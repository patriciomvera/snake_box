import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s40943 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3162407) (lf 129754720993336) (lf 155655)) (node (lf 1044936279962452104) (lf 1144021520621748288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527527676485877768) (lf 9150449851752004452406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899561) (lf 846766899831537684) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739467) (lf 3408225) (lf 1006739467) (lf 1006739467)) (node (lf 133602945179827) (lf 7084324430306089467934) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 1080977167783559246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 127554087092272) (lf 7584211023) (lf 7584211023))) (node (node (lf 98966046916740) (lf 819744752982736926) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 9297933724652820332584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827015) (lf 720654014831771656) (lf 1827015) (lf 1827015)) (node (lf 16980582645) (lf 104466222448676) (lf 16980582645) (lf 16980582645))) (node (node (lf 88255274414894044026257412) (lf 900818886352863267) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139650863194270) (lf 9371846803936382615596) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892547) (lf 8707628891700623392780) (lf 1892547) (lf 1892547)) (node (lf 1711436586065690716) (lf 1062953977073467434) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 1099008064202113132) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 112156629106755) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 1144014369366736950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 97866467393556) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167489029) (lf 3195245) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864341) (lf 9297969747952281223198) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412361) (lf 87970057805832) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341966) (lf 114361827065936) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3825377289) (lf 1116999920575774750) (lf 3825377289) (lf 3825377289)) (node (lf 35737953542185) (lf 7527136365566029725736) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 90169080578056) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 846770199574429734) (lf 8523800631) (lf 8523800631))) (node (node (lf 6912663591) (lf 1144013272338382900) (lf 6912663591) (lf 6912663591)) (node (lf 106115624304800) (lf 9372062976718496792620) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564517) (lf 1062953975060201484) (lf 7852564517) (lf 7852564517)) (node (lf 1720444884832075870) (lf 12348489776) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674276) (lf 136347495694371) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 8855355995265201438784) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722662957) (lf 90170691289124) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10671480967) (lf 3408249) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 9150449838557864919070) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948557) (lf 122609506451536) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 15839002732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 107213658783784) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 1134999473396383784) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056347) (lf 936852085713534984) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 1044938478783889446) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 31339370061863) (lf 1080963977066709046) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713432342661) (lf 9150449850652492824628) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1062937482520002574) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 15570108464) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 11208417415) (lf 11208417415)) (node (lf 3288703017) (lf 1144050655733727352) (lf 3288703017) (lf 3288703017)) (node (lf 130306960662733) (lf 9372081002112122585152) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091597) (lf 801734202898137130) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114359947870348) (lf 3408255) (lf 114359947870348) (lf 114359947870348)) (node (lf 11437512781245968695334) (lf 1144001175227203614) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 729159) (lf 103366441721912) (lf 729159) (lf 729159)) (node (lf 68727597867123) (lf 104464610885668) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12886220958) (lf 94568939520044) (lf 12886220958) (lf 12886220958)) (node (lf 106115557138605) (lf 9150404810258172526636) (lf 106115557138605) (lf 106115557138605)) (node (lf 1827023) (lf 765699906978791436) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 855781797144182826) (lf 2056315) (lf 2056315))) (node (node (lf 89462576903014139050622984) (lf 105559559241763) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13893165191) (lf 9298086853637220974644) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 8560117990604973473806) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 129754318340146) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 130854635929710) (lf 1204357)) (node (lf 876587) (lf 109962102308936) (lf 876587) (lf 876587)) (node (lf 110514274869385) (lf 8855337975369133785142) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 846767999343181844) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 8855211861385427648542) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967695) (lf 9372081009808703979598) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 103366039699506) (lf 8523735119) (lf 8523735119))) (node (node (lf 188423) (lf 864777994370547742) (lf 188423) (lf 188423)) (node (lf 9076653868811560468630) (lf 7527082322370501181480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 87970057420808) (lf 2023575) (lf 2023575)) (node (lf 16712114357) (lf 1062952877159186468) (lf 16712114357) (lf 16712114357))) (node (node (lf 99517145063557) (lf 927848737702264884) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926222979120) (lf 9371864818334892130348) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925283) (lf 103363488645132) (lf 1925283) (lf 1925283)) (node (lf 139105067180221) (lf 8781695107665167712298) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 114362363281476) (lf 2483101701)) (node (lf 59926403915789) (lf 1135019267223158860) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 9298276005921082507318) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 101165002326036) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758472331) (lf 3285391) (lf 13758472331) (lf 13758472331)) (node (lf 11363716797751741415444) (lf 7527091324072197799966) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 62127843418185) (lf 78070896001038) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 127556100817000) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832359645192) (lf 774711505823563816) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 66524279119913) (lf 9150449844055423057960) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007699) (lf 91268592222216) (lf 1007699) (lf 1007699)) (node (lf 16712130791) (lf 1044926379994775590) (lf 16712130791) (lf 16712130791))) (node (node (lf 100616656707719) (lf 878307492667850806) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 7527091336166825705524) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 114358605185036) (lf 15638241477) (lf 15638241477)) (node (lf 140204578889919) (lf 129754989428784) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 138546787385379) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 8855365002464456196160) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 936838893184614436) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722761) (lf 3539321) (lf 9597722761) (lf 9597722761)) (node (lf 134702859460773) (lf 8855337962174994251806) (lf 134702859460773) (lf 134702859460773)) (node (lf 942163) (lf 14966620196) (lf 942163) (lf 942163)) (node (lf 1085498367919587536) (lf 6789149506826970382372) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 105014166282395) (lf 1144021519011135528) (lf 105014166282395) (lf 105014166282395)) (node (lf 864792845495992488) (lf 9372062974519473537064) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389402717) (lf 9002947931467330224136) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543862660726840) (lf 8560226090190170095654) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57728185999399) (lf 1116999922186387510) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758931077) (lf 9150485879449511854132) (lf 13758931077) (lf 13758931077)) (node (lf 16577847527) (lf 738668407435853838) (lf 16577847527) (lf 16577847527)) (node (lf 3211529) (lf 16375513136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2751537159) (lf 3539279) (lf 2751537159) (lf 2751537159)) (node (lf 7583703081) (lf 6346436652957855711262) (lf 7583703081) (lf 7583703081)) (node (lf 130305886822541) (lf 1135017065582428232) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 882798996190953514) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10109185075051545919507) (lf 3539327) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 11437512780695877238806) (lf 9298275992726942973982) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974931) (lf 114361826435152) (lf 974931) (lf 974931)) (node (lf 68727597867061) (lf 1062939679261065252) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 352291) (lf 1116999921515298860) (lf 352291) (lf 352291)) (node (lf 105565801316524) (lf 7527136367765052981292) (lf 105565801316524) (lf 105565801316524)) (node (lf 12986944728738600517712) (lf 6272631652368769122316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833459) (lf 8560118005998136262698) (lf 8523833459) (lf 8523833459))) (node (node (lf 128104447402149) (lf 1080969471201902627) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 1135006070466150452) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487591464) (lf 1071960074937548814) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490077) (lf 1071960077756121144) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 13154877508) (lf 1204359)) (node (lf 1053936882281627786) (lf 1117002671837872200) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 9371864823832450269238) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 104463537143828) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 6715425577628246376478) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 1135043453861691488) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 103366442352696) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159251) (lf 918841536971112478) (lf 12282159251) (lf 12282159251)) (node (lf 3825655861) (lf 9371756729744811786280) (lf 3825655861) (lf 3825655861)) (node (lf 8120967257) (lf 936836692550746120) (lf 8120967257) (lf 8120967257)) (node (lf 16443547829) (lf 1062953976670814244) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641602578041397330052) (lf 107214464090164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926222979120) (lf 1080958476085887020) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315726437) (lf 855781795130916876) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 104465550426160) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 129756331606096) (lf 4630618117)) (node (lf 130303739125925) (lf 1117005970372755534) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214411) (lf 7600959383852160712768) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 12617678868) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996995749) (lf 9150404802561591132190) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858317001) (lf 10738196528) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 13154648132) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579275) (lf 819747502097350696) (lf 10671579275) (lf 10671579275)) (node (lf 8120705081) (lf 7600959370658021179432) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 104462731837448) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 846774597621006374) (lf 17114783975) (lf 17114783975))) (node (node (lf 1035920284480454790) (lf 918841538581725238) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 9150404814656219037748) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 134149814779916) (lf 15906676901) (lf 15906676901)) (node (lf 1148555360443547838) (lf 129755123646512) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 3288653839) (lf 139646433230883) (lf 3288653839) (lf 3288653839)) (node (lf 100344827939109294114947084) (lf 1116998268757999680) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 765703206855852070) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026924169) (lf 3391869) (lf 14026924169) (lf 14026924169)) (node (lf 9002857885867424759972) (lf 918821191845249054) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832672917) (lf 103365502197802) (lf 14832672917) (lf 14832672917)) (node (lf 7852679219) (lf 91270471270436) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014032031887) (lf 878301994438541356) (lf 105014032031887) (lf 105014032031887)) (node (lf 1116998273120780456) (lf 810742497369554988) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1024093) (lf 6124958620587021942796) (lf 1024093) (lf 1024093)) (node (lf 136905641238713) (lf 129753513033766) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727649128485) (lf 900825483422728227) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 918833286473154612) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 828740400520232974) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 101167015591986) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152082650513412) (lf 3490135) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446953) (lf 7379454321087469649950) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707800064226900869260) (lf 9372081006510169096264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 1071950180540858410) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013756563) (lf 756694358199435294) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 6715389554328785485864) (lf 105015777091735) (lf 105015777091735)) (node (lf 974919) (lf 13154017348) (lf 974919) (lf 974919)) (node (lf 13724936101522781798452) (lf 855781796741529636) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1400995) (lf 1144008874291871788) (lf 1400995) (lf 1400995)) (node (lf 1135012671898681516) (lf 9150449846254446313516) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114833147) (lf 882808892466692138) (lf 17114833147) (lf 17114833147))) (node (node (lf 101716168319113) (lf 1116998271643877440) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 9372026952319524274228) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 8781713106670514438158) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440927) (lf 1044939579503476792) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3326259) (lf 15839232108) (lf 1335435)) (node (lf 26941055131661) (lf 1144024269602144328) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035209) (lf 9371873831031705026614) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 6789203541226405904404) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 7600869293167915466782) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 9372063014101892137072) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 1062950677867495480) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 819742003734659206) (lf 86867861594142) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524816023607) (lf 8855256902879259574312) (lf 66524816023607) (lf 66524816023607)) (node (lf 991321) (lf 738665108900970504) (lf 991321) (lf 991321)) (node (lf 8121147495) (lf 127554355527716) (lf 8121147495) (lf 8121147495))) (node (node (lf 8412526040113556504708) (lf 1116999922052169780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171361) (lf 9150666019036560490540) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852630117) (lf 8707691942095406694412) (lf 7852630117) (lf 7852630117)) (node (lf 9335178535360133824700) (lf 104465953128496) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 134155988795496) (lf 10000343173)) (node (lf 103915460010125) (lf 131948912312355) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 9298059838636526469184) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712141) (lf 114359142055956) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301723143) (lf 3277173) (lf 5301723143) (lf 5301723143)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448521) (lf 14966833312) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510795824) (lf 13959954512) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 19059671060) (lf 927848736896958504) (lf 19059671060) (lf 19059671060)) (node (lf 136901614297269) (lf 9150503887250951602216) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 7674674271766769500168) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 7674674288259443916838) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 26940786663461) (lf 100066497658934) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940559313576148996) (lf 7527136372163099492404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 103364831592462) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 936856480001851440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 7449436199) (lf 1117024662070427760) (lf 7449436199) (lf 7449436199)) (node (lf 112713566560397) (lf 9298239982621621616704) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 104464746020902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14027071629) (lf 3506557) (lf 14027071629) (lf 14027071629)) (node (lf 9002857885867424645268) (lf 9298086841542593069086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134155184308372) (lf 12751364144) (lf 134155184308372) (lf 134155184308372)) (node (lf 16577880243) (lf 8707628904894762926116) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140627843104910) (lf 878307491996762156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 21073182770) (lf 7084369473998944649260) (lf 21073182770) (lf 21073182770)) (node (lf 794719) (lf 855765302456254476) (lf 794719) (lf 794719)) (node (lf 1121531563521802424) (lf 104465013538858) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 31339370061833) (lf 918839882200645667) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893181639) (lf 9371864822732938641460) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755017) (lf 9529851918) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375385) (lf 12617924658) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13490004101) (lf 3490139) (lf 13490004101) (lf 13490004101)) (node (lf 3691405331) (lf 9297915704756752678942) (lf 3691405331) (lf 3691405331)) (node (lf 1695823) (lf 1144026463994642508) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 12617777200) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 172037) (lf 810734797835231262) (lf 172037) (lf 172037)) (node (lf 100617327796375) (lf 7600833269868454576168) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 15838576723) (lf 1827033) (lf 1827033)) (node (lf 16980549875) (lf 855785095276462116) (lf 16980549875) (lf 16980549875))) (node (node (lf 55528894341157) (lf 878301994975412276) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833759) (lf 7600959372857044434988) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 6567806579146423091212) (lf 1876163) (lf 1876163)) (node (lf 17114816747) (lf 1071960076816597034) (lf 17114816747) (lf 17114816747))) (node (node (lf 828755251310133384) (lf 1135014321366990912) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 7379562420672666271798) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 936836693356052500) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 8707800052675719594040) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375401) (lf 130854232637496) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 9298023804341949300790) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 7674584206371291693076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 133602810945683) (lf 7379472335485979164702) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644900102929432590) (lf 1117005965339394126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438324303) (lf 129753110380592) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 819741998096760862) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9371720700947792756776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023647) (lf 6789041405042750504968) (lf 2023647) (lf 2023647)) (node (lf 139104933028021) (lf 882808892064038948) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517413531813) (lf 900818886352986164) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796011678) (lf 7600977387255553949740) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892515) (lf 93467883945996) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347548) (lf 1098982774092496938) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1089541) (lf 3424567) (lf 15839248492) (lf 1089541)) (node (lf 26941055082509) (lf 112163273048140) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 9150666024534118629430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 846777894947979284) (lf 16846266603) (lf 16846266603))) (node (node (lf 5167751181) (lf 3244397) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 9371756724247253647390) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434569) (lf 666609716234977292) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983758) (lf 129754989854828) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1261038683465875464) (lf 1134996726899245086) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362543157) (lf 7600923341861002149928) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 747672308155727880) (lf 1007709) (lf 1007709)) (node (lf 7986798647) (lf 828753594659766310) (lf 7986798647) (lf 7986798647))) (node (node (lf 6912532487) (lf 1144013269854871604) (lf 6912532487) (lf 6912532487)) (node (lf 106115624272032) (lf 9372080991117006307372) (lf 106115624272032) (lf 106115624272032)) (node (lf 6778560549) (lf 1098982772079230988) (lf 6778560549) (lf 6778560549)) (node (lf 1720444884563640414) (lf 12752224304) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 136350381572192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 9150503900445091135552) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 828752502127525924) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025317) (lf 9298023791147809767454) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 1310803) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 15973220462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 157236471259158) (lf 1116999921246863400) (lf 157236471259158) (lf 157236471259158)) (node (lf 136902151184565) (lf 1144006672785342504) (lf 136902151184565) (lf 136902151184565)) (node (lf 1126021967398912154) (lf 1044938476770623496) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 13872496543863466164280) (lf 1098981674312433702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26940786663433) (lf 1080963973643788342) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369576645) (lf 9298023803242437673012) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 1071944681774759950) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1071986461069115440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 1144050657881211000) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 9371864833728054919240) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 828755800662409258) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114359947870344) (lf 3441023) (lf 114359947870344) (lf 114359947870344)) (node (lf 11437512781245968695318) (lf 9150666011339979096094) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 974937) (lf 104465953349688) (lf 974937) (lf 974937)) (node (lf 66528306159669) (lf 882795691481890852) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1335331) (lf 94564442988588) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 9297978762848117375020) (lf 139101174472885) (lf 139101174472885)) (node (lf 2089183) (lf 87970325856268) (lf 2089183) (lf 2089183)) (node (lf 8523849851) (lf 8707664936990316838954) (lf 8523849851) (lf 8523849851))) (node (node (lf 89464347826477860678582280) (lf 105564055797824) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15503777927) (lf 9371873829932193398836) (lf 15503777927) (lf 15503777927)) (node (lf 62129453998121) (lf 101164599672846) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391773) (lf 134152364916786) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1556668) (lf 1335429)) (node (lf 94569476931722) (lf 109957605818435) (lf 94569476931722) (lf 94569476931722)) (node (lf 128107132035271) (lf 9371846809433940754486) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 765693303735009300) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 1089970077883973778) (lf 9150359766565317345310) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 131405532717199) (lf 1117024657037197408) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 104465551327282) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 450583) (lf 878307491057238046) (lf 450583) (lf 450583)) (node (lf 1515577) (lf 810740298346299432) (lf 1515577) (lf 1515577)) (node (lf 1108007568620961942) (lf 828750301493657608) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16980549861) (lf 1071960076413943844) (lf 16980549861) (lf 16980549861))) (node (node (lf 125906229469349) (lf 98962489376803) (lf 125906229469349) (lf 125906229469349)) (node (lf 21475369016) (lf 927836087681400876) (lf 21475369016) (lf 21475369016)) (node (lf 1990851) (lf 104463000272908) (lf 1990851) (lf 1990851)) (node (lf 139104664527069) (lf 129753781469226) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 129755526299716) (lf 4630585349)) (node (lf 11068532859376786292748) (lf 1135019269370642508) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7181279307) (lf 9372062982216054931510) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 104466222317588) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988677) (lf 3375473) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447603) (lf 7600878300367170224158) (lf 103916265447603) (lf 103916265447603)) (node (lf 62128917192781) (lf 103363623149582) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 129755124072556) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261056277933637640) (lf 878296496611885096) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8120639541) (lf 9298023796645367906344) (lf 8120639541) (lf 8120639541)) (node (lf 1007691) (lf 846770197561163784) (lf 1007691) (lf 1007691)) (node (lf 16712130743) (lf 1062940778772693030) (lf 16712130743) (lf 16712130743))) (node (node (lf 127005875314855) (lf 900819991971561526) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 7600878312461798129716) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445)) (node (lf 140204578824383) (lf 130854501072944) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686631) (lf 138549404860512) (lf 3288686631) (lf 3288686631)) (node (lf 100344827939109294114947140) (lf 9150512907644345892928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630956) (lf 1044925284241702948) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805698701) (lf 3187075) (lf 10805698701) (lf 10805698701)) (node (lf 134702859460757) (lf 9150485867354883948574) (lf 134702859460757) (lf 134702859460757)) (node (lf 679955) (lf 104464745390118) (lf 679955) (lf 679955)) (node (lf 132507124990160) (lf 846768000416923684) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 105014166282391) (lf 810742501865848876) (lf 105014166282391) (lf 105014166282391)) (node (lf 9150449853405433594024) (lf 9372080988917983051816) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 794717) (lf 114358336749576) (lf 794717) (lf 794717)) (node (lf 13872496542763149099064) (lf 114360350015526) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727112241161) (lf 1135007172595253302) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369543813) (lf 9298059832039456702516) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 846766899428884494) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 846777896961245234) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4899020807) (lf 3211601) (lf 4899020807) (lf 4899020807)) (node (lf 7583834161) (lf 6641584558137745408030) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629901) (lf 1144024264971386952) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 936842191719497770) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 107215269134371) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 9372062969021915398174) (lf 105015777091763) (lf 105015777091763)) (node (lf 679959) (lf 1540179) (lf 679959) (lf 679959)) (node (lf 66528306044981) (lf 11006246948) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 417827) (lf 1135001675037114412) (lf 417827) (lf 417827)) (node (lf 138551351550132) (lf 7600923344060025405484) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457348696) (lf 738667307924226060) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1040507) (lf 8707691958588081111082) (lf 1040507) (lf 1040507))) (node (node (lf 101716168335497) (lf 1080969474624847936) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 1144013269855109172) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 12617629710) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522845) (lf 1098981675520393272) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 1044949475376562256) (lf 1335431)) (node (lf 128654337392778) (lf 1135017068199903304) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107668906181) (lf 927841585239539766) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 936830091722620948) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476885643) (lf 3178857) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 7084360459103108497438) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 1144050653250650208) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 104465953980472) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 927848736225869854) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136309) (lf 7084369471799921393704) (lf 66524279136309) (lf 66524279136309)) (node (lf 794713) (lf 10738532360) (lf 794713) (lf 794713)) (node (lf 9298276040563618513076) (lf 12752027684) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113757855906) (lf 1080962877555081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421881) (lf 1116987273641721900) (lf 106115691421881) (lf 106115691421881)) (node (lf 7852597349) (lf 8707664920497642422284) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703804) (lf 1062947375842476080) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 130855843250256) (lf 4630683653)) (node (lf 103915460059277) (lf 1135020366734786638) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772262603) (lf 900825485033406528) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1062953975597072404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 9297978755151535980574) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178595533) (lf 101165807853624) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722499121) (lf 1044949473497514064) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86871821664394) (lf 864783498371137576) (lf 86871821664394) (lf 86871821664394)) (node (lf 8120639529) (lf 900812290893873192) (lf 8120639529) (lf 8120639529)) (node (lf 2056413) (lf 1044909887320358920) (lf 2056413) (lf 2056413)) (node (lf 17114783927) (lf 855781796875747366) (lf 17114783927) (lf 17114783927))) (node (node (lf 8486322021408760414342) (lf 927841589735833654) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 9297978767246163886132) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 738678309348737038) (lf 16443547845) (lf 16443547845)) (node (lf 1148555359906676926) (lf 130854635290672) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 4764803079) (lf 4764803079)) (node (lf 7449485351) (lf 139648916504672) (lf 7449485351) (lf 7449485351)) (node (lf 100344827939109294114897932) (lf 1135012667535917120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 91270202916902) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14027071631) (lf 3416479) (lf 14027071631) (lf 14027071631)) (node (lf 9002857885867424759956) (lf 9150503881753393463326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443285653) (lf 122608164356138) (lf 16443285653) (lf 16443285653)) (node (lf 16577896691) (lf 765702099828031524) (lf 16577896691) (lf 16577896691))) (node (node (lf 105014031999119) (lf 864785690750451747) (lf 105014031999119) (lf 105014031999119)) (node (lf 1116998273120764072) (lf 9150395803058917769260) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810637) (lf 8781289767206029213708) (lf 1810637) (lf 1810637)) (node (lf 136904835801273) (lf 801734195516145706) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31338833158153) (lf 900825489529700416) (lf 31338833158153) (lf 31338833158153)) (node (lf 6912860231) (lf 8855355988668131672116) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266164902) (lf 103363622862862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 104466222563378) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520455) (lf 3539287) (lf 11342520455) (lf 11342520455)) (node (lf 11216124835161333661736) (lf 756691605259616286) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8707854109071898132620) (lf 1080976068271931468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 1098971778305130538) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 801725406134829203) (lf 756691603313459230) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 101717107859607) (lf 7084324435803647606824) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 1098992666072997968) (lf 581655) (lf 581655)) (node (lf 139104933028083) (lf 9002812838871671652388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1466531) (lf 1144008871808360492) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 9298023798844391161900) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 90169349013516) (lf 1892581) (lf 1892581)) (node (lf 16980599027) (lf 936852087995236394) (lf 16980599027) (lf 16980599027))) (node (node (lf 128105521160357) (lf 1116998268757762112) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 9298276004821570879540) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 765699907515662356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473695) (lf 1062953978012991544) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597579) (lf 3391797) (lf 15973449838) (lf 1597579)) (node (lf 59926672416811) (lf 927853686511222860) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 1080963973644025910) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 846774596413046804) (lf 7315742795) (lf 7315742795))) (node (node (lf 3020005387) (lf 3342697) (lf 3020005387) (lf 3020005387)) (node (lf 64324987412501) (lf 810734800788160542) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 9372081028500401651824) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374758) (lf 1071957877122252856) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1543675913) (lf 107212987695134) (lf 1543675913) (lf 1543675913)) (node (lf 3825655849) (lf 9150404808059149271080) (lf 3825655849) (lf 3825655849)) (node (lf 1777865) (lf 6789140484234552836104) (lf 1777865) (lf 1777865)) (node (lf 8121147447) (lf 129753378816036) (lf 8121147447) (lf 8121147447))) (node (node (lf 1368103) (lf 1135006073083625524) (lf 1368103) (lf 1368103)) (node (lf 869299194305118368) (lf 9298239971626505338924) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637)) (node (lf 1139544861982818492) (lf 936849882931986480) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 130857722298476) (lf 11074084997)) (node (lf 130304812884133) (lf 131952334995552) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634004080183119200394) (lf 9371846814931498893376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722712109) (lf 129752305074196) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5301854223) (lf 3342709) (lf 5301854223) (lf 5301854223)) (node (lf 103916265447589) (lf 7600923336363444011038) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948559) (lf 107762877620292) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488242360368) (lf 1062977066146562152) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 19059671052) (lf 92365419511843) (lf 19059671052) (lf 19059671052)) (node (lf 106115288719529) (lf 9371864816135868874792) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826971) (lf 8560117987306438590472) (lf 1826971) (lf 1826971)) (node (lf 66528440393785) (lf 8560118003799113007142) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31338833174565) (lf 100062001127478) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940561512599404548) (lf 7600923348458071916596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 104464343220238) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 1044949469739221040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 11208302727) (lf 11208302727)) (node (lf 7449436175) (lf 1135039060579942512) (lf 7449436175) (lf 7449436175)) (node (lf 130305886871693) (lf 9372026958916594040896) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1071947981517602854) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14027071625) (lf 3539325) (lf 14027071625) (lf 14027071625)) (node (lf 1499191) (lf 1080950779504492574) (lf 1499191) (lf 1499191)) (node (lf 134154915709076) (lf 12751462448) (lf 134154915709076) (lf 134154915709076)) (node (lf 16846315699) (lf 93469494558756) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140627843072142) (lf 918841537910636588) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 21073182762) (lf 7527091331768779194412) (lf 21073182762) (lf 21073182762)) (node (lf 778319) (lf 8707529812508821061644) (lf 778319) (lf 778319)) (node (lf 9187586568371679461560) (lf 936842186350526506) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57728186064937) (lf 918839888039215168) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503794375) (lf 927840485727911988) (lf 15503794375) (lf 15503794375)) (node (lf 66527500754985) (lf 846774596010393614) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408153) (lf 1062953977610338354) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490266249) (lf 3539291) (lf 13490266249) (lf 13490266249)) (node (lf 7717969971) (lf 9371702681051725103134) (lf 7717969971) (lf 7717969971)) (node (lf 61028197556295) (lf 9372026965513663807564) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 12751994928) (lf 1957999) (lf 1957999))) (node (node (lf 434197) (lf 810737553727979550) (lf 434197) (lf 434197)) (node (lf 105015642742935) (lf 774711501327269928) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 15839518828) (lf 1777863) (lf 1777863)) (node (lf 139104664576181) (lf 8560118002699601379364) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88253503491431971867082756) (lf 864790095440904244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565935550622) (lf 900814489917128748) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876131) (lf 6789167508031340363788) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 12617859114) (lf 2072701) (lf 2072701))) (node (node (lf 1044936279962468516) (lf 1144019866924613667) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485877828) (lf 7527136373262611120182) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 10738630676) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 114361557975096) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 134152767569976) (lf 1106053)) (node (lf 368683) (lf 927851487487967304) (lf 368683) (lf 368683)) (node (lf 114912455614661) (lf 9371810780636921724982) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 9002749779680795328532) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5033271307) (lf 3473761) (lf 5033271307) (lf 5033271307)) (node (lf 819754100241744018) (lf 7527046288075924013086) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 100949364644899552838074382) (lf 1135020364117311566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735147) (lf 130852622024752) (lf 8523735147) (lf 8523735147))) (node (node (lf 188435) (lf 878301993499017246) (lf 188435) (lf 188435)) (node (lf 9076626847213796245654) (lf 6715425583125804515368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 855762003652886536) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 936852087592583204) (lf 16712114405) (lf 16712114405))) (node (node (lf 95119098552453) (lf 900827139937992756) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 918828888426643500) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 801717702841729036) (lf 1990891) (lf 1990891)) (node (lf 1711436585663037532) (lf 12752076842) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 872488965) (lf 3506487) (lf 15973466222) (lf 872488965)) (node (lf 59926672416805) (lf 1080976073842098252) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 9298239977124063477814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 7674674278363839266836) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797121270128132100) (lf 3309933) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363446580124630417428) (lf 7084369466302363254814) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 62128917192783) (lf 122608298328076) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 130854501482606) (lf 1974385) (lf 1974385))) (node (node (lf 1261056275651919880) (lf 1135014319085289502) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 66524816023605) (lf 864783493874843688) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007711) (lf 6789149491433807593480) (lf 1007711) (lf 1007711)) (node (lf 16712130803) (lf 103365233475622) (lf 16712130803) (lf 16712130803))) (node (node (lf 56628540137479) (lf 1144021519816441908) (lf 56628540137479) (lf 56628540137479)) (node (lf 106115490054304) (lf 7084369478396991160372) (lf 106115490054304) (lf 106115490054304)) (node (lf 15906709733) (lf 12751831052) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529118) (lf 107764756545584) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 136347495694403) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 9371864829330008408128) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 103365100175396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892837519) (lf 3449251) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025301) (lf 9371810767442782191646) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080978823360118984) (lf 122608164306980) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1085498367919587536) (lf 16375873652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 157236471259150) (lf 1135014319756378152) (lf 157236471259150) (lf 157236471259150)) (node (lf 136901614280873) (lf 9150666016837537234984) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810525) (lf 12617580552) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 12617826342) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57727649128487) (lf 1080971125167358006) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490495621) (lf 9371810779537410097204) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 10738581518) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 15838576688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703085) (lf 1144052854756982908) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 1080973869248675912) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 103365502828586) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114359947853960) (lf 3473791) (lf 114359947853960) (lf 114359947853960)) (node (lf 93696104703966975552176150) (lf 9298239963929923944478) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729111) (lf 936849883133509688) (lf 729111) (lf 729111)) (node (lf 68727329415221) (lf 936838887815643172) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 303139) (lf 107213927219244) (lf 303139) (lf 303139)) (node (lf 139101174472877) (lf 9371765739143089799212) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826975) (lf 1062937482385784844) (lf 1826975) (lf 1826975)) (node (lf 8389615723) (lf 846777896424374314) (lf 8389615723) (lf 8389615723))) (node (node (lf 101716168335525) (lf 105559559266368) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 1080962874132398132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 104466222268430) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440925) (lf 104466222612536) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 936856487249707076) (lf 1597573)) (node (lf 128654404575394) (lf 109964249792584) (lf 128654404575394) (lf 128654404575394)) (node (lf 128106595147913) (lf 918834385984782390) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 855777397621211156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177395601554) (lf 9297933719155262193694) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532684431) (lf 1135039055815114848) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 1071954578587369522) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558581) (lf 9150395800859894513704) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 104464343171080) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 1098981674178215972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 98966986031156) (lf 99517413499013) (lf 99517413499013)) (node (lf 21475369008) (lf 9150512896649229615148) (lf 21475369008) (lf 21475369008)) (node (lf 1990819) (lf 1062926485121531916) (lf 1990819) (lf 1990819)) (node (lf 139104664527037) (lf 130853293113386) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 8781695128555888640080) (lf 1409392645)) (node (lf 103915460059301) (lf 1144026468625399884) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214667) (lf 9372080996614564446262) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 1044938477575929876) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472325) (lf 3441009) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740197) (lf 819742000042917918) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192777) (lf 936830091924209684) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 130854635700334) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261056277933621256) (lf 810740302842593320) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362543145) (lf 9371810772940340330536) (lf 4362543145) (lf 4362543145)) (node (lf 12765696389844770111562) (lf 828737101985349640) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 17114783987) (lf 11140464678) (lf 17114783987) (lf 17114783987))) (node (node (lf 819747502366670982) (lf 900827140072210486) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 614467) (lf 819754094670823476) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413)) (node (lf 140204310388927) (lf 1540144) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 3288686607) (lf 138546787385411) (lf 3288686607) (lf 3288686607)) (node (lf 100344237589254090412032012) (lf 9371873836529263165504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 1062939682751217700) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14026924173) (lf 3219847) (lf 14026924173) (lf 14026924173)) (node (lf 134702322458773) (lf 9298059819944828796958) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564237461) (lf 11140751398) (lf 14564237461) (lf 14564237461)) (node (lf 132507124957392) (lf 7674593222366639472676) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 105014166282383) (lf 878300894926897196) (lf 105014166282383) (lf 105014166282383)) (node (lf 1116998273120780468) (lf 6715425585324827770924) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369933) (lf 127552476479496) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554793) (lf 127554489745446) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31339370061861) (lf 1135014320695902262) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 9371846808334429126708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 8707610878401625505806) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 855785096215986226) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899020805) (lf 3359063) (lf 4899020805) (lf 4899020805)) (node (lf 62125695672361) (lf 6715371534432717832222) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898132676) (lf 9150666034429723279432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1044928582776586282) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403094675) (lf 10939531331) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 9372080983420424912926) (lf 101717107957927) (lf 101717107957927)) (node (lf 778311) (lf 1827004) (lf 778311) (lf 778311)) (node (lf 68727329300533) (lf 6789203550022498926628) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351843) (lf 1135014320024813612) (lf 1351843) (lf 1351843)) (node (lf 138551351550124) (lf 864785692898099244) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457315920) (lf 846766899294666764) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1007731) (lf 101166478721066) (lf 1007731) (lf 1007731))) (node (node (lf 128105521160359) (lf 1080971125838446656) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 9150666023434607001652) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803303) (lf 1071961174449176590) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 12617973816) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 13960183888) (lf 1597575)) (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 8855364996966898057270) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 1062930883168043028) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 7379508364282998194206) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125265038) (lf 1144052852273938528) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 936849888300892216) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282224791) (lf 86867861331998) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 7379517376979811090472) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901705) (lf 6125057697579801018376) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 8560226089090658467876) (lf 2023543) (lf 2023543))) (node (node (lf 8412490009117514285188) (lf 1080971125033140276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 1135001672419639340) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258181) (lf 97865930522636) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054572732) (lf 11945787440) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 129757942218856) (lf 4630814725)) (node (lf 130304812884139) (lf 1135020368882270286) (lf 130304812884139) (lf 130304812884139)) (node (lf 13758980235) (lf 8855337980866691924032) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 12751896596) (lf 1941613) (lf 1941613))) (node (node (lf 2080497675) (lf 3178869) (lf 2080497675) (lf 2080497675)) (node (lf 99517816152213) (lf 9371765731446508404766) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448525) (lf 12751994963) (lf 14027448525) (lf 14027448525)) (node (lf 62129454063665) (lf 1062963872007028816) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 19059081228) (lf 878307491728326696) (lf 19059081228) (lf 19059081228)) (node (lf 106115288719541) (lf 9371846801737359360040) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 9127198728) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 846777896155938854) (lf 16577781943) (lf 16577781943))) (node (node (lf 1035927981061849222) (lf 927848737836482614) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 9371765743541136310324) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 765699907113009166) (lf 16443547813) (lf 16443547813)) (node (lf 1148553160883421374) (lf 134153170223152) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4764852231) (lf 3424585) (lf 4764852231) (lf 4764852231)) (node (lf 7449485327) (lf 139646433230915) (lf 7449485327) (lf 7449485327)) (node (lf 114912724082885) (lf 1144019866924875840) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 828753601639153702) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10805682313) (lf 3441021) (lf 10805682313) (lf 10805682313)) (node (lf 9002839869819446395028) (lf 9298077834343338311710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184308420) (lf 12617146416) (lf 134155184308420) (lf 134155184308420)) (node (lf 16846332147) (lf 846770199440212004) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191075032088930599054) (lf 864785697394393132) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8254808107) (lf 9297969755648862617644) (lf 8254808107) (lf 8254808107)) (node (lf 2072797) (lf 6272559594774731063308) (lf 2072797) (lf 2072797)) (node (lf 1121531563521933528) (lf 828755793683021866) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57728185999397) (lf 900825483422752832) (lf 57728185999397) (lf 57728185999397)) (node (lf 6912794631) (lf 9150503893848021368884) (lf 6912794631) (lf 6912794631)) (node (lf 1908841) (lf 104463134490638) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 1071960077353467954) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13490004103) (lf 3359067) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 8855193846986918133790) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1117004865827766348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 11409817642) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 7379472340983537303592) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 13959323728) (lf 974871) (lf 974871)) (node (lf 16712114419) (lf 97867541135396) (lf 16712114419) (lf 16712114419))) (node (node (lf 1351717) (lf 1144021519279570988) (lf 1351717) (lf 1351717)) (node (lf 140200686117047) (lf 9371810775139363586092) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925349) (lf 8781397853597086302220) (lf 1925349) (lf 1925349)) (node (lf 16980599019) (lf 1044938479052324906) (lf 16980599019) (lf 16980599019))) (node (node (lf 128104447385737) (lf 1116999922857476160) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 9372062981116543303732) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 87970862727188) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490079) (lf 12752191544) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 16376103028) (lf 1335443)) (node (lf 24741897609229) (lf 112156629106723) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 1116992771199860790) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 855781795667787796) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489035) (lf 3391851) (lf 5167489035) (lf 5167489035)) (node (lf 31339638464533) (lf 8855247890182446678046) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 9372081032898448162936) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 12349341752) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3825393685) (lf 1080971123556745246) (lf 3825393685) (lf 3825393685)) (node (lf 66524279136297) (lf 9371765736944066543656) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040025) (lf 846766899026231304) (lf 2040025) (lf 2040025)) (node (lf 8523800691) (lf 134151425392676) (lf 8523800691) (lf 8523800691))) (node (node (lf 3691323431) (lf 1135014320561684532) (lf 3691323431) (lf 3691323431)) (node (lf 106115624304824) (lf 9372026947921477763116) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 1062952875548573708) (lf 7315693605) (lf 7315693605)) (node (lf 2089087) (lf 1044936275599491120) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 134156257230956) (lf 13221568645)) (node (lf 130303739076749) (lf 131948912312387) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 7600977398250670227520) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 134150351650836) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480971) (lf 3252619) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447573) (lf 864777996316704798) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 107762877718596) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 1071984265401319528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 156136825323532) (lf 92369916264488) (lf 156136825323532) (lf 156136825323532)) (node (lf 136902151184567) (lf 1080956277062631464) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 101166210285606) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 22542605918217) (lf 107214598307894) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963909) (lf 864790090944610356) (lf 13758963909) (lf 13758963909)) (node (lf 7047274567) (lf 882793497424855054) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 13959299120) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 7449403407) (lf 1144046259834699888) (lf 7449403407) (lf 7449403407)) (node (lf 130306155323589) (lf 9298276011418640646208) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 11141382182) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87970460827784) (lf 3359103) (lf 87970460827784) (lf 87970460827784)) (node (lf 31339772796967) (lf 1116979577060327454) (lf 31339772796967) (lf 31339772796967)) (node (lf 134155184144532) (lf 114354779979824) (lf 134155184144532) (lf 134155184144532)) (node (lf 1126035163149394098) (lf 828752495148138532) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 8191210140077751713934) (lf 927848737165393964) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 172631513251882) (lf 819749696624312364) (lf 172631513251882) (lf 172631513251882)) (node (lf 1040479) (lf 81373255860236) (lf 1040479) (lf 1040479)) (node (lf 1121531562716496056) (lf 1062942977795948586) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 57727649128457) (lf 918841539252813888) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 8855364995867386429492) (lf 13490512007) (lf 13490512007)) (node (lf 66527500738633) (lf 846777894545326094) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424537) (lf 12752142386) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812293645844612) (lf 3318163) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031301390908245950482) (lf 6641602572536254922782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 9372062994310682837068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 107762877497392) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147925139) (lf 810734798842003486) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 8855211866882985787432) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 6789032397843495747592) (lf 2023641) (lf 2023641)) (node (lf 16443662517) (lf 9002839860469435924516) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274378863047984037892) (lf 864790088998453300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650863194294) (lf 9150485875051465343020) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925351) (lf 846770197829599244) (lf 1925351) (lf 1925351)) (node (lf 1711436586065756268) (lf 936853187506864170) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1044928033423917192) (lf 1144019869408149568) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135164195684672269221896) (lf 864791190456238134) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 6567779561946705330196) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309861) (lf 8707908139066776682552) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1138821) (lf 3506473) (lf 127556101046376) (lf 1138821)) (node (lf 352267) (lf 109957605818403) (lf 352267) (lf 352267)) (node (lf 128106595147973) (lf 900819987475267638) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 90169885884436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177462849698) (lf 774706003769131038) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 131405666967755) (lf 1144027563506270286) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438291535) (lf 1310768) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253975) (lf 864780749256523806) (lf 253975) (lf 253975)) (node (lf 9076653869361651826838) (lf 7084360464600666636328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 765699906710355976) (lf 1630359) (lf 1630359)) (node (lf 136905641205941) (lf 1044938478649671716) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125905692598437) (lf 918841538447507508) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926222979120) (lf 9150503889449974857772) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 828739301008605196) (lf 1925315) (lf 1925315)) (node (lf 139105067245805) (lf 114360618450986) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 16376119412) (lf 1409359877)) (node (lf 59926672416781) (lf 1117004870861127756) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988683) (lf 3342701) (lf 11610988683) (lf 11610988683)) (node (lf 11363716797751741530132) (lf 7379517371482252951582) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53331750395977) (lf 765690007548936206) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1540256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056277933637652) (lf 1144021518340046878) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 3825639465) (lf 8855301938875533361192) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 8560036922513145774088) (lf 680011) (lf 680011)) (node (lf 17114800375) (lf 936839987327270950) (lf 17114800375) (lf 17114800375))) (node (node (lf 88859811120682653817520134) (lf 864791194952532022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 7379517383576880857140) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645)) (node (lf 140204578889967) (lf 127555966140464) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 136352529055840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 927847082797678656) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 104464611803172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394254614662) (lf 3506553) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996881045) (lf 900806793335734302) (lf 103915996881045) (lf 103915996881045)) (node (lf 680003) (lf 122608298524708) (lf 680003) (lf 680003)) (node (lf 132507124990184) (lf 747687701318516772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1288081172555022350) (lf 1144006675268616232) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 136902151184553) (lf 9298275998224501112872) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321741) (lf 12751798280) (lf 6510321741) (lf 6510321741)) (node (lf 113643491687329514818043960) (lf 12752044070) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31338833174537) (lf 1116992774085738550) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369609413) (lf 900818887963639860) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 6272631653468280750094) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 15972810800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1122313) (lf 1122313)) (node (lf 4362477609) (lf 1144052856904466556) (lf 4362477609) (lf 4362477609)) (node (lf 121509793800333) (lf 1117002666804510792) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 104465014456362) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 11437512781245968597014) (lf 9372026940224896368670) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 680007) (lf 12348710968) (lf 680007) (lf 680007)) (node (lf 68727597867109) (lf 1044925280483147812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 319523) (lf 1116987276527599660) (lf 319523) (lf 319523)) (node (lf 139100905971885) (lf 7379562415175108132908) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517712) (lf 10738565132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1024123) (lf 855785095679115306) (lf 1024123) (lf 1024123))) (node (node (lf 92919941079177) (lf 107215269396544) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 1116991671688233012) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 1044938477173276686) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473693) (lf 936852088934760504) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 1044942878306795588) (lf 1138823)) (node (lf 1053936882281627786) (lf 1080973874818842696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035269) (lf 8855355989767643299894) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063144) (lf 8707628896098669903892) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 1144046255204073568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 11946688562) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546515) (lf 918821190502735902) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813353) (lf 9297969753449839362088) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 882793497022201864) (lf 6510288969) (lf 6510288969)) (node (lf 16980549813) (lf 12617809956) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229502117) (lf 98962489499700) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926222979120) (lf 9371873825534146887724) (lf 175926222979120) (lf 175926222979120)) (node (lf 8929278100447367282850) (lf 9395634188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104127525053) (lf 828760191729549360) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 127557308317776) (lf 2483134469)) (node (lf 95119232770189) (lf 113262784675918) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 7527172407557188288576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 1098981673104474132) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758734477) (lf 3457393) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740181) (lf 8855256897381701435422) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078755400) (lf 10738098224) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 1556640) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671579283) (lf 878300894658461736) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023593) (lf 7527172394363048755240) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827037) (lf 103363220209672) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 6789203551122010554406) (lf 16577880247) (lf 16577880247))) (node (node (lf 1035927981128999074) (lf 918834390481076278) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 8855256909476329340980) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 130851279847436) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443678942) (lf 114361960628272) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 7449485355) (lf 138551552344160) (lf 7449485355) (lf 7449485355)) (node (lf 100344827885064449117683724) (lf 1080969471202164800) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091627) (lf 11007164452) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805698697) (lf 3375485) (lf 10805698697) (lf 10805698697)) (node (lf 6936804533563976614036) (lf 9371846796239801221150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449493) (lf 93464058789930) (lf 16443449493) (lf 16443449493)) (node (lf 132506990739664) (lf 8560036937906308562980) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 105014032031895) (lf 819749701120606252) (lf 105014032031895) (lf 105014032031895)) (node (lf 1116994424628740264) (lf 7084360466799689891884) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 761933) (lf 129751499767816) (lf 761933) (lf 761933)) (node (lf 136905775456441) (lf 8781713119864653971494) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26940786647049) (lf 1144021519950659638) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 7600977391653600460852) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 846770197963816974) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 9002839868166017318962) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899282953) (lf 3424599) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446957) (lf 7084306415907579953182) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 9372062992111659581512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 1062942981286101034) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013707411) (lf 756691601501478942) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 6641602578033813061672) (lf 105015777091751) (lf 105015777091751)) (node (lf 974943) (lf 1827006) (lf 974943) (lf 974943)) (node (lf 13724918087124272316468) (lf 846774597486788644) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1368227) (lf 1144008871808172067) (lf 1368227) (lf 1368227)) (node (lf 138551150149804) (lf 8855301941074556616748) (lf 138551150149804) (lf 138551150149804)) (node (lf 843877) (lf 855774098549407756) (lf 843877) (lf 843877)) (node (lf 1007723) (lf 104466222497834) (lf 1007723) (lf 1007723))) (node (node (lf 128104447402121) (lf 1116998268757737507) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 9298239976024551850036) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 8781695092272004923406) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408159) (lf 882809992917844024) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 15570796648) (lf 1204363)) (node (lf 26941055131685) (lf 1144024267454660680) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668971721) (lf 9150512902146787754038) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052578913616040) (lf 9932505108) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 7527082316872943042590) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 9298276037806919712880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1044936279357980728) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159239) (lf 89620801650718) (lf 12282159239) (lf 12282159239)) (node (lf 4362543159) (lf 819747497601056808) (lf 4362543159) (lf 4362543159)) (node (lf 729161) (lf 6272631650169745866760) (lf 729161) (lf 729161)) (node (lf 8523817079) (lf 114360215797796) (lf 8523817079) (lf 8523817079))) (node (node (lf 8412526037914533249156) (lf 1116991674574110772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691389089) (lf 1144008871808598060) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 855785093665849356) (lf 7047258149) (lf 7047258149)) (node (lf 1139548160517701820) (lf 103366441500720) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 130857453863016) (lf 9463472261)) (node (lf 130303739125901) (lf 1144027568137027662) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 9150485886046581620800) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 9002947938064399990804) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080497671) (lf 3195253) (lf 2080497671) (lf 2080497671)) (node (lf 134702322573477) (lf 7379562407478526738462) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178595529) (lf 12751994975) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 1071971071261786192) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 156136825323532) (lf 918841537642201128) (lf 156136825323532) (lf 156136825323532)) (node (lf 101717107974313) (lf 918826689403387944) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 846777894142672904) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 855785095410679846) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 100062001020963) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 7379562419573154644020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 87970460073998) (lf 15369543845) (lf 15369543845)) (node (lf 9408965512754617893054) (lf 1556528) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 9597689991) (lf 9597689991)) (node (lf 2886000655) (lf 139651063988320) (lf 2886000655) (lf 2886000655)) (node (lf 130305886871749) (lf 9150666030031676768320) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 103365234393126) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026907785) (lf 3473789) (lf 14026907785) (lf 14026907785)) (node (lf 9002857884217955877012) (lf 9150512888952648220702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960776175764) (lf 14966816816) (lf 120960776175764) (lf 120960776175764)) (node (lf 16443662515) (lf 855777398694952996) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140627843104918) (lf 864785690951942188) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 21072592938) (lf 9371756731943835041836) (lf 21072592938) (lf 21072592938)) (node (lf 16980353229) (lf 666609713886167052) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 103365501911082) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112224777) (lf 900827140743299136) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 1062927584633159694) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424531) (lf 1098981675117740082) (lf 3424531) (lf 3424531)))) (node (node (node (lf 11342520453) (lf 3391835) (lf 11342520453) (lf 11342520453)) (node (lf 3691421747) (lf 9150341752166807830558) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1135019264605683788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 101165807632432) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 172051) (lf 878296495940796446) (lf 172051) (lf 172051)) (node (lf 105015642841255) (lf 7527046293573482151976) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 1071984262045827155) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641320629) (lf 846777896021721124) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29140078370853) (lf 819754099167117364) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200686117023) (lf 7527172396562072010796) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 765688905688498188) (lf 1990885) (lf 1990885)) (node (lf 17114816755) (lf 1062952877561839658) (lf 17114816755) (lf 17114816755))) (node (node (lf 128105521160329) (lf 1135012670153392192) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 9372080995515052818484) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 103364831641620) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522847) (lf 8560226100085774745656) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 15570813032) (lf 1597587)) (node (lf 59926403964965) (lf 112161125564492) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 1135007169977778230) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 109412288176133265261412394) (lf 9002812830075578630164) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3020005381) (lf 3178861) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864357) (lf 9150395795362336374814) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434573) (lf 87970057707528) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788374734) (lf 12752224416) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3825393673) (lf 1116982328389730334) (lf 3825393673) (lf 3825393673)) (node (lf 8120639543) (lf 7379562412976084877352) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 8560027915313891016712) (lf 16711885001) (lf 16711885001)) (node (lf 8523800679) (lf 765703199339659302) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691307015) (lf 1144013269854748707) (lf 3691307015) (lf 3691307015)) (node (lf 869299194305118368) (lf 9298276000423524368428) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 12617613324) (lf 7852564549) (lf 7852564549)) (node (lf 1720444884832141406) (lf 1062950674377408560) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 131954482479200) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162635) (lf 918839883542921280) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930661) (lf 765702107344224292) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706443) (lf 3375481) (lf 13892706443) (lf 13892706443)) (node (lf 134702859493557) (lf 8855301933377975222302) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 114359947386960) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107217) (lf 15570567272) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 156136825323532) (lf 92365419733032) (lf 156136825323532) (lf 156136825323532)) (node (lf 136901614297257) (lf 1116985074618466344) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663131) (lf 882808890184990728) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 104466222465062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727112241189) (lf 1080963973643681827) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 8855301945472603127860) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 1044923084010487822) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 1071984262045827120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 1360113478563840014) (lf 1135043458626453624) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 114912724033677) (lf 9372062987713613070400) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 93469226172458) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114358739894408) (lf 3383707) (lf 114358739894408) (lf 114358739894408)) (node (lf 11437233557518980268054) (lf 1134993975838244894) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 729171) (lf 1826864) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 103365099257892) (lf 2007157) (lf 2007157))) (node (node (lf 12953329823) (lf 94564442800163) (lf 12953329823) (lf 12953329823)) (node (lf 172631513251882) (lf 8855256905078282829868) (lf 172631513251882) (lf 172631513251882)) (node (lf 778271) (lf 738678309214519308) (lf 778271) (lf 778271)) (node (lf 1121530463204868280) (lf 11408900138) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 57728185999369) (lf 927848738507571264) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 9150512901047276126260) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 7674674275065304383502) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 127555295051826) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 6715389548831227346974) (lf 100617462112403) (lf 100617462112403)) (node (lf 100948774286038799349235726) (lf 9372081008709192351820) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523751535) (lf 114359947362352) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147925125) (lf 819741997224189982) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 9150359772062875484200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 76974940848136) (lf 1777815) (lf 1777815)) (node (lf 139104933028069) (lf 101166076067876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274414891845003001860) (lf 878307492533633076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019871287656606) (lf 9298059827641410191404) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990887) (lf 855777397084340236) (lf 1990887) (lf 1990887)) (node (lf 1711436586065756252) (lf 1044939578563952682) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1044936279962468488) (lf 1144019866924638272) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135754527523827993837576) (lf 8855301946572114755638) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899593) (lf 6789140490831622602772) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326245) (lf 127555697705016) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p40943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448c8c7838506f609ac19c83691f59465e2e087270d1617e42c7837b05d61b728c8c0ef0509448e8b087270a3a1d641858755070a24a4495918f06f20d248c891230a8a2bec2ac91958a26464e8ae856aa24724ac49491610e4e14743aa8759070a136426a82bd055e16a436e9122a32324ac49491610e4e14743aa917d870a14cc3b8877709aa0db42d49123a24645f28c7c5630f621ed429987790eee170426a85a90b1d463609c918ba22a1f6a881c1072206050a8c4d069024d461e0839132a30b044c1ee850aa30717e489151818fda237c41a838ca18317042d290c0a2ff09dc7ec517d95fa45f45795161a2c22bea8bec26b1f5945868be854922c145f628985590ad6220446988d122c21b7c8b9517b8dee1c1c2c7517984d60e3a8b7c7270ac61bcc37f877122dd1fd63fa8359111220ba8bbc6f70e0e45b28bac88111a623448b9c7670efd45c613b8fd2a2df1ebc8b6c68b0d1e163a8b5c31105c5458e2ae9162a2d3237c43f51298aba44a28b3c56506e6459608a8156a2c715ac43f88df22531fb446e9128a27f157489f51618e022c02895c5512255457e09880bd02a9209e4208826a2bb0e2c8adc887111220f28acc1270fb2237c8abc7ed0285455628f86050eb9454e43f915191be23728a7c6050d9d45362ab86610f2d452e2ae87210f3d452630286cca28f144c2b551458f3e450e46e88df106a0e2a8a0c67f0f4144fe2a491072262234427188d3110215aa89ec7672277157c086827706b220ac46987ef028544e61ec8422a26f41d43bf513591a62342899c55f028544c62ae8763220e1e7c897c8d1225b234c470512b8aba1d8c88388d111a61fbc4709129828613d43cf51278b821eba892c77f0ad641d683a88d0a2471c9c2b185ed0b1e1de434587aea2431c1488fc5e90b1d447637986ff0b1d446e44487f4a2331cac3ac5117a0ee04e288ac8d30fc5444e2848758a223221c44488c6a21f415c1c5910d8fda442e46f8834a213158c39387b0a20f1d8c3bf5105a0ae440e09c91018fda43fe46f87e0a1fb155487dc51d09b143e639390f78e1243d628e8758a1e704c40ab417d806a05f2878c553077a135a877c3310a3204aa876c08b211d43ae2e885cf0a1543a6316869aa1cf1ccc3d847c382de17443e140f18b0a1624078828aa1cb231c3efc8890fbd438e2d2860e8467169c307421182e2022c1198210a157189c045823704211fe685587f8a17b171c85e50e18126150a86fc51f0a1511de2e6862d08ee06d286ec6270419435e0b990d6a1b716cc38950d98b821a6a86bc0ef0572424a86ac72b21a7147c305875aa1a3023c10750cf875211241dd484b90fa212a866c45b08d6150a865c0ef007e0402325c6a70c9543261ee802087730ea41dc50c782e615f42c281b500220a32862c173001e005c0da857f0519192e30c864aa187146c28550c18d7a184245dc61d0b3a192a3e1c06303651d7e3e188ba8eaf1d5c27e875e912f22f444b50bf8c4219c285ec05f03691f4646687d0a177237c45f47b98f72000a85cc5b10ce142de3178542a16b05b402282c7033142ce28d84d8a163119422b8542902b232c40a479b8a7a11ca3c9c7930a661e6a45cc0630a1522a62e0860e90930ea41dd86f10f7f212445488b88f77039c368816b108621243dd87bf102a22e413e831f0ddd42be0b6804104720642856c05f036142ae466880ca15306b40d7800f0afa084a848c16d212119e60b68678914f1f0c453480191962002853c16d009216dc0cb489f913e1932448c5710f862242312c6230c4a150a852c117060d428600186ef21421ee2851c8152143232c45a509f8c4e083a84ec3af009216dc1e6509b8a3a136a000c16b03920b7400044258aa611b2000c425000209f223bc00f041d11c623b853108e1426621a84728fab21f43ea4847917a211a84bc16d009216dc0ca48a391461fee45e87faa12b18c404a8210a1271b5c14550918b6a1b5c14580090331423e316820e8cf30a1414380090aee066233ac6750aea19e2846c8df0fd9422e2e0860ca11316bc3c85087828e13dc3f888c510dd38b678382a31c5942162c786910ce5420e047862704252b261c78a719186231441c46178c2e29c456585e11591185e30b8a770bbe29d230bc5e30bca2b8a30ac6170ae6185268fc1c50372347a838c56120e1104e20984070a154206316869c9ffb18bc10746af8d5e1ad43598ffc8d5f3e743578f9ea0ff417c0ae907d826200822f5c3db07ba06d2212c5bf034d107e21284fb083d17a631586290a8515be2f5856f0bd141ee0988096a0f3152c09b856920ef1f8c83ac8d3110141ce214844c90cf10e424b47a98ac6142c3d485428f8b1f1443344b18ac20f6421884b1092141c61ec8494a0df10c4236506d8db60a2a835cd231a5a072469946a18c5a084a34fc6a10afa1a7a834c7ed11be1f62833c733070141962af876b028a418e3cf90618fea2224473486b81260842257c3f5076e12bc42288cd10d5417e087812f02b941762d3860ca0b70c941c550598caa199c2c750578abe411a82ac6570cd2163a829c30d20a309dc171504f84ee0a9a826c999132e163a825c519063e1d12824d04918020c445e0504986460c5c5d85047821a050a822c5130acd410e044808d0a8541062c48575008a066281fc16502f9) (ReplayFast.packedGroup 6 0x497e197925ea4c3222c41f8390a0b715648fe915b20b5497e2ac91fd110e222441e9234915f22c4457511389fe444a92ec5570cc21e4292dc7290bda1d5292cc50b0eaa18141f252578216471292ac5570f21494e1e184d4a4a3475c3ee88c5110647528ebc127025603d407d806f169e2d9c87ec55521671c3c859506b8e02475a0efcf2903be41aa40fc721033a042c28982e7103e237c3ec812701ea03ec5a7870321f9493e1979234a49b06741735245896e41c291ac267071d202e458880aa45f042c17281cb025545163b391238e2e050a886c33115fd2c0e38b876314d12c063a283018602234257fc10715fb0e2c886913295f744d441b4af98aa203ec57bd1612316049a57ac10715e71dac0a1c55d02852bc628c923495df15743b58331245929a62ae914492571b7c3ca492994d22bc48918aff125224ac57d85590a222bcc57783950732491458185630e6643cc3da87b1160219ec29987610a9244942b586df10fe220446f88d310be21d43f188d1245e1e0427f851b027204ec1838af501ea173426e91a9078e2bdc3218441094e2bf4296869309ce11f457c520991be1e7e46e879e95df2bc4579912315fe2bec9228b0306ea43cc58085490a2215642b5888111a623448318aef066a1d9c3f187330ac604e489280f50dbe0b6484b920909b9492e37e87110b1d492607f80fd0041491e3749124a48b2bec8918aff23bf14442ac854b0ad621fc46f88dd0e2e477a921c5df080149062838505060548fe2aa8798a47b10c42a1523b85b20bb416b52398df2163a91bc5590a921d8c8fa5235824e43943a252338fc204ea180c8d311810bfe17f8509060148c63f4888911b1418e3b386e90efd050e8318142a1e71ccc9034a6995f6448c57f85110ab2152c2b5887f11be1fb48798a69020e050a917caf10e660dd49038b010ece1dfc09c80f50dbe158c26c92098a661ec2903c563241143ce579912315fe14442ac854b0ad6220446988d10fc621fc46f887510be2bc4494892b0aca04541b9815b22ca02cc9038b010ece1e043bf813902761b7c37480f515de0cd426c84dd09fa146c1838af500be43cc1e48af7094e110429680c509ce11fc57c520795e22bcc8b3854122462bfc28885590a9615ac44088d30fc6481c09c439f866a0e7a916c717228948ae3f188d3245320dc1c55227a2160e32911c5592445489607a813895e7448c57f8afb0ab22bcc911d1fd2443221c444883d243f0cc41c551658a6a14bc8b2521d8ab2445c8fe521b91a648663f18138a2631c5c89851258ab214442a49124a42f0b8c90ac35924272084908c8d31055483e46f881e9f9b09dc7e650bba176207a906d151117d21b646f886d09ed482e39687310b1d480e36f8744907f210441f51f191ca21964588864a3271984260847295e32bc48f8919302be480a904c7710f61481e07d8aef06c6481638785550f2947c657891f12407480c53452018abe4802901d20315f546f62af91bca407157c8918aff0a2248062a5856b10fe237c3f69046a3ff1c3c8eb50518e360c4c82851fd8a22152c2b551fb8c86177c81a51f98aba1e7a8fbc5590e361dac8fac79f22a615aa8f8d19323e22c0c8f9c3771d5d464e57d8af122462bfc57983190ab214442a59192a3e32bc457d855d22462bfc288854b0ad621fc46f88dd0aba448c57f871b23bd47be13b8358a3db14548f5c5df0e9147a633a8e82a28315748a045678a1e12b42b351e7818a12c28f2c7730f29478e25d8494a3c313c4200514b8ed6452a8d3c5f923ba163a8b0c0fb0271448e57d854b22462c0c2ae914710fe237c46e91e1234e458487a51e1a2462c0c2ae871523bf1dac3cf51dd8c9e1dd43c851298b56064a87fc763027243fc89451db8aca0dcc879805702b543ce2b2837322ce43cc8ecc12f004146f63b191bd208d475e2aa84d8a3ab152c8a351d38ed6473a8e8c55d0cfe09ac1c6883511be1fb446e814309ea1e8a8e7c55d239d455e8ab91468fef21043fb51cf90fe221c46f88891052237441e835b0f424736127838ca3770c5c8dd51cb8a821e528e4c399238f0e5c80551b5918a208a8d3d1b5234e0cf4578810b0616448c581855d15f647162a58513228e049c8e1c883238323143ee51bf8e521c942c751bda0c2452a8ddc76b228546e627b87d911be21b28dbc8df236d450e8a1914aa217442c46e51b7906a0e228dacaf30616448c5818afb232b15742a59194a3671a4c24751b18ac60ddc0ab85410f6145660859158a35f15642b4915790fe237c0839156a2d345a43f651598a2615648ac51a98ef21ddc2c75123a352448c579872722c224a428e875906860cf45778af104ee46c48d78397072637da8d7c5630f6246bc3bb8286a363448c579833d15e20d0c57782770e4e24a48d89191072e46ba8d8d12315e61c9c4948343067a2bbc5788277232246bc1c98e88a35f158c3d88fd30ee20dba8d6c03f0202005c05851ab8eee1b728d4d12315e61c9c8b090f5234f0d0c07d8aeea34b096c7d551a3818a12428d0c55309b1467e1de84d4a33b12d4218846ea33720f488d8144a333109c23a5197813204ea8c7c6430f0945f64448886a2474584393851d0eaa24a4495917d125624a48b087270a3a1d543ac9123231e0e142b187af232e2bf4495892922c21c9c28e87550eb2)) (q (ReplayFast.packedGroup 6 0x41c8a250478a320ccc03785e5025643943a443158e2e1d8c2a886e90e8a230446988d10efd09c68db851d1252207c8db9047065a1dc418a91ff172209c41c3883511be1fb43939187150e439c380855520d61d643ca9291857a0d228dbc81f12520cb482391ff252209c41c88839118a230c41a88df0fda2e4c4948271065a1dc42f085190e9213d48998fa1236e0d42948c315172247fe40f89290ab20cb413391fea4e71284949512982da44a2930c7030eb1411e494881f065a207c4948315208e49845cb876b24e549f607a8122a4e72e44138838714d220e427a84e3118a1f749485261865a15648ca8b9d04e247fe93091d4a08f0cb482391ff0a364ad2937c6df024e49b607a84d8a4d71dd43b9858e864312d423643158642147418a4855918a21524a6d27d0ead1bfe8e1812286430c5493587270642181496d43219252207c18a926b24da1dc439385630f5e0c2c19087590e061bcc37f894b129a45b2936d26b062a1dc439385630f5e1a4c347910924da439c963816106d23a4417882eb0a160ec41f2801324e549b618a926b0e4e49b43aa875d0e060d22936c31524d61dc439385630f5e1af493687030aaa1e42936c36906923fb2935c315103e24a49368605065a49ac5cb926f25ba2d72935c32d0c0a465496e926b16c94b7639592db8e021d52935c60502161c043aa871524d54ae632d92b8a4db0c5440f8929065a49b440f831525b624a290cc8d301ea486296dc32d16f601bc83580f502464b3e3ee88c510720e2a936c54b232a2e04037906b01ea466a197c0f505a90c5618a851b065d497e94a8386a36f439c54347eb90821faa8cdd18d02450c5640f8929065a411c3b883151726466c873926c862b411c3b8832d0ab2152c92f8315256e46da18ac77121ce0c5441b88d30fc645845a9870f24f5411e196904723ff2e5c9168b92a08f0cb48238ba1239f144c8e750478a9615648fe922d1102234c3f1813922c203d48ff8b56865f24a440f832d259e0cbc8238b7b150e145c037810725b304ac96bd0692265411e3b8925f208e2df2967c929103e0cb496b877121ce4b3c5c9926d96ba1c6c93652cfa08e4b3c5be52d79252207c197d2b5065e2dea95ac32d256a46545d052b58ab214448fe91cf110e220c5c08889118a01bc2f288c70fba4a6694c812aa3372a1c3b8856323364ad295cc64f0b1d46de95c87ed04ce46da967c55923fa221c444883d259d466e2af86931716099c05d919aa5ab126c5c252d3857a0da2968c6fb0e1a45b2916c55d0ed648b2197cb93172e179428a832f2411493e3a488bf0f3f237c2ae879ea08f1564287924f0e2a411c19791fd0bca479a823d24f0e6615645b092d31516411c3f688df10fe4adc96852d3a59e20f44448887254e4b42927c5630ab21ebc34992d110fe221c46f88890fda20f496790e7249e4ae654592b917194b46287854b0ab247f42b484a117194b3e927831596c20c5491a51cf8a9615643b591cf0ad5479e8888748903f207c5b651d7864e2d3a8d9c7d911bb237c46e914a903f46cc28e89292366207c5b792c916ea1dc439392cf16ce475c5ac90e7258e05841b482691cf1475e289854b0ab20c6c08591d70fb21f7446f88c50fda220c82b9045150212ac2528b6923ce2daa967c5130a96156403784ad0bc64114440888311a623143f188550fba45842008b4f09e61c0c8eb830b0eb14b262ac91d5257b21fc46f88dd22df1dac8a0481f903e2dd428e87710e4e25644aa916f2212144c964875906f60c2c95e481f903e2d6428e92c8a59b152c2ac911720894b2e3308792a5931cac2a592c7169e458419380fb0fc6234c3ed81230e0201bc3aa860516cd4b1e395870306721d6240fc31b103d44b639092bf254a20ae896882aa58b152c961c76b22c7458c27292c189c6050a95fc76b23dd46ce4948b7123662db2904c55d0ed61c5c3a49209117d46ce199851923be2dd495f8b6f257a46cc54052bf8ab20ccc28c85e123aa221c4418889118a231c3ee874909ea475a95ec7710a9615648738b590216475c3ed87dd11a623143f1888322c215a45a792bb16d212749538b6aa577155c330870f0f21466635b847d0c6a466295cc0bb02894ade2b18693256b1ebc3d9873306f54ace288876b22c5468e2b283d90972468a958c31d255f1c6c3a452ad818a2daa955c8d30fc604ea873c56506f2439a954c09908a14a9e2b28693018a1ebc28291e2a54b1dac8fc52a3893215944aa8959094e12845b48b6b0cc203142188155092211cc097813107c24a860568020a3eb1dac2ae91f4a53f13548cf83c30ce54a7607d926707214a6e94b8386a53313d43a4529782724a5688a883690471fc446288232499466e8cd8386a5270f442005291824e4a3e07a928d8a3a41aa945c16d05a14a263938758a50f12ac25684a516d22d9c2588b6aa4ef0b4493b82d2a50b205c3e0c00310fa1f02941c54b22af157c8ab508f82e2423a940c107024d49fe04c80dea4fb1af43c9527b8aaa49e691284d8a4ef01140ca5251813204da8d9c5110abe041c1999250a13f0f648d9485f91be217a096c171213d048e09684e5024549d68a888aaa4e71c9c8b792718eaa46ac8c1526f8e4249b6085926b833a48d4173920f106949a62918138a4cf049c932d1c11071498e27284e305cd) (q (ReplayFast.packedGroup 6 0x207c5b9855104e214745b69317110621548e084010806405427983b506e204943849198a3fb01f48fbc039007a135a8f1c11700ba142a8edc4ad16d943fe1e384d49e2f207c5b98f1721fe130c25f91d796de46be97f8b68a1ff3c5c138851d12522db487f8605235e019c8ea8ebf1d72220c8e091d716d212745b583d90836425c72781d11d0d475e28e90f1233e471607a870923ae048a8d7cb6d1252107c98083bd16d62da424e8d1126263aca87fcb6d103e09c45b791af1d722dbc255928716d2032487f51af96da147475c84ab094a2da45b583bd07b2107278bc81f16e61544138851d1e2e126426184b9097e2dbc5b58b6916da10a432193171102445442c913508960ed43c0878524d2469e36f919981ea136a78bc2710a3a207c4aa89591e2e181436686cf0c42466433b83bd233e106c37a83db0b1d46662d685af0eaa141420d4f1782c22db440f8b7316de3c5c95680d521fe2da48c2c67526053c5e5b7881f16e61544138851d12522db40b092ad23aa4c1c440885921ba17fc7de81cf03b23c5c7fd81950326425c161804509b54486211841f26020f3c1de8b6b16d210a424e868908f9440e0888020a1ff154c1de919f08e211bc2d684330ce1437620f9301076a0ef497e50cf8ab64662854c31b245d427e2f691a6a10b1bd4890507f86464a7283cc621210912be1d484ae9a3f4a9c95b48df822a476a469c55121fd23362ac91c49197157c88148498b3e21223ddc2950f7523162b2907e9187156483c48bd8e42493245bc513235d22c628891f6914315448b0489d896e427a44dc56123c505f62d1817c911f1544883488d8ab247f2444c565230921f60b890a88c971644325487b82e2437243cc59b219d11de0b884769083070c68f41458abe05122b6c5590ad909f60b5827c876f0ea41db43bb87520eea0c0c165030111fe2ad847e828f157c0a347a18aba1e823d2c55d0f4912162ad84848907156c241447d8ab611f2240c55b090105fe0b2817e82f705940bd4831908220c2437c88910dd1f5e44487d68fd322243f448579112215a001c8bd00051f2e45e87ca90ef233445b4845919a211243ac8cd114120264588808909f231442740e9918a03a2402c8c51009217646288c2903b231440e461f91a6187a428c8d310a12166469885c9037234c40d483391be2162414c8df10511ef641987bc90e720cc44d484d90662132217c87d085d1f3643e87cc8ae3232c2b843d791960f5a3dcc8cb0f71187e44e861e8ae322342b84871911e15c2296c87b0a5921be43c852c90b321d4296485190ee14b227bc87309ed213e43784f68faf21c427b442f90b210ba1ebc84f07ad1ef642883d681d31f5c07440038f7a000a98cc71715e5069e0b381a68acf15642b353178a2615a62ac8568a33f146c2a9919e8f4715743d1504b8e36412a976c55525d9449e2b19126a32305cc8c850bd82de42f2868c17121a1435619f90d4a15b05bc85650ed82e243b2841c1712105424e0b99092a1230adc84845eb82de17aa98ac5cd21013ff60b88ffc90cf1584433506d82e641b2350c1710d4106660b68198832f05b40cb486b82e221aa0c9c16d032506560b68194832305b40c841b382de06ca0dac16f0369082e0b8820a836305bc0d841af82de06ba0d6c16f035910ee1d9843a879b0ebc1e644918ac212421f2c3b107c9084e0b88212841b05c4106420f82e2083a249c5610925123e2b0848e892b158424a44978ac2125a3dbc5630f6d1ebe2b187ae8f67158c3d9428b82e60a2a146c17305190a260b98288850b05cc142428782e60a1a0adc56502b505562b2815482af15940ab41598aca05623d8c5630f611ed62b187b4a2131dc488450f386ea43ca8d5c72d235542ae0b890aaa12b05c484a505f8aca417a989c5d503ae107c84b8e48a62317543ab530f8eb21d5c92d8725234d4c3628f86050eb54c2e3bc87770d1e460c8bd875682bb15940ae52dfa5be049a74cc6750c863a62984c3db0a1545de393875522ee1eba983cb6f16e6352c25f930596d219d43218d4ea607190c81852fba6022dac2118421097e0ed497d8b68a6030f6425c8422a5ff19d43218ec0a55b12949569286a5fb2da45b592fb8c8610a422552f98216411628985590256470c82252f7886211ca97ac51f25e718143aa52f180ce04a2977c10b05cd4bb63859252a24f1cc489352eb8e161be48b652e98e2e1c6c5ba8b5925cf1dc48734f39833a3ce2972c64f24154b8e2b083d90a154b8615082a31ded48ce90887eea2bf15948af47ed8fda237c91952578ab20c6c92b52df82162d6296ec55122e515ae2a885590ad622043f1c8d30fc6451e2a8813891a31d643ae86f7230509c61388b730aa224a45b888d10a362db45b388878ab2451c3eec8871106222446288c70fba4a628eac55923a923465b8851912520ccc1388b7316da15648ea88871106222446288c70fba4a645b388d116de17843a484f5238a03d41b690f116d219d4321901891a309c45b98b7116da15648ea888111a624a44438889118e220c46287dd25322d9c46887e310fe237c43a855109860db43b3813902761e0407a90f116d211042238ce90a594b6e05e80c100414a6628c833300de179494c52b5917e47fe46f87ed20ad214e296885311be21d28dbc5590ad545163b39124a0d7) (ReplayFast.packedGroup 6 0x2f49245313a1ba220c8e0885d1102216443f885f0a961464859812709e613d43a287490dbe17542ef931316ce0ed428d919f26022da45b5842908961a9c23e50b38aaa146407a80fb249a2d3c8598b66a62717542ef841f16cd4c46067807711894c1e1b69014a60b0cdc7fd50a583524292981c08b01614be697c8740a5ff046c8a3527f9102216443f885f0a36182498090f10846107c5b58b69079e0ed4214847f089a02cc93f52df8dbe412a926c85d249a4b7c1da86df09b94bf602485b703314be627883faa5bf177c3a5529da11a21fc2b6524d90aa21742ef83fb09e21d22917c5190ad947163b887aea35f4bac3d75185885211f202ec05d16d9377e3ed8371a22a228202ec3711bbe036c02e854b0a2643744408883222a21548e09185231f147402b80f501f6115c5a785530e12136c1da924d16ce427420185d5040143762a593169bbf2db41b88ddf00ba144c98b88811106445442a91c121ba46168e28124a1bb377c98b888310aa144c1b8805d0a3a015c07a80fb08ae2d3c298870909b60ed486e8b6707fa0f3c1e88d4b16d6033c24850dd80f6182c21185050eb50dc66ef805d00ae0c2c19f8b59021641145b6405d96da0dc402e80670a3a015c2a58513262e220444191152382461491790dd0c0e130c1009161169e1c240c591af24f94376289854b262e220c8e08881230a2da489a851d00ae2dbc8c7924d0eae180494e928d0aaa437294ec54b262e220488a914716e549f626a84d901fe0f32926c60b0ead463e2a586df0e02463c5b951c580ae13cc0858b5922c2451c5a78b730e12155486a91c516cd48be1b8805d0a26152c98b88832382461442a8881222a14742a984bf096a2d9c5b583d122c22d3c38484d5076a4c441fd51c58a3a1cac8b08b4f0e1213543ad83b50baa0fea8c2c05706160cfc96f405d80ce147402b80f501f6115c9468b4f0a8a154c384834516da136c98b83b51102216489a91850c0e130c02e518596d22dcc5b7864322ef112c295878086e32db42898370a1bb478c26a437186e2377c033851d00ae4c5c0b0887f0aca217c8bb90dd0c0e461408f810b16b20cfc3958e2504021d6c02287090e0a06628c2c05721ba181c1b881610aca377c98b887f10be45dc44191c100ce049c1858201230a42741858ddf262e220488a851d22c22d3c38484d5235f1d6c2aa87150e4e46ba8c2c51d084614143ae50dd86e205842b28ddf262e21fc42f888110b245dc033851d00ae2dbc8c2811f02162d6419f872b1c4a471486e87010aaa13543ad85a923c7011c1e6518586e205842b28ddf262e21fc42f917711064704093805700ce377c98b888110b22dbc18590dd16ce0dc40b08b69230a0f3c1f583d116d6031424880df084e0264226518580ae377c98b888110b22dbc18590dd16ce220c42a911516d214748b08b4f0e121d5c2ea83fb076a13542aa918516e5437628e860b084643742828b730e021d6a8bbc0670a3a015c4aa895901ea03ec0908457251a2d3c2998709068a136c8e2860722ee08045ba9121213947165b98b6916de19d43218ff886e3377c03380570fa62d9c28b83709bbf152c5b6437196da015c03387d316ce01b4035855308ae10f44ab8953262e058443f885f1e2e471408f810b020a2d6419f872b06e2377c46180810007000c05251c580ae1f4c5b381611e2e4c5c44191c110aa220488a855308ae14740939161169e1c2426a83b507f6175418587090ead46be5ba923716e53c5e1e783d116d603146fcc431092134463808756998319fc3d1481f8c6a11ca3e9c3bd04e1115e28e80f501f648bc26c4371816603140a68b6b090619ec34487b516e909c6305841e8007000c3e9413fa0f21b3202ed09d0401015e40f8b730aa209c428e89291e2e2d9c037851700ae126402e84bb16d62db41e89317256e220c5ac885523821cac20085d50eba0c2c19c812301f62d3a02ec371103e24a41388b730aa23c5c5b3806f00ae145c5b785e308ae0ed493e91ae80af24a478b8b6700de207c5b9855104e214745b68cc10942129c5b58b690aa610c402b846f238a135c04c87db01ea445409f405786e22db478b8b67198212845b584a716d210c4494806f0792344c03e805700ba1242660c37116da24a478b8b6700de207c5b9855104e214746608d11256e2d6439591e300fa00e401e924d1bf10dc678b8b670a2e24a4037881f16e6154413883710932034c94e84bb09822dac5b48b6d02c210a41e8931710fe220c42f8855238211f41fe83b5238a14d495b8b59022a05741bc868916e94ade18d92f8a53b0dc406d8f1716ce145c494806f103e2dcc2a8827116de178c22b83b5260a49f624c8553238a2db48e08883262d115e24c840310aa220c2b48b6c86e33c5c5b3881f16e60dc422b8b6d02c212842538b6b16d2031421884930cf61a4c5ba876323aa21fc8edd1510f41115e1b88f1716ce145c494806f103e2dcc2a8827123b6033c5b69317110621548e084570baa100420183cf07a20ed45b591c50a62124222bcb670a2e01bc28e86cf0d9a188422b91c50aa619dc2d6875709b60c2c93e51c58a3a13548e284d688af2d9c1da803d0b5e0ff41e683cf07a2115c2488b6aa49b03ec26d922f8e122d3a8edc06f1a950dc678b8b6716de476c78b892916ce01bc5b785e30a2e)))) (q (q (ReplayFast.packedGroup 6 0x2a0239ec54b0a26038c05980c51502041c39e445780ba2db45b78b6709422dac21888b308ae2dc4289849902c2152c06284930cf61a4c5ba8717236e32b643f91510f452dbe02b88b300ba126403d860916b30ef420f48b396da144c02e8b6f250e4ab40598a81020e1f162a5873da36e21fc846814688af2db402e849900ae32b45b7860708ae2dcc367866116d2129c24e8b670f8a2daa22bc05700ba2db46568b6f09321524459873d00ce01ec5b384a1094e2dac5b4843108ae04962a4851316b202cc0628a81020e049483481468e7b015c02e8cad16de181c24c80e501c60264059873d16d61f140628b671502129c0838b6908ae04dc8808146995b12b42528b6716d61f4e03d87d296b3124c33d869316ea1d8c8db887f110645448e087a509ea0492459cb6d0a921cf45b5805d00ae22cc5b786070f8a2d9c2538b690862144c24c8161018a124c33d869316ea1d8c3d08957a2a646da459d287095a033c5b387d38a3e182c98044578aa6115a3e2c07b0a3e4c0239ec05d0932015c250849d16ce2da403d87d28c97066c0fe440590de239a200c7c51165017602e8d488237152c09c405d9c6e340c02e805712aa256408d806700e601dc03d80d121662db4289922f110621545b38405238221fc2ac812b06562d3c6568b730c9612ec5b583d108021cf439f886d0a524492325d1d716e5101625a84c116d62dbc1e892428237017402b80fb169e101408e811b021633f468544059c6e2db4681864b12ae03d407c80f701f62d3c20291d88c9703ec5a7922f1106215465681210c9510165b6854b1a0638dc917888323822174440885910fe144c2ac805706160cdc0958b590c9610145b9527f821e00828ecc05d231f048474e51218e2e433e3b191f8a167040c0838a8122be47640aa4e3796da38dc9664f17a4d21dfa74cc8810a96486a71cc681219d38de5b88b6d00ae03d471b830b01f62d3c28e928d08ae1c242a984db1c7201ec84e836d05b138e65b690dd1106215471b81210616144c8c74e3781ea144c681805d00ae437407d8883169e215428e928d08ae0d14384855309b638dc1da8607098612ec5b3909d16d608041e8806707f938de5b48b6f1d322dca712c70f09b9384e2d983cc9c0710c42474d4b8d02120a3fcd03f0ff209ca69bc42908fd340e02e8eb899fb0cdc5ac4953821e03ca409c5cd036901b62f4869c80bb01745b8895306562d3c409806d01b62db42a590dd1102220c88a885512ae04e4656c51901ea15543878cad09ba146c1da8b6707fa100c1e885df16d612ec5b7495786da35124a9c81300da036406d80d300ba2dc402b81b712ae254c5b6854b21ba4114441810b020a04248e08b59024603ec07c8b4f066e34b467e8d03010234dc3e0836d102242cc1394813902604846a4d2cd16d934e626e909d05b133ce96b812699bb1dc43d94cad81ea03ec26c870f169d204e036805d16e22db42a590dd11024454409864b023604e2325c77b21ba220c8e088551102216443f885f0a9614644ab8953024e03d407d80f901ee42cc2aa8b4f16de1c3c26184bb098213745b38b6b16d20ed403583d120e610a404e83fb089611f43e088a50c95204e5b690dd110244545b992ff00ba2dc45b98b6d21ba220c8e0885d1102216443f854b0ab201b406d851900ae049c07a80fb01f203dc5a7840516b20cdc1b68fec880b217c28c895712a61c6c82587490dbe1b9c37085d5080a2d9c03585df07e20fdc2ec8b6f10da12ec260852716d62da4226844b08fa027430c875f8f8221c2202c51b0986136c5b7840525f501b6036805d16e2146402b895512b22db40b090dd10fe220c8a891c10ebe0c7c5ac81151026049427a8d4b019e01cc03b88c506f24a945ba481380ba2dc45b6875f06562d3c18f8b5906164374441885502c201b4983851900ae25544ac80f50aaa1c3c26c84dd09f6146c1da8b6707fa100c1e88f170e7e2dac84e8d49018a124416a807300ee10e413f80208ebf437444191c110aa152c036930700ba2dc428c8057208a048c279810b01ea03ec5ac8b4f066e1c3c2aa84dd1a720ed403d83fd16cd167e8c3911b11ce3302266c7330f610fae846913280db019c983877b00ba2dc428c8057036e25544ac8b6d02c215642a590dd10fe220c42f88550aaa38e435288130616047c18f832b16b22d3c387806d01fe4c745ba8717195a2d9c70984cd0b3e0fac814459f90da380c2648cdd19e6167c3af4e1396ce0c2c26a83b51c063c5c84e927d0bfa0802701c86d07f61cfc6794cad8a361824890406d8656047c09080570d4a21fc0338519036e32b493f8e1309ba38dc5b382730e7601b4407886d0ff63c5c0bd909d1c05204e02b8b6d21ba220488a854b02c2019c02e8b710a3225544ac88130236042c5ac916111862d3c04c833701be3894060931a9027015c71c86a5260e2db486e88832382217443f854b0ab2019c3bd805d16e214640db812701ea03ec93f8b4f16ce204c9828b58a4f70fc443648138e36146482587490b260fc443684c919ba1d7e37882730ebe204a71ccb6d21ba220488a887f0ab20584033930700ba2dc428c8b6f2626048408f832b169e49ec5b385df1c7203fc9748cf5205e21b41f58f1720524c7e2d483cca4f71c3c5b6854b0a3649ea98ec11506f21ccc85288c52637) (q (ReplayFast.packedGroup 6 0x51c61f080c3092151be1cc8eaea8db01ec20e546b952e127454c464b821647048da812b05ce019c325546985ce1754325546784ba0b9aa0ac07b28293a267448df7052e3912495c54512555196097810f02ad518e324945e92a704bc4a95461850e1b6c36b8794a86f1d9ca1b405d821a20c402e8824a8bf1d141808784a8bb198c367545b802e083aa2cc10727ad515e2ab866d0f2d51562f380710f9a2262a29c4c30e79514644091d4a89f042c9eb4af781f6152c57b544d825e150aa25c10b1199512624e944788521202a22c241288709240458212a8831464936543f8a9622c2a1ec6630f2d50ee07d9188a84720c4a119056a873042c0838a90a7db042c9f6527f822649fa909c277242550de13b9215106150ae3b8942aa86b13f48d8c4ff2361231e4638748a64314d42998377264250ce1bb87b0a86303ec6fd542f89fa1ec2a16c85d0e9150ae3ca8393240d50a632187670f01509e1258fac9063043482844f7906213daa12c43b0a85508e88d8824a8431ba48a2541f8a922c02a0ec86f11b14626086918920ad506e3bc87b6a83319243c05417847e420c12454158c12130c20f4b018dd22c02a09c54911615036a06941528263d5aa0ac217044635f2a09c21d1b11503676f940d1da9504610b82251eed503e10f8fa8a81b08646b6540b808a50262da8198a80f19fc81254058cc60902679c10719e5454e8da88e32295105e8a985688817105c205850aa80717142e1850aa75b169c9d65401a03a3f6414c8f0ea7a34f442b453ff8b6208f40cc53fd820e042c5da837715214fee2b2856307054fe60858126a7ef177c5b453f5a22215a29f9c7170e3630829f8c51910ba47043a484f5024d4fbe25d80e4a7db041c55853eb846e04b2413c82711d12bc60858af0a7d3412c9f3d20d22952c065809062a7cb042c9f1c2770e42484e95f921305c54f8604e87c0a7bf154409d53dd8a224d829edc31115f14f669e58880a7af03ec46653d58e1a1e4a453c819114e19329d2c0fb274941be330906ea7a70cf43959154a7a31e7c43f53cf8fd220ba9e6c5570cc211b29e5d11522c14f2613a91aaa78f21fc9e2d15125494f0e28f860508354c2e39387b126161ed29e0c5c703694efe96e93bda26a1fba9ddc8d90fd222829dcc3331251446619e9118a76f415c88d88e7276b1c8466053b381f60cac46653b1820e4c629d7c08f00414eb62d287928c6f18dc3af5117a22e475285cc62721714eae8a393a9a0ee47529d3d057211a21fc8ea53a58622049a9d1c6df27432174825539f8966124a9cec3b30a854e6e19d839ca733128445b53978d26123a832c71720c94e5683087a2a727041c3908af2a72318043ab538f8e4248da9c6c33d0f621ed4944875d0ef21ddc2e085a70b1d4e2e8d487aea71347fc43f538780820662301c5f70c06163a9c2c5ad0c42163a9c1c3330bc21d2a9c0c60b0eb94dfe44191c110fe483c0858127025603d403382d303fe09d49bec19b05c94dee43f9379a11a461a9bbc37523521ec29bac1cf1f41213642687fe8d2b1a5c34a858ea6e716bc1e653718e360c4c3a3536f87ca142a9b6c7671065231e3eb88c6a65f4cbc0a3536b828e1fcc340886509054da62bf8712a6cf0d649b2c83111b54d8e46a92dc91931fdc4645361a0ee46da9afc8c726bb45f48db46d58daa1c4a9adc6610cb60f329acc50508454d5e1ec848ea6ab220478bd115226a3c5a97cc5532342135c36f83b525f14d4e42e885525f14d4646c917d262d4d3e34987aea5cb196c972534d885220ca9a5c66109821b3a9a4c53f08e54d1e1e89184a68b017c0da506f896641ba44fc571113d4d0e30d8832a6831c9c3ae48d18e4e234299fc63508e94cf63b8933b8e4e1eba99cc0f5228d4cde2b285050f6e05242a153358e42433a999c6010b1d352e1e88d4aa6632194442532f89e611fa996c6210ce54cae1bc8156a653181c3ab532790ca23943d1532580860f32991c55d02161c843eb88e70f4947c623e91f10f494c862848156a63b181c1a28756a63721541fe5313866e3a72983c1150e660de41814b758a2e1b7c26e83b508062dd41fe530589e604aa97fc1ab0e6a174a929c51b0e0a494a97dc09908e94ba639983790f6d4b5e305860107994b363b192438e2e490a957c01102014ab638483450eb14a8e36f8758a50f21943f9526d8656049c925c4f50e89490e33e87a4a45f00f401b8470a3b310cc2c751d7a0b210cc23651038e5e0a0436e50e58a561e92859c3c50839423e2c784370d1a123a18ac51906560c52834c7631c6f1c5c3d24d49950243945b44d0b802e0402681c08f211d33f654090e520952dd6279873f02552dce90587ae96e31dac5b7c71723f12db634487a296d71b7c936448b8bd2122c21d4b69863e4aba5b3c3d909212d3e92d926b0f292a06085831f0255256638b923692ab0f4423f48b38866150a39ec07b0c120394071841f0086021c0584125822e440a02ed11b028d015e02e805716da22cc0928b69094e12745b38b6b00f6182422bc51b260104964598b6d00ba12645b78b6709422dac21884570e7a019c0928b730cc2155c23980c90922124c283869325462dd49628a80824b152c218851312aa256409291b701ea03ec43f8b4f211a2dc4248849309f60f7c346924b23412dc605980c5028a) (ReplayFast.packedGroup 6 0x2748394dc1877a505246ec8dd10fd36f69c491b69b774bac8d786ca9b6f1e5c8d787949b6712f433086ce9a630fac43f4cb790ba470465b4af18a36467c87886df01ea2bc20b3c16702d60b9235cc8af0d71343e2ec844c9a1b461c846887f23aa008a684c52708f934062a4856899831b7c95a904a997b14640934cb78a3249bc8254cb18a5611f2578c71b15e132ae2d687128f7b13543de84d88fff41543cb46db850e1b6c36c87b08faf136426a80ef0f7b011c08046d5a72a415a325c4c30c12108a1f7d26b0da90fb682f835502ba231429f83e109210d562838113092205fe21c802081e712542498507016b14fc0ae40558a3643c2011c0f3016a008c1a0833b175a042c1a38be70e3614644c78991131a0c2c0db835525b639ec65a8cb715360fb41738e59104a07940f681eb22361f5c7238ea91a1a051c02a80290b2e05fc2de83f101761ef43ff43ed84a609447568dbb028e12243f98bdb10ca3df4214949086ab042c185839902be034c54d90571f461fc48da82e704a23792079c34106762eb4085834717ce1c6c1858393072e03cc54d90570fde1fc490891b505ce0b8c1aa8e7904960d6a1aac7610ece0d545f48e791cca15543cb8251210636e2079c397072602d4011834106762eb4085834717ce1c6c28c830b06ee2fac3b580f3290e2fac38d8cc129161e92079c0cd01e502d6011834106762eb41a38be70e36146418591c907da02d454d837717d61dac1f780f306ee52145f543ef97d61c6c28c830b01c607c40fb807b0c962f1c471920d0f4a19eca4440b5a39202d41a3834117ce0cec5d6871b0a320c2c1f780e303e207dc32587f1230d0fbe5d6810b0e36146418580b3028e1fc48e091b502560b9c0338253049603940438e750d423b0a1f6d1c900460d044c8898d25b62a6c185834106762eb41a38be70a321c6c05a91c90216415c3f891c1236a04ac173806704a6092c07180e51d5a399c04386a0816f146c21140b586820d1c5f3833b175a02d405b8399072e3e8a05bc0e5016e39fa05ac34106762eb41a38be70e36146418581b7016a0e5c74340b7995e32c4085871b0a32019c0fb807b15023a045e387d907da21b205ac10b131e262c66c8faf1cf6336c0af80d501962a6c6988dd5016e02d48c4905701f203dc3f887b9109e1f1c1f780708047008c1cc83971f460d0419d8bad02160c2c1a38be70e36008c0af8a9b20ae1fc48da82e7072e0e641288cab01a63792655c02307320e5c1a0833b175a057c54d830b068e2f9c28c810b0e36415c3f891b505ce092c7b7885d000e32ac0c2864b0baa1d22655cb51193e32861328be4993f083c31686270d95008e03b8023000e0d0419d8bad02160d1c5f3871b0a3206dc65580ad008202ac0218bd116a2340407180b31a1209945f29415178e36cc24d8bdb018a327c54d8cbd1a1e32ec1f79086993f042c38d851907ea0fa45408ca1193e46e26d9ce49044a085c75a93eb1cd534266848e7f1c8239f41fa85a3077221340bf4d0181562d440568bd10086010401f8077000e001406692031a02146c26184d717ca1554323826523d134065a88bc7098a36cc0fe81b50b9a36dc2be820f1a0236fc68483f71cf9340668083f71b7936fe12682551ce136de6df8e8104aa3af26d9c1ed0d861b046db8e531b6608946e04e5384aa094472d4db79b6e394c12e8e84a4072d445e88be7097212ec5e38be50bbe191c1328e831d021694339857d0c1932ae003800502161c6c28c830b01ba03940598cab1536031c25c84bb028e2f1c5f287f10bbe50b2655c0dd01660394085871b0a320c2c0628bdb1efa10a4a48886310ba470409380f51956146c1e2920309b532ae2ad810b0e3614641858bc719560f441c98cb5109d3df624c8bd1098212fc5f28bc70d02177c1e88483285a218a655cbc702161c6c28c849929262f6c2ad83d1085232ac06e80b308fe218c427852902a22fac1bb83a09957153c38d803f0156010c0668b5128c6153c7be837719562faaa49c4bb241a0ddc062815b02b2037427f853527ef00fc02184d6a41b3304906851927ee2f920a8c68907a210a48f840f3821626444c680b30182031405e815302a22f6c01086890f4a238c47291c1236a2194171827501e603d4094806701ca1264a48848308520f445e884bf178d524624c848108fe1a041e88be509862f1a96dd46525b5523e9358796a91b49fc0aa51af8ee24b948d7548b8d1212ec5ed548981c607dc366548791c2238c90891b506b60b9c1258cd584ae374a655c76b0aba1a2421487a511c24844428835b1956093466a54858ed602644c8898d010e0304062815302a200845ed86890f4a238488a921106b20d6c13a820501e62d4407a80af027a153c5e854838b4a07f285bc20f212a42da96dd2db20f93df60558b51015a2f4400384ff0a36056c5e3820b018a03341028bdb09363df2a31c4db09ae1b7c2aa946317d152069909433240e135c26c877707961c4a83ed46502b60564089907ca8ff482c3da547d80ee01cc01053ff80824ffaa2ec4b70d261b329f0c513236d21c62bb8286889b129c2a485130ab24114093802707e201ac1fb886d0a4e132c226844b0c7a4f84438473da8ba1cf2a3dc6090d9951e629e846ca8ef023c3504cc197ca1c6c6608beaa8eb412ca39d11123a9))) (q (ReplayFast.packedGroup 6 0x307270fca3f148e26f44a085e1063a067479d4951a40e1cb44a88eed290a007c70f90f3051a3f629a2c213047d1ae6288856d0d722212776ce1f02e205bc0b98eed1ec1348e2aa85428b6716bc2d987929a2b348c0e881c503ba3452691d34503ae06fc6915489a9123eb29a2d3451a31522678782231b3d3c1e7ba8f07042e3e9aa43c2d901de0a32778d4871de235f410f8d6c9de3088477854879b3a3c2410e8f76a90b25443b887b3290a18842aa8796a90b481c9058771240e13f47b354638d7a438a972c34107394aae00d800d016149be52385df141948362d881949c3f387c4a892038ee248128dcd0232372283c2558a02a37312b42538a24a04728fc50684a3145d387e2aa8e1e9e030c748f34e1f92a2481c3b887b30f2e188427e91091ece480c8dc90f3073a387c080834f02da008c71582971e013cce2da81929de308a476a4951a40e1dc43d9910921e6158c1b18365241a25449728fb71de24ad40af8ef31e66152c82b87ef222a04ec2aa90230432088ca318ed69de34aac972895106ca0d8c8848ef106222d4a778cfb721e60d8c36d8365240e1dc43d987710ac63bc4a4290ed1ec13bc610b821b1de249bc7ed54859b223d8411394630f1e3f6a108c62d04214fae13b8fd09f03089c7c052e592a20c7c955d20d07323fd2937c6210b6246e40cc4d979fe64ffc6cb4e1f89fa1dc42aa8f671c3d25461b1836521e61b6c9068399290a2544844cf951f420a5414982911f92385ca058eea9ecf1554385908909a925461b290f312a23d9c1328b5c9ecf25448798c1b0ee21ecc903895106c643cc34589b90ee215547be8e1fa4de006c70f495186ca481c39687710f6643cca438f6712a2253c9f58b5e9ecf4aaca42920d07320d947b34af78a222bda7b3c7710f6650b4102832b1ecd2bde195810715ed4aaea43920d06ca1dc43d99207221243cc5b089c71392308c2a5869325ca305ca1692ab02be2ac2a43c365221243cca43826516c1521e288854b236e220488a9161290b0d941b187710f6643cca428baf169a0814132942d1ebd5216879836312ee25e4903872d0ee24fac3d952ab840a02ec0a28f591f021fbc11392aaa9030a6471e4f1b9dd635cc1138f1aa41b48341b287710f6650b41028e74a8df3a741488e4ea8c74254316886b90d6150a811c55509fa05b472381990aea15e49374da59f0a3edc10b821b04323c4c81193ff1b494fd69fa8748a85b18b410653fda7ee03929f6c2651d0d49be2aa877124161c2c9378790a68b072c763520d86ca43cc8848363241a4d145ae93c716994fae7be916ca3cf14442f091e7236d4f1e2a593a922c14e5618f8e9ca68b09dc1d1930180460d3a966c19d1cb14ad613b8b52a367152c4655189a7da4f5a799ca9f04ee2ac2779cbe704ee3072418d1b310613bb67c8824b1e65387e27e91b92406482c00a91889bfb3bb470f8ef3054237f270fc29f053a387a776cfcf1c320a8c776526f89fa1ef426a85af2405483687983630db63a3a901c01d003e482a8f4c5b1032546e6005800d241546ce410921106ad46c62a780a3027946be2e69344a313040401083af09ad43c628891b691bb23748db4faf840a3dea7bec5550cb61c2c3c84ea9890214842b44e7d80ee0392738c0f500a9394e3d987b50e6246a26f2c5470ad1343e1bb92da9a1b1b7c8a248738dbe467a3e4c54b02750fc636784890d8d0f5e0b7816d03f9008e8e483d70f3a008c289834706820cec18583f1020613d4085943927fa055c0ad8bb112f225dc29a8541018a030496d91d50f9e01dc441885d0e8a1d2436f85d503fa1f243b4c04509b90fc61eb8d0d00460d1c1a0833b06160fc438a876906ee343c4cc899710e5343e1f8871507ae0cec1a083471a1a1da41bb802306161c6c4bc897710e74b6c46680f5236252023b4ca9f0e362a421f8c3d70046144c6868559068e0d04185876910e62a7c2a5947523aa233443f8881110603d442c885d23821d24540806707e2146c65b8d0f07263a9a1f8ca9507e23792687c5930baa1b7c47c88fd153e14cc2a98555285e2a5c55084db0dc20ed46878a9526022a64a35842920e6112c04c864301ca130c54e4e47808a012426b4dd58b02161c34e43cb8796135243bc57b00161634080871309b121ce1eb837728de0e823e7c1b50e6217343db47c9867601dc02483c900860f140fe80e5036a131434787b28ed30f5c01185131a1a0d1c1a0833b06162ec44bc897715220ddc8ea88cd25b6220c07a800500ee21743a287490dbe17543e481570a6a150426c84dd09fa01243b447c9800a13fc28484db09b20124299876983fa204c3db43d780460d1c1a0833b07ae2ec48ef8bb48b7b1c5c9e343d780460d1c1a083d717ea10b646e91d487af008c289830b036e375421683d723662a02216c10b236632f21ebc0270e36042c28985590616152ca3a91d501ee21fc4408883241e454442e81670e92164c723884f075616f402983f100e21f1c3e487cf07ae1ee443b8873085a179c42892cd0ed21bc2723c52923f1375638d810b0046144c686855906820c2c0db8aa302be152ca3a88cd23aa03dc36f80f501f22204441885910ba47043a4812b1baa3796661884e9bab019c2ea899f13460f3c02983f1179a01c428d8af126021f1c26d842317b22f8c3dc83b50932) (q (ReplayFast.packedGroup 6 0x183aacdc5732b35572e2bc85810c1954362c083b10b0e0ecca8655c98af6160c30755c7863a2eb2ae2c30705fe1cbc14555c380de3532ae0c32b063e2ecaadfc2130aea15f430755bd808a065a20cc4190c2956ee03d81fe82d305a40b5835eab730114abf55b783060b62a43d48705a156d6077828aab671cd43979054ab6306b40d7806121d556be82b8b1c812b025410943dd87ba430aad6c073035207e2ad5c16d02e208faad4c33b0401114e60f833b1681113e227852108a534e63878d38ab4f13f427f8304ab4b09d41ae55a38306092298fc40f263d568607782af0511567e195831f176956762d88196ab3715f433755998c4e084aacbc4fd09fe0c0aacac3750999555e38d9556ab270bfc1838111051556460fd90bb0401563e39987b4ab1b3e8480186ab1ffd13e627c8542ab171b5caa855898b5a16bc26e558789fa1edaac2c5770b0a19baac1c429093a1a24a4c87a2ab0312746f2557f8b620662abec0c301c5553638b954caaf718d41225579a14e107aabbc5b5032d55d60839319192955ce195833316154e869d088d4aae312ec249556f863e1c6c42e91b520960b8c36f827505a52dce3498b72aadb0e5c753556b8ee21e5aab4c2410eea510aa2ec56107b2430a5b9c17d28ba14f421b85fb16e5559e1ed85d2aacb0dd41ce5563aac2557e102955eaac31d9ca0c46538ca6163aaafd36506b555760c181faaab70d041cd5559893a3122aabc717184d49b628891b7110621748e0926caaab03140ac555387b202faaa8c5b50e2534e626c851b1a7142ee02d81b4a0a342ec828554f840a0d6a94fc51b253d553666b91f8aa9716d43cc483b863e0cac5d7430186021d0a1c4c26b0d020e2435d88af1075442e13587170cfe442aaa4c681288d2bee57d838caa8f4a1c23f554584ea0b5aaa1c6430ef9550628c83310e9154fe2f885fd235154f61078575033154ee1d8850aaa73029c0558020a9e73bfc7d08fff29e6366aa9bc5750afa184aa9ad1e9032616d43c855339a8e407c0eb8f129f0305cc0b783048e9708647c047438e86138c3a54b6789722d9aa98c7170ed619f48f8552f8c86192454454dd8a7e0552a68c16f29a13fde0b794dc9e031c6c78046af8d5e3fda418c277106150a62a69428a74b042c9d24cfd8a3233f29c1c519270547ae28791ea9a9314646a440918a620242a83c3412a0d0b8615082e0a81f085ca074b698a322da2540c51915014ab628e92ac81d3132c074442f875a10baa59c3632a4d518e2e09462a90b0184a59532b8116521244ec08f041521e608a932a82fb158c44e416582ca05f2018c03110f1502e166940aa5db146c976551d84ea0d7410182450562090a24ac359105e484488d88e12a3905fe24a849307c205faa96c7310e5a46a48b687b2aa5712841e8847c8917150c048c091091554a621494b4aa3f0ebc1d885810af2146ca8f55278e061e4aa92c1b10609548e260846eaa43031424b551f8836107403d860e9c4f0d841d24e059bfa389c1488e04aa1b1a6c24b526f8a821e5a68ad26f147d210668a950d10823b3c0e78d26aa3b47e4a8dc4f5226554661b283a4aa2f003400d80b12a2b13049e65513868e065aa88c49927864f34a88849d094e2812a88ca1b0942280a9e6c3af07664f326ccc4bb2a21361e1d783b30aae198423a4d7b9b0e366410d8d7aaa230ecc1d89396aa1f198c1b38792aa1b34546998ee7037a3ca29e1c3af07624f0aa85c51d09ad4f669ec90dcaa130454183550783060802a82c331197910e60c182d0817f02fc21c8490aa0752b433786230f5d4cce2fa93328f0b1704314858e8efb1df42918784a7cf1fdc4748b6c99af148c8ab4cd38a324f9c5b44cc599ae331466955018ac21594a7fc005000e031aa7ecc5f0d12312a47bc8f725062592885c38f22161e8a1c0c3850701331610b8cc4a9f7002c058520d80824832a7cc08b041553de2d58041032953d62e381aea9e707441118928a9e3171c17781aea9df16ac0fa94ed80760652a71c1ef29c553ae2be8672a9d30aec18154e78b8e06caa72c6d101ce09f2a71c5c700b606caa70c5cd035d537e02f81aca9bb171ca6854db80b606c2a6cc05b0359535e02d94d58b8e06c2297c5390a5e50f2a69c0db0d9949861a19260997332e467654d1836200542c74cb986c20e062b185650702058465c54cf87020c0a8b1c5510ece458aa66c6a30d8d532e04c94c98406090aa63c5bb0bcd53162b085630d7a1a7aa61c6590b1d04de2a58136a9831d743ac85ed22f552fe2e690ac82f700bc0bd42e1853a3c3216fc2e109ea0b7aa5ec2d109a60b3a81fc02f207d52ee208909ca97303ec19388cca96f1a243d054b587a2128423f54b38a121ebc3d885cd05f606d2a58c6d7051152be2d385c10c5a417437a858ea95b188433754ab8a3a155438084d4a9531a441ef848ea94f0f1c23654a58b4a16b43aa54a38a1e12842b44d018a1e3402a50c50f0ad9527e25d86c8a93b017c3e744e189c213cc698cd310ad1526e08a837302be056a9a9c5150bbe4d4aa4cc8e511ce21948be847d09c215a2a4bc54b22ba46daa4acd891dbe08a47d45443a8860832a49c6010eb53fe601e85a9082a0f327fbcff91f361ac47fb54918bc2177c599548b891e031c06f5485845e0104058520781aa036c2374eed8622) (ReplayFast.packedGroup 6 0x4daaadbc3672b6d5ab68d781fe9a3f1dc468f440388064c66083910d25064c62b55d04301614f2e07a90fc88074f2c28c910d2506100cb54cbbd065636ca201c02f221a4a0c61f854f11961c3c14785550a3203d426c84dd09fa0ed48c387f110ba2154b548c4f0bbe12a41fd84f1080604843a456a982825a9cb1353cba21a4f2c0179283187e30cc5de854f21fa5a6e07a88caad2b1cdcb4d53cb8a32041c19580fb27ae4a0461f87db0a9e4f2a39ec02f221a1cdc9b596952d4e0a3c195873cad2b1cdc1a896951d395a9e3b88f7d0e661ebc94189e713c62ef4975910322d94dae9418c32a3af01ec9b546038aae12fc03d919f077a1be420f85f723ae180ab52c4d909ba146c84e552daa5a1ec2200c499096a311c1328400ad470f2426e56a1895a12ac617569fa4220d6a6ddc7711b755a762508c48ad370d4c74e969986560ccc5835697843e3992b4ac333063e2c4ab49ce4f03723972b48ca692d1f4ef41c5505da24e57dc82e8790ad1b12b428a855524995a2e1148e82ad1312b42b6568783fe07e42fe81989b7713046dd925c919323248f6568589ae384c26c535da6ba20f29afc717249e1d24291935ea49f1c5c92756838e2a1edab40c557015e19b4b23567fa20641643cc54d18b9a5342b3ecd131c9e06f472e567581ba039425c80c6918703d4461566582e605bc184565181ba0394059849908fd58f63318368a77b20dc88a92689b6703ec679473d89863a741a986091b661cf29b5c4bf2c7948fe387923e9a73155469c53138ee249728cbc665049132be2d785ad09a9208e086882320ad10061e880bb080100be886802f2506314a296c4a307a202ec9b5402f8a5a4a0c083910d189e32bc8cb8499096a12fc6238c3307a200bcb3a417b8a320c7c38d88c6805f06dc21e8ea706d60db41478215015e060c6b38e4f005e05ec3fe87d5014a02049b55197995e4a0c2a8852d221a313c08387671d4e0db40578eb901c23a1c05986b3028e4ef43c04cafa21a4a0c2968c4f187e041ca1483eb119d214e21388328a5b14b4260885325061464083910d17fa0c7c82b85510fde1fc488a91c1232e4c4c095452d90a64a0c8868c3f0a5a2ff2211c50509fa1824211452d8aa2157c3b3967d20ae130c25d87ef0fe61fdc6198c4724222194214934706b614b41278caeac5f0154162919e90a7214c2608551250644340a087670aa658bc1998b25230e1fbc88a9135232e1e0407080e50c6a01cc23984350862031ab17c853250644342a98767098215442af962f177a5944592833719663a448c3836d0fde02bc332966510a15946465918701ea1fc402a885d23824a64619531380ce0392429d283221a30fc88692830aa214642af876710a6461c3f787f1222a44d4b28885527be451c96e87810932130c22481210e7e100c61948538ece1544083855f2c5e2ef4b3e8499098612ec6198c470852214c9898b2490a7146482385e500de13a44299292acfb1d9c2af96510fde461a6fcc4b51bf159ee28c937b2c6d59e624e80bb288d59de36f84daaceb1cdc30a8ebf0bbe17945935673a7524f7ab38c57d0ce14d969b28780acdf45f4a51566d8c6a35ec11082271ea959ae1e4846eacd312fc1de846eaccf177c6035665884e11ca8abd23306b5202e2a4915684bf1fbc3f9921110160d5c12f827503360c12b31c4c101c959861c692950275597e72e82511b8959762b888b4acb7153c051813aacb309d41ac5657898211c2b2ac19d1cb9594e2ec875eaca3154488a913502761e042208447197e2142b27c7112c9b0f1c26e564b8dfa1b72b24c86f105d591e21884b508e5591607a93f09d77191475d44018d021002137c26f0721012e1e291f727ee391c025564384d646068c09132a68f126c9a356418a2258dab1fc4a30d7543261de851b219201d420e563d815e0392b1dc76715f61dfab1cc255071d4c6e98d8882ac6f15248db44018d761004241524b89ca492ab1ac8db25b9436e26b90db09b145de2a69176a46348c409d563389861b3ab18ce871a26073c727562f820e146457c562d870a0dac7534d37893a34dab15c735261158a605d847eac4f1dc4b12c37b0f610dfe1bf8eaea8331534a0c56238a9a45cab10c70d0df6163ab0fd1270c1948b6192922ca553090411f863525511d0e2f0874295932b243a2561d90aa0feab0dc20306b5586684e8248ac2f177c5b4561589e24612b09c18306a143261d890c8ac23098c1c7560f86560c7c5d2560d866e4292af2d26b2bc9582e09295b325c558262ef8bb6ac0f20e41c756058c8e1142b01c4e710a158068b687aeabff06ac18255fd8dbe0c2c16955fb8e360c643a255f980f657de2d2860cab5b0cdc0c195aca50b4a1413e55618a9a5582afac26b04c62e429c1c6df270557ce133826b1679030e0618020abe31d9cab1c54d2ac557be38586690f3141c625c9070abdb1dc4a1e55eb893e02ecaa440c3824a06a403980c32bd30f8403255e7840608fa943c49f0176051c9439548abcb1e5c3ca86f920a94c6698c8c54884701ec21155e38852217c41995e189ce4612aefc6932ae157762bd858d0e25576e06380dcabb301bc09555d78cbe16d412153698ae64da2aeacef71f960a5c7115367a6ce45caae9c5790b161c4aae8c1b507be173424b55cf8b9a07faae6c5790b02))))) (q (q (q (ReplayFast.packedGroup 6 0x450abc3c245058e090abc2c7212d215e0e8b788e92f0320fcbbb577f80c606c2bbed1830eee4cea978c0f525e15dee2a4851326ba5d4abbcc71b283d5dde135838ca6cf1d9c9b357758ece09dc9b35773890221fa4abc51112ae2dc2bb8c7950eae1d642e1926aaedf042c18f8126a2870c5c8a1576d8e2e0cc4534576b843e3deabb4d20b23895d9e32e858ea637143c1e8931aaecb16943ab5763893a3794b8f887eaec31c9c3da575fab12137426c84690a364c92baec5c721591efe1dc87bf0ddd5d6e10a820a9147199423847c38f8606cc030850a8303228c0c04415882a5d42786d75b1c023c3414d8eeeaeb75d6c70d82991c5d5d6e15182971fad5d66368827caeaf045487297558a820572ba9c31707154fe618b93f8aea316a4309574f86ee2542909c721021a484aaa3c12f02a9138605d814509c2551aba6c393069921263688848ae975d2c14e82971fa15d2e71482911c4106f60de81cf1e595d267878e31052e3f62ba3cd4507ee40423a6c5a70e9a1c4a81dc6ab0d6240eaba0c0072e814b4624f92d0ab335664124574581da04caacdd59b21c55d0e9628b48ae83023cb77557d8a9e154463b53f58a224fd2740c4b92af9390e7408e42a223567412281908acf14442ef856722221d0280fcfb71e8e07140e181b9203e351c789973f80765cf62d58196ae772eb40ce8b0aae7308145a857379f821cfc7e457358dae0a1a91cc5551efa48e43c855bd859a56f2b99c04f1d2f00940384d6d811e084a3e7ce971ad9044e3e7949d02260572965c70f06c64b2a025c51b00955cc67eb8f0d05223faab6cc87f111620a441f8359071609d4b6c479f8ec646041c684f50f3d120642f915109015cbe28c83310e890e7e1b9839ea71b0dd4399851d2719448e8a8885f0d12448c3d2572daa161c4ab95c2b1045a5c4c14580172a795256116820aa07f0b0cabb4efb83a240fa040c08101493b7602d81e700f9392e76e8efb038a3b22721ce411c86076c7254dff9bfe0a6c77e4e979d2e52541118d9c9d2f08a41128d889adb3c246b694949d033a040e881cd1d2d3a0674081d51ced5ca6875936eae4f0e141989048ae4b1c8417357238c5e0832b90c0fb1195549e1b39526ae3f156c2a3934cae3b15543b887909c7b38f4802829d1e395c6e0768100a6034c041a6447b89ce11ec42850e58e661eda240c483090213c487251cd8f4247341ad57198a0e0552b8bc5a50c25421e2949086ae2b21fc8a8888b107e483c198871702160b9c3d18253071d5c4e0048007045a083c2c2828a876f0fdc1db5711850a0a1c008857f03695c3e1a383a4ae1b0c8c1c550d18c4e4342a0fc511283d45a682b91692c815c2e2a591b696eb03d40908b74ae130c341c345ff86f644222f9c5ff0be646a2b83c549262d5c1644091352a931524b6150ff8e0a147487f529da53a461a863c32315fd18c624f9548812314fc04844238986108a04ac6310129431617b90c5218e084a92cd25b24b14be628a92f89c3f573470f4cb7863e32da43bc01d10ed52be0b894aea1130a3c8444af1863e2bc20a8c49b02a10d560878354a7b7042c9ed53778e664dda257c02b095d5c0e2f98754ae031b3422e86c6adff10cc31956fd8a9245d4b1b56fb8e02467ab7cc51d0e024462b7bc5cd21d15b7e08696deaddb47fcb7656f58be60f6c20d4ea981763aa23cfc79f1069546e84691512a361e8ab79c763061a450ab78c33f0eb55bbe122959d047d35b61138d6caddb21fc98b564da81259340cc56eb87660ebc23a56e98ec61e02b73c6590d355b9605d8c14adc71c9c94487550c0e0d22b4ec5e90d3522f618d88bca6334c64b4e8c34a63312b498c56e1a236461ab6fc72102855b7628e91a0ac2b01bc95b5123893a585266bccd7020e448ab6dc76d0ebd554e25c95528bdf17ec2f756d986160c0a2f7c5ef0b1d025e21a8096adaf19942398433012a0912333c6670d295b5639991a1078e13fcb3291a8ada7098c1c656d18b961a72b67c50b00260f92b66c5df0d6d5b2e25a96c98862124ab63c66d0f315b1683a8780ad871d9cb60c6450f015afe21884b308e54e7e218939ea47b158491e532f90be4234295932eac8b008c1ce524d8a22177cb4484ad1106591492656bd8e2a1ec2b5dc20504ca3d7ab5cc33323cd5ade0339506ad6b026440f4ea98f5e19ec7548144ad671ccc1ba87b49d531fcc846886510fe3aa29cbc43109664e5ab54c4bb272d5a9e06c86cead3f0f7c44d51938aae464a98dc4a12636528ab4ec4ad2d39560eb4f88e0a64f152c09bd361026d4c662528c30a5b30f7c28552d18cfa4c9c8c252b1808e10726ddc5472b05232625595588e7b46ac8b6447d8bc24ac2201c771229910063b8931325a21eba017d319005e443428c92832d51097e251847c805f00bc88684030e7a097c94189e713c62ff46dd831f0e36415c4648c4e84bf443401784030e7a4b64b5880570e1e0a3cb5383372506313c2ef840104bd594604c965084bf461c627873300ae081412f942d1ce95ac633680af06ce568a12fc7ef24224454132820506b649a407a91a109f613fc701825f0176311a96cc519020e4a0c592833300de4b62b4ac54b1e011cf6201910d005e1cdc39e936b097e01548cf951f0e1e5abc3019694ad5f002c00e81008e7b100c886873d1b82) (q (ReplayFast.packedGroup 6 0x18d4b3496530082397c73296b51ce616643df8d07036e36d485a85ab0b6e39b473483f70d625fec425889930065f942b757fb805659361fb83b89b6b0854c008e3f0c6a59a4b2980411cca1efc6838df31b6a39a484e84672c9a0aecbfd4db5842a600471f86352cd2594c0208e5f1cca5ad473985991b6a212c44c97fb300706dc0f281f31ca239b42df83f70d62179a6dac027042a600471f86352cd2594c0208e652d6a39cc2cc83b907ee39b40f997fa8f7f600471f8635042a53bc73685912cd2397cb298e650f7e079c7288251019236d23dfc21500765ad473996692ca653bc7369097032239a414782b1058e0aec7308df31cc61b44019873f0f7e0fcc06b8e6ab003087c73a57ff842a16d49c397fdacd2594abfdc1211cc55a5eb4b8ea2aff300f49b943b7804a11141db57f59cc65fbe0908df2afcb1cfc73157d79d8a3afc39f8e9caefb5df46b082171abd5df611182191c7d5b966b38e87043239d2b5ac2c9281159a6b3482270442397ab34ce6f04323a0ab29cd631aca086c6b05651982250f618b915c907b20f4bbb531ba52a5dda891c385224631e2938c7d5014947d684b84da907b5e7441e5123a446311274cc83f071532de0858cb6995b168c1dc884d909a05923b4c0490ed1309e1b2943c984b21e42a092e8984749fc2854c1b87a210a4b289072982b1dac3d04c0f8e4e49c2604c7272efa1d520f0c19d03c12ffe0ce892c96bf49a48fc49c38ee6440a22ac9c301ea11549468c2318362abc5af4baf82c200ba557c9c301f62ebc22a836301ea306c2a5928d184648143b891f49387125c60d49bf995a475224bce9923a9050e083814288ab309460d84550aa6303c4df8497184e306c60789c325062aba4e1cc231836270c1bb8b5fa4462ffa4e1cc251836144cb1b8881226a445443f85350a6615644e14b1982be0e924e1c5510ece4f7c3c084470882270c41949c582be0e6a4e1c7b1198633d428489c181a605724dfc5132c6e222c41f8881222a21fc2a98c0f0a3a27043848497184e5fbc5ff89bf06160d14b348390937f154c607851d0e125fbc5ff965b16be20a41c682670ece451c1ac8b1901ea09d40c182d4892f144cb1b887f0a6a14c43b189bf17fe125c9628aae892f45440af9123182a03140aa85072fae125a4dfc9c3137e1a1222ac455181e306c61289c51846144cb1b888310aa220489a911510fe15642a889c3137e1d9c8a393df25ba1e0407a80f701f2027436f86e10dce110422384490c7a1364419851b09ce30241fd83fd00d6594a4e2cc1b184a144cb1b8881226a445428e914716d64b7222acc1b184a11544e0d79f175d1156b5a8c1b184a144cb1b8881226a44542a896e5155e5fd45ff84552446308a22ac431182a10d44e089c50a3a1c24bf184d5233e49241da845908aa3024060931b00ce037ab72c5130862041cb7287c4ad6b3094b5a8c1b0a2658dc43f908d2fca306c28996371102445489a97f517fe451c07a97e318465fde1989496afeb15440af8ea706c22d7c3b393df0f025fce1138e86afe3147438497ef86864a22bf6c0f52fc55ad66128baf18361544b5a849927b15ad65d780fb1836144c2a896371102445489a813524d25ad2bf5c33124965412bf4c39124ca048abf3c70909b15f968c38aaeafc71c24b6e57e18a964f62befc72721a55f7634487a4afb7492426c57d98fc244548a8888123f2138c8db57d78cf61e82beac13b0fc242348a89557a26613d486751f5984e1444aab91f4afa71dac95297d191c24844aa756b5ad6a1e02be7c2051cc959a61338b18ac0f17a499952e38c5610ea864d1c12c0d3cde28f92e281db0f0429f8535097e0154b3480ed2e3602a48649248878314fc29a84bf078202b42374ef99df23cdc0dc8f988913122434f55bd8b6a56f2be6c2b523213d060b9816f05fd0ede2ca83b69bcf3dd47a082571bcd5f2e2a983bd08d91b16bbe86c4af93406c7bd82591e895f1e13483331f2d45068a0906122655f16a06823f00ad1bfe37f91b690d74254313886aaf871c0c98e515da2ba4752be0c0fb0dd25102bded7bd1c815efe1108ed2ace315ccb3857bd9cbe08746b156d18a1617a4b6857bb8ec629a457ec4f515f95ee628b93f8a8235c8ca1687aea81f170ca0184130a3a185286fc6110c1e1cac86f4f099e125044a078f569e133b7c784821b1da95ede28e85552ee15ed6062949aa5c300241464feba03a1cfc80b4e239c464b847f54eefaf6a0a5414f8eeeaf6b3bdc14c8fcaa7ab196c9ea57b3861a443aabcc4c30c0a55e442057b190be45448c284f10f495ebe19e872b06055b062a896c0af5b12ac98b57aba2de5ea68979428af4f4f7c1ad80992bcd5e962a88767230e1fbc88a9211226a4f7c1ad82210f015e8e28784a72ac241d683a8de4af435e7447344958ed61252bcfc0fb27555e768be91d4af371544b9056e1aa9e5b8441757998ece553abcbc76706b15db67db83931f41549e186838aa6bb198ca9349598a22256291bd35d07191a163b185490a265db48db923710fe2204445871f0e3a454489a883f0f421e043bf838b0d0a16641919795acba1bbabc9c7672f23045439983792db15e3e428886509ce1212bc6d2dd01ea09d436f82d4af1701a43af50878abe0f4405d908702a157b61b395ecaf130c641c551438ec6) (ReplayFast.packedGroup 6 0x28c4189871b075e28bca0f8a350aaa135427e942b1dfb44b451b4e059bfa381414982971df95a5e0fa973eacef5a5c72253ab875e52ac28e8a352cee1c2426d8a2f01ea4eaac13c72b304959de51783af295628d428e9676b04b159408a953aacef15244c483af001a007c080967726a9608e29c850aa4e7143c93958218a961fb48c3581f815a607603c80e49aff35fc111821d1eb135fe6c582171afd49be29a926eb0371a04626581980de466a400c51906562002c0bc55509a9194e32f8652b02b01141638190b027152c8f384f511994d568ea80fb26a954f611682b12a7960460f8903ea387042c18f8cbd238643c25a7cb4f2fd30ebca554b4f8a3a2d3a945c513271d49de9459276a49f493c7d681c51e89595633286ca90e321c40cb4e099252382416d981102be2ddcb2a4e0992520c6c1bb8929033a604c0858e092fd20b9c412917d23aa2e5a704c377302624a40ce82db302a3cf416d8343072638245ab58158aca1474ad8581392520674390914b11c646d4977581192520c6c0b7819d1e7a3d1c1c98f44b01f0734796580d863a0c3c5a953c183f24f04100523d8aae48f2b88cf3d2e223f428bcc31722f1489e1359226b017181c367580991ca21949a3580786c60e92bf4c7210e362e82b2ec7010f29589e18b8afeac0713f4b13505d8ee24172a34c0fb2fd149ee1e884a30cfa32c471b4f2f86460cc45a94c2583763e724e1c6fb13852e8e1b1839e973f1cac303833f0eb92e561b6900a96c70e3c5ca4a8d8a7e11b21c7c38f25062a325aac007033125ae203909c871f25ac2a591d5110244548b08b55071e2d8c5cdc33916ff1cac87b496ba3aa21fc8a88b9f12d62dc45d1496b973e144c4b597f700ad25ae4b5838f16c60de42a591d5110244548b08b55066e4dda4b5c38f16c60de43998b9f0a964754440911522c22d5408a851312520ccca4b8057066a0c1c468c15f293652fc612438f871e2a349d38b94871f2e541c797e516a90e3e1c7815f172a50f402b438f871e2e548ea887f1116454441f896b2ea6015a1c7cb9516fe015c18b810b0a26475443f88831116483c42e91c1107e04ac033917917360e3c4688267173e24a438d8b69031251a25bfcb9523aa21fc07f854b23aa220c42e91c11e5e2dfc28d83c509b61b7c3849475173d3cbe289855922a20a3c7978b9f063e221c4b68929004632ca797c3432c0525b6085871b16d249ec540496b92da25ac6878f2eac07147438492891e5d4bfeb2e86f0a2d7042c13b916aa5f718d497d4f2fa2962e8a468cb9523aa222c41f838b172a25b44b5830b062e0cb41918b6312522d5446891cf1745234630388d1265213ec37b87071e5e45b497f55318cfa54c471b541da83a50a2a98d5312c062382a2fc6e928bd489e91387a0b00b008c4945087820e421ac01c3792b1d60060908138afff391ca04572982de05b40fd52bf91725ca2880c11b220244ca415c7210ed64afc41587a4a0df155c8375233a4665e5a2f6c7290bda1d72bfdc2c91e655fd63948725270b1b3c9c286ccafdf042c45e481b90361f6a68dcd2d1a4a06e468d5053a41e414a1dcc55529561c04946875721ea0ebc2d480472d5e140c39487252e36163c93583b8afcb0c44a2756538afe1cd4a72c28b06054dde0af83a2a63f155428e8701261d4b863458632a5ab1c3cb8e4e77872a39da90ac3752b1e1a3c9bb507d802a007c08c953a9e8714743ae4f319e7607447914f2f8e0e1bdc8d4916d267539ce16d819d061e09dc7308f2e9cd33c946e982571ead39862b195b09c1309dc7988287232219e436b8e091d960a8c7a14e5185de53826f9d34b016136de28993a4969f52ac38085550b662d3a6dac2c3069d0b7e90a82de9ac306bca7085cf0f69341e0d794e10e624712682c15b02b214242a0943296ef06bca6f81ad0b02001483e4b098036007c099939c91331c3c2aa90fd09ba5a949b992e105ad22562bf8612912747a47998792909701bc68248459e661da40c8481582be21e2400c10715f11efe3cb82bf0f211eee2aa87711b6d179e27192168b37166c25092d48b372dec24e8b76877318943c841a788be4c7a019c5a9264900061028e650772398c0008e690b361efcc008e3f0c6a085415d97ff006607c40f98d071cbe39b44259802806739cc15d859b07ce06448578193000a0024022803b1ac215cc2bb85ab1be6341c2248e6d0066210c4008815034e39cc2f381cb1ca206cc16d82ed29ca39822f3d19f16110ee60008e690b361efc1f398011c7e08541dc8e650bce0644022803b1be6048468343b99cca600471f80011cd2166c3df83e70bce06dc31a82152cd2397cb2980412d6a39cc9c385ab1cda1ac439f856f112a2114bfd807b1a0d00ce01983b88bcf1eec16380331be500063df83e7300238fc10a85b70092425c0cc81b7051e36d473188991a0e53bc0f38e6d1cbe39442c886b10b7e179c73288932d6a0ac440088151ce639843688000913336d444c8e629b6b600471f8049042a16dc0cc82bb1cc92266bf798011c7e08542db90b51cc9212e44a88452ff51eee1638df30f760ee20d3c29b1cc20a2416d82ed1ca201442df81cb034d1eee1648e7305620aec73087bb1cc51efe3df8d07300238fc31a82152cd2594c0208e651096064416382bb2fe9212e10a98011c7e))) (q (ReplayFast.packedGroup 6 0x37a44de48eb86621c6cbc4810b106a483ca3347dd893610a41e8887f1116217c41f93472c7211fa39fc4bd0cca5f2a1d3c9e7051a1d141d387dd0a961cfa3eec9f50942129424e89d713da2774a8a89f910e6451239fc9f51402177638b876b0a224f421d3c28d13ea14441d389350e8a0ec42b185dd13da12946f2854b0ad2220c42e847d13520454399873f2186275a39fc74513da129428887dd0ad91ce642e91c1253117766f2893513ea160400a85dd13ae130c19987392a2a4b9c4ee89a903660d4424e8f388e73275c4fa8511075e0ec44fc85490a3610740339145234e1bfa2eec93513ea12842f285dd13f23404441885500de49ca2eec5790b020f9c309893513ea179400a92e7135206cc0ce831d06a23cea1fdc0bb02890e9e14687451baa0fec4f383af13da50544eb84a119a227742a383af282a275c25083a70aaa43749ec888112fe4454387844da44a13721d3c8eb13ea0e9c4fc84a11a02220444191c110b221fc3b385dd0bb214648a297630e7e1ce437084eb089933464f683af0766545426089f921ba22042a9911508de13de04c93de87f70ebc6ea89ed282a275c14687451bda0fec4d489ed13ea0c7c38d83d10ab613dc4ee849b0a9e27d49fa89e689ef161c00d821302161c6c28c83af0766545426089f90ece154c23780af00ae0db4aa7820519a213da1fdc3af282a275c4f389f50a3212841e883af294221fc440888322a2445489a885507f637bc50092e713f2152c96e8767228e4f7c3c086df01ea112426e855313b937be3b587172fb937b61468de59bfa27d26eac28d13ea37546f289a90e360c7c14689f50e8a279c252854b27e937966ea86a5051a1d142c3801b0b0237941f384a32b96084c34e86811f1240b47df824d1bde034c75e4de5851a27d428c89d71bca37b46fecbaf121537963a2828d0d4a279c252858713ea160450086990ed619f471b903311ce12fc8be8de513b937b608a856507621ccc8614dd5851a27d41d783b10baa177c4eb807b1ba937a61bc97569bab146c2104dc386f2439c08a97549b7f147c1a3938093bf3aa448842dd8e12467a146c745051a277c16e8a571b7e43749ec8881134a445409c83af01ea28126dfc4a1094a286451b8a5c85bb0b74497c00d003e24bcbf88100946b0ddc9bb4a1b84ee3882497c7270ac60ebc28e84d70a661ec4a19837520f924967028dfd052a0a646ff42dd851a2494500892513ce1d144ef82dd13ae147c51b91d51102445489a892f13f2375499e492f875e451c8d392dc85bb0ebc25090dd27b252ac28e888112fe27e488a892e851b24941d7828d13ce144c16e890b143626a49c794ab13f126d643f958085bb249414682dd13cd24be384933909b50b76289880b230e42343fb887f11d21d1451a856d213626d2146c79d0b02161c351801b0e8a1a2400a828d018e0b744978ded072a37a2497c5870036084c7c6824d1f660e547d542dd8d12161c00d82131b8636fc742428d8d12057c16e828d02163b5a16ec3731d590a360af86890b16007c2c08015051a06d44978ed71d363a3416e8e5a9daf1dac4de97a1296d24be1858347068624bc4de93d712f124be3908b6d11c646d48b588bd125d35fe6bf8ee11dae08646b749df8a9615444ef5265837a3bfc0ec81c71e59480e39396248fc71f8c47051178ed61d9c5335109893a5c7c43f9706a1371d1425084992a224f0c50a49b5875e52ac52d4925924a26d251bc4c3278528d63b5867d0f4126d651b89b51462473c4ef4a31875e52ac53349df875e426a4daca350aca26d408a8fce936b0ebc2a889b513be26f44e780f5146244fa4dad1432ef6295a492c9b5146e5fa44928a35946a22048ea891a946f0ebc51b9283213752ac5274a37a30e1fbc51ad135222a0ebc8a392dd01ea28c636f909a945f0de488449dfa22e26f24dac7270a3a60942b1953b075e52ac1c2800d003e277c080836b136a135a4efc51d0e4e1c2487c92ad09aa136c94889b58a663a9c0a587b093131c2408049398a325e2493293f8922746349404745945e1d1494189128e8b1d144ef8381127228dc4c48a35145e144cb1b887f22a24cd44da8763022a3f3c5b78a309f9f1474395953a94371474c134989927228dc51791d510fe45441d78b71295628c249cca2f127228c450d8fcf1312042c97389b49f9f28bc289874513be28d4b1b888b107e24e490f8a30943724e4518874513be443448949898e8a277c19883af276623344c480f50aaa3892502c51d0e12136a49cca2f0e4e1d144ef9283122624e451a977b136a1474c124939a506244c289874513be1dc48739497062e26d23a2c745127228d24aec77116111d16517895d136a4eac5188745287e28da3a2c74513120d8c901495da75628c4517854b127228d48798957146d24e6517854b0e8a26249d58a31075e1d9cb20914511021b7c88a9135228e4f7c3c080f5013218d426d84dd0a36154c5028a1b110e5e8c49c895d1dfb0d84ad147458b16007c147828b145e3bf44da858b275615e41478fcf0e2643cc51b86df0e8948762a5921c8e8b4eac51885110e2e0caca3987449f9f0a3c1d7800d003e3f3c2aa941f820213727e7d3ab146228bca108a349dfb0a3c9d58a31062609dc77e8a352ba61ba4a0f8fce9dfb4eac518942312265d3c77e541fa756) (q (ReplayFast.packedGroup 6 0x3d42aa895d09ba1c3c4d2411d8e8a047c08d8147123a152c28884a50ad2220489a828d058a0e3ca14811c871f15e42c382c50cde152c28884a50ad2220c42e8881222a0ebc5159161133a04e409d965b01ea02641c789871dfa146c4a2938309b525961999812858b152c28884a50ad2220488a82c512ca04e24c3c511094a15a444188552b9628542ef888724e65adc4a249658aa6152c28884a50ad2220c42a8e71142a177c939812124990b162a98767058925762b1895c926f1dac921491d828e046c3a2811f126e24744b2974f130e29724b2c1470e8a047c52d876712ca256c51249658a220ebcac08ac91101256e2a982c5a3aa0b1444049378a9614441d783b3258a5c2c52e887f1102423488a913520ae2abc8798a5b0ece4f7c56487810132265451248d781ea1a6636f844c82a31fa48a3411f8b0e051c51f811b051a1d142c08151139a1a6452b876b0e2e19f492188e3098a215442e85190e8a156cae58d152046283467b92930e920f4408f884e82a31d1408d814702a20a3452787670aa6293c1d783b30b0e15e446b846d08de02bc33848d78aa228fc24c84bf2b96345450688d7015e03642318ebb12c9235e1e883af076611d431a8781119e235c42f88af1c710b162a883af0766445489a813b25f61e020a8c587147e15e45118429093e153c0a88a57139a293c337864319f226b20a8c55b0ed654c20a3c93702360a343a28151149e1d9c2a882c51236041c8c387ef222a4f7c04c873b144610a40a3473b875e0ecc4ad42c5949e15443b3855b075e057c1628a572242238488a91350e764f7c3c08a23089210a465d8850858b057c1d7858b0af20ddc1d19321286a135426b82c50e25054608d89370e8a545451189cd14ae1c5c3b584c502a228324a4d3b114ad24de08d8745126e25244e6c5632e9e1dc42aa8b08929354542a58511130e28b424e958127b221fc4d2908d241e0d8c8c3892702be0e7c1d289cf0616008c38d810b05ce06744a449878a96284249bc93723a9256e2a99522926f22042a5873b023a12744e6473ba22a0ebc1d984c1027602642a9846e823b152c440911522c244d443f85110ab60ebc2c3801b1456261c3b3914527be451c36f8781013203d426d86350a36280c1e88887126e008c77e820f12b6089cb368221199e1cec08e886c939b152c44091150276152c440911522c20ebc2888ac9133a220c8e0885d10fe156c051838f06c2329cb8f9117084a273480a896d09862852653c54b110244548b083af0a222b244ce80a3071e0d846754ac9a26a44542a5876727be5d8c3c0844919e1284638b90f110fe45445b64a0f866a0e724aed74f12b926562a9933e89cf0dcc9bb414782821d142ad85870036005410980c70176051c3f787f310a221942738ca71952093c2424425866a55921d3c19d04c23c7a08dc42502360e9c4ca851b141e22342a588811116445441f81392f1203d41d784d709b6155436f91451399283e4ca851b075e283c4de4995a4462654399851b0662609457f891a941f24e4bc480f510724e8c26d499595de295a4c2c71b06322b22262c00d0a360ebc2624545875e0034262c01f0aaa131426b442582360a342128a46889b15448a387eb11b645ca212c51b075e003400f842501ea11342aa84c599a21352226c5130ad6297a212c51b075e135c26d85450aaa1b7c8ea917514bd046e1468745075e10942268555132a046c5238a11094a143cb448881222a152c9ec8139098a266208dc745051a0e9c212844d132a046c68a902306620e2208dc745051a265428884a50ada1d141468995110244544c280f5023526162aa83af09ba1b7c3878883238221742aa97eb01f626124cac555075e283c52c8a3f0a2a12842b68881222a152c9ec8139132a131607a8e24889b10941d3828d0e8a11345078a59147e296c25092211a0111361468745089a291c5088a5f094a34043b38549110244d4a1487812d86289c31a89690aa602bcb75444d851a572c1d784c50aa637543b3844d1a2a405c1988de5130a3ffc15f82bd09b911362a8888d228a220436f91150899131614695cb0e8a13148dc8cf5205e34542ef8a1514061d9c8844de5ab960a3c37495d32072449468a4dd58662293c9268a14930b0cc44c8924d130905ee085817a99a31c3c08049ad8ece156c214941c89c344bcb744425874e0a343a28425141a2844446887f211a13841fd890c89c32834508854b12ae2864446888b107e5e244d6873325ce04541bc8a1508ff1d9cb6c4425874e0a343a284250a1e128423f84290a8e560443f888b10be20fca949347016619ec66897f714c65d4c4e484e11bd22482668d58110fe45443b591f909d25d8a23fc745051a0e9c23f842493bf3dec7d6821b203111fe250850f08fe33445138a2b0a96525c4ab8319224626c43b8873325ce277a668c5870036084c1d795150982228c1b68cd1071d11fe28787670a9234044409115226a1e0431a847e99a308147b9447f875e4f7c04c9657292e0cc45134425875e11fc51195150982293c3b388a312ca557c21248eb9052553a212c5510ece0ebc1d987810c6a1092451c4c1015e228a23fc28d0e8a0e9c24d842907a211fc48d962910d321a43fb83fa88ff291c198847f1d3221a223fcaef14ae126c21483d1268e11fc33d80b311d6) (ReplayFast.packedGroup 6 0x3fb4980838b0a3a3b8274cc25b1bb61dc41c2836b175a3a648ea4ee196d620da75ec73706623af26eecfe91bba3e5a74cd15b1d320e32754c1611d4d376e3b8838506d6402c6ed83851e751dfe87588b884b71dc41c2836b04b63aa47708f3906923cc418587270ec20e2c41b91350aa21dfc36f851d0eaa07cca004f399e623b841c28ddb1d520cfc79c8f3b86f2058279cced902c13cc67708771070a0dac3bb828705d6402a795c5a70eb93ca61498e309e4f09dc58b4ea98ee20e141b583231d513c7e8a393cf2f2d3aa67f68ea906993c563bb853322da56243674ed98a82045476c815c9df70dac7184ed98e663b62777c01f001a0ebc080950a9dcf5abcba44ee5a35e3d1275ec34d1fd92dae2a887610a66445489a813916d61dfa75dd0a70b6a5cb212dcee1070a096c75e837b06161dc475d4ebd870a1dc475e4ee18ee20e141b583231fd93a663bc8ee12036093c12a8e991ef53b863d5900a9bbb093c12a8f651ada377276ecf2504ba3eaa76cc309297e563a76bc23f281a2d8a764c5b129053a962d885ad05c1096e12d83790ee20e141b587771d4a56d407d8e2a9d4b1dc41c28ddb04b61de41bc8541022a05746b6873306060c241b58f6f01f608140658e2b16c608fc0f280452221096e3b88ddb1d921eac7528777050e0e141b5827704b63f52767c82923dd3a963b88ea49d9b0c8c8ae4ec98eee0a1c3b8838506d645c4752c32322ba307a6dccea51d9236e412a8e789d9335b4732824f1cf1376e3b8962c84b709dc7e9814d1bb6095412d970906ae3b1e41488349d7b0dac8054ebb86d63aa63bc900b1fda0bbc3d58f4520365f2412e8e998426023c6f54e8da57e0c1a0c0c59d03021932745c7672c920d6a742c34529253a0611a887a8fab1f5440b4e71842a50b272dc22d2859395e2e681b11c97003c3504e3983f607544944e3785de537a717c1e729b5389e0a681609c4b07ccb9e4e238aa611ca6aac215043635f485a8d549b133ea46c482211ead35eeb368d7b04323daa6c0d66d1f3d35c66b88223044e086476c4d719ad235c410b8d809ad3086c1128d6898fb31f46224e05894e2b32700c32d161937fe2b985750d3536a628287ad091d11162228da72052111c81544459b5240c42228dac9b53110c2248da898fb448c63e4dfd851e3c3417082eb06950b8671182e11c020a7c7174df19dde5cc26f7d06706f515b62b685492d8937b6bbe97bc89db5f7c86a8345050d105e2a48511082e41a223dc4ed08f5343e0af8d0e810f021cba04de58a224d7a200d5150801375e28c976e9bab1544b744dcd897e607a6ccc77925c134161bb8d04995b00d46564d878e6650426bac3132ef1357e03a8e808b47088c77d43bb8b460eea6a9c23121713546699953c9a7700ec76e4d3385625c4a698c1ed29e11d36369874c9a4f152cabe4d25aa1a046a68dc03b3021345611e920c9a03154c87f4cf99b32046a67bc11b24b133c61d796d499a3155cb3f4ccf821655ba65dc55b2bc532a60579196994f143cb44464b80f6192a651c3312d310b1e163804502010eee01a83ba984b4efc82b48b9a7f606d403088b8974707bca6d4ac98e5217d47a14aaf9d3a3a1c0ec8aaf29c6344a557ce871d3a070472e4a5d897a453a52dc54b1a6129661308e5e945b07cc81f4a2baff647d2513c0450582064205bc04308d202dc9b94a25844a089c6af42978386070468d41df852e0a6c78e41c98392077c77281c51e29077e0df81b91f7507267a48f2703a23b320e3c1c70392077c0ed81d91a4d07260e38d251e46077479d41c7838e07240e181c51a7507260e38d2d03963e720e3c1c10392071c69941d583aa289472581c103923b9a0eaca271e6207340ea8f28944f3b2476381db1d9d28960dc81bf18492846a408e06940722740ac89cf8262082a4e6c9cd1e9e09546e649cd84a609446f849b5844e26d412982511aa526d66ba82551aa126967958fc304ba375a4cccb0b160a10b45884995822a57124c4ce571cf2094c7524987a8ca0a1474545e784ee0434188972119e6148c2f3495b820e45024a2c5e104da1aea431c86311c649ea4a1c71b021621b249bc4d5059a135a48ed5d3283d22f61d7800d003e0404ae984da8e8b03ec936458bae2a2232240c68920d1108607a9256871f143c9a3885f13690b162a3842929325ec43d2887f09c615a2146c51f0841051e2f19292823f0ebc006801f0a3a154c26a89890aa6542a08ec54b07f6423443f93e082371d14146811d058a296452384a50236047c0a389212e9e298c33e85130ada21fc8a88481229602cca4d89c8828f047c08d828d023a0b1452c8745148e152c2529317258a21fc531908d21e6051a162c11f023a0a343a282c5230e423443f8a470a264374ac08499279a289a162c11d051a248408e828d0236047cba78a630ed61d142ad800d0b0e162c00f85810af20b144e4837302be2e8c8b29167020241342a080fb184e25a4a8b8d87144e10a42a791b101461f846518832858b0a3408e87450236047cba78a6302be44b44cc872102161dac5b688e111c648448da954f117a25a44a183411c4d051e82b89c8823f0a3408e8a5f0e8a291c3b383af0a2647544408ac912b6289a08ec7450236047c288854b123a12942b4887f1102454488a8937023a45842a583af0272)))) (q (q (ReplayFast.packedGroup 6 0x84c3d4899d0f4e1a4c6ed86df2aa2451c3c187e515222a7c8e08dd68f5314cc3b8877721b621dc3bc85410a7a158c905871322da46a43de84d50f6a002407587a928060f6cb8083cc91e3096c3b8836f0eee044414387db0ec214cc3938f431dde14744788bc7003a05b40b887bd0dbe23ec3c1c551230e1fbc88a913502761e0c678c0990c6a090a5e3d183178d23c6bcd87270eee33c43ae91830c0e23c44804cf18eee0e4cbb0916d122e5f944804bc7a2da4d041c99760909700d43fc42a984ee0b7a088c25b0ee214cc3998375022259947a084ff067a21da088c25b2d6633e439987770ee214cc8b682a909fe396408890da8e8f3eb46f5873f84a23d12088c25b2d661ddc67c916d0e660aa427f8e5902221a4c3b885330ac6376c08089872aa200e4ad4825b2d661a4c154877719f245b439984ff1cb203d429989870222040401c85631bb600fc1ba81170d1e06c43ed87791a16084c3b895510e7e1d84aeb88411ce629ac9238a728e7f1f6c2a888ca87bb001495742a999f21cfc15483dd2f361f6a1eec73f04b65acc34783750e661ddc3b885330ac61d1c1ee851b21b656d41818309004606c23a3c25b2d661a4c34787db06ea1ccc3a382752466461a3a3c3030612008c85694db10162f6c5e38b0b0176212a154c25b2d661a4c347867b06ea1f6c1548a9915362a7c2a88533228a590436f88811f12445428d8139152a03d41c784dd19e22a5a39fc25b2d661ddc8b687331c550aa612d87db0e7e0dd43998761248e1ba42a880fb0a320cac450919b15f21f9427a881d10ba1d1c15482a703ae09d4181833b14e51cfe3b8877904b60dd4b5986931ce62b5c29e8add2fc2128424e8acb0e7e2b4a739c36f151608349cd820514ee09847ab42df833a0b7a478ce7311e13f0e33280af08e50c0618092dc9f673bfc1498ef49f3f12ac83a94289db33a1c1278ec29d7756f475d49c1850e3f6212dcf9f1382096c3938e2b8a663d0a6fbc643189d096e12d87db0ee20dac7d980fb1bee1ddc3bc853313823bbc2c787271c562ff47e181611db204541bc833f1fa706ac1834fc391421f84846854110f2461c55e4e2baf3e1f6a6fbc9a72d5e37dc0b083791c553efe13a8f1e9f7709dc07d8f1e9f673e7c3bb82db050e1dc41b5917e9f3f27043ed825b177a14747c4cb6b28a1342e0038d0a93831dc41b587db0aa2096c2a0853d0ec214cc7d984ff0a1a146c7cf80fb17822ef47c48bb70ab221fc44088831d4e33ac88a913510a221748e0816102761e044b68099088218d45d28bb908e60de44e04f9f84b61f6c2a88f9e9f671dc412d87db0aa21ddc29990db01ea3e7e09c911511023e247cf979f18a13e7e3ed855102721f948e0881d0ee20dac12d85410dd2451465e88010656375c0818abd05522ff443c8379300605740ba947701965f127c6c7eb11b6418a7c4cbc12c822ef27b5c8d90fd245827a7c8a10fca470442e97c09e8714747a14f4986ee1ddc3bc87710a66057c687943528ca34141d080050f7a35b41b795392bae1c4a4c4ce6113113d0e4c387050ea915a6b6285689db31dc41b5825b0ef215040b08379022a3b640ae906d019635b400491112f893cee25096149e7312b4b0a4f318622413a497c2771fb917ce39385330ac624bc28e90f509b213543aa87bd068e17cc4c380eb1e57503c3084f158d623e82770cff50732402a76bc54110293ab62a0853302ae519427f87bc9d330ddca3294350f79396619e8f2b2231267665789870d8d1fd63fa9186930f16a42d384d48fb726743ed47ddafca2aca3edc7db0fba03ec4c387711d322b7c2f38c1f06ea5d8472c8c909d33096c3b88c529cf703ec72cc519065633ca3edc7dd04b61dc49e38c530fba261c9e383770ee25d846488a4b149e03ec3bc853d0a665acc3da947f183e13f46578dd70fb644548b081351a4e02641e384749b731504299851d21ea1d742e09084930f1dc44ce825b18a61f743d58db90ee215040af8815183e09dc4c34ddb8ae614cc3de84d5002203ac1e1936e9b732b7c5258a4f01f6041c2f39187183e1fc49c691c1192232f61958cbc933b4f1c3eec7710fba096c5e18541133a2a843bc815f102a05646b68e671cf6093c1258ead235e39624cec7dd0ee214f44ce8bcb020e145c5f48a5b095a12845f78be12d521a4c604c5050f692f5e2a588b6933b1dc45f487dd04b62f0c6048771133626743bb8533073a0c2c8c381070a2633cc3f8908d14b603d48e0887f0932015428d812b17ae436c03395810be644e45f04c098ee2152c3ee899b133a096c5e187770ec214cc1b79187020e144c46587ef14b603d488a92110932146c02a813b06b6436c26c809904061c9cbb08dbf0be6494c75d8f15295a090a3eec77104b62f0c3b8837715424a0c5f4425b8ee20e141b5825b1bb62fa43ee928315411f763b887dd107a2fba3eec7711d322fcc393899b133a1ddc3bc853d0ac6460c76b87ab06f22ecc77083171b720534aef8be10a3a3024285870523520f6c3668bcb0932130486e87dd17ad3b860a58db89daf1dc44ce87771336460c3bc85410a66158c74f97610d1e45b476b815d20be13fc08a8285210a303a76bc0d3019635b436785b11dad3a663b88761111a222c41f97892f222eca57dcafb0f01376e12d8ddb1d321dc41c2836b062e) (q (ReplayFast.packedGroup 6 0x26663b3810d1dae415c89d91010fde266407a921106865e5c13a851d0e120b4c16a836114553b5e9c98b429d775e6cbf88b0a923b3aec7778ed70aa23ba449e8941164a441482b80f50fee23a499a8b430e4e3be459e96250a661ddc7a191830a3a1c24bf1891d24f93be682b908d106a5dda774d1bd021a440407a977b165a1c9cb1285331dd13bbe9418b169daf3aec4058b2520ae1fbc908979704ea44d42a8910501ea3b5c8874ee98a3a5f9a76bd5fd22e53aee76b8b0b0a924b0c75d8b109daf44f41478b170aa24b0c58e8ebb8222480a756c3131d33154438d8e738a322c02715c665015e130412280951c453876321945e9c37146c03c84c327f9386606280e0864310c419047658eca4d0c3c046b7a4ea1ada6eec551231a54126c6cd711dd23d7410e8d8c9bb7470466780f51bad36e614882951e3933c67938b0a99570e544a84bff8a3e1c9c9794bc78bd246fa5bad3292fea1d7250dc5511e2d26ce1cc8e8687fb145c42a91c1260a0ff24d7cc1d2fc22ec24cec99d16260c7c594499d862e0cc458d491da2aa147c1a482bf0ea924062b994ea91e31bcc36e481f8aae11ca40ac51d0a151f6e2a992f6883b147c20e47b583d252fa356c5b1047642d22f9c37702be55522d3c50d21b50f8e29e8533294d096ebce88d882af0c2c18f83031759044612d87770ee214cc08896af02ae1ccc1ba96651e8213fc19e90da82af04440b8816d0fb615443b08157131a475443f88811052445489a979902761e04678894a82af0444b5787db2f3e055a153c2770622386c70c83931c39055e0b980fb143626e2088c1570fb65e7c12d853302220a9c777938c854f1f6c0ab8551054e4eec83142a78fb6055cbcd82a715b9044615381570fb615443b0811122c21f842d388290dd247bc1f145a781f615443f287eb103a236c798906307c75e6c558411182ae044412d87db0aa217cc36f91610fd658d2153c1570222096c3ed87770ee214cc2b183771dae5e7c1f187272ec23bbc6dc85f30a3a0d1c36f87511d7653841538b170b4e2102153c0fb04ee0c44153881d26c50f8ebcf80fb0aa245847c683e28b4f47dc687415784b61f6c29985630d5a0ddc0ab87272ec23bbc9c68db90a3a008ca708f89203e2c2a0abc25b0d5a14cc3b8891d06ee1ddc3bc854102be2054687815702b23ab4980800509fe35b465593690e2655442d393f71afe06d41218e388d5b1ab4088825b0fb615444ce87b5153626bc8ea890111011ed6478880b0f691f563ea97588f6b154429e87610a66461c3da88cb0fde048489a8d4728521e0406a80db103e2f424d7c5510ec214cc54e8a9f153614647cf91252c822a5c36f88811106467c88a885523822a5409c89ab895a2dd4926499d9d5e1ab6088825b0fb61dc43b087ab133a26243568ea71d860dbc3548ec1046a093c73a46ad8aa20e541cb8fed20361ab435490150f02036c46c8d450fd260024cec8f11539262674383951f59240689a91730dbe17ca478c80b17c91ed67708eae822f1ddc39995932d6617340d88011022e53923d4c55124624b723c1cfed1c6204846a243e39de63c7a088c25b02221e0c1f187710a6624747a447a78eee1de48b6947e8f071ddc12d81111dae0a1c1f183770ee214cc2bd816d2d5e1c4c3c19301132e25dc18f8ff48f073c3449283991d310f8e12d811106ee1f6c3b097611dae1a4c1f187832d5e22843f09115105222048f789b91366144cbf09581094226bc02a89aa8f0714cc393825b02220ddcbb087770d26046c3c143e384b604441bb97610d26046c39387770a660f8c3c1cf4322d90f8e12d811106ee5d843478ed702de05b44bb83e30f0624b41a386072b211e0e18d92cd07323be21f1c16f2c8a2ffc79f411184b61f6c3bb853302221e0c3d3872719f23d0c28e83e328721ed447d87a88f6b44cc5b587ee8f53460c8b693412ec20d1c1cb898887c71e9c12d81110fb65e6c7dd851d0a661c9c7a18cf90eee0a1c3b88901230645b48d48c0f26820d1c5368ebb1cc2174c42083db07c647f21f5c4e507d51e9e3c181110fb61ddc3b887a70f525e6c5e380fb050e09dcbf28e1b150e2b7468586e91ffa3f5c38995510b5a3c223d4d3010f522a4454f831f1fd91ea63d4880b17591ea63b090570fde4844bcb835b0f525e6495a47a9a2d25ce23d3c25b0f0604444789301073a1eac3bc87a715222a7c18f8ddc8f4f1e0c08885330ee2247447893010fb615443bb87611196461c3d380f50fde1c4c3d484dd222a48443da851b2f4e19943b4937291e304444ce87da8f0704443ed88f10f062676bcd899d178f2ac4a108aac933b1d8413b97e502160c4456e871b242d1e0e299877111e21e0c48ec01f001a0ebc48e478391e20444980825b0ee20dbc3ed85510eee14f4299878309f613f428d899d0f4e1c4c46587b501ea5d7c11d866509ba0f340028007001600f48b691a9278206b42e986c329151ed63bb87610a66232c8c380f50fde137488a921102760d6c04c8203048605b4b5290a722da54fcb8047a78aa21e9c3da499d95222a7c18f9395072a3b823dac65f0ec214cc465918701ea1fbc26e9115242216dc09d94cb06b51e9e2b987770ee255442d39591035e07545828a6b161a45a4585478391e204443b8836f0fb61ddc3bc87610a66158c86d80f51a16) (ReplayFast.packedGroup 6 0x53fc0cc957f0b561e2436386cf01a207fc0d481ab018e2d543514789a3d244a40c986c707e215cc2ba86a2810f3abc1b987890f6a198ca8c83650f260cd419d80871a3640fc00280ab27de031a3dac7891d5e0dcc879889d0ff60e941b192fd1cea3a1c76c8eb104963974a5f87b51ab2505475f8d1307ee2a0c5c092c516f51fee1c983350676224a3c4ceaf1b4622740b2c3850d4a1dec6cb8e4f1cea3a1c0db833b04e60e94407880d0ff621d40b2824b1db23ac472e85cd075e05bc17e82f70f1222ec7604da38cc60d94297926f0482511404a87751a45365e4948e4f1d0e362c0e682ef1d393646b1889289b175a4c7434d8196a22d5c9628a7c9ae346b4baf4d6fa15e06446b1c03b01b91e263c687891ac535aea7c820b113a038406e800f000e130c03e4d65897612422f3c0fb0bcd358e36e92b899c749ac91c4cab9e825ed408d92da90370004512881b1d0528960008e6e9037085c72646ad9ade2c4233cc15706ca0d8c33c887b1c6653e43568a251c9a088c6b246ad9c825a2c6b14679840a055c73a45bd818a55c21f4cd711ad50bfe105889d053b024c0aa415785420d941b1829d25fa05d46558399072a52ac26b850d0a36055c17f8bf517d62f3438d831f0ab2042c0af8aa319c63fbc82b8bd70fe20fa442742ff84ee0c4407d93a510360a920abc36306ca0a741508399072a44b426b84ff09fa4bf4a5582db0cf20bfc3b5842d17ce055c356902302be2a6a26bc55525fa5ffcc0b42ffa25a2d4ca1f8b5085430d941b1829d072a16f4150940b1c223f5a150c2ff06ca0a8426b8b5d258a057c53f44d786ca0d8c14e92fd07320e542aa8d5b09ae4244acb42ff86ca0a842de8363053a32ac1cc8395172e2d942a582ff1b022e82150c2a10b79356e2aa84dc9ab300ec0f381909aaf089c7a94ca5994a08641108e14994b355c10d8d5a8d5b3e6410d82191b2d0a8614e8399072a0d941b18e3305423d846528d8b1ab23b8470682931faa3642150ce3307320e548488e111c1a0a846d186ac85430a847704e0d9c663b847c882a19f060a847064f919b463562708d0b50aee56d2356c219044238443568fb09b47368c10c8f9905423ed26d1cee105423ed46d1821b27fe40827b0cee11ec20a541498fbb1f0538ce106820b16ab15d45aa4da58a9636069ee91609af735ec6c04d8ba8161ab47c8821b1b1535667088d5904364ffc7194da1affe13526c5cfdb1fe60a548104ca5843208847c8878d1f6116f61b28363053a4bf465583990b7a32946c594ab1761362e5da815f175a335c5484ca586c632ac14e8365072a0e6417f8ca502be331c5f592831545331e3b5954f242223845b74ca597ea08143b5835b105e446c0af878fa30e2a7a17fcca51f1a0bfc848878e994b1cac3ab875d212213fcbd7478f8e56444c183429d99560e641b28363053a1e3c2decb5716a20ee48ea85bd16a51e3e3c78d8b198e088c6524d8b872a0d941b194f91b4932961ca83651afe362c65290389b1f085c1118d828f1f0d8c1ca878f1b4936366c78eea9aef188435e90d88f1f35dc3c4878f06ca41326bbcfc51f6636847754d6b9b1a35ac11497be9ad735ac10f8d769f673ecc7758f5f043e3f127d9c36529f10a761ca8ee11f660e54833829d1c6a435c8145067872a3c4a7d9c3951fba3c4c1488ee09c0f5d2c7d98e06a09f500c309502f81b21b2a79fc9291dd642247d08f3f21ae40ba788d65b20ee56026b7d2c514d5331e1ca8cc706ca35bc6bf90391e21363e7af821d1b1d413666f886a9db73f146d0c2291b1d362e6d08d8a9ae735cc77582191db540e63c7878910d540c601c8100a05f0a7c0e68fc8a0533b848149026a05b0c9c4944e3d9c7a40b414f82a11c0d40b671482a31dfd40a614f8f129e23088c1138f10a047455c82b4fd7a04e3b8414a8fdc9f233e447cc4fd58b6a4e1a7e6d09521c2082a7ddd40b1c193e467da82951f213e360f491289ebb00ec0c84f49850e0a142c2945a9e7f385c844829d05423bac8488fc89b4336841128d6e9e673c6c11282231b593cc6685971b28493c9e1618f328c1f16ac3074f1d81ea234a78bc5572d8d3be646c87e9026913361898fcc822f045c2664995a8ca04540ad89952ca642b259cc1112b29266639381110f6124762a9851d09a9227e25f866d08e11e7e2cc889e8c37433c38e871f09d21d8c2ae855122561e7caab97d50fde44d44288dd50c3616641138441113d2336bd4914a8fc71f8c8a547d98fb229cc4668a6c91e71524a1484ab26a123be8f78ec72a4d2336bf285132ef629ac53788cd14ee5fc49c78a7a919b042c2a4876711de23cc38d9641228a0c7c43f888111061b8437388cd241e20a488a913510ba470407b80f927be1e045b48a8106b60b9c041861d1dd11f664cc8141123a2ce459f85510fb2232a777d2112f2d1f6649f893b0e3615443b3810d184a1b843739379117e1f643f088cf0f02415c3f787f1242246d4bcb835b04f2187418f8a8116d203e49ef82e701063ba60288ed78b7e1d7a59cc999028224742a4810d2202415c07a87ef211a445489a887f027659042a4876725ba46dcb8387810dbe143422391a1167126660a0891d162e59ec58d491d923a266458b8ed72f362c1276bd1632fe22c724ccc1411332247275dc6df184926664cc880b1d75))) (q (ReplayFast.packedGroup 6 0x46c25d82a08a1b022c8558ffd0f2d0e3e33c8b508543123c681909509210976150887b04b908463658d030422038212ec2a10aaa425412e836302ae0e3ca16820b1ad61b1c30494f92326001c0498d0b09f25a121c7c2a12e4509762aa825c85430a841b2866324de1e4c297838f02be02542aa85430eea51146b6822f1a3603721c7c171071e0fc61b28258871f0a8418583650cc61e4c36f80870aaa1c0437c870f26020a1c1f885d526961b3c3639633093212ec33d86a10706001c68596850a1a24bc488886b135e2aac2a3838f0b052aae5568c2118264fcc84343f19556513c08583f127c6324a1f8c10b0a320fc2555caab155a30745c1c5191b652aae2898aab1bca4622555cdb315690a8604382a092232aa45eb8c0c90d7301c5eb8aa68b072aac6098c192566305a1f8d05126e10a861b283a502be0e740b8838304b333e43dd408785b6021c15083f10aaa096412e86632ad2309a12ec87b2e461e5a12cc3f1010e057c16d82a121e650142c1866104b20064a06897112c24b1447a42598b06193c32d82db010e0a841f8940502be21ac5c186f90b1e09647d78d6284b3160c327865b0cc20b6c04382a107e25014488815f10d60e745c186f921e6096436680d901b6503410089291c7253cc19382f71b021c3c16842598b1e1b0c2e385ef281a032c12c8f791e4209746e742599afa3c2c12c8eca9afb085c7344d719dee3d9410b8f968b070b6c04382a107e25014488815f10d62e0c37c855521e61e4c3cb870f0e161dd42c1858f19de50346c08d5901b6358c36385f10b8e40b449492651a79358e2e085cd1c71356636585c10d9d33be06c96a70b821b2a2c1c58314b61a8c81787ce922312ec16d8087054215541f8815f12221e4c3cb870f0e162e0c66b8f0914b52e0ea8b940d11ed244616d808705421be443583f102be198432d8911170638e447b816f027d1be62aa87730df21e525c1c65b09760b6c04382a110d60fc40af90f3122223dc5c18961250623d25c1c64f0cb6335c2c792050be2171c6c0902d1e7e2de679e824b1ed917be08d85ef0b363e1c81982591e95166e2cd8b8b1706129c5bc49499e42085c79248758762359408d486b90ea198c43d886a802f342c00b80070aaa1ef46ad851b26e521ae43a86610cc60cd42aa83f1010e057c16d82a121e621ac3ca87731ae250346c094012b6a1f5c1458d5b0a3600249b9486b90ea193c32d86610cc60cec19a8087072e15541f8815f05b60a8487987870df22524435940d198a410c2a189110875252637c8a5b1b02252417682f32e92133c2a2858f19de43aa4a4d01f125121d619d8335010e0e5cb7c855507e20b6c15087930f2e1c2c37c87752886090443a940d01b2545cb5386cb0b821e1430988bb00aa006243ac241129221d252dc1731dce252a4a4c92929a2407a43ac9290d8e3fdc80f4769a29a13049a586610ed121ae10a85350a761504937886b281a022443a813292231984327887b281a032ca8b801920f25a7c2c74019803253ea3b4c7850d9513162538a5a827f12ec09f43f185b6021c15083f113864f540b6815f21e61554b7c870f25961e4ca878769032a35640d592b90236131425d8911148e252448d4911a506243448884a72029356696585550e1e5a9415a82db05424f54a878769032a1e4c902853d066a270c0b6815f1ab2358cadd95a724f9358e0b694ef0d861af42f892b9002a006c1d8948a9ab30354a8b81ff0f6b17c493543f182da0b6c04382a121e60fc4331852f24de1e4c2da87b52d4e032c06c86cb0b82155461385e90a7a49ac35183b11ac91ed604383f10cc61fb416d82a10f2609143da9577000e122c2618d590d421b1a6acc2db0542198c12282132df254da3f6c0db2d2e1b3a3dac2db010e0a841f88663048a0cec04a87930b6a49bc297816d21e6122c25d811b0f6a1b1c2f8926b1a451ed631686c12b9e1a8a245c0df28ee1b2a1f8c16d010e057c16d82a121e64bf4449833b07e2198432d93ff2afe56e40038009001a00ec09987ed01be1ed4a808cd70aaa135c6ad848b09fa13fc84886cd1f1a0c125aacb5519c708646cf4cd78a7a52a49354b559ef2094c79047ed8cb60b6c04382a127360cec36181ff05fa0bdc0d592b924d61be436e43f1912605b43c99409212216d4006855509ae1e5c27e84ff2bfe49aa0b2cd8902ca0fc410c8d9c87e33ddc0b2c227043635f2043d0f307e2021c3f6836502ca35bc5aa8cd700ee53bc0cc86cf0d8e15cc2ba84bb0d45335e5aa80e301ba12ec9c385730aea16aca664b55a7fe358cabf41658fda0d941f880871d5e2d540b28e871b8a50b412a8ec296ab19e43f64a59802e21d600480b08ff7424c18247ed87e2021c75787ed074a0cec3fd86630f26346c81f80ab01b91fb63f683a506763abc6d18d968fdb0e9419d833d1d5e0bbc17583f1010e0dcc87982151ad61fecb3b82151ad6503433087ed235a3a223f6c2151ad629641308e6887e30cd4c03408790ea3abc043821507e222741b9839305d60cec3f64a5996222c2c5358cd716191fb6059940d019259dc330940d013208548d68e890fda081452c8b0a8fdb1fb4b188a6a8fdb152c3f6814491775abc6714875810e19e41d243f186e643cc3fd83a506c61e243da84bb07e24e1c73e819887e316ac2d883f08f6b) (q (ReplayFast.packedGroup 6 0xc4048828703a6035c06486cd1b8e53841288eca83a70a1c12e8031037e074c1288dc7019638fa0e9c0c704ba021c0188091027e3c1c14381bf1a2e07749a58f090cb6074c76582170c6a02640438499098612ec35f80d9074a0c2c2284287818e00c40438091037e092c765821701b2391210bd4e10d99074e1f393251e060fcc1fb8f0501ae34720dfc25d010e031c0188091027e3c2432d8f07269606fc10b81d307ce4c947b883f307ee3dcc06b8d2a83a7021c0638031012204fc0df821704ba3c1c35281d309861b341f781d10b2e09446e780c91a5600a40eb41d3818e09740438031012204fc78381bf03a2085c2cb8f090cb64d2c35293251ee200d40e986cd29c225240eb8d2b019209446e741d381b239920dfc0c704ba021c0188091027e3c1c2cb8f090cb618d404c934b0d4a06fc0e98d2f00520a1c24c84c309761afc06c9325074a0c2c7d283f703ae11465998b31165e2c5421485470216114442d920f05ce5c9438a91c516690a1e12e8087018e00c4048813f03a634bc0148f07037e165c784865b26961a94366828703ae0fbea708948836706cc14bc005001e02c2143c3e707f20fdc9928fb883af01442df945483a7097406a80d701920e941d086cd1ca2252466a8e5e837f06fc0eb894929b234ba09fc92903a60a1c7e081bf03ae3cb409f8d34850f07440e781b91a9a04fc7a641d39e323bac0ee81c51a423b4409fc0d700b6204c3664091810e031c04886f90682008c018934b235a5d2452c82888267372c76f824d1da9024626b83a48063031c12e80870062503404886f90266074cad082870682008c52d8d0b28021c2c2678545027e1e1c1f782970d8e03ac2e6814fa8fa07f209fc03104ba50340488087018e1be40e995a1050e008c6769401099e151438583411a16296c2aa934b0f2e193c09f92b908763cc42a18005001201dc0fe90eb0232057c0a783a0852f1e1c1f786c70b961724c114287810e031c018825d281a074c49482871a36362a143c92929b258c41cb953283a70e9471c84d729c224a436680db03a63c6469081dd1dd504ce6be8d1081234a34048825d00625034063934b010e1be40998297050e135ca798929064e60345a644d783f6080402d881329a50a5e0188087018e4d2c04881330df24a341d28287a6020a1cba441338df22262048c25d0062503406380870f261b1c36784bb02361c043c985550df21c2c387879714b60a1c1f797492602358a018c0c704ba021c0b685830b6a17140cc800d01221b1c018815f0aaa2d3c975879707de0e0c2e68c188063024412e81650b8a4bf414b81b7070a1a948088e8704e6203c4238d9f00624062048c5830b6a17140cc803b001a0a5c0b680c70c9e02441d280e503ca1afc37c84d70b1e13ec27e85d28123031c9a585830b6a17140cc80070076193c048878b0f0e00240af81330bdd14de6f5824d1ef209546e740918a6e10ec25d86cd0122037a2f7c4f92ffd17163878583852e031c9a580870f26160c024937325fa130c03d947b06825ab406f45838f260a5c0438d5b2b720b0497283a502be48143b883828a5f0ecc43a4297818e4d2c449909727aa06540228d390586356a063c25d275a0a5c2e2816d29de17bc0af852f0f6a160c0f980df02ca224c0ca86bd06860b0c0028007001a031c66b87950a6252a49ab86128f6b0a5c2e285ef02be05b49d68087073a1ed45aa940b056a1e4c93b86bd0be221ac95c91ab07052d563da839d052e17142f7815f02da4eb412e808716aa53dc02095170be249ac8a680b1011a338c3c982d30d7a4ae436c91c50705338e0b696210c9e36641c14b558a5e097447bc7691f591ed62e2852f275a09747c6938702ca1af45aa8fac8ed3338c7bd452f852e17142f7815f02da4eb42aa86f911ee1da43da81930a5e17c495c87968f6b1ed40b693ad240a34e407f926b0be206523dac55503e6224c5139097058613722f7d4ef074a160c07245c584ba021c2e2940d1a7a24a42f78d3d0f6a097404383971ad535f61a18a5b169d35aea7a8c189a7b1ed412e85c5052e07b40fb80e51a370e5c60ccfb71e8e092c7c247b584ba1714a068087074a057c47b85550df206ec49487b5019e538c60bcaab1ebe376412b8f2c955737ac4d7c24d1ef506ee4d781d329c606ec7d081b91e7906ee0dd980e935f3bfc77581d903823484a718ed08b8b09742e283a52a2e03547d785550df21ed4494891183a63bfc77581d91a41074e0e98d3d039a34d20e9c1d326e91ed69d685f103f205bc95c948e8b8b09747d786f90b8917be6c594e32c6117163da8661052e193c35e8911003224a443593ad04ba163c2e285c71b16032c44d85ee922321ac9d685f10df200642c7486b87620ecc247811a8f6b0a5c04387930ea21ed41a080230aaa1be43cb82870a7a5d24269846d23591ed6387834e852f0974361829701b2035c1d285830f6a3c246c847b5852e1b0c25d811b09824eb42f885550f2e0064935458383e653da14bc6c30f2612ec08d825d010e059414b83a50ea2160c0f98db48b070e943c98751275a15543878797069e296c3da42978d8609740b287930976046c9d6808702be036c2aa87010e1e1e5cab58d810a5e296c7d6926b0be2171c1a78929205a0a5c79e452f82da1ed40c9438f86c60e3a150c3b10766) (ReplayFast.packedGroup 6 0xe3e099815f071e0a9c02b438f8266057c1a980c509760e3c2d3c49311361b3429884fb0ea21ef21c7c0c50266057c0dd852f09761a841c780df2f8a00ecb77438f82be031406a80ab02020e3c2f78e5107d90a9e0dd8217042a04b47d74217826606ec10b82a709761b2c3a280c50976037c3e4868d288a43b42d347c980825cf22d3c68d0d22057c06284bb288a169c494829700ae06c41338e688e8b057c06a96970f9e092449480570b1b099c7d642a7842e04cc0af81bb018a14bc2c680d5206251f4b4b81f70f9e09240b982a700ae0c8caea458d842e181c099815f037616340b7816d02e207e43898f0904820c2c4b88961232a015a2c6c0c50976037c10b85fd0a5e16340f485ef270d1c4e06287128b1b163406284bb01be085c2fe86090c0e04cc0af81bb0a5e1b2c346874528e2359401084fb007e010c26d4745818a037c2988431264a1d14061803f09b91d1606280df069a4f04a2282968b1b031425d80df042e181c099815f0376169c2c687138d26226c6f483e1069a4f022d3c2151e12425487684928b1b085c30380c50a5e1b7c25d80df0baa04cc0af81bb0b1a090405586a102fd163602b843b0b1a2e5c9168b928b1b15ec5d0854b0e8915ee191919488772d445ab8b531e5e37921f7c05716a2473c5ab42a781aa51f43e78249129508e60b9816d1e19085e25d86ce8267031425d87c90265056619181d28267097434981bb018a14bc25d8217054e141c08a8d650a6214fc0ac837d006204cc080857b0b1a1c4c0b681730b4e3c344c6897713424e3c4cd4133897603140dd82a70a0e359429e852f042e14fc08a825d0d2605641be80e1086214c4284810309fe004c3468565047218140998754854f12ec062852f042e004c12e8693037605540ad853f0202468c6b284fb0a0a0a9c11c837d1f020fbc071438f82da05ccba4897a84735c3c11c42a782aa14d40ad858d071e038c07082a706fa00c486d42a7a9363e0418581f702e205b415394051be50a9e2c6816d0af605cc3898f0d054d0e3e009823980fa038a0ddc0c5047206ec25d852f08760e3c10b87c981c600dc07047b58a5e51f40714789862e4652385c32306222c4a2f7c0c501be02aca9c83552bd117165878b11160a450c5834297a8e210c414b458b961a2c445828b070b162c2a11cc1bb08760e3c062852f09760da41b5866304720fb407980ab0d42037c01d8242847306ec1b4836b0cc610ec1c780c50976052c22885c504721fb406f45c984ae3c8a2e2c37d0d420da41b586630a5e090c06a80ab2a72040406183e100ca0bbc17b8e07122216fe5888b07239e2c2a2c1cde11f3a09347b444518cc612ec365443b9a3e0daa1c7c1bb071e10ec22844d780ae253ca1e896088a305c40b6836906d6198c121443b82da05bc06a845103fa07e4303830b09ae10ec4c68a53245a290a26bc97b13c636944f8445186d202bc22884cf92f64f1c4f1445187e205bc1968451131a294c50f922d0a9e03ec521919b2af201bc5044451865a10ee8ca93c713410fc64998947239e24f21c7c0c50976038c06284bb01c206ec062838f0a0e04546b2853f06fa05621c7c09904ba19ec062815502b614fc1be91a31aca14147c083ef06160a9c1c789fd14c2416c529438f871e278c5778a4287df002c009833f00f90e3e3b587c923b61f82153c97b131a46544d041bb818a14bc25d815f01c6038401b821704ba1a4c0dd425d818a12ec249889b0a7e5c6210bc0c500420d54a6e9470837712ec062815f01c2038c01b81012f6a0a1401881bb042e26344bb842d1341085e07d82a72f3e26e20ddc9cb133603ec15341339026150c21d8693097606ec109837d0062038c01b96ab004205b4aee82412e1e1af41d2830b0266292c9eb899a826704cc4c6897725162682099c16d1bce39a409981d112625f9449e41d3994638045e041bb823615849ce41b38e7a5da209fc1d31fa23bd414f8fe2818f15dc44a4087837624a2018c03106ca0974a02816d0cc609140438cef0f2616d4065852f24d6155461340919e523f62043c03106ca0974a0286630f2605b412280ab014e49bc043951907420fc4516813f0a5e52341c14031810e00c41b181570122031c10b81b31c9e3a3cb9a9191050f3b141518dfa842f0d8c1c78b4d085a47545ab887f2e9e42348c38a7c8367055ca3781570365074e6dc8eff05324012063c67900610246018815706c602440c88d6f302a00ec063839312a21e22048c03102ae02440d9c3931d5d0246018809100760114063c1571bf6463c689409180620d8c97e94150122021c0ab81992afe16ac36386cf018e34ec06881572cbe055c74340c781ba46bcb43409180620d8c97e93871faa16ac9a591ad1ab500c604380c7269600c40488041037e4f540ca8341074a036406a81b2837f55fca0487928367010436786cd27fe0d0405881ff001e204a09fc0cb019a0e943678d1506824ffa048c1bf03a6021c063803101224d2c09f82870d9a085c42085cd03650a1e06c8e40827f09740df81d31da6021c0638031012204fc784865b0c6a3c1c04c934b042e34641438499098612ec35f80d9019a4c941d28dc91dc60c2c1fb825708a10a1e0e981bf018e00c4048808704ba3b4c3668e410196372412b94e11d95085e06a8e4083a706fc063825d010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ce15583089b4b1ccc1bc95089b47471432b920a9b3b374c8d28f569b333b746e9429d8d4251dc14e42fd8e4e04541bc966530060bf4349811a9b2f44dcb1b4d91a3524cea6c4c6350f9135f61c68835106e20a488a8d71a26a342237dc4410df5344688a9211226a34426b7ce1723223e526b5c7d9168135963ec8a78865f09d41974d63862e43249fc4d498cda495269ed29722f134be06296ca9a5703146fc4d1d8bc61aea68dd31b0271051e25181469a331a04a954d178646497c8b04d13862e4b3c9fc4afb84d6190c57d4d1183063426bcb978d228d33be32f85fd0d9d338e0c195448bb7176cbc54cd7864636ca66ac32328d12966214849f0a9e19fc2ae916f0ed62962613c19d24c611f2512ca25285109be13792952cb5306619b8fec96eb042c18b89398aa21d9c1c588ef106a20dc9078829226a5e5c1ad92dd0f0209ec30e863f0dde22d42b8872303420b9a028c71b021615441988767071624e490b8835106e20e407c80f704f6483c4149115226a21748e082e706b64f7c96e878116d22a0402880830dce187476b417b8ab61c6c18f85df094647b41e888bf02f6217c684486990d257aa5abd4292f02236a5aac379166b09ac7db4b33820e590a598c4ab0bb92cbe3978302962b181c0c19590960f191c5b14b059dde2382530c65f0bf61b3a52dce7f1d6a1ac47594a5991c2239442888652bc128b62ae84290d1252dc470978f11c9289646786811975283e59c8361084928263b5895a939f14c429e87949397028cb02499b84fe51f24a5c361129525ee9e287e092ef454cbf7494f86860e924a6c2d3048a03d4928494b86e6283a4a3c35b049e1e823d3c7a72a5924c61a18998925b1dacbe8916e9223080cabd48a78c6a3bf244ac373201515a62a487670ad1224e763954e90eb18d4a65485b89ca21e2426d4c906b5210639097d28ff70d9475347ed840a28923e4d51d05a91d4693888168e8b1c5cb5c4713acb20b4a386c3331fd91c2e1bc87a721cd1bee2cc87672f325e5c1ad97590412229a379c55706ca19b4ab5440188060d9c98986fb0e1a1dc42b195150cc2155c200952d22da482c6f784332dfe273c2a146d7af323b1cb6946d382224cea348c2010bdf17f4a9f916d21c9171632897668b7f0c941c845a7a91242ac7d7458da22a44d409d8781013255ea2c5d3891119149ebfa875689cb1504873443b8982602a1f8c0a925410fbe22f824887c3057caad43d7867a0eee1b983a2871f18d4a8e82d285fb266419c930a85f7181c5ba42a7861a525c1c584e509c6414c41a42978ece23ba11cd66f11cd085e1b992da83770d84a22419785f60bf495f417fa3e2149c99141478a2e01bc0a341338cfe1a0464440f3909a0eea061c4bb018a14bc0dd813302be085c0cb838f07e2030c11c947d01be03cc34986bd03fa05fca9c80ab03520fba0bfc0c50a5e51f40fe82010976037c2c28297036a0bb4ba440f3818a12ec06f85850a5e4e7c079849302fe14c429e843701560a9c2c786770f2a1b5cba442a78aee3b2475285ad05de0a24786423982e208e415380d5281a08fc52d42a7801612ec1eb80df0d7a181c9cf95dd0cc602c2061c4bb018a14bc10b819707e204cc0af81bb054e0c2c061898d07c203541eb85d50c0e1c4c4cb8de513410f860b8940d047e252a061c4bb018a14bc10b819707e20a9c099858502be51f4061834d0c0e07f41f080c50b0a14bc25d8693036a00141f7c37d07d9030e0cb80c5097614bca3e80df042e0fc4153813302be06ec19f80c321561c4c0558faf07dd0fc60b693ff28fa037a153c197042e031429782a7022a0fc40fd81f90d7a51f444d85051f010fc606282a7032e085c099815f037614bc25d816f28fa030c06f8201015642ac2ea86bd0c0e600c7d7843b00ad0a9e0cb80c50b0a085c29782a702de51f410086bd07c3226c1f081b4854f07ec0fc85d50c0e019ca3e89771a92265a0cbc0c50b0a085c099815f037614bc25d819706920e3c1f886930d7a53843a282a70b1a24b42e2858b129a1bcc95c43f182be0fc22c6c34905c21c2ca5895d487e312ec06284930a7a03cc953837c871f0404818803f01bd065e09980c502be12ec1c783530b4e0e3c0dd813302be085c0cb80c50b0a14bc25d86930d4216fc153858d0c26035434883f10bde0a5c01046918c2602ac7d789288c27503411f8928854f05b4153959c8b7f05bc0d88e51000a0fb21c7c13302be085c0628585071e184c34986bd0b7e1d140d894db000a56744884613822a03142c284bb0aca491444d86cd09f614141f085a5209e1d443ac45858d225a7a1c7c1bb0266057c10b8197018a045429784bb071e226c6b286930d7a14fc0ae85850e8a184c1f893850da61fea309c75702b23fb22c2c1b105ee0014080959d2e910e3e0dd8133042e065c08a80c50a5e12ec28283e1071e06c4183438f87c204542828f8100420f6427d815f0ea206c43ac830502b20a2c2bb85850c26084c1538d711bfa38e481885ee854f47a401d85ee832f04cc10b815f018a12ec2b2838f054e015c32f819701e6124c922889b0d9a052c29e84fb0a0a0f841ef904f254e1d643a880c506fa03ca3a8d0932a49065e02b865f0cc61a4c34886bd0ea21d140d894db000a065c48847518b7e2c94bcf8b2a8e8b07540e3803b2b39) (q (ReplayFast.packedGroup 6 0xebc15e813680671c9c0768565070a028417e8cf9006604441b589992c5a4cec0a5814d1bd61474b71877f0dea1c147a2916d02e2095c7bd403399f20bf4393851d21ee1c24956830b17fe1d5473085f924fa14cc99d92a70f621a2c36086bd033e0e2401984db057a0b0415794450032303a1c4c7550bf2159422283cd1ff20014072814b19ed067e8ae8b37052e099c79640a181da1c9c050819f06f20e2441e83d3278e2fba1e9d1d5022a11fa1c4cd2707120e141b583d317ca03ec1918fe51ca24a6a1e9cb5717d209ac68b438997a231dc63980fb1415067e07680a1033d0a5e606819d166d067e6938389033e0a5c6e98c1f17d203ec69e4389943a50f49e38ba88143147439385650e12028408a83791f9e0ce4b32850b1b4a0c0c3ad85d100c6385c14084ed0c0246a41f2869521c90286050819f907a346a05cd1d5110244d442c91150a2615b468d40a1851e349c50e80b908aa323451e8a39062e042c1c58767106a20dc9078829222a44d4bcb835b0276588c3c0827904f6081c10480a10b321bbc45a87b90ae2067c39182e681731c2428e8d270e4e28845248a4d183e5ddc1358d3d062e20d441b88392cc203d407c80f710b2027426c84db0a620ed405c8c85018a2d9c634909d09520ff4033806f16820d1474293c1000a0f3205cc85f0852127c34086310712112c8c28cbb0172164431c83d32db528866938dd2943b303463b8c73144228745ba4d63aa861b7c3218d630f010a5e22a8be5052e32326dcc491023515b625586430ada358e8bb9269076a466268dd43d08a9285e18b832d162d281e7b5942889af32545a18c6b0aa260620b1c775251a1c0428e87bd2d5e03ac93591bf28061d5209bd6af0222439c39391910f5e14742b290f50eaa1ef48d58349025e581a076c38502c603b4a8a88b30e024a34b7d851d1a02497492d80f50a7a49ac8c98a53142e02642a5850f026d03b607684d7140d31961028b96940f31942a58a0723a9235e02a88d7233d281e44091352432281cb6e4c65870a0dac64a86d71c562e5a26bd7e30e1203d48cf8b9b092e135a5acd0930fad14865ac852101f63b52290c521278e2ed25accc9518420a5c5f548ed8c0a2d62290c3172895135e6108c6b0a2e344a076cd010a3a33e417e87270aca0e1426b81112dc658b44cc933b254e1bd40a5868f22da03b4b6744d78a3a33e439383852fc61c2487b82c1057a0abc6548c0f09ae097e0b88fae82c7058c1c2928d2df6147407a88b3092e15946478c6b2eee145c41a88371a2620a442f9115184204e4934872b022a1484aa7850b172e0f3cb40825e9167147494687010aae1dc49448d4925a61e5212fcc8f18d6321c340825e82c7058c76b88b30a9647544409135173623b4503c6df1317486c07d917317ed23b65cd851d0e56159408a850b0aa6467c3de8755002204bca018ec907c922ce64a8c8f141603d407d97e317d503b62a98d01023e147402a83bd12725abc2c780ed1165196607a85cb8dbe5b720b1c11f02c6172c088851d21ce47544409135222a152c32c86df243603eca1e92dd176519662a5855324f1172e08f81630222154c28e85cb026204bc3de90e7070a0dac28e8659131638c232cc53f070a0dac2a980f52e36134c63293f70782391c50384752bea19649a245cb823e058c08890e7023e058c2e588ed131703ec5d68be51316263c5ba8be891db0e1477d45cb8aca154c08f81630222150c2198435012a0e141b58d010a3a1c9c07a96af18ca23b437a84d30b1e24e450395f32bea02bc11f818524fe142c2e5933a927312fcb7a48ed8aa6150c04a891d233e42c422c8a07048a57d20b1c5531a02147439397e30e1203d448e919f11da04c449c849701fa03fc07a851d0aca319418b810b140e058caf995f524fe49241a2818328fa142c03181f89273159408a83792cca36e492481a91c2d23b607a87270aca346c24b80f50e4e319418b810b140e57ccafa8345015e1d6c2fa81632352150c85880952f0d058e0b18a3b11da24e45254d1b8aca04541bc8db902ba031495f4c6588aa307c505c5511a35281e6b1851718ca282c6348a0716e93b5e769854b23aa220488a813901ea03ecbf18ed5a87a2ed2769ca5114aa32546478b7518413b262b280c5096a34acb6485cb2d393b1e31286709d6b553c9e7965a9d4b03d409a4e8b9bde1152744c55b26993a0eaa380c29cfb14d48e54e6f95be450c556458da422586c2c64687a42244d43434e698e522c52732cc21033a2d0a684d27111491c4e74584bb018a109c24946878e2634240c1836c8d071a0c34388909cbf12ec06296c88e271dac38981388dab1c8436a4e51867e57ca726c0772781390689684548e2703d4389443986ce10e271fc557233938e61858d10877f19ac2388473077e476270bc50b21d65dfa70ad1bf0eb53846bc18c949c1b44b45f44def84d637bc9de838c9c0f06ac0fd4e019bde11526fed143152137e633f84549be70c34bc24def8cfe489a6f3c5571a920da43ca4de18222439a5a2c26b04ce2d126ecc6932489374e3b38afa9b9f1fbc6b8d115242235c2335c66b2985372e1318b629b9315cc2fe95909afb060c6be4dc7aeee2b8a6dcc11506f21ccc6d282af06111f1e2b887c69b6b3c7c648499bacca0cdc181899b040102d606280b52345) (ReplayFast.packedGroup 6 0x322a137c017191609ac74385ff002e322c1358317070e20e48e082a70ee21c3c2aa856502924b54902862506ce4a7c5c98c6704de5ee463a80f52162356a2ffc017166a322a276c0fb0d810a9e00b8c8b148229145ba8c9084e313a48fc40c38e4e1a1438486f50185050e062907081871c9c0889600817315449b3403380f609c200bc0330172005c28e85550e024a34a5591dd24b60ebc02380c30e564b1c34292f526b622ea061c38502c20e142ff837e802f02e401980c307a6005a092c4131e55005e0a1928d2d5e52ac1d780471a16049438085550a3a1f5c1c282a7002e03d439590c7070a2fac222830b299d005e94696af002d0a9e94680f515b60e1448b84ed002f4a34a558047075e1c042aa851d0ac64cf43b8971d11663d9c996865726e6005cb058f30818700cc05c81430dfe4a3407a91b30f124a3407a80c3054d1bfe3c4928d01ea23bc37f93931d1523be5568a9b1be62b823c4d4ab075e4a3438085550a3a1c9c99e87712e3a3d0c3aa8621224e464447896af0b1d050e1e9814289db37bc57041439736050c276878923a228823c4d627184113b694680f5155a23bc57041438ee24a3490282bd21f102e601980b9028613b2382c11b097621aa37fcc212f662faa342c51d0e0a17e43aa457b823615847e7456d89823f0a276ca070d0a15ec37f928311fe461c3f891c109da5eec5f480fb2e42335c0918d270a2e019c2b68c688dff135c36f928311fe44ac8638be88af7281c1c281610af61e2437f9195065a0c8c53546ff8a962a8c5768a7b0a2603ec19196370dfe2204033806f222a2b3c09a84c314911e2650387889207126c4aa457b940e1a1426b86df0f12240c89f857b1541240e2a58aa326aa2bb23c4ca9b092e2b82342c68525061e2247fcbeb2f3632523c4cb1d2f362cda342cb3b054e1e246fe96f30d090a9e55182a71569050e5cd80330172050c9418a0711fe2bb43c4c789156523fe503915d062e2ad4342c90311fe1a120a1c0330172281c59d8143147a1c549568a16947b2bf40a1ca3d16ae0c5c610876302852d5ebdd910f18412cee7378ae0940f0e145038cf90e4e158c28e870917361d5492d85f91676004c00e811919ee1a4c1bd9760967746a4b124b37975a46f45f54b1d97d25ecc60f4b118d0258fa05cc0330172281a526d3c7153928769e38a96817300cc05c8a1c9493026407240b9a50602e4524883d15c9292619c91d51102222c41f883d07161b5c1968d711512060c53a40b9949a1c2428e80b914912936a1e8ab29493475444091150a9650f45548a39afda04e250ec033143a0e140b08a3917360dfa51cca391666323251cca3906722ccc08391870dae46043f78b911ae2060caf94a39947228f6b138c1e94731c2428e8551230e2bfc46587ef142e03d48d084db061635c4bef909c9443589c22a4a1d973600cc56f891512322b6c5ba8aac940f0e140b0962c9317063c12146958e02340434a48ef8e420c5cb4848ed8a2e4f6a3bfc51d0e125f6a186c30d2e124a6c41a85231d9d1b0647793bd2a4d1a560b18de68d0f144c91b45d18d264cea2b6c4bd11d90bf624e82fd28910f161e284da88471c2493e89870141030e2a5876b2fb204e2019c033239e030a12bc53524f1030e06182570845148622a93e517c9108e94696af01ea14742a287010aaa11141858323261e37bc5f2425784ae14749634257a51a03d428e8545088a0c2c18b89b90ed64c7c70040c38186095c24b8be884af1d8c12b86df111e233c46d882922a220fc8e642578846147426b825709db0c8c1968b0a84af1d8c2a8855d0716095c5348835106e03d407d84e9222a44d48d08bd127be3754220883289af1cac19f90f48847108c24b8bac81872e6c06191bb183d030e2ae85510ec6450c0618a170716095c5348835106e03d42748833222a44d4bf1813b1baa110460640c38aa21c241c28345255a1c5486788e1222a1a1a05fc0bf0185125e07d8323088b5a3c12b44238e420c5c8a1969101ea03ec9468be887fb46841608ca884af29a41c584f509c6499a076c689301252da050c72b06721d6a019c0ed0066028412b83d3a51a03d424b4257a51a03d463c854f0a3a04e488a88372ea63084963970d17d5028601980ed0142095c28e8d270a420f4c1fe915d06460cb458843fd8e56181c19f875b0dbe4754440913513150f4e5f5916107130c8c9154257806603b4050838917360f4c8ea888b107e457418b825687a71c2428e8d270c0e0d143ad8729084647544409115027203d426d909d2b210e2607680331a4e02841c487090a3a32541e98c210e560ce43ad930d0c0e31ac5a1832d00de135c07a84db04ce3fe469643d38ece558c5cb8317071620d441b8829222a44d42c6835b27be04e43c08203013203d431a84470486136c15d8183213a2d0c26182671f350e26384851d0aca31e48ea8513287a22044418c11222a21543958115067204e4285875b261a03d41e785d50c0e318c26d8b3b076a01bc1ff42fda6624c5a12bcb1d033f0cb491a41378c0e0d14734875a814303b401980a1026e20f45f8979f193504de6938c8f192a2fac5038c78814300cc0768d270a3a2e6c0509651287a30b422a91d50956220488a8859226a358a050c03317363b4a019c033070a1dc428e85550e024a34a5592890f2a))) (q (ReplayFast.packedGroup 6 0x4704bcb835b02724b7407397590da2081c10480f90dce205c40c87c11122013408485b90e3243bc0da954100ce01a42ea8b3b162d263e0ba851906621c6c276810b2ea620d441c920f10ba4704173816706322a040cd81cb0baa019c4c78b3b02ea24fc0288b409677060c0fe498f82ea2fa44c78050966b1464198838502165e2441a8839138e344c9078ddb0dbe03d41718ce306a12cce0c38dc8963b50bc12b4b1b80ce01dc039812b25b6040c9884749a0363b946f543198e360c643a44b11ad061d2257fc68116220f4425188ab1052217c658954e8ccf155c25a92f70cce380a57ed5b11e792bce7068c1e95df046c062852f1a4929c65ae912d16a129a6098815c94934dcc124476f8ede08241ad4a458aa2418a520c4c10cc21b22323c7632d8108ae05186470455102e205860c947b02bcb31499ba14a04544cd82012622457a515c0ff1443154cb514a1b8e7a1b3250bc26b1539281e6d98da487130e2409c46178c2a185c80b430da4d60c324e3c38b14e25cba162c49d05890e1e054838682b30e140ac489f815e227a4c5c2271ad125b63958e5892ab1654b264947b02a28aa4a1c0311a3d23c639288f0856f0adcac545a38b2e168a0d3c043034d240e4468174802f1cdc00b48ff8d1e1a2c349811b0b1d23be28c896c8937126c60d48bb8e025eda362c86b0d8922ce0db901e914b14644a1489382de2dda43acaef02e90b2e02a82cb233d20f6282872f211d20ce6f582511f591e3e2748e888d0f44340ba461b82ea0cc437480fb14363774460924a8bff261c306427184e23a222b0d12d1839125e331971c870f130484c426f8ac21cd496c419f8852240a0bac19f02ea17fc00b819f070e05d624b91cf002e09bc3528497033e2b745228a41230e1fdc474861b19221c3c2aa876b0fde48441ad849504ea44540838175070a2bfc3438af323020c2c1968715167e10e4a678b9309fe086475284d8892f067c0ba801715d64a0c64944458792228a191c8932c21067e0ba8017092e0c8c0ba870f088a473c8ea888b107e220488a85130a96005c09c9497033e5b4c07a830b169256dc5d0444586461e3c16d8175002e09bc649876b088a0cb459f88331726198c1b381832ad248fa419c8932da5111600b817519261dac5208a45051e0e2c2228a69106a20e407a80f901ee13d4271871d1052470487e812b06b60d64633806b040e4a12191c175002e0c8c24bc497239e1c4e9e38bf4892f05d400b8c93092e2f9a191c175064647548e991d5111620fc4408513002e3274a4b86d7033e0c2c5d08d1116910c8e14780170f1e0b6c0ba826f0d4a324c648855d0ed6154436b8b9306460c2c1968b3f1afa060c6b888e1219e1e84a5b84e90cf6093c3898c8286471dac2ae838b14d220d4274882922a2251c191478f82ea1a1c00b943d239e30aa343c175002e324c8dd8c1c88ff03fc26c438d8e664714347868b0ee23df43dd92eb22da48e4881963c82eb0e343438175002e152c8ea85ff10fe2204445908d222a20fc8c38139033e03d453b96d3066e2a2c15381831ae2461c574438d8d0e09bc0ba801725ce04541bc87330a9647541c6847f278e2fca23fc47f23a90e3600b92e7111620fc0cf8881222a21fc4148cf90e6604541bc96652f262d1c19b838d027636941818dcb013206ac13a82810306194ca6483568bdf1ccc08a83792cca17ba348c337030656b4181931105021a4237dc8a50c991a1e0ba854b04de1a1c1318cf9002e1e3c37d943d138e2d849e387bb06ce2ec23c7c26304ce005cbbd8b1b16c24f1c8ea915d176238e444046fb802e50f46144317a5062ba20bac01702ea2b748c3908d106a0e3400b817515ba461c3f7913524224454863878f17cd05d618b801704de05d49738c91070a0de416d86a51f46336c66c836b051e0c8e3b38551071a58ecb308835106e20a44199115226a5e5c8a3878101ce1bea18bc017070a05d49738263172632442a88767062e2f9c1b58323100b16349144317802e098c5c98267167e4b9c648811506f21ccc5218a47066e060cad68d71060620dc13a827f071636d409083172622457ca3e431786f2351a0f0c65f131505d600b8c1d062e290c137838509da0e2c5f38835106e20a488a91350f1e05d4648870f2a1e10045c9965b18e905d618b838b1072201441b9135222a20d4414801709da2f9c5208a450aa21b5c3b39797228e45cc5c9835b0f0209e413d80f90dfe081c2cc86ef02ea060c45a8b3f0f7201a40f0478f802e290c523826f04ce098c59f8b9303061bfc64883670f751bfe2a887670d834f7c1ad88750f0109be13786c123aa21fc445908d107e461c00b8dc68d83005c1378c8b16662b722ffc54b002e475443f8881211a445409c80fb0f1d0e1e56e90c717cd0a9e38795b684df0a9c137854b002e47544409115107a45845f642a7802e0a9c13791d5111620fcbbb91cf19310c361b39055247d0a9e153826f0a96005c18681150e66600c1bc90e70a821de40ae80c50d3a17341848da5066e0aac5a28fac861b11541358686854f50f4137c017070a322c13582a704de2f9c19180fb070e282c186929b106a324460e85230a9e20a408a873306f2553c1ad835918ea2e4c1018275015e19b4181830906a6079412142a799165e0c649426f802e09bc60e801716aa) (q (ReplayFast.packedGroup 6 0x5fa137c017186602bc28b8c4f18aa14749ed8bfd022a0e2c25a80c50fb609bcb7396c88717005c619851727b62ff4395851d01f6311c33e83711bbe13d4093830b254611321c4c3cf07a234ac623438586d638aa1c0c0eb0f7905fe28b872102fd0dc63b187a506e223820bfc67d07a205fa191c01718a62ef462a831518a10c763f288e316bd0c668968aac84d729c45cb4263992615845f341e1863a309a0bac6f91381059e25b883d28b904164dc8a53225a2632081cbfd225a3152073c5512261005e343801680a303d487e8ace802f05d491181e102ce1dc43bd8017020a2a1c02882db070a058407384ed0205078600b8105150e1b5c56f405187020784082801702ea14641c28a87122a246455682631a26261407a86df00a22b7c2aa960309b10146028817483c305d4198915d02cf1a44082c381020904d639a8fd2820b039c082813502ce04d4973810482cf005c1c281e0826b05d4198826b04c60e4441b9115106a20a40828135040a26e44de83232f32596c291926906ae307c606813b01ea09d438790fd2626468404c91ab180e115427d86670bbe2bfc609413582ea0cc41358263072220e442e88351052483c14785190e36042c0b383230ede149429481350756213a135c017020a0a3c0ba833112be258c1c588351072483c414885d0ede04d45ae8017070a4b9c0f0c379172904d60ba851906621c6c08580512bf60c6417182e70b261b440d092fe820b0a3c0ba8331020a0e2c41a8837107220a488a91c1026a0b6c43a8323040a596c36b8a5114aa448c291876d24d20d5c64a813b01ee03e413e870f233e026c40b8c6b0f82042403590ee826b05d4198838b1072470442e8837222a20d408288750646596c61091230a4a14a457888ef18d5039e1c080e6820b005c43a8b968207361c87381612f9d039e09a810502060e1400b83690222039c54d8b5106f24ba4102942d1edd039e07d83891256039a09ac175066248ac00b8175066204d45f48b510ece0c8a09ac01702ea0cc430d80fb16c649a41914103870a005c1b48ebd02e900be976851b2c560c3200bc5a103c2005c1b383851d51005e0ba85190662525c1c285a102c205d400b802f1535005e00b85d90e660e142d0816103c205d428c833101f600bc48d8917071a2b6c13585bf19aa41fc41b883900ce040c27a911510ba47b46fa8135158e342c1ee809928ba576a348c87515c117661c285a102c205d4082802f0bb23a1c7668a168bb305d408283850b420584017890310fe45440f083310cc6176455187171bca26fc5b685d50cf6527c54c45d99d9a0412073c17501f6039a2d0c175244607842d08367002e05d42ec83310d223064af946918b4207841b38fac8bb3078400b85a125ce21d40f083670cc605d4198838b106a20dc4149115247e1d841ad8203048a0264057813b0a9e448a2d0c381002e0784973810582ea0cc41c58835106e20e4414911510ba470443a8beb14a2295407d9161197a51049f88123026a49a42a7810502121b7c37586e3004a0d6c63c82070412467c3af85d918d513b6147817506623a7415d82bf057a0aac7278ec51bf63a3c2d086d101ee1bc4851827c83c307841c0d22302e9099e8018de328ee3db20f0c01702ea07841c08267191a44345aa8ade84cf078400b838104ce1d9c0ba910d0aa2005c1988385131e058456d8e9d07160cdc57d883914e62b4442e91c12532235c5634381802e0784133817506620e0464a910b19190e062a8828f002e0b6c10a8175066221d43b3838b191e20d41358a0b15f620a4b1d966101ee03e4bcb835b0dc209f4103875084cf0e1413381112c5a439c0b0426782ea0cc4133861b01f632546f78c8c84cf13b45f441e1913220140f08175221a005c44c8733100a0e041988a4f15be0de408a838b107221748e0869116821bfc13389b71f451a461bc83370d223a4a37fcb411c2e4a6428d8c6883c305d4886828f002e0b6c19883850aa21d9c4c78161122e245448c838b106a20dc41c8829222a44d442e979706b6451c09d92dd04ea080c10480f701321b7c37386e1235609f440c88910e32163437f81e12a820aec47f85bb1d35263e00b873306f204544c746918e6604541bc96650d2126de08a83790e66281a4c7c7670aa2005c0ba8331071620d441b8829222a44d42c697970dfe09d4a744899900a0a3c43a801705b605d41988c9514a229541c58767106a20dc41c8829222a44d48e0979706b6451c96e820701ee03e4370827d102e1f0408486ff21de060c0348b42900b0e141b5880517d203ec1c48e2b1a4d20160ba83310aa21d9c40244ed96062faa073c3310716271c41c84f5238232f200bc1750a320cc4a4b887502ea0cc400b80e709da30843b8838b106e44542aa898f175a0d9caf6870f247e3c5c22a8c0d04d6153c09c80f521fa2264603857f0bbe57dc7d3498f82ea0cc41c588392382217441b9115106a20a44dd89b710ea308407d8cbd2882458409193f1026a49a408281090dbe1bac371854f004a0d6c606820704124c4c3af85d708a913b60ba85190662005c1c2871b09da042cba988351072483c42e91c105ce0c64540819b039617544c783671669263e033834d03fe2c2a073c1750662263c60f89b71376154430d876707162eb441a8837107220a488a913510ba) (ReplayFast.packedGroup 6 0x233cb7c8be90aa24f7c469888f0f02214422086df071912de03593b109dd040e27a806b09da13bc07d81230a4a040c28e8c1f09c60c9c5a08b9f096e3232292c4f500d613b4277852501f6232c8c385230fde1fdc90888e906b61e841278fac8a4b0d94290d3b1192113be5f584ed09de040c64a84f5af3601aa277c06b09da03ec649832b1e9e13ba081c365020513be679831d0a320d9464e44ed80d611d400b8bbd2f36314c27680fb002e279c4f184b709c6313c185931e89db03ec00b8c510656138e08388cb19e6148c96044b7820e450429188ca88eb005c62a4445adf22d8a18ecfed063355b48054163966e2fa2091d6df23fe1f849344103adf20ee494694ab0e020d1c8c890a7280101ae035810302462a6c5a88365112a0d942b28991175a155418c930129561c042d981630f290c667f683b904d70c7c5f3412380d6040c0918a8715c20d9413596f915ba14641958fed067629cc3b5900b1fda0bbc927426b86322b82091c06b0206048c5cb826b06e6402c1b9815707ae459c8b28b930a821464195831d067624a4a9a92092eda0744789431d86e63fd2135c06b020609ac091c123063a0cec1b2803106e65ed434f844508ea19fc804447599021a2480444458d3e323c5a18c8704d21a047d543c18a321784904431d86e60d941ce412386ca03ec18e81231c610c760cb8365063a3a9a1c4c24d1bd50c761b291c71fd9065e1958eec824752ac38083b92322011c2d995132801040e00b8bbd002e015c0358abd01f6065c08181150616159400b8c5502460cfc3958701164a0c7461f854f0712311ca2e981918650e263b5801714b203b462792f518650c7600b855513ce1a52091c0fb032e0c2c00b8c5518a20d4c091831c854b45445b84123802e31442aa8c5513ce278c33680af2d02180c62381231865065e2b280170aaa0a94193832b06222c946288bfd0a3a4a34a5587010e5604543eb90d5060a524c0cb8302854b15542b28103022a0a9428e928d29561c0439587d70a161d6c1828303080e261c0cbc1972d02478a152c01718aa03ec62882a5063b30fc2a7871712f64582152c555002e19b40579681188e048c61983bd113d048e28c80170712048c8c9881f08ea313c24c83b510c6177cb0e41238ed61c5c28c84270d12482418e91f123820fe40914103802e040a137c67f0d123122035c26f00d62fa454d8beb054a0f0444a8373022a008c585839902b65ed45ed8689116652fc81243c180462c2c5d683aba66a209cbf7439186e62712152c4e717d20a945a88beb175a1d8c2a893350b1a2382152cbad054a2faa1c6c38517a10a963b1914b11c244d444786df24220d6c47191b5222a1c8408597ef16160a9418f8be726522f944668bd1228e0e1607a96dc854b0b9c125976c80d709bc1c2806b15be3254152833d15e50a9664a8af30e560dcc08a830304ea03ec3b582a506b24844470916f191a38d486b9328854b2bcc5a0832706e63b844ca406b870a09bc03582a485f7026448842a595c20a9418c406b80d603ec135811506e61cac19e80e99f7e0c0a035c06b054a14740748b19068e0aa62b295b104cf3eb47a282510496094c6f58f7b28ee406a074c15f0a3a159407483470726519414295b11fba22cc6784105800a061472640e9820a1d8c28e856515de0e3468583dd01d2099c18882a908aa45bc4709211226a0d6414a888e855317b430382a9036a56ec6034267aeda099c290867f2006204c3508b7884cf17b430382fb036a07fc0688f3d04a2378a074c0e92b625db479e82510496094c133438d82be50c2154c38d05f6303425d80ed18250a9628e80fb0d324462074c32706222c5a035c0fb02be1d9c28e8391191e01ac610811506e61cac19e916528ca2d64181406b8ece2954528855101f6042c188827705524d9c8f7921716861b7c37286ed105a20bc414871509de138c2748723068e434c40e91c101d21fa443788cf18d60a94094813d010a1e04014806b0c6d0e462b28391022a0dcc395833d27a65ed4746439198420c4413b82a907220d1c5a143919c5246447e8438d82be28f433284c1015e2974c0580e1245e030403e438584de0e1456f8ae1062a2b721c2c38516c632541c68c8d1c1a307c1b997b50d3e04cc812438d82be292c5278e0d0ed6307c1b997b5042e45946428e1b18d203b42228c76870b0e141c683151916098c1b997b50d3e501a1c6c3850aa2294c52b8c93191e146419586e902be0e346438767148a2c0418088cf09d24fcc2ef8e89042e459c63583c118f10e161c28763062a2e4c5218a4702be0e4463a83ab18ce098c1b9821722ca386a1d5c2632f6a03b4641439182be291c5218a3d0cca130491788df04c50e162a88b9719261464195838518f20e346438767148a2c043c788ce871b5ed41b8438582be295c5298a3d0cca130491788df06e34fcc58043238cfe1a245ee426f802e015c1918abd070a005c1378c3f177a314c62a876301f615441b881150e565174623844d228e1b7c3f084d71d122c9427584df064e2be21b8c385002e2ef46298c5517fa1c8407d801706e20c7462391b50fa60e2ebf78b2486e31c843448370870b005c5de80171866314c4768bfd002e314c07d8551089a1b7c26b8b25064e6062137c01718a6235c00b8385177a09bc629417f8946)))) (q (q (ReplayFast.packedGroup 6 0x406402d86c71f5a1ac40f28fed002e313c0d38deb201643147ec81cf03062efc14991b30abe2afa0e7c01700ae089c2f68d9e839b099c02d8e5704ce016c80d81811bd642b42be8d6c834f406c0c0c2551f5900d602d80350c5a510a01ac181006a3eb402d82672036069c1248255201637ac862805f01960e941a3833b0682008c43a81b526d250020d3c05b1f5a406c12a869483033c3c80c8fad044a016c00b80570492022c35080171e1e40647d6822500ae092480d8255112900d678790191f5a089402d82671cae406c0d380351252092412a900b1bd6537c06582ef074900d60d390191e1e3eb41128e572036186435481cd039e07447f68d45202e34c4a7185c707420cf41768415202200d406d90150d96110c11994010301069e78790191f5a089472b801700ae092480c8fad044a167400b901b0d5207ac59386c70d96069c425901083d73eb40e781d111bd016e80c8ced04ce016c35281bf1f5a1ac480b81e911d906fe02d86a51ef6005c80c82671e1e087c7d682410d661ac43548057202a405c80d81bf03da0e7444c8deb217a0dd424441bf802e015c49481cd039e3fb46a294e3067a106202dcf7b002e406413385bf071206dc02d81e703ca3eb44ef8d45074a22646f580cb1b3e020c0128273101a1f44052844701a6405202dc3890b7e40647bd82671e1e087c7d68241037e2e442a5824f203607bc488805b03d60e74409839106ea2a249618b9c83df005c7bd81b72032087c2ce81ef1f5906fe13390191ef616fc1c48f0f043e3eb42ce81bf12061b3c48881eb01b60e92488c20111320cec8d78dea920706dc00b81ef83de1fe46a248ed8b5623a603094f48b7f005c4ef80571132225412243899ef6099c7d685bf297e0e222dfc5bf1f59237e80b94d71a89233611794f89153537c29bd4e100c714dc6ce40618b8e53540318060913f0854107462f8c5e3eb22cfc43d0b3d22664d78fac912b17b46f548758aaa0dc43cb44c58a1e1312437c54301261a82431c77128ad1fe601487f8909f00ecabb48498a6a2a3241ec70f214d1e6e299879a907314d49a44837a29a14f440f4835802e313a030c06121bd0fce1f9900f07f234fa1f9c3f307ea350a40ed7230f5d2016b9187b2801f003c003807c8fef5a5c06f47db8dea43d2106c21504191e3e2d588a88e9f1cac19c91548e93159461146ffa4fe057223bcd8708ed1bb60fd85cd2b211bae3aa872b06911b963bc91a928fe06ac1bd46e389f613f42e9938a8b43171c3a985a08daf17045d14699845e43b234ac89d1bd518be3178f7a8d23134c7184687881e427231bc0d31d4d06fe0df8fac8c5f092c7a2450b8c421b3217ac2f50a15189e35394c68c3709b411f46038b5e4c922f6c0cb1d4d176612a901a8b7f06fc7bd459f8132406412484490b3d16863a787c28b3f4274808458d97fa06745924561abe62c941348c4e8abf053475344ef9c96204a271d747202d12be43d901888a70aa41ad43718c5e35b218ac24f1ef50aa6125824d049e1d22136c627012a438410941938326314a114c3351fd9088e2a696e8843b2ae43218ac282f305e46468b0718ed06fe127901a832737dc61f417986e22e443218b8482070004755406b960a452a01fc06b042a0e3400f877b19da05e40c98d0b07ba5abc2aa8991020646b401f843d07e206fcb8d80ef1e1e3f6410e8469219a40443c380351092407210ec21520321434bb5419382f2007c1c68beb002e2ef40188be5251a2f9c38b8ea702be167c54d4179803e0e34035821501f638c46858555020614347d74103842a367c0bc821520321e4c114810282f356e4787821d0ac1058e0008ea2803f0e34035801f1f5a32841c6806b003e05e47d682230a3a08541548a9b02c60cf45cf896d1fda2c2c0c981cd1e1d098e6ff90be8447007c03584e317d505e600f8123802e2ef200fc38d19da01ac10a80fb1c6205e400f8fad09de3c3ca448225235a00fc80c85531a025c6c763401f82f2157c035838d01f63eb400f8263044632446468adf065609b409184531fd9088e07d8e31042a3d3c3b18c8b0446191478795b92031098e0af826307420c541b98af282f301ac1c680fb1c6208543528fad09de3c3ca448179044a46b480c843d0aa61304234845b202a3a9c8089207095e3512277cd0b042a56e4820820f13bd0aa60af970f074a0cf4154426382be098c1b983a0803f157c035838d01f638c410a8c93192a13bc374815f203a007ca05803f291115860968f7a8abf01ac1c680fb1c62085400b8c5318aa154418a876318a2157c62786452d82406446c95b90cea1fa47878d010ce2189c7bd821d0279157e00b80fb1c62157c28e8d0b042a2e7c3038fad17fa405c1888fed0ac23c3c7d78225025a40622b0d2fd03e25054ba38c328abf08545928177064e3c3c5138fec86e319143248c72832f2bcc64a401fad5e040400f8551042e065c131851906e10e360358215071a19e41b44525adc22b72111c551044a088c77c878089eb070c76844ef99262b844008c94871b0e3403544ed842a19e41b744e3998e2f9a25bc6df21e911169f383fa871b08541b74103a8163c3a035c06b02062e5c5a8801700ae03ec0918b5d2762234c2228b92820701ac2af84ed09de040c25b8be715ea1dac9c9918726f213a45d687ef0fc2) (q (ReplayFast.packedGroup 6 0x16fc2e485ad15bd17261028c8d19220d8408396e1230e148c3f791152cb604ec63b80990596154c63485df0a5a3214b2396711d0257dc73645bf872a110c7ac43cb879616fc0908cf90aa21d9c2e485d906ee5e9448f954f1d6a20bc569917d0fd21304165931702722b2c07a84a10b222b5c2188693010117663b3836108860e8c15d8ded01324f7c47587e08b931d9c1e585bf024233e41ca815f2dc2247c3d383e31d6a2b4a1f1c4c107c516fe09083610ece141410296e115c6057c2d6c3770b47280c7334121ac82220489a911510fe20a42a88361228a1d9c9ef91470dbe1e0411080f5044e0d744d9827505aa26cc7d09737024253bc69a43cbabe20f2a2ced321286a13621e5c59d19f20d841e58c7514861d9cb708add02be0ddc51a8d0f14061e9c15d80ad0cba0fa2081ccf906c2110c3d3865d02050f2e3b38361079613042d185ad07260dd41bb97a5155a081418f8e63042321ec10845ad898233e41d183e306820cd43d3893d137205bc96645a3898233e41ca815f07c61e9cb70891687c7154c32e83c70e220f8ca1784d487971d9c1e5815f2dc22b421e5ca1f19f25b845688377146a343c99094350f4e0afc1e5459dabe21d9c2a8859d0b46026405693df0fd6236cb618a3f1476343c2cf45a38b46359c7578989044e08647608e811ce9168e3b38361072a168c32296c111b21fa49ef914701ea164422185ad0ce218843bc87b28b5b3f1410c8f8a8b4b075449e45a38ece057c2cfd6e115b516761b0867502f231cc1328fc48b2f41dcb2d45918aa6593a2b7c69318124e5a2b3d1871559157e4d5812123c2159a282d70523a9123e18f8f1516d1121e5df9609178111de8c58dd688cb2e946eb8bc088c308541b64443a85a20121f9c31b2bb10f9e595831b18050ede00b8c5c8743005c62c4315802e2b0a181c85308e50bd637286e285db448499a8c00856731148a58bfa85233e647f986b11fe109ce6e885c91ea909be3b5835a84cf127c2a887671449093e00b89da8447005c55b421f919e1df20f6c3f108e1070eb079048834f0ccc18d8c0081db1dac076418184de606a0a3c76b2b05034e38d92ee80c30af41598302809f2f245ef8147161900a63218222804b00a47d680151a8a005c02780251e8a52fc80d8061202e07743558b2680c3013c01480252eba3d12012c04f00523eb400a8d45002e070c5938025202e1ad431b9014804b005400b80291a8a3eb40e18933164a2c9c49a804f004a169431b901504a612ac252901b16422c8c31085c128c610c42c783e7237e092c6bb846508863dea027c0291f5a00546a280171bd61d1c027901703ba2c9c355901b1cae26ba027c029004a16943a38ced11d100a601480152016389c75340299f5a00546a28017004a00a480b804f202a1ad41fc8c4f186a037c20f8469016e31041ec9558809f3eb46f585d90e8e00a480b8fad1a8a37ac0db802511325bdc98a90ab08ee121c6cf82311e1e08042d1900b0ffa0bbc17687cd10261184b99800509724dccba340299bd63eb42ec8deb002a00944198f4503d207b401488992156037a014cfed1e1e05bc2e080250c42169400b8ced11325bdc98a8477090e402c86282ed0f561eb47ec8461290a0a44a56840b0f16087c168897e802b35147d6801503b20c7200ac061002a099c0148deb074252fcbae80d30d9900a603080151f5a35142ec804f0d4a005c01286bf0d7a405480b83f900521f344088273049a0854a168f7a80c3060480d831500c1060603081b7002a1a947d682671a8a005c01286bf0d7a46bc80a901706760fe47f68201074a0bd40658d9f0ed209cc4078897108e15bc1db8feb202204843484061802a3eb46a28deb0bb237ac7d68061202e06dc3528017004a1afc80a83f903023dec8558d9f2e661f344088e7104e506066f5824d1f59018601286bd034d00567d682671a8a005480b81dd0302018405994bf0742406c3558b3d02be29d40f7c1070a261f120c0c26700c2351400a90171f5a00940c0901b0d56077400b824f1ef6434417a821503de3c3a0c0d1af06760fcc1ce40619f5a37ac2ec8fad1bd6099c01286210b9a093434d80612015005613380152036060418acfad004a420c18a4181a03606046f540159f5a33b4012801503da0e746bb837509de0aa47bd40619ef60dd427740158b4a018400a4029804a3a5c0388d9f0052345478743a1874a38dc1d043f38c42173434d8375235d08ce1f9823285eb08c486842f385e60bd200ad4e7002a171c87185a50c22147c0b78621298a46fc3e1448d8056255210fd1bf223a087a244c4fb0a0a5292221c77705da1ec220ec01718ad106618f8bfc882b005c62843e78c421704860869d091a10721c4c1fb03f21704afc42ed8ac61eac4374233a02635041fb900c843f49ac36e905483df165c3fc41eb802e278a0e8c10f2a8d073e1d883b31b71073600482848103123c6d483df2715016e2d69764806b19a46d1402584ce406400b805b006a3eb40e681b703d2079c80b8d450d62073c34c8d9f044e09cc407880d0f961f44a3b8deb285a00947d69019044e5ccc04083e70b3d073e80c803504ce07340f490170b223eb435881e71a8a07940db80172036073c1d282551bd6032c6cf80d3044e09cc80a880f07f2225c31341cf806a099c0e681e9202e) (ReplayFast.packedGroup 6 0x1a72089c2d5022601846288709022601846288c53263a0d1428e8c4f06da060c1ea88cf11b220a43f49797065e451a1eac7670aa250a43c08c3f0c6a468407a91470fc220a4057884c8227044c16ac103068243e212bd70b10fe2204846913520ae552422a411382260db210ec7670a96475443f88811052445489a914727be4b743c080f501321b7c6c4411383060d84030854b043a31741a2872723aa4a0c4408ac3222a04e407a97e30e12147412b875b09b2136c2fa85331ff2044c0fc421d8ece152c0c191d510fe22044149115226a1b02089c8b90225018600b80608213146c10e406182121cdc081806103470f8c55e40618e6e040c084844300ae314c2a889e713c6158c16a8379022a26dc399806103462c9470b83330a3630cc2f283010dbe1ce43f2863685ab1cdc08181090886015c6298bfd08321c6c08582d51866411c592818307aa1d9c2a8882d0fca235436043d582161c6c42e91c1236a2da454082e70baa019c0cd8b3a86f721fc441920f105221748e0876f06b6081c26342d58e6e040c0848c530886015c5fe847701ea172436f84190ac60b2c28d8c3f09b214c48d18c4704ce20d410e858d06a22bf210ec07b0c9618242f58b3a8213005c08487370206087413cd28306290876084854b0a2246dc4409115027203d428891b71106470442e887f241e1cdc2218b63020627dc4fc8563036a300c08a89b70e66068c5958e17110e146c61c41b58e362a040858b69063e019c17385d50336072c59d8b2a82135904445883f243e042439b81030886015c0b081b50a921d9c10886352c82220488a93df0132451c07a91450dbe058443f88290ab20f8c552837114de221c55b919f043a2ae455f84470882130c65f936c836b590444191c110ba220489a911510fe20a490785490ab20b6c1bd8cb50ece45141d6914727be4db40b487650dc21b9c07b80f9010a131a0d1c73306f2060c19b90a513364c1c13f82812a72600c8738dc328ee1e142999589048504262ac85492c8221fc1d68881222a451c09d802d1052451437386e10ece0844288828f04f20b541bc81692f2e0d6c07b97590c3a020c40b88190f82224402681090b721c640d183d5036a333443642d584f21cdc2a496411102445409d8099228e03d443f88290ece084431a91450dbe040c221805705aa04544db83710c6f189c31b815c8c4f52fcc01437183060cdc3e442d58e6e040c4d389a92c82220488a914701ea152409d913510fe1d9c108844300ae156416a8b1306a20ccc4438bf900aa2feca148447088211549b684c319c90b562a496411102445409d8099228e03d444191c110ba21fc4148767042218d48a286df0a22060ca8e824305aa0c2c58d86270a1217541b89477162109e62ac85492c8221fc1d68881222a451c09d802d1106470442e8829241e451437386e10ece08440b4979706b609e430e8083098f2da4540831f1dd2034a1d6c3ad098e4db2284c5490c6e057427f85091f121ec231bc5411639189e88a813b0132060c0fe82430bda044c5b584ff06e205722f6c5410262095c35095868bb3005c629447788ee451a2e4d3a125b916fe26096548b3b0c7c7b6454da85a0bfc284881c88870854081836c87c705045d743cb9d3a3a1c55781db1d7d0f1636f8a2a80e3146c1e240539e022da4b0b8a811bae22942eb802700a61f1c03842c98a9a26b2081c36102062d8c164844306c20f8c8ea8881226a445443f85590aa21d9c8a393df25ba1e0407a86df0b3a057c1e58a8a8b3b18d404c8551198616749b6842708822a142608e22879733e41b0815f11ea0f2a1f1c36107c5110e67c928306c225845c98767230e1fd43f78275242244d41ad92dd0dbe0f2c7578ed907261cf4beb85ab1ae10f2e1b08399072a3b846b887a70666062c49442c986c2040c5b182c90886144c8ea8881222a44d41e5896912ce2e645458d0f1f3e451c96e8b870adf03d436f8a2087970d845b191d51106470442a8881222a15443b39145228e084436f80f50796057c2ce444382060d8416483e3950e057c8f943cb951254bc54282cb0aa626ac54142c986c2040c5b19283020e15441b08b910ece461c3f79115226a04eca14878101322e1431a82cb0aa62decb23852d17150af60628d2b0a0e056a158c64504235b14b20410386c20f2c08185bf19f20f8c15882bd07260dd41bb8ae9156608142ec831f15aa398c2608210857b040c2df82b106c2110c1d18341057e0af42ce8a79040a1722158ccf906c22f5cc10849901320394070889d2cd237b40b682c9056216c4a778a1a87c70f2c2df8cf902060e540af856f12461e9c2ec83e315a9176649185130a96596c788911515b222045b98e05262d15be1b083cb0b7e040c1ca844319f2152c2ec82cb07c615bc3d38a332732284a2ecccf90a96461c3f791152cb604ec5148099040a1e9c7ac8d7f0b621d2a2dfc5bf0bb217b41bb93ed15c917b61b0844306c20e8c15f82bd0576206c6f6867508d65d7a2ecc361072a057c22185bf2d762b922dfd283020516b65728ab32c2e2b32081c361192216b410285bf02062b7c1bb8a3514060d045a085c984c23d62081c3610b7e292cb7091870a461fbc3f891152382596c09d8c770132040cb31837500ce2a0460f45bf840a0e542218f848b5b0814646826506c2))) (q (ReplayFast.packedGroup 6 0x1dbc01480f901ee020c26387512eb105460a888e122dd054600b9115226a451c01480f52fc630fa013c02700020d845c883a106c22e443b187091d6a553c0a88c728743331c645412186860eea013c3610002009c4968b930aa20d840af916f11c2238c757913510ba0e4c1b996e9091e2d72013c70906860d84005815f22260bfc73a8ed91d0e1a7c12680c51b890006005802700020484176c01718c10486013800125920e82013c001004e002c64d836116c604846638c968243002c000802719360d0c2168b7f08a9009e000800b004e048412bd28315d9009e005825700020d845b18565004e32742a5888d1102220c0af911510ba2154b2d813918fe03d416585910aa631c44439617095a177c9268b4b185a4be475c8ebf061604541b9813509fa102a12bc00106c22d8c00581210a961c2428993612cb604e41c28c7e82430004013c361125a2d8a000c2ed0002095c289963710fe45440138b9b16e21072000c36105da095c013854925862e6c0008ae30242103a000c02704ae0bb41b08b9b000225645cc4001804e0dcc08a825706c215242899637110244d4b74815f02b62274000421782be085a17ac373015a32aa176c2570a264af4b1b42578016095c176801718b60d8417a42ed8016095c00b8c5b06c22e740908c9884af005c12b8b9b004d095e005825706c2144c7cf96fd2c6e2204441913510aa4704aa48ba1171215ac165855313562e0212bcc5f0a2247548a28f9f0ad6220c622885523820b2c2a989ab1875009e00b802704ae0bb41ff928b08a90ffe945892d06c2144c384856b1f3e0e145ad4151905e0e140a842ed86c2002c17682f5973a1d9c28995632dfa15ac32c8c7a85db0d8400585490a2614148ea8f9f2dfa22045c486df222a0e1409c42a5a58a2afa12bc00b004e095c17a845484af0a9421685490a2647547cf888104ae2fea152cc5b0a92144c8ea8f9f1102311412bd1151471009e013800b0a920bb41b0825707fe0a944588454881f4b1454442a586c2504c2079549054a233a207d2c514fd0ffe15883d52296238447391352236552482b8ae287ab4b1455842b1a58a2a2a12bc36107aa144412b82b122d22b9a158c3610a220ac412bcb6504ae2ad2158c7670a920ac48b48a8e87ab2e842828c9885db002c01383d505da239c88d89591802415c56043d598be30148b48ac4865f058475740278016009c2a4832f08aa0f541b0840f0a0a0ffa207c50516c90ffe494874516c10f565898c050e8a3002197c32f06c20aec704432f86a20df47fa81a713390bd62168c5a85bf17846694027804e0aee28996370ece049e475887e804f002c013812706c22d944ac8b60824f30144ac8c00804f002c01380570682049a10ec0f706f5049e0af85131d3a4e3c18f8ba0804f0d840c1821d0216144c3b3854904f258dc43f88811106454489a91c122961e04095812718be27fc4fd8c5b0c7e009c07b86e106f50876185821c85570d14383939082271c9c1a28113263a181cb12870726821e9c3d582f48227181c197400b802e002a081d6fd16c501860b893af1189002e00597f10205002e030800b02262e6c62842798a92365a0f1c11500d1044e005806102262e6c62e411380162e6c030811325062b02089c5490016044c1bc89b723aa220488a913522e61b7c313850880d3147470b400b822609e40348c5303c6002c6278551157a2ff482b88cb0fde03d489a97e3285230fa0f1c11304f2002c034811318a609e40f18c4f0e4e147c4f389e30596222461f82ab04ce311a155d1a32aa614c43bf41e3986604a66278b250bc601bc28b8bfd0636042c2c6856103c6200c403920f0fbe215c173812909e203d41ff83b5140901a603482ab18064e9c18a42ab80d20aec13c400b8e4e1c2428e868521f22ffc94882ab00150aee2899637110244d488a85490e4e451c8b9962501ea1b7c29990fa80ff1d9c43f8881105244d4bcb876f22e61e0413d879e80d30aec13c87270e1214743aa40038ece1524289855923aa59cc43f888111060eb488a91352382451c8b9878101f203dc2cc80031f3e111c04e8441164e11544f492b726da01a426490a08007136c1d7851313b62c845fd89d9021604ac034806f185e2224038802100fe000a15dc2bb21f209e215dc279057e0aac089929105761d4c393856305be27e44fb8b2b181e5f8c26c84db0b4214cc2d48ff9224e1ec4308967d0296104a16fc2ab2522254c15f875305be17e4302800bafc6136c1d783cd0016303a16fd2910ea61c9c2b184d909b614c429983af0b52449c99d87b10c22104c207888900e2101c0a9849121021a742c4802120f60264b394279822601845948c5d0ece31440d38c010216144c2a489f313de495c8ea80f901ee21fc4408883241e20a488a91352382067416f835b0ede4f7c96e878102560b9c13d80830b3201a4391875e8227044c13c8b9b020509e608982790c020f52197c337263a5ca49a086f70e0e33e447f832e8c031c2428e80a08887231405e802087ab110c02b818300c23144089833707a909e613c8601157a314c089833706da18760c18dcf230d180613c806118a2278c30085f513ce46a4873811284f31874089836d03060cdc10e82788c3b044c19b89b703d22e6c1eac0610886317410e8056865f0bd499d42d59a56) (q (ReplayFast.packedGroup 6 0x13641d784fb013609744f58c5b18ae310444383c91a562c9c624815107a2115445285292a9d097604d854b00020d8c1b3812723aa220488a813901ea015cb2d85550e1e136427d8d5b076a220c43f885f1052027c6218d2b1896553c2958d18813f12b48e0885513564d4a04dc54b00020d8c1b38127001647544409115027203d402b965b0aaa1c3c26c84fb1ab60ebc87e80f70276026c04f8885115e220c8e0885d10fe20a49078c3b186e30d44e989d113aa30bc13283c91a564c6461886810d722514320863b163e05445fc954f0eda131a0a8c4ff09fa0de419b90a52b2e09fc221400b824e00041b183670016015a093c3d30001021e9478138809b00041b1836700ae009e3b5802680175f4c496871718ad0006093804d0bb201340058127192a1dac1b08b6300025b8456f400182be01340058127192a1dac1b08b632a9e48444708001027a1c5c3908c91010e307a09ec76b0f4a2db433d825d1909049e00b800b024e0134630804d0016049c09e8aed06c22d8c102854b14ce299400088b72dc2461c46584990ec21fbc07a91152422596c09d835718fe026413a82cb0aa631c42508c8908625afca5485c52c961bf40a8413d824e013400582ed2752002c026812706c22d8c000820502be152cb2d813b18fe026426082cb027a03846388c89113a128473542bb90520ac63b5954e824f005c0268127056210b460142b1809a0d845b182b1085a331c61442b1809a0d845b1834321ee1c54be9416986363cf20a8c4fd2341049e5cd91df009a0edc1b08b630ed60814b708ae906e6057c2d14087842a0ce4273836c809b005c043800b009a049c5708c550ece0d84b708b96824f021c005804d18aa021c005804d06c20004632815f024e324c2a88767172e294c52b954f2be220a463c88cf0aa64b743c083c50c6a085c96d838718420e4c105859c824f00041a18565009a002c0438361172e057c1588c6518421c2428e931d222656c40938b4281cf199405784c11071021e00080e706da0134043801718a21c5c2a88763254a238488a9211226a09bc3c082030c6a0544592818309ee090a0a8c519066648242ea85e52c6630ca073c361010e0134073815101ce021c0268763198e1492073c361010e01340058aef02d225845c9912101ce238447186df242246d4bcb826f04ea0aec5ae831f2eda092c06942bb82be0cd41b982172b2e459423f416980020134158815f0ec605a2158c33509cd078e00b89e6834b005c5fe412182de1692043c017009a00040908087034a2e6c5fe41a5802e015c2a8914b11c2238c88a9211226a46d49ef826f2dd2026410186350486060c1c54121842a0db4090855126f21f8446793df2dd2089c0d2413d89763862043c343010d048610a836d0aa20134000812117362ab48a588e1222a484489a826f111e5ba4ab082210dbe2b441c2813c834b26247db41218ec6057c0908169aa9e210490888e1296e1e84609867b04b9059e00b8ac480e32ae41f18c42809b005c005816700e201349418ac482cf005c2a48071009a4b0c3b3828f12124754289887f11025bf44149151226a040eb74859902d1013600b800102060ac403887670a92002c289804d18be4754b39856b2dfa084443f888301ea1b7c31a885d02ce30145b485d50d9e1b1c24c84c1097619ec63e8cbb1899059e00591d510fe20a431a809918be28044fe8001197204541b88b2d110e30ec261851b059658ac53081670d9631f4626867b088e32ea026c73700160ac403881030a2627ec4ff800119721d9c2a48559051e4754b39856b2dfa21fc4408099005a03d407b86df0a3a20a489a97e30f02311431a85990c7a0274220951d26da132437788b50ae21ee42dc804d03c630140d2813703620df466541e3822a1cac19c84d703c60c12158c5132dfa1524b1b8881226a5ba42cc887f22a220a43b38559051e0eb40b4d2a50ede2dc40b4871d0e3e5e52081c36d00e301c41cc82bb06c20004005808702060bd44ac82b08207057c038408786c22e6c043407185760d84005807102060bd69418a8e82071524961842d23aa29fc43f915117362dc4158407185760d842a482f50a264754081856b01ea03dc07c876706c2220489a87810b32216443f885f0dbe002c4b7897512e625c41dd8ba10dc20dec5b283732f6a085c8b28b8f078a01c426e8b8917020ed401e849a87770d84000800b02424c747048b6485eb000415d83bb06c20bd44ac842d16c10bd61b08549066a0dcca4d97b51956459405980ff00960ffc2ee91670a7e0dcc8b28cab2f6a12642cd82f52cd50ffe5c68b7d23aa1a242509772877704841a18361010f1c2428e931d0eae251c04343a79e663b6c78d43a19b1a363c6b942ff913a29a4105412785fe0e9a014c4c33039009e09391d48003009c000800b0052314c7088c8c80530004013836116c63234005892d1929009e0058001004e11d4013800b0002323c1b08b970ece5b0446788292f31009e00080270051020e00b8abc804f009c00080830aa22b6c1b08b91230e232c83587ef01ea322c88a97e32cb631ca0a8ca8720d62e4a041c361004e00043b1892d12b62a1a013c001004e00a600b883506da08540a88c51002e27844f28763051e45bc47088e301ce4454908913510ba47048da86e10dce451c9ef835904de) (ReplayFast.packedGroup 6 0xedc5b88c6080ff47544409135222a21fc8a888290a2608542a58559002e01fc3b396730ad64b74016878119d603dc2078085088202943ea82fa80ff31648b78c6080d3009442d80cf1b85000e221800b000601a403f40ffa13a292203fc70326ba000400b928d2956147426b80f501fe0ebc03f89fd180a512c92b830b165a060c21c82cb07da1b6478b857721a60f3203fd1d510fe4544216916f08a901a6001844326ba159408a872b295618040d985a90249000e0018b9b0886002c2b291d51106470428980170e12147409b95b100d2300c1f38b2b085a042c0958c6100de2ffc61c40698a3a1c2435291d5110244d443f8513042a00042a58559002e1d9cb3983ad0ad61e0407a97e309b601a45fd89d900fe06847a240698c6a02642ac84470882103c67484c32c31000e00580690006110c2b291d51102445400b8c590a3a1c24000854b002e04e407a82b3068a060c16c42b398062cacad88269033a3c92001d1d5110244d443f88290a26110c10a800b0002152c3b396730ad61e0407a97e305661c9c00184af84ea5e5a001c0170a2615ac07a97e30a3a4754440913525ba1b7c39b828f05a6254c185834500050ace8a88559002e0acc0d4cceb0882103a034d1d510fe45440058017035231648b7806918c106a608a8565095d04a6057812880d30ce46d2872b022a15940d48068895f1cac19c91d5110244d428992dd0ad61b7c07a851d0c02205426d82d92fc625aa221c0170016015c0008ea71f5a110c6cf94f901962aaa221cfad0132089c25788f687fb2cb461d888718bd0b2e38183450ee61dd41f69333031638520d9c70321aa1cac1a28f810aaa52ac2bd860103660f1c2fa926b059506a61a2930704fe36940d483790e5604547c0857b0c021c2422181e901fe0ff2276c0171626259460044e78a6e305a26bc77106e1069e7f681a713390a061408b2e899300041a18b18831f00042ba818f0cbe511224dcfeb1fd9109621292dc891f3cd423fc87d115111d63b3809f16dd109617d84238dbe03d413a82d286bb4f7c3b387810132229a17dd3df0ece1e0417d835c85fb4754289871b28ea1b7c17e44198dbe03d416c4413866a36941bb83e111a10bf6441885d063e2da42ea82fc881f15449b642118a9208420c0c6a50301102e19884188457089c11543ed8002521a1aac1cf06a90cb60e783ec81a70c7c06941a7865a069a0e1d7270385100600084ec871b00041c643ff8a3e24e21cfc001073d0f8600083e087fb000491d43c5800210921ddc0012e990e3e0008d3887170004a5e43858e4a1f6a1bdc001247d0dc6000920485af000416b42d380020b4a16cc00105b10b4600082d0859f0004167436f80020dba1b4c00106d10dae000836a86db11a430143678ee623c21b1c001215d0d860008cec85fb00049bf42ed80020ff216ac0011bb50b2e0008cd0857f000466741d7868a2c520e5c1cb03ad09762818bc6845735544c5411786ea045a105c54705f906ce28e842282a32524765413b8ece4754440911510fe20a428980012ce6451c2b4809901ea0e3a094c66b049100be4e1802e824f03d487e8c0a813f238404dd115242244d4038c763000201c4bcb40878686000407a870905b101c688396e906b609d436f863504062532005c15f1d4e0006005800106c6005c1b3805703d6078c102808700e2100461f965b0fc220a41ab827525aa1e3432d864f036501c6043800b00020d8c00b836700ae07ac0f18c550ed6553cb708eb524222af461f88e100e2314438b87a516da19ec72f8c46810f00041b18367002e015c0058205106a09940938c3f059600040058363002e0d9c02b8205106a09940938c3f0aae026c3b885631f9a002c0008363002e026c04f81610ee2439c1b38057040a20d41328127187e30cc0438c510832177c2ab905d0ac63dfc7b4814925a60afc3df90b109b9027e005800106c6005c1b38057040a20d41328127187e0b2c04f4127acb608ac40487e6813f005c0008363001630cc04d883506ce015c10281eb03c6027c55e91872dc2041c3f785230a5a4454908813b188e1c3c1ab80992792082a04fc0010aae005c1b1800b1866026c3b8883506ce015c102854d21ce021c628905d0bbe39b204dc00106c6002c41a801706ce015c4968c54810f00042ab877106c6002c00b8703267a04a41a2879125121d5c32a84fb224e0b52005c017001501c638180868017097404d800b00020d8c1b3805702a24b141f1809f1286049c0388c4b0a263c4204fc3d3013d05460a88ab884bb026c00086610016152c1b1836700ae05848ea8881222a04ec04c9193212a1fb2105c5572c8e199c1ef90588137002c000836306ce015c04d83d300e205462cb91d4813700042ab800b06c6152c1e991d510fe2204441908d222a04e438782cb01ea356c1da815107c6026c55f4151a30e2b0204fcac507c6317a04dc09f156d021e2ab925d0ee6427c9a5404d8a96021a005c00b0a9600041b1836700ae01348ea887f1102217c88a965b027604e404c80f50002155438784d909f643f41b1836700ae026c98992d52d4a21ec1d0409b80ae311461d866109820e1c6959193040a082c6268427094254aca5a82551eb5002e00581270a9600041b1836700ae15648ea887f110220a488a965b027203d438785551ab6))))) (q (q (q (ReplayFast.packedGroup 6 0xac2029c0010749013e3949308809b13f439690da8053417c14540059f5e1434a444003a78e001400b800323aa220c8e0885d110244d443f804f178200a42ac804d03860d345d2846528ea2da407a86df00a601a45dd8693128616f4213810280d3005c8ea94750dbe220488a887f0ab201a45dc965b0852015c24b8103802e2f0c1b58ce1081d01a600b94750dbe4c4c2608af106d62edc2508fe680a7005c5df8487233e146c5dc84d9285215545e1404f800a005c00191d5110244d4014811107a62f0c02792dd0dbe439c28e96e2809f005c5df91d5110244d488a8bc325ba451ca1486df01ea5b745dc4005a78e000c026802906ee266498080f902be5194ba78005009e17cc06285350a7e056c8d184ff00a62fb441d8e9280a74754441885d00a62ecc5f996171795014e28980531a1a1ef2029cf9f17a9013e002804d0006057c014837701f2266498085132e9e040c029804f17da2f4c41d876719665d8a029d30117e65704749404fae9e144c081815f06ee26640278053063e3a4a029c06917a9013e0348ba8800b000c01480f923aa220c8e0804d06ee26640af82bd023600145f68455132651d46eb856f1a1d00160af802906ee0af400191d511062174026899926025d3c0028bb317e62f84ae09617094a3a5425f8bca800b235c8ea888323822174440913510fe0ddc4cc815f0a961564087800528ea585c18f86e70dc2260c4c08cb30eca014a002c15f06ee0af408d888310aa26644cb804f0a0a343c03b8b53000a06149e0410f9106470442a8881222a2ec45d39145228e154c4d5410397c22f747cf8bce81f30ddc4cc815f28ca5d3c0888cf9146a4c84aca94331a0a50d41a7872d017a52743de88772aa21d340a740698592137c7cf404d80063784014d3c701f2000c014806923aa21fc8a88829009a1dac00b82b1296e1e8402b8bbb0cf6114207cd3c70052000c03491d5110244d443f91511052144c2a5801712fa2f0c3b1810304f100a69e38003009a00a40af80bf0062475444191c110ba220489a887f1052483c289854b021e2fdc5da8be31346267c3b3856b25ba5e5c3c0835b0ede03d407b80f90dbe09ec2cc8207098e2fd4b6e8cc31d122f62087d1d510fe45442898c150d122f849c78baa80534f1c0af949b01660dcc8b2812523aa220489a887f10be144c05f811b0062043c5fb8be3134259cc2b592dd042e026407a86df005213745e683c9033e2f62087d1d510fe4544087813716e22fca09bc6890ec61e82087c54b12ae2f7a05fc4bb026e141c08780be826f03148af8e8281cf115c34f4069802e01a2026c003009a005c07393c7177d039e00b92c900d34f1c5e2404d8006060428991d5110647040268455274a04da026c00302be06048ea88832382220488a85130a9601349648069274a4c045fa959f1d3901368ea8881222a0134073418182be000ca4d97b507ae02cc0c081a1278e2fc20d0d1d510fe45449e38b7117d9060634f91d510fe217c96493c717c61a04252820b1d6e120c5ec84bf07a22f32099c7212fb9039e0af813301ce115400193c7026d039e001854b23aa039c4409115278e4c049648e9d00d20c7c5fa413382be000cbda869f23aa3b0c440911502664f1c1918bf0826704cc450867f0d022f8a092c37302be0cf41d140e7a3aa220c8e085130006039c9d28125026f10b45f84125a3aa220c8e08513274a220489a842d17ee15aca1492dd01ea172c5ec40e7a3aa220488a80030a9611549648069a2c22ed202fc663015e20da017c51d0e12039c2df8d010aa60bb412e85e92981002e16b961305a5000e02f81250ee2475444191c110ba21fc907802f0006110c0058001026e1c3c2aa8f1700d2042c6eb871b063e2da454080f50baa019c1c796a505ae0d4413a937d03f901a6221805f024a000c005802f0e1e543c00087711e2e0dec2aa85130aca005c5fd8455095601a40c0835109da03d41c7413780be04943b88513005e000c221800b0002159400b89f113ea1c3c2aa87bb06f63c5c62b8c43095601a409b81818306186a09bc01718020d445948421071d0496001800b005e475444191c110ba21fc9078443002e04941db81b5180504968ea8881226a00042a587672ce602643c0863500fe02961a881a680ff0004ad140698132230cbaf405f801600bc000837d201500be02f92e70006017c03491d510fe454422186631386045400580010aca152c00b8aef031e1c3c2aa837b1c561d8429e8775288a05b40c196a5005e0c3416082b50e6a0c142e685bd07fa255ca7e87a080d3000c02f80170a96002c22180010e1e1e4c336806913fa276c4f88b3113d501a62aa8aef00021c3c3c9866d0cd218d48ea8885115e273c08a8565002e00bc93e84fb00d2316c62f8c3b2d425b3433d9521030101a68ea887f22a2152c8b789570839017e16d80030886002c000828f00fe01a402f84430016005c4fc80858e6604541bc9665031e1c2a02fd1d5110244d488a887f1052144c221854b0ece59cc2b592dd01321e0407a86df0c6a1ccc1bc8115000233e412482452a3a06342f689530612057402f806080d30a3c000800b0886000c16d806900ff4754440913510fe454428982150a96156403f86a5014a1d9cb39856b25ba00b43c08ceb0b32103c3b28441010a342432640a5802e) (q (ReplayFast.packedGroup 6 0x1d0c36f921d01ea5a3426c8d5b0a36429c30a8e2d1799049e2a5834f0512115409387451569049e2a592c5110e049c4b242898a965a5445893a715cd08461ea8c2a839b0634879877106e21e2410841bd839a21c20c6c02d031a06f45a1801f00020cd41a18b17167e452c47088e3242246d4137942701a506f60c6802d037a3254144815f04fa0cd41a18c1f19221c8416f97ef191a46d4471813c851300b464a8adf05120d0c2904289805a0c2c5f49213183e0cf45c18c90837b0634016830b0aa20a240008335068606f41d58c1d27e61464952920911c217542f085e5226a115460396e90c6a58ca0dece6503790a260c6827d805a00fa0c6c02d051624f45a08941057e343c00380ab04fa00040c6828884fb09f410842bf8fb20cd419e8b0b1e9e2cfa145c28b00020c6215cc5e7183d0a2e59c834f022224c499d839329c206e2144d5990c2509f61bb893083733eb400a8f45037207147879697202d09e64a8803e81d703ac879803f00064f1c35640eb86ca0d3c027c51d0aaa1c04a55928d0df215143ca87930f7a5abc02390550a7219b49b980eb009d060638b854b2566479c0c0425b800600fa10ec343007d084659c834e837b11fc7a241af8922124c1ef90e8835b0b04b5241a9835a06a40de84f4835b06a469081b91a5106a669a81bd1dd5069e22e83ee834306bc0d6857f00220a220cecb4314e62c5c8de8b40826f000c59f411997ca3d3c64640f7955a1c6c56f8adb1c3a2b4204ec8010a3250ec60f402d813a00b400981a0813b004c001802d013a2acc0a78ae9063e4754a25887f110603d490782bf01a60d040ce409d802600b4001814f02322ba2016c02d0026053c07b402da6f62232009c1370ece4a0c00980030a9615640d38511228a508410896410ad61b9c3708a970c7a21fc440911527be00b404e8441088e103c26584e909d6508447e88f9035229ac011821d15220c7c673421da8422ce414541a9866641142ed93f4834f04dc941814f027104de9418013026e069c00085110ad65904440911527be00b42ac854b10fe0eb48a286e10dce1d9c10881a90006243c10e8aa8834f04dcb20887f1052451436f85110ad603d42578054826f000409b876723aa21fc41484531f5904de0019283029e0f1409b8aea829f04ecbf881112b2a053c94181a6829f04ec009825b0ece5fc4088933b0cf61c9c0a7934f04f2000c2a593c723aa51ac54c8cbb10fd09e60018a1c84b75fc44cc851d04b61b7c944830b07260c7212dd2dd2dfa0fac467413ba50604ec00182d715d907760e08f448277202c009813b03ba096c001854b0a264f1c10541dd80060004384834317364c7400a8fed0eae3594a71839d1e8a07044c4413b8276053e9e38003152e23cc54e413b8e120d0c28991d50ad621fc07a814e8273000c9e38a9e81ef000c18b402f86ea266200ec4c1000202bc65c95ab19521994451873b005e060c3678d59077a5d42009d1d510fe42348c380f723aa220c8e0885d10fe007400980030ab20684260813915662bc45408b69159a0fe467a88ee8273000c08cc54b078a09e207bd1d510fe42348c380130a2215ac07a8553228a1b7c26e83c70ece084431a967301325bac00e96bf01ee1b84373855923aa21fc2a583ad11ae220c8e0885d278e000c1648275023204e444387d900460b4c5488a9909820c7c47784a119c904e654a8aa700020b4c5408b6906823eb40ee8d64823305ac13a82db04fa206402a88fb152a2a6490a84a115461a0c20b4055866a0b4a00ec0130a22046400e8013000604ec0d0888d1106217402a8ab315e216b202ac00315ca154c1ba83350272146c02a83bd233e12fc07a82b912ca4904a368a788273223444191c110aa220488a800315ca152c5668139095a177c92685110abd04ee00985110aa6000c1658181111a508446b813b22890b2e00080130a221cdc00188d7228a15ac36f80f5059209d416983410c2d0b26446887f10525e5a00ec0130a22046400980030a96007413cc95715d900763b385110aa6000c00e8181111a508489288d7027715ac4418a9510aa47044d5401d8ece154c2a5855900020054675888d04223a9c43f863501b60354181401380060b2c09d8013003a202c18b4119a6f65c2a00ec003059604ec0098ae90ece47549e3887f153e20a4000954f1c562a2a009c7272fe233e4088934f2b2a1b4c34787271a02158c2a9827900260074b57811900aa0f9440a42798da6147406187d70e7904ee16582c92506000c2a58ae915c61d9c46b851323aa14149e38acb04f222045458a9f095a1b7c88a913502760d7419a8a771e722ac2164d2832fe20b240d042cb8596000c17682fba5062baa176c2cb026f000c2a592c515d2144c8ea93c704ba21fc4408a9f1052445489a8335026e0ac454542cb85da4a0c16542eda58a000c16482d7834210b45cd8ab284b7147488c86df04b64b72165c00315da0b26289856b0cb25bf215ac3bd233e0ffc25f86f5077d0ace28982788517255c551425da36e21fc9bc88dd1561085e6de8b6084172a4446e8aa2833b067453c41b59e0229ea0d9d1550c0a149a0d3c0030fba2a820d0c003278e2a820cfc31f289506060018a4c829f0b4c41484ae826f00042a584250ad504965178788821f05cc0b682d0820726cc7d64069a79e) (ReplayFast.packedGroup 6 0x2ce402d8001022201340758727286600b40828a9b175a12dc61241058aa212dc96e9775119e42342b340eb80b60004026812103ba057c1bb9465020a040401680eb131a264496d40eba8ca0a1410892db0766046c52389bd23460c4c075421182da577449241dd80b6000402681dd072a00b415f85512e422eb41358e9c83bb016c000802d0595048602d8001022201340ee815f06ee224c108802d1c3e048468782ab04820a2401d81c6855704dc58b8ead16150a263c7860f0b861eda120c04d03aa5734acd8d0f000e02acadf824284230ddc0af805b0002013415e811b005a04846878dcd0c2a084409b8b0b2ae603aa090c16d0241084610881c683bb016c000813903ba0e5414441dd827201341e5405b809a2c6402d416984d23472038c45507562cf202dc02d00e2016c56f83a3009a0e741ba8c1f0bce5fc45f4405b805a05a4038805b076e07745688ae12f562b6a0eecd27009a077204dd18701361fba0eed1870fde44d404d8c792852323a02dc02d02d201c4026872703ba2b4456d86432032016ca8141dd809a01c41ce83750e4e00b40b48d2703ba06741559503048107767d69721175a1d9c0dcc2a9204505a603881b9005a5fc41d18071037200b4bf88b9b0aa201340b483ad0306021a0cec04d1ad63fb400a8fad29b207720b4ccb9033a1474ad881690ec60c141d58aac860b041c1824169809a05a2182d6df228211520dcc07103720eda019c3bd097e00ca0dcc1b9015e01c4026872702221ebc5648dbf2b56147408f838521ea1d7433594af048906e603883b7060a005409c94d903710eb61d683be87831c2448e43a395be0e8c64a43bf91962b821dbc13b007d0eb604d87ef11c2452c2b343a394123232195c763266a37e43d042cf80f659d2038c32b059e0e8c016804d19222b746499379230e15443f088cf0fde484403843a3859e0cac01683a3009a00b407c8ae10c3a00b40268b432f8e323a1d1d57515bd0bf657082fd15690b3e195804d059e00b46488add0c3a322c1d18b3e859f0c1416743a384d23eb21cdc4b92a3d0b3e195802d07360b3c5568c1f0aa21d9c12086350f024de446742cf830601341cb82cf15bd0e6e016804d0e1a35aa1cbc04d05a70b4c82b438f84ea09fc1af95392bcd0cae13e832b009a2ce40168bad04d63fb2195c27d06562ce40168128865709f459c802d1e9e0cac04ec09d15bd0d6e6788f8e869f1554af243478cd222ea186c18306ca295c82a94450aea0c32194d0f3007d0c8e93587fe8633060c1b28efd047e505c32b886704250c5e0018c20861f47941f64305809a55920edc1db1a990c0e8258a9081ef03dc5f3830f183904ae016812b17d10c0660f84cd19210bb6507803e8123024418e42418ece060c000804d1dfa090404c82030f524f7c36f87e105a220a4ad240b983060bb407a80b885db3c7c22682750dbe0b42167c4770832172205cc2cf01720b6216bc06719f902e636f827501710b4e16a87f0859701341648bad04d63fd2164cf4f02510afe2a88add15362ab43749774852f0b6407782d0851700041ca899885133584459427b86663e82108c03b03a905a6732816918410826016817a839b0e341d2418d871a0e6a0c0d115226a4b7436f922505a505ee1c68ea6813f027c8a54121ab92048209cc02d1ad503e62a8847481ef0ca4ae3406f8cae41548df9702809b01bc1a3833b0682008c02680f7006200b4693813901f2007a09cc02d061603ec094851912262ab474c8ade81ef47243fd830b00de0d1c19d8023009a00b41a080f7007e0ddca32828502f604e44978c1c82f701bc19d834106ee51941428023125e307a09cc06f0a320c2c1a3833b0682008c026802d01ee00fc1bb81111a4e5af458040f781f6349c0948519122603da094cc1d0bce2b72026c0af009a13043328129147a0e6424582448253013433284c100de07dc367404d80de02bc02683650cda09240f88024809b01bc1a0834702720e641cb815f04fa02bcad585530ac604443d887b316121cc4396804d0252342cba28187223d04e6037833b068e0c2c09c83bb063904e6037834706760d0401191d7005a0c2c07d8553015e007c08886db0f621ecc27e87310e5a19ec45e88770bfe19acb23813901d6307c6348c8d02f6321209ccc8b1de63f7c6b786b11fc104ae60f81278bce2b7a075c6e90b920c04b33845480df0734037821d00de049c0c68031039a2d0c0758335162e2cfc38b830b0216452c47191b505c609ec17388e1167a334c2eb949127d2164c147876b127e24ec3bd867f0de258bc45a82970ae2082431c842b0c3d049e03781cd024e324c01f833512ee3072093c06f039a0634018803f066a0c2c09383c112ee1152093c06f039a4fcc0c680310616323c6108519021611f445f920f18423994173406f839a0634001812700de04acba18a76825707340c68003024e01bc446887f211a45440758335025629ec8a58a6c8257152c95995ae824f0d941a1804e80df07340c680310006049c037833502724b14389406f86160d3c108810b00de10b4575406fa0ae1fc48e081810a26456409580f500de43f463641818a964b1479c9159279631ba093c18d039a00c400183650616049c19a828903022fc4a2c8ae685130a240c093c715450a262f085110aaa4b14b85888310ba))) (q (ReplayFast.packedGroup 6 0x5c02b8005024d016e02d81211726049e001854b1516144c10b412180b604845ae831f024e04a400b80571c12005c02b83411d3904a600b815f00ad049e02d812116ba005c02b8a87063e1c6c14782d310466012090c01700ae0484016800309ae162c2168a8e8243000c446887f22a2016c53f811709ae55345b24117802e00b402b405b8242005c02b800500b6526c543405b802e015c002805b172600049d88b9706ea045c7d6824d1edd048600b8057000a04845438b93066a0dcc000815f07c24ee4748412181662e4c08bc01700ae051483287ef172e4454908913506ea25445b191472f2e4b7407a82750dbe015202dc01700ae00141018b93002e015ca168117172e0dd402d4117828e2dc2082d4b7020741840a240f9ae9e00fa05fc71b23d502e600b8c3e813f1554af7404d8006278a013c0a9086a207a002c04d004e0cd419d833d000a027c081803504c22d8a002c027066a00d48798005014f000c9e38d80800b009c19a833b0aaa00d442284010009009e01690f30006029c01880bf02ae3eb401380b8817f029c20083a481734a0c1328ae6814f000c01a802d21e60bd4001802d2df2152c01a90f312ae2a2c9628ba0813f000c5878a7915ee2d1a04dc08f216d024697e84c12cae1b3c2fe938680b75c8c87240518b56422a027d2fd1b4101363bd802c806b01440268b9b009e00d4018809b00a201342648adf230e1fc48e08107149e292c02d8c69183e02740488b40813b145c1f9404d809e026c01a8031009a283c64a80511296148456f404d809e026c01a80311922307c38d8051009a027456f815f146a325409e88e3236a334c06997ef0baa066caae8b40813b013c01a80310136307c648839700a1026e028809d17360144027809d141e252c2a8804d013e03e404d8adc813f0144000855115c2324c8c3831d0fde0ccc88a913506ba2d0a04ec03500a202742648001009e00c4048819c813b15440278051009a027451a80a7183a027c64940a7809a014404e80f9009e013451a93f300a2000418b810b063e1d9c2e492170dbe09d416881831cca123a04ec04f00a20134000809d15ba30743b381b91f590276000870d01721f62048c04d006a014400083a50306181ca8386ed29a5016e01a804d098606ca028c035006201340288a3504f9014601a803100a2283c13e405180a2013c02d8a9b175a2fac01a8031237a2fa2028c04f00b62eb454d8991131a00d40188be900a20134599876720ae1e9c81187f1236a024406193288123013c0268be704d6034c18e824b1ced016e02780350062013402d809115be057c51a80bf031a325464283730d1220ac60f4091806a00c413e804f006a00c402d8a0f0571016e0488035009a28d4027805a812302740278051006a013467c8a0f0592181c99497290185014602782ed009e00d4018809117d22c2c5d6805117d61d8cbf78825236a446c471918702662a6c5ed815f017d01460278091175a2c2c18d973b009a014436994e11caa0a2c18e4091809e00d40188091183e065c01a8031009a28d40934091809a02440af8a35009e01340e6409181220276027803e8123013c02680510e4e041202dc031003d0146027803f009e00d4018804d146a045c09c80f700b6014404e812880b703dc54d8bad10461c6c5f340518aa25c8415f404f806a00c4016403580b600d4053805b009a0ee401ac05b009e0d94026805121e60e4401a8c8b1926282456e40358122014401a8121036a016c1b2804d0722013c48b891b0ed62dc4470921102561c3c21c41b581224ec4090412b830656b41c74121806a060c02895ad00b65ac44e18365009a0e44879804f14a6295c6478ae118f20c34434857d0356321c0dd838907be1c3c18c82972a71024602d8365009a01441c890f3009e024409093b115b50486027805b06ca0134028839121e6024409093b114e504862f0851906664822048c04f009a323c5a1826904f5014602d805106ca0134a8c839d02be0e0a028c12b006b016c01a90f3009e00fa01ac05b009e00d45f3803f2e9e04a201ac04f007e016c2aa804f06ca5d3c3b880350f2a2eb46608a9a809f014402d8365009a013c1c896f901224a0c9648ae281235be41b2804d072243cc17d404f80a24f1c02d80030a96013c04880a70a260972053c04d0e1e043c2aa8365296652ac28e8669075e5dc2048c4d70006029c0488aea814f135c026870f021e0d943bd94b314620d1a048d3a71855013e0018365009e4a0c54f4051a3be013402d8365278e0244879839102421c3c0878cb90aaa223443f882925062b9c493805114f656b40c182a70872492413a80a71dfa08fc101835f0ec209b2028c54b12ca221c02841218a96223443f908d12ae461c5514091809a02440da91df00064a0c09041b5812204ae26b805a812314449e3805b0aaa04ac001854b041622349628091110504ae02d8555278e0d94ba787710f2a1b7c446888310ba4a0c18141218a962b9c55a82fd03690246acf8bb517e2493465b851b179900d61b286f90aaa0a3c2b190f30ee21bccab5895d28c219a404896af1a165d1419180351a461a5c97140eb815e154c15a405b805a03ac1c6805a81d7016c0008b3901d6016c000804d0242057c1bb946513320a14016830117d10486075805b000204aa075c05b0002) (q (ReplayFast.packedGroup 6 0x16d4a76878280e300d403885b1032a425c0228d5a80e3040c3c94057806a289c84b8f271ab5014e056819e807f3a8c72282251cf100b631681728047008c6498ae1099200fa011c14f071a008c260802d00a632442648be880a7057c01f8057073e307402983ab026d00b601a805515ba2a6c48b83430366015c7d6801501aa033ca448deb1a761cfa011c02d006a01540a7838d004601c41c8822915b6191433f82651f52098c7d54071806a015411487632fa20caa016c03500aa01c4114802d006a0154185838d072224b456d4071806a01540388229925a3232038c03500aa00fc1c68229005b01c432388cf22a20caa00dc01b00590036006834e81d70034075406f801a01ba0d9c00d0365044e006811280c300340304085801a0212040c00d010108ae0068e52844300343a4421d801a1bfa10bc00d1b21084600685ee81870034061420f801a0fc2105c00d0e79082600691be83db00343d341eb801a194a0f1c00d28f9077e006962083bb003493f41cf801a303a0e6c00d1a1d06ee00695b283730034a9f41b5801a54e20cfc00d25b50676006930a832f00349354193801a45ea0c6c00d24910606006920a82f700348d44179801a23120bac00d20a905ce006858e8043003401040a3a242209c069402d805a32540018256805b00b4104815f01462b82029c34100a5059600681ec82b30404023981682af0a3c09f91911c79053e147803e828f005c55c413d82f200d400b8192814f029c1b5413b82020c9c01c82010273328c0ac8b2882673bac7d0829f1f9104ae0958133052608ac70541339aae35e2095cca5043608841498d84825335ec0958293025104ae7c98d9304323d8a094cca51c1d049e01a80550cf20dba090c0392561047e331805481d303a400b84ce8237393c74782991d89045e399816f02e60de408a8308820f077c50840f983d603a607c80e9020700d433c805481f3029c074c03504be0152050c0a117c9028e01a97a500a9028600192831539004e2999478801b028400180f9000a003400983af014603d46ad86df01d251d448240e9801a0ebc05180f51ab61c3c07c80a1000a004c288920115ee25e2051c0a30142000c07c80050026067c48240a381f2028400280130a2200d402a800d02360ebc99392010132028c71f89b08143004c006855501f2257452b801b8e2e00d4be98054801b005c006852f01661c1433d83b102360eccb548aef0036004c4fc8a011216040c834400d8142006c009800d0b0e16042bc866f01d2183400b89d713f227748fd89ec81d300341cd811a8143154c08d83af0766028425a846e8143028400d81e308c6073c05980170006041a050c55302360ebc190401b803600b401a80550b0e15e433b92ab149e288c32480a31b59006e016803502360ebc2c383b10af2154c0508321003619c49cb817a8143046c1d783b30b0e15e42a980a08027003408b8a5f01d2004c5234117801a291c2aa800d01d20014001854b12ba27244908a632dda1b5424c867b10d503a6006801713e9006e06c80cb039d003607c8035003600342c38579023e19cc95580e881f3046c07c81cf0166031400b810703c503e608d8499097203e2083c1ef121503e60f1801713ae145c001929d1215003667c8aef002e03e4090800d13ce242c0839163022d048600b8cf91402003601a80310542047c01a85870af24aac33b800c822f27e4262951513b903e600b8cf915de28dc4eb8a0d121a28640189163142903a6107800d806a01540068579010e0fa40008198814f00d41b740a1add611bc2598670810f0594122805480d708dc981405d848e3bc402a405b8ee2597202bc001129d015600b805700b60174053896101f20e345cb8117007e04845b1876300d62a1c38496df16ba234c24a80f504ea0152035c551014e03e401f8117172e021c5ae914b00d6238413a8180810f029c07c803f022e017402d801700ae1cac1b98115060e1c2407480870a3a425c0f480a081d3005c02b8373022e016c395811501d104861d785b31175045e05380f900b6005c10e8056814f005c02b805b022e147402e83af02761c042aa80a700020d0c93094b30b6639f408785030c4a46fa053c01700ae016c0538117800a5fc43c4814e80bb016c00b805700ba03e4a55814e81f303e400b80572fe2016a07cc05b002e015c393811116a22ce4a198b5d0bce2a1a02ec05b0a3a52ac02e80f9172e007c38484db09aa03d45b1811711a62a1a08bc53516c6005c02b91670fc62d7207cc05b2956045a02ec05b2956005c02b802d002e015c0af805b29562d8c28e8b97150e007c3848f1d09b5016e02d812100ba007c09080f900ba016c00b8057024e2d445c9943716c5017607c812100b6005c02b8b9316a204a48798b5d062609dc02e8831049a5db40ba41298242016c01f40f98242016c00b805701f204a41948b5c8253048402d801f01f2048402d801700ae049e59c8b5c81f303e400b805700b6048416d801f16a22a1c1bb812928ca0dbc142917e81f3048402d801700ae03e4543412180b6005c02b8003000a04840938a7f14fa0c4c0958133225a2a3a099ca7d14fe005c02b895104ee05d41c9976d1fa25c441258f491ed904ae00b8057000a000c53f8d7516c5049e090801700ae001402d812715ee2d32093c58b0243) (ReplayFast.packedGroup 6 0xcea00dc01500121a7a00ac0150012001400b800318aa006c1c6901a803719ec33e8d2f188d00560af801b00ae040c00a83a480370504001801a80131304004802704be02bc06f8031004e0bec00e90a6806307d436740278982010433080272cae1e6c1bd82ec804f01040b684c10cc2009c004803b03ba019401880d500b201a417685b70002100c0488541032e08742f88a4106820cdc1be4091808201a495d82ec80d313040208661001200ec02c816d004e077403280d50aae41bc2368013086601a43cc9313000206642b985ab0d462902034c16d061a0b0c0ef85f10682290202cc55704e206541b180132a95010600484c102da01040af81d101c2038c02c80658982002401d816d01220554138809b10910106001801709820024230804100ca314c7388003002e305c2e68e2f01be026462a806927bd025e0548131012d016602c820e8123130407080a90121010600480410152091cbad80628083130400480df054e1b3201dc0410076037a048c1d10f6901960b68009012202a405681cd00ca5d6c230806280cb0244032816d015a0734054868b113e11844ef4065815a02a400484c102da15942d8846b0136116c032868f03da05ec19d8543002205243da406582da026c0ee84c1018201940dc86cc80cb0024260816d067600440398065266e1ed2060c4c103d21b32048c4c1012209b42a982b108e50246260800901c2057c23080df0076021c04d81e708c2305a004c5530011008600b800318a5002604880210012026c060832b05f602bc21990a7000235b404340c181220084004809b098206542d586ce813716c40ca825e80431304048816d0182083c05e802100920bec238828b000202f419e4091817a0304260816d01ca0244010804902c9024607284c101221b242d5809b03ea00240cc80af0642053415f8cdd04b5026e06080bd01ca060c0c4816d004204bc2b2809b0306000404380cb02c5024615a80e5018a02f406084c102da03f404880010306062c0c4829f0042021c16080c906821a8c0b9818102f6100c14182cd0db90d062f895ce812313040728d5901ca130407e8091030e03140b686a30d9e07b4b4b814d06410afe15f8335806a0daa15ac0e5087503f605e80c10c5618a419d40e5866a147405e825f025a198426080fd27fe0ad401d80e481fb198405e80c102da062401082cd068211a407e84dc868302f4000825f067b04b447b42cd859a0adc4a94335817a097c09685b10182130419a833b08b60cf401d8199000223da19ec0c1066a02f412f8651113e1304330833d0676116c072433d817a097c328889f0982198423580e581ca057c23088f686771594a26816d0042083c19d433584be16c4260833d03320004169833511ed0cf629e853300820cee024846e85830b041568952866b11a42358936839716541fb81ca854b36546ae829b1b610856657825682330584070406f8e4a1ca40cb81750f3100160378023000a11549d3806f0046000c0028455085a2b9a037c0170232008c00182a480ab01bc02a4137842a04da04dc21501350bfe10a82fe813f027c02a400d801a0152048c215012103ae0758054809f0854027432b8ada015200ec01d00a9069e0d38054806b00d402a400b8016015207fc0ff00a9063e0c7805480ff01fc02a4085810a015202fc05f00a9042608480548653218c02a432396760152190ca3d00a9075e0eb8054863b33bc02a431b9a92015218cc2151eb9006610a8018862f0854480430d842a3f52183c2151c650c16b40805486070854a7c412d842a04b20f5c1eb00a90c0610a981485fb085486842fb9146015217ac2152d690bb610a92fc85b74aa402a42d3842a5c8a165cca900a90b2610a9408857f5b5c02a42bda3ae015215cd5ad00a90ad610a957e8563085443d41bb837601520dac1b500a90aaea878054854f0854a7742a1842a53da14fc2151a050a6610a9088851708548f44289842a327a142c215113909f610a940a84f70854a294279842a43b2138c215212d09b610a909484d708548484263842a3ff20bac17500a9098632b8054847708ec02a423d847a01520c2c18500a9066610a8198845f08bc02a4237846e015211ac23500a908c61188054845b08b402a4183830601520cac2150329064610a819084bf199402a425d842a19d212bc2150ced02c610a80b08493092402a424384860152126c66900a9061e0c38054847f08fc02a4247842a0dba122c21506d102ae0558054848319b402a406f8ee61e1c0374229822a58aa0d9d15104e102be05780548233005c62d4023906a06cc646822908aa15443b38023028200bc647949b2f6a006c0598c81145a31ca017c22908aa008c41a8413106a06cc1148455023200bc6454023906a06cc6468767006a167c02a401b8036008a114c229106a00d402a81b3191a0dbc3b382051d3e408c0af8ada845320d401a8055036632343b382052046210456d8377191d06ce41a81b3006a01541148adb230e1fbc26b92110562323a114c83503660004ba78c8f063a0c2c41a803500aa21041c88454836706cc41a80a10452323c59c837708aa179c56d4229836602843b58e41106a00d402a83730b3d06ce13c883480df19a4037414f84121d6a09bc937009d00560f8801480e3171c3074057820600d402b80712816)))) (q (q (ReplayFast.packedGroup 6 0x7a60008f7a83cf005c0018bbc80bb000412080af00b90096000802483bf00042d341bd800206f20eec001182d074e000802b0d32277a0e6c0011f59072e29e92e8837300047a241538002054a0d8c0011e1d029600080a4834742740e590c28343000406b94bb01c90466000901881f7000410282651eae0ac47d440f3853e0462027c0010aaa348c27c8361009e3312078c0012029029e0008fae812300044ef405980021e4a022c0011d4d00fe000803e807300046a240278056000600080fb004d000601c800104b6011402c80390002378407980350699016601380f3006a00e4000825b1bc2005c02280e3012238a48c880f0808b00e4000825b020e029a01cc0f3006a0dac079803500b2011401c81b92e3901660798035002e068402c81a2834303cc00b803500b23142093c003004501963638065000903063598e8680cb019481b90350d523f02049c093018103ce093824481df07dc03e402d8d9e1b2c18e802c80cb40ec7e286a70d623f1a022c1cd00ca011494680a680cb05840138065251a0684020406582c2393c0db851d004e00040d88eb12956118401c806501e63b0408d84492196359a022c16100020b1c02280ef1d1e074c164806483a7009c76282951d3a0cfc1bf41cd82c2029c28e802700021c042aa94ab0fae429c08d41cb89fa4d620e3c6eb0ead06f6158940c805700ac7d641b98e02029a0d8c4d309a21f5c08d41a188c201920ccc199136a36620ccc9cd1349065610986a12835064639594ab0a3a5bc4853416b8036439400a40578956015a0aac727255903c600b825b0006038c98381a501224faa068c0030b190306078821280a70de402940a1810612ac0a3407183d201c2029c11500a5026e05580d0812f0364050402b9e6600ac060816b1b5e396c6cf402b844e086480c8f8b004e026c81e802b008a34cc0aa402b844e406400082ed2056026c81e802704323e2c0cc81910aee16acb9590351fc20a54800809703ca353c0158f5082d73ccc0608dad0c32367c000802701360bb46d88da70b320ea40d08195033215dc2d5972b1b5636542dd816b052a1b446cd857103e2210c2468cfe832b009c02281948343009c00081910602065669982a48313005c621418581360c34043418199f6337c1128cc880ab1e4c02a879482f705b40b881be82cb0f3c46341638d6e1e8a0afc51f0eaa559c0c9415980062c920aacfe1053638ea0a9c1490245053e4328484829318b431081be828303a4061402b84ca00aa09cc139052e03bc6f880d882770abcada413985b20b8406c413384da0b4c870975a82633ebc01a40d9802e03645de801701b2000c9418a9281b304c401a802701b20c1c4ef93ff11ed036601a80270b4e00d401381bf01ca036404582888263009c75340818ba214f434984bb2d521b142448080825f130c8a4412b8a8e5eb2094c103029d017e260805e824b44440804123a88606fa028c5f500a100ae01581ca813b042c04e410f8946352a083c4d7024900b60b8802c80b7155402d410587d2090a081c10f01d10206040822a820323dc11f40fd81760412072c7cf0491007e147801e81a30614124406980d2074a04dc24701a2026c18582f5000e0004186802704fa1e34135949502510346068863501360004186802704fa16d4135812a81c7000c62840d185ea001c6a8809b00020c3413e802701c6089c06840e386160a6401340d19b2a0a4c6ae40c19b06086c6d640bd9ace5fcc760409b81361e34123409b848a0bd4003975b00020c346bd83992ff900b62e0802c812f07c418c4091864a0c4c036c00317f901a614783270271019600b8027006a016404187012f36314a02cd3c7004d014619f8e06808f0bdc0d0403b8aca08a201cc039023e0cd201cc039008e08ec01a836b004e1e3401d4039808e00e401a805105d60eec946836a80a300d402c80470476014401340598f1a0daa023c047007208d4000803500b2378412d405982c239d4743816104963974177832e808f00e400080e9006a0d341a4851d066a1e34120824d04c252ac104804725ae1d5201cc039014d015e2548c32807308d411d8027000200d43c68e3d027e56d48c8857f0e5e43d4013878d027e38f40778133000205641ee81010a3600e4afb8201027606c45bc40538e660c2201dc1071dea00ec7f14051a04e3c4c1518e3480830a1c727403b85463882018c6a5002e23242528c3c804f000401381270245009e9418003024e000400b8a928037000c013836b002a009c0008125003500be00b8b248037005401380010222439c00d8557001200bc0e1834d006200ec07e869d0b82091412086ae807700041228241015e1fdc3574031802a009c000811121ce0d340e180090036155c0178565097e01440188245048202bc116831b012e00ec06d8291029201b42e6827303fe158201dc16d03a203740f1884e806346bc06881ff038e15840de835a804f00540138009065200bc1328fac804f009c00480311aa6188434e85cd0c5d00c6004803b0062054c0a6829d004a0324043403b80121d1c2e68e2f004900c605e86a10062032c043403182da014c0434027802a12d42189471018a370cae88746803710c425a9471002a155c3b8923d02620cea00ac009002a006c25a80c5086234aca3883df035e1a6c04b86290aa6) (q (ReplayFast.packedGroup 6 0x34601580d080db00ac0364069805601a20a3c02b028d020e0158082803700ac00d4031805600c205cc02b0171002e015800a822700ac0894199805606920b3c02b02cd065601583e2831700ac18a41898056070a0c0c02b049d05de015840a82d700ac2b04161805616320adc02b0695055e0158b2482ab00ac48341538056278a0a7c02b02c10536015834c828b00ac6224135805630fa091c02b157504860158c46823300ac629411780562ef2088c02b1579041e0158abe81f700ac55240f380562a4a071c02b18a9036e099822e819b0ac408f408f811e1944234820d0505023e013808f037e117c13c86ca811f117c0e986ca801300242a0853f0a7614d404786510d1604cc319408f841a0a0c2348090801303ec004808f05da0d84858408f80120334071400981f603340de80fb08ba036c066800901e65c040fa828301be023c13140f3805603cc14140fd8e1e016207dc0cd004d036e26080da81c7083c07d40db81b609c4066802f01c60d8407dd0b1074d038e06c81770361036e13880cd07420334158879a819b11a42338387019a098c04840cd88d21164233854306c20bb40c040c7847252da026c02b0099021e015800318a9018e00b806280ef02ec07e83fb088a14ac3f984f1029d018e0158063010e01dc071811d1581018e015807700c603345eb8ac08127146c03c90b280c700ac04981c7093201dc253850f095a018c20e802b019a2b04b85887f211a031c0598144818f00ac21896c92bbe19eca8d8c5e812700ac0668ac10126107403b84ab00c6031c258404b8242012a066c02b01c5024e03b80931bb2031e05981ee812700ac9628c5e810f00ac00b8c4a80ef00ac20a406380560622030c1d5005d0116012804501b603c2003c007041208940a68044800f001c0e6828704aa09440f481f709de06e2029c16d0306062c15682c303e608141058053056208ac11d82530469014e36480cd119a0a140cc400f80560cc412c40078052041c08a811706f206740318de1001e001c19b8060801f00bc3998379022a014c03b81a9001e065408080c901aa056a03bc0530052045c0ce80772a6e171cb8b812280ef01dc1bc829c80a7378403b8029022e067402980872a6e031c2e385ab02e5021e01781c71a76570a029cda5055a014a03bc1c7020e00a408b819d00c617542f2802f1bc2001e08b8337260e067400382b7051d001e08b811506f20cdc14081350e665834983827f000e0a940c181eb037d018e015801701c5018614082108053005c09380610056018c04381070042049c0aa81e7005218d43228643055e073435480af01ca006c6f48249062201b2031c12700c2055401486350222049c0308063004a4cec0f8815280c700ac03b8126805300ac0f381070042049c014806100ee00ac19f806d04ee1d9c2a8936506b101860178269039900a6015812701f604640f38087020e0084014806d04ee01841018d5306ae055c41486df043d0186031829103ba188403085cd2176073a014c02b022204541bc930702ba00a40499585015e05ac0804155810e08a40aa802b01c6370c01a8259863e01b2114c02b024e0d1403bc227004a08a403b807301dd01fe31a864300fe02bc1574087818a02cc08380210ece049c0e38187021e218490891350aa2099cb608781055e18d4057961b010d041e01582190ee2071c87381070aaa0dc412c81e7052a005c015806d024e038c13b85df1fbd09663b8826d2c3d08663b8837101d209620c3c02b0431025604a806280c300ac11f8087030e006c337400780c2001c0ca41c7802e071a0cec0c306f20ce40ce42bf80560df215cc1830572014414b81b502ea0392111c69f03ed071e01581c726d6088a13ed7c301d209f2017c017005d05668a392dd08465e5a017c02b02b229bc941802e856b00ac1a9426580560d420e7c1c706da073c012821b8d8600e20e7c36d0536071a066c063019a021a010c02b0041071e015821a8073099401c83f501e1050601581c6818703a428e87270282030c3ac41418056266428e872701d205043aa81cf0c0e0bac1a442a380560a8a0c9cbff0d1e1a2c0c942af8056000c05c42a98056005cb5042a783360c8a0b8c16d02e20172152c1df0263073409881b084670ac41414001800208ca0ccc0010331026e000809a85470004754417b800205ea09cc00102710a76000900680ab000402a41498002052214dc00109c501be000806e85330004165405b8002016a04fc001013d0a560009460801b0004006429380020c3a0d3c001034d0a4600084e681ff000407f428f8002126a02fc00100bd0a2e00089ce85130004194428780020aa2141c00111ed05460008150824b000409240878002021a13ec001169d0966000825884e7000416d40e580020392091c001024509b600093ac82030004080426b80021e52132c0012021097e0008798849700043cb424980023fa20dfc001037d091e0008fca848b0004675423f800208fa121c0011e6908ee0008f78846b0004790422d80023dd2115c0011ead08a60009016844b00046f54131844a046201ac0011fd900ae0008131006a277c181802a826300d415880010261018e0008062844f038c2ef821b800630ca10cc0170006311a109c0011d41083e0008cec80bb029c02e42098002402a0fbc0012035) (ReplayFast.packedGroup 6 0x71cb1782d4806b00640418035007247544419475063e217436f80bf00f100e601a80830032018c01c802f002e042c92b94b901ea5f8c079403d80260a2201cc039016600d4041814f23aa4fb415e887f038e217c256810f00a612d41094039829e018c01a801927da020c00b82bd007a071c65388830082470401c40418306069c1e0403d815e038201ccdb701e500d604181470256220489a80a1004e00640a780350a9600f40178f01007100f63b88013002e04ac44191c11b6e03cc42e888110b221fc42f854b030600f40e3807b0082014c214863104e602cc06e823706f501060e381b70fa6554c25c8d5f00c60b3c73f8e4916d202643588cad089d00f6095888310ba585c01cc05b00c500de89a8035a8520082013c019004e059c04197a12769009e00c93b7002e4a0c0714019802e01b401692830331003600c801302da01242db909d0aaa009c06990a71c4a0794006827d0e02016c946806f03225f341b3803507b6039c2e940358026065c01a400d841e009c00980970b6e05b40068027213a146c01d962b029e0bc4757403582ea097a013c035213a009c41e85b702da004c01b4035804e16dc84e816d002600d485380378bee003201ac0130306427428d802f004e1a1c2aa816d00aa09ac14582ab00e21e3c3b8800526ae00c47de8ffb03823d2a013d09d0a3616dc2aa816d0032004c01a800d006e0164135811f0a721dc40138183000a018c01785e11ffe02ec7e04027a13a146c85381ff004e43aa01bd09d0b6e05b4009800d0aaa146c01a8019107a1c3c0ff81ab0b9e17340c491c5006e047cac68004806f4714032403580261c04037875a803300dc01a80191ff200e4017803d01aa016438082b51c8500f600c803501c900e601b80e9006a00647fc803d002601ec03983cd1c2603fc0d081b50aee027c06a8771007200140458a5a8073036409c811b0276010201bc0fd006b00647fc97f90aaa10442048035007200dc009811f00f60404017806902de0172034c07b04ca1c3c28d801300a900de87e851b06c2004c08f833705e600bc03a810100d2063401b81c880d30cdc017810100bb06040e484ab01f100e6bfc80350e1e0d8420480130aaa00647fc8103071601740dd90c305f200e202ec70f052500d6bfc855500323fe402e8701006a1c0403d82b480bb146c02e807b02820ad202ec013049a146c130805d09b203d408f807b020200bc3eb8063027e005c4b28116806b01ec034803480bb1c04094402787025a9200cc013003208c411e811f04c2427428d803d0b6e1554a5d816d1ff201ec03a883d024a5a94069818d0252040401780630bc2009c06781a90b05009eaa980311d65006684e807b107a0162009c01300320354000401984660064013403f8a3604da00cc0910aaa056c054808c8027006400987ec806f022caa98030802700640528013265600fa009c019002602943f6813106c2155406d4013814a02b400c80a9002600dc0914013814a00642aa81bf030a0bb412f8089002500de164803e8033029401b80a9025a00dc05280a90002032400c805d1a2a078c0e882a2806f0294000803700d6029a00cc1710031029605e82b12dc900a60148014811b098c125408b838e0aa425480b88113035c0004021802e00840c59283023101f60038693039605f2030c70100b2047c15280610506033402c4061a7fe5f0c68a404f8186064c09740439e76071a016c01701f5004607280d501ae00440808eb901823b02008c0e501aa010c02786d7002201ec01640118086013c0df80e5011603540bd86d70022078c016cd8b005d00460df80e5026202ac02180d7002201f4077802d0dfa0a5a027c0e501ae1b2a021c0e501ae1b3a01cc1fb00c1000606f80390002010c234836d0b5e146c00c80b100d60224046804f014a02dc28083db080e03dc691814c809f097418b8197009d02de06f803900020db428d80a50c9602dc15081de814b037c01c800109860db2000c001004900c601880b9093e023e00b8120800300e406f80a5038e130c00082a4807300940bc80df02be023c01c82a5038e00060009415054105e601284c102bf037c0adc2a52656024206fc0df004d0536285825681ef14cc31181970429037e1418025029a037c26180f7038e0a9484e80a481bf037c14f86cc829b0bf406f86c30049048e2ab826304bd03de22e86c3097a0a6c0e340d3858606b205dc1d903b5029610d829a8003107c000409784ca060c0a64079a33e071a029c0170245011e42f849d017659e469b932f08f500260038101002e01b403c80470012025c06180630e360c4c10c8dc10042349c739400980f618240368009068a018c052882101a6066c02981fc814b484410c81092f320082023c0170202000c03c806d009a0344023814b0149011e01780970186056c07b82770486011c123414b8c0a2ffc393851f1cc2064c383815f0afa085a004d41500f618242b184c3021207fc1008009011e17ac0a581a2801309ec004941480f3000c08080f903da000c08080f9098617ec28d83c3083e106c03a80790a0e067c067817882bb05340ff41018046049c9418017020d032ec01801b09ca04541bc887902ba51dc065810083530ccc03140018002071a015c02b044d029601580a4834b00ac0f340578056015a050c02b0141))) (q (ReplayFast.packedGroup 6 0x7c06c800d0672003c88a9211226a0562007c0030002023c004807d002e021c4708c150cf6031404a85bc801b0004001808f09760004001808f001201f40318021002e021c3b1855d0d4a154489088e1242244d4aa792dd2dd209bc3b780f1048a21442cc8207087e10bc37d40018002040400684a50089003600081010d0211e4111800d002200849738008801b00340318017001d00460068063002e0004080868108f200241338223026a032c007c1950221003600081010d0211e41118001054600242b28479000e147c0074001801a0044151801702a6002410c802106f2001c08a87330ac6146c861962b002a000417f820500f6536c206822d046a08ac0e2802e802b00240ce80631e9e021406c401180060a8a006c011000600349418166801b00442a5800d038e528c43f885f0d1254ac29580c68023005c0718023002e038c0088135004e005401082990ec6009415d88ce8023005c071800d01da071a006c01700220084009811f02f600740068027026a0064041854f0026047c004876b03661f8428d92ed22c200ec0cb837b01b1009e0098299002a008a006c01100420184031801d0e2e36ec001800d0026017a00ec06100c6004c00b808701c6059c2a585112e1621fc440804700be0512008c0170022021c071811d02cd00463bd80090ec6004400f80d9004e1d3c031848111c244d4012877b0012004400f80d90e9e005c00e813508521d8c2a8855b00c612041228404804f005c011c019022100463b1868922c60b14008919f0dbe0aca008c2af028d003e08a87333006439c29985412da1003600c81468017005c00380868013002c008800d002e0024043400b8022000c00680170aba1e74002802300da01340c3810b0e42031400580210026018408f806302ee146400788e30f4647e433d8529293e226c2ea8164801f00343ce80050026047c25d80c5236a5fbc017809b001d002e00880170046061c062800d0f3a00142c2806d0e42042c001877b003e1d8c99a83ab01b22384471802f226a21748e091b5004a075c0318177014614648258b6905c6066c36f85d504ea0c8c978800a804b1544a0c8781055e18d400a81308047004400181990d1200343ce80050e421e8c471885d00460084009811f00c200a40314023802200343ce80050d121c843d188e510ca008c0e39347055e0054152829880470044006879d000a1dec001801f01b21d8c34487210f46238c8da97ef005e238489a8023055e506408440238c1212f41de919f05ba107c36f82d700c5006634480768023004400680190042003400b80250046054c0cc8111237a44f482b80e301b21fc408991c102ae052c04e81c6804b008400691d51106470408092830a26154400b802d02aa4e3c6db816701b20204089804f00a6010c017401980c20402008c063032a00440098063001a005c01681070106047c0199474802300842a88063001a04040ca8f4f005a020c289810b23860c7c06c871b23aa51d407a887f11061b7c907885d23822da454085d500ce0004005827521520b94153802e801f0afc196400d8022009c0078007001a018c578801880230094456885d1156483c013800f000e003403180190d4a0784008802e804b009c0078007004a19ec3408143030d0096013800f000e005c0268025018a0f64aa984b90056146c04990710f5a0882012c031004a22fc42f8027055e000c047918509e6511c2a78429118221644e5920f00320034031871b063e0b9c013800f000e003400b819b01a2094403d86bb0baa0c8c0ae402b818a2d9c29f84b92aa60f6400b804d01260872014d2df00b100960068063005217840178027001e00940034029801a018c5b48018801f006400680630e36009c00186a5002e021c9da867f11c6239442e88af001e00a40e3808b00561454b6687410c6a04f4019c6df00b100a600b80270032021c006806305be00bc012c6a5002301ec012400f8032009c00b8087276a238c42e800d00c6003c439904a801f00640138017010e4ed4471885d001a018c38d81c7001e47b2006c0270006006400b8035010e4ed447191b5001a5fbc0ab400d8032009c00b8035010e4ed447191b511c244d433f8721001a00a4019808b002e021c12d83450e421c24168810b04ea0ba40cd81fb03f21754008863502c500ce00b808700064274a5580170042191c00f8183022d00a601380350032005c0438721276a23840069135038e005c04386a5005200cc01087630c8e05fc0578187047e031421884b5035d00ce0098241015e0392006c859002e021c001800d00660aba006c7d3011e01ec30586a5087a153c24f92d108520f3c14683b520e6112c04c8635027a00340724035804e00d4003851f002e01342b2805b00720344ad8803701d6154c1de803f0266054201bc021000600dc047403980b600840138003006a023c0038033006f099c1574035800e147c3938017009a031425c83d923463cdc298804b06a9009e01a9283004e1a9400b803902d6058401b8d071e5900e600c8035021a00e400b8135250e023c013819520ae018c3f887270fa647040e38517274a4ab408b40378072005c09a80350032415c01b87ee8073006401a8027007a008475d803900c600f401085512d365b7201cd0570fe2423443f888d10ba005c73d9617022e) (q (ReplayFast.packedGroup 3 0x4c00b804d001e00142c2868d031e05ca007c003001200040478017010e19ec60a88e5115e002c0098305026a0454352825b001a018c3958f37038e015c0b4802f03060524028869a801b096c00b800300260c1409a804d022a03f431a81bb28ba071c02b96cc8017005c0008003011e00240108551001a049c0058063001e021c33f906911c2484489a8647285207dc13796e9055e006c1018635015e0412007c115000d002e00480010006023c08a800b034a007c003c00706f202d2005c00d0006002c0b581cc8017000c006812700421544000808f0fa6002c496916f00fe1382006c0210002000c047800900fa) (ReplayFast.packedGroup 2 0x546000c00481150002023c0038017010e002c009804d0002000c0478009060a04d412d89c3000a050c0e3800f024e19fc8b7805711ca22bc006816900c600bc38183390571003e06285850b7a063c21b8172800b002400580030002023c062825b1386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40943 : (runProg 6 (evenMask 217) (s40943,get4 s40943 0) p40943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h31 h64 h72 h76 h78 h87 h88 h93 h106 h112 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s40943 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R (R Z7765 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z1041 u88 88),Z4588,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1862,Z5669,Z1862,Z1862⟩,⟨Z2669,(R Z7193 u30 30),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1284,Z5212,Z1284,Z1284⟩,⟨Z2020,(R Z5843 u112 112),Z2020,Z2020⟩,⟨(R u23 Z2797 23),(R (R Z7338 u16 16) u88 88),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4206,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1408,Z5325,Z1408,Z1408⟩,⟨(R u107 Z2235 107),(R Z6732 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u106 Z2984 106),(R (R Z7453 u30 30) u31 31),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z908,Z4433,Z908,Z908⟩,⟨(R (R Z1622 u87 87) u93 93),Z5480,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2513 113),Z6967,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7608 u31 31),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7813 u31 31),(R u65 Z34 65)⟩,⟨Z1105,(R Z4631 u112 112),Z1105,Z1105⟩,⟨Z1887,(R Z5701 u112 112),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3811,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1323,Z5245,Z1323,Z1323⟩,⟨Z2054,(R Z5967 u16 16),Z2054,Z2054⟩,⟨(R Z2838 u87 87),(R (R Z7364 u16 16) u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u12 Z579 12),Z4244,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1424,Z5374,Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),(R Z7492 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u23 Z954 23),Z4466,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5507,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2531 49),(R Z7012 u31 31),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R (R Z7651 u64 64) u88 88) u128 128),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z4697 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1953,Z5764,Z1953,Z1953⟩,⟨Z2747,(R (R Z7295 u16 16) u88 88),Z2747,Z2747⟩⟩,⟨⟨(R u72 Z331 72),Z3859,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1347,Z5274,Z1347,Z1347⟩,⟨(R u72 Z2091 72),(R Z6272 u16 16),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2872,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z724,(R Z4296 u112 112),Z724,Z724⟩,⟨Z1450,(R Z5410 u112 112),Z1450,Z1450⟩,⟨(R u109 Z2327 109),(R Z6850 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),(R Z7534 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z994,Z4498,Z994,Z994⟩,⟨Z1770,Z5614,Z1770,Z1770⟩,⟨(R u113 Z2602 113),(R Z7064 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3325,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1202 23),Z4726,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1983,Z5788,Z1983,Z1983⟩,⟨Z2774,(R Z7321 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3882,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R Z1382 u31 31),(R Z5306 u112 112),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2212 43),(R Z6533 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2947,(R (R Z7426 u31 31) u88 88),Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R Z4350 u112 112),(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,⟨Z1556,Z5451,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3105,(R Z7580 u31 31),Z3105,Z3105⟩⟩,⟨⟨Z1010,(R Z4569 u112 112),Z1010,Z1010⟩,⟨(R u107 Z1828 107),Z5636,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,Z7132,Z2646,Z2646⟩,⟨Z3451,(R (R Z7729 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R (R Z7773 u30 30) u31 31),(R u65 Z21 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z4602 u112 112),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1867,Z5676,Z1867,Z1867⟩,⟨Z2673,(R Z7206 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1304,Z5218,Z1304,Z1304⟩,⟨Z2032,Z5852,Z2032,Z2032⟩,⟨(R u23 Z2807 23),(R (R Z7344 u16 16) u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4215,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1412,Z5344,Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u106 Z2988 106),(R Z7457 u30 30),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z923,Z4444,Z923,Z923⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z5487,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6973 u30 30) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3193,Z7624,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R (R Z7822 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1114,Z4642,Z1114,Z1114⟩,⟨(R u45 Z1892 45),Z5705,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3823,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1333 u30 30),Z5250,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2061,(R Z6121 u88 88),Z2061,Z2061⟩,⟨Z2844,(R (R Z7372 u16 16) u31 31),Z2844,Z2844⟩⟩,⟨⟨(R u12 Z589 12),Z4254,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1428,Z5379,Z1428,Z1428⟩,⟨(R u45 Z2307 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3033 107),(R Z7507 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z970,Z4476,Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5590,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3250,(R (R Z7656 u30 30) u88 88),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),(R Z4701 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,Z5770,Z1962,Z1962⟩,⟨Z2754,(R Z7301 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z380 72),Z3864,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1351,Z5281,Z1351,Z1351⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6348 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2889 u88 88),Z7401,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z753,Z4312,Z753,Z753⟩,⟨(R Z1460 u76 76),Z5416,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2332 45),Z6872,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3077 u64 64),Z7552,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z998,Z4504,Z998,Z998⟩,⟨(R u106 Z1775 106),Z5622,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2612 113),(R Z7070 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3352,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3688,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u23 Z1208 23),Z5193,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z1988,(R Z5809 u112 112),Z1988,Z1988⟩,⟨Z2778,(R Z7325 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z429 u13 13),Z3886,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1386 u31 31),Z5310,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u43 Z2217 43),(R Z6577 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2959,(R Z7430 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4360,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5465,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R Z2457 u16 16),Z6933,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3117 45),Z7592,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1019,Z4573,Z1019,Z1019⟩,⟨Z1838,(R Z5645 u112 112),Z1838,Z1838⟩,⟨Z2653,(R Z7142 u30 30),Z2653,Z2653⟩,⟨Z3456,(R Z7738 u30 30),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1093 u93 93),Z4612,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1876,Z5686,Z1876,Z1876⟩,⟨Z2677,(R (R Z7230 u31 31) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1309,Z5235,Z1309,Z1309⟩,⟨Z2044,(R Z5866 u112 112),Z2044,Z2044⟩,⟨Z2819,(R (R Z7353 u16 16) u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z554 107),Z4224,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1416 12),Z5351,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u43 Z2248 43),(R Z6773 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u106 Z2992 106),(R Z7464 u31 31),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z930,(R Z4452 u112 112),Z930,Z930⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5499 u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6984 u31 31),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3205 u128 128),(R (R Z7635 u31 31) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R (R Z7839 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1128,Z4664,Z1128,Z1128⟩,⟨(R u109 Z1918 109),Z5754,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3830,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1338,Z5255,Z1338,Z1338⟩,⟨Z2076,(R (R Z6247 u16 16) u88 88),Z2076,Z2076⟩,⟨Z2853,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z659 109),Z4266,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u12 Z1432 12),Z5383,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2315 109),(R (R Z6821 u31 31) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),(R Z7513 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z985 u87 87),Z4484,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5595,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3260 u128 128),(R (R Z7663 u31 31) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1154 23),(R Z4705 u112 112),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1967,(R Z5780 u112 112),Z1967,Z1967⟩,⟨Z2763,(R Z7307 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u72 Z386 72),Z3874,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1355,(R Z5287 u112 112),Z1355,Z1355⟩,⟨(R u106 Z2199 106),(R Z6413 u30 30),(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨(R u49 Z2902 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z764,Z4324,Z764,Z764⟩,⟨(R Z1464 u76 76),(R Z5438 u112 112),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6887,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3093,(R (R Z7563 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z1002,Z4553,Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R Z5627 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7108 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3373,(R (R Z7696 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3722,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1219,Z5199,Z1219,Z1219⟩,⟨Z1992,Z5816,Z1992,Z1992⟩,⟨Z2782,(R Z7329 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z449 65),Z4190,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,Z5315,Z1392,Z1392⟩,⟨(R u43 Z2222 43),(R (R Z6649 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2971 u42 42),(R Z7436 u31 31),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1571 u78 78),Z5470,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2505 49),Z6942,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3134 109),(R Z7598 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1029,Z4578,Z1029,Z1029⟩,⟨Z1847,Z5649,Z1847,Z1847⟩,⟨Z2661,Z7167,Z2661,Z2661⟩,⟨Z3463,(R Z7743 u31 31),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3561,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1098,Z4620,Z1098,Z1098⟩,⟨Z1882,Z5692,Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z7238,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1316,Z5240,Z1316,Z1316⟩,⟨Z2049,Z5870,Z2049,Z2049⟩,⟨Z2834,(R Z7358 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z559 u76 76),(R Z4235 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1420,Z5359,Z1420,Z1420⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6781 u88 88),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u43 Z3007 43),(R (R Z7482 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z934,Z4460,Z934,Z934⟩,⟨Z1663,Z5503,Z1663,Z1663⟩,⟨(R u49 Z2527 49),Z6997,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3209,(R (R Z7644 u31 31) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R (R Z7848 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1138,(R Z4693 u112 112),Z1138,Z1138⟩,⟨(R u109 Z1931 109),Z5759,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2737,(R (R Z7282 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u23 Z319 23),Z3847,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1343,Z5269,Z1343,Z1343⟩,⟨(R u72 Z2082 72),(R (R Z6264 u16 16) u31 31),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2864 u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4288,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1443,Z5394,Z1443,Z1443⟩,⟨(R u109 Z2320 109),Z6842,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,Z7525,Z3054,Z3054⟩⟩,⟨⟨Z990,(R Z4494 u112 112),Z990,Z990⟩,⟨(R Z1755 u42 42),Z5609,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2575,(R (R Z7059 u16 16) u30 30),Z2575,Z2575⟩,⟨Z3317,(R Z7667 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1161 23),Z4712,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1976,Z5784,Z1976,Z1976⟩,⟨Z2770,(R (R Z7312 u16 16) u31 31),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z394 72),Z3878,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨(R u106 (R Z2204 u105 105) 106),(R (R Z6461 u31 31) u88 88),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨(R u113 Z2934 113),Z7419,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z774,Z4332,Z774,Z774⟩,⟨(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31),Z5444,(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6909 u31 31),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3101 u128 128),(R (R Z7570 u31 31) u88 88),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1006,Z4557,Z1006,Z1006⟩,⟨(R u107 Z1815 107),Z5631,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2636,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2636,Z2636⟩,⟨Z3432,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3739,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1266 29),Z5206,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1996,(R Z5831 u112 112),Z1996,Z1996⟩,⟨Z2786,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4201,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1400,Z5320,Z1400,Z1400⟩,⟨(R u107 Z2227 107),(R (R Z6697 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u106 Z2978 106),(R Z7445 u31 31),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z901,Z4424,Z901,Z901⟩,⟨Z1617,Z5474,Z1617,Z1617⟩,⟨(R u113 Z2509 113),Z6960,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3145 109),(R Z7602 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1036 u88 88),Z4584,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1856,Z5663,Z1856,Z1856⟩,⟨Z2665,(R Z7182 u16 16),Z2665,Z2665⟩,⟨Z3489,Z7755,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3508,(R (R Z7767 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1042,Z4592,Z1042,Z1042⟩,⟨Z1863,Z5670,Z1863,Z1863⟩,⟨Z2670,Z7196,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1290,Z5213,Z1290,Z1290⟩,⟨Z2021,(R Z5844 u112 112),Z2021,Z2021⟩,⟨Z2801,(R (R Z7339 u16 16) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z512,Z4207,Z512,Z512⟩,⟨Z1409,Z5326,Z1409,Z1409⟩,⟨(R u107 Z2236 107),Z6738,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2985,(R Z7454 u30 30),Z2985,Z2985⟩⟩,⟨⟨Z920,Z4435,Z920,Z920⟩,⟨(R (R Z1624 u87 87) u93 93),Z5481,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2514 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3183 u30 30),(R Z7610 u31 31),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R (R (R Z7814 u31 31) u64 64) u128 128),Z35⟩,⟨Z1107,(R Z4632 u112 112),Z1107,Z1107⟩,⟨Z1888,Z5702,Z1888,Z1888⟩,⟨(R u113 Z2712 113),(R Z7248 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3813,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1327,Z5246,Z1327,Z1327⟩,⟨Z2055,Z6033,Z2055,Z2055⟩,⟨(R Z2839 u87 87),(R (R Z7366 u16 16) u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4246,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1425 12),Z5375,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2300 45),(R Z6794 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3019 43),(R Z7502 u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u23 Z955 23),Z4467,(R u23 Z955 23),(R u23 Z955 23)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5508,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2532 49),(R Z7014 u31 31),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3236 u31 31) u64 64),(R (R (R Z7652 u30 30) u31 31) u88 88),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),(R Z4698 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1955,Z5765,Z1955,Z1955⟩,⟨Z2748,(R Z7297 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z333 72),Z3860,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1348,Z5275,Z1348,Z1348⟩,⟨(R u72 Z2094 72),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2878,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4304,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1452,(R Z5411 u112 112),Z1452,Z1452⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z6851 u30 30),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R Z3074 u64 64),(R Z7537 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z995,Z4499,Z995,Z995⟩,⟨(R u106 Z1771 106),Z5615,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2603 113),(R Z7065 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3328,(R Z7682 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1203 23),Z4728,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1985,Z5795,Z1985,Z1985⟩,⟨Z2775,(R Z7322 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3883,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R Z1383 u31 31),Z5307,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2213 43),(R Z6537 u31 31),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2950,(R Z7427 u88 88),Z2950,Z2950⟩⟩,⟨⟨Z830,(R Z4351 u112 112),Z830,Z830⟩,⟨Z1558,Z5452,Z1558,Z1558⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6920 u16 16) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3108 45),Z7584,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1014,(R Z4570 u112 112),Z1014,Z1014⟩,⟨(R u107 Z1830 107),Z5637,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2647,(R (R Z7136 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3452,(R (R Z7732 u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4603 u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1869,Z5679,Z1869,Z1869⟩,⟨Z2674,(R Z7215 u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1305 u93 93),Z5219,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2038,(R Z5863 u112 112),Z2038,Z2038⟩,⟨Z2815,(R (R Z7345 u16 16) u31 31),Z2815,Z2815⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4216,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1413,(R Z5347 u112 112),Z1413,Z1413⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6769 u16 16),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u106 Z2989 106),(R Z7458 u30 30),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z924,(R Z4449 u112 112),Z924,Z924⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R Z5489 u112 112),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6974 u31 31) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3201,(R (R Z7629 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R (R Z7829 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z1119 u30 30),Z4644,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u45 Z1898 45),Z5706,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),(R (R Z7257 u30 30) u31 31),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3826,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1334,Z5251,Z1334,Z1334⟩,⟨Z2063,(R Z6133 u30 30),Z2063,Z2063⟩,⟨Z2847,(R (R Z7373 u16 16) u31 31),Z2847,Z2847⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4256,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1429 12),Z5380,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2309 45),(R Z6809 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3035 107),(R Z7508 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z971,Z4478,Z971,Z971⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5591,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3252,(R (R Z7657 u30 30) u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨(R u23 Z1149 23),(R Z4702 u112 112),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1964,Z5771,Z1964,Z1964⟩,⟨Z2756,(R Z7302 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u72 Z381 72),Z3866,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1352,Z5282,Z1352,Z1352⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6369 u31 31),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7402 u30 30),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z756,Z4318,Z756,Z756⟩,⟨Z1461,Z5417,Z1461,Z1461⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3078 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z999,Z4506,Z999,Z999⟩,⟨(R u106 Z1777 106),Z5623,(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨(R u113 Z2613 113),(R Z7073 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3353,(R Z7688 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3690,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u23 Z1210 23),Z5195,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1989,(R Z5810 u112 112),Z1989,Z1989⟩,⟨Z2779,(R Z7326 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z3934,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5311,Z1387,Z1387⟩,⟨(R u43 Z2218 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2961,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4362,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5466,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6934 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7593,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1023,Z4574,Z1023,Z1023⟩,⟨Z1841,(R Z5646 u112 112),Z1841,Z1841⟩,⟨Z2654,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2654,Z2654⟩,⟨Z3458,(R Z7739 u30 30),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,(R Z7782 u30 30),(R u65 Z26 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4614,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1877,(R Z5688 u112 112),Z1877,Z1877⟩,⟨Z2678,(R Z7232 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1310,Z5237,Z1310,Z1310⟩,⟨Z2046,(R Z5867 u112 112),Z2046,Z2046⟩,⟨Z2821,(R (R Z7354 u16 16) u31 31),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z556 107),Z4228,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1417,Z5353,Z1417,Z1417⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2994,(R (R (R Z7467 u31 31) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z931,Z4454,Z931,Z931⟩,⟨Z1652,(R Z5500 u112 112),Z1652,Z1652⟩,⟨(R u49 Z2524 49),Z6988,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3206 u128 128),(R Z7639 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R Z7841 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1129,Z4666,Z1129,Z1129⟩,⟨(R u109 Z1924 109),(R Z5756 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,(R Z7268 u31 31),Z2731,Z2731⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨Z1339,Z5256,Z1339,Z1339⟩,⟨Z2078,(R Z6253 u16 16),Z2078,Z2078⟩,⟨Z2856,(R Z7383 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4274,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u12 Z1433 12),(R Z5385 u112 112),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2316 109),(R Z6824 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3044 107),(R Z7514 u31 31),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z986,Z4486,Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5596,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7053 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3261 u128 128),(R (R Z7664 u31 31) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1155 23),(R Z4706 u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1969,(R Z5781 u112 112),Z1969,Z1969⟩,⟨Z2764,(R (R Z7308 u16 16) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z388 72),Z3875,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1356,Z5289,Z1356,Z1356⟩,⟨(R u106 Z2201 106),(R Z6416 u30 30),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u113 Z2921 113),(R Z7411 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z767,Z4329,Z767,Z767⟩,⟨(R Z1465 u76 76),Z5440,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6898,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3098,(R Z7567 u88 88),Z3098,Z3098⟩⟩,⟨⟨Z1003,Z4554,Z1003,Z1003⟩,⟨(R u43 Z1801 43),Z5628,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2626,(R (R Z7109 u30 30) u88 88),Z2626,Z2626⟩,⟨Z3375,(R (R Z7697 u30 30) u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3724,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1227 u8 8),(R Z5203 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1993,(R Z5828 u112 112),Z1993,Z1993⟩,⟨Z2783,(R Z7330 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R Z455 u105 105),Z4191,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1394,Z5317,Z1394,Z1394⟩,⟨(R u43 Z2223 43),Z6665,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2973,Z7442,Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4367,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5471,Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3137 109),(R Z7599 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1030,Z4579,Z1030,Z1030⟩,⟨Z1849,Z5650,Z1849,Z1849⟩,⟨Z2662,(R Z7175 u16 16),Z2662,Z2662⟩,⟨Z3464,(R Z7744 u31 31),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3564,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1099,Z4624,Z1099,Z1099⟩,⟨Z1884,(R Z5698 u112 112),Z1884,Z1884⟩,⟨(R u49 Z2687 49),(R Z7239 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3800,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1317,(R Z5242 u112 112),Z1317,Z1317⟩,⟨Z2050,Z5871,Z2050,Z2050⟩,⟨(R Z2835 u87 87),(R Z7359 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4236 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1421 12),Z5360,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6783,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u43 Z3009 43),(R (R Z7485 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z936,Z4462,Z936,Z936⟩,⟨(R Z1672 u88 88),Z5504,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3210 u128 128),(R Z7646 u88 88),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R (R Z7850 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1139,(R Z4694 u112 112),Z1139,Z1139⟩,⟨Z1939,Z5760,Z1939,Z1939⟩,⟨Z2738,(R (R Z7289 u64 64) u128 128),Z2738,Z2738⟩⟩,⟨⟨(R u23 Z320 23),Z3849,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1344,Z5270,Z1344,Z1344⟩,⟨(R u72 Z2085 72),(R Z6265 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2865 u64 64),(R Z7388 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4293 u112 112),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1444,Z5396,Z1444,Z1444⟩,⟨(R u109 Z2321 109),Z6843,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3056,Z7526,Z3056,Z3056⟩⟩,⟨⟨Z991,(R Z4495 u112 112),Z991,Z991⟩,⟨(R Z1756 u42 42),Z5610,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u49 Z2576 49),(R (R Z7060 u16 16) u31 31),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,(R Z7673 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1164 23),Z4716,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1979,Z5785,Z1979,Z1979⟩,⟨Z2771,(R Z7317 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z397 72),Z3879,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1360,(R Z5303 u112 112),Z1360,Z1360⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R Z6463 u31 31) u88 88),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R u113 Z2937 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z775,Z4340,Z775,Z775⟩,⟨(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31),Z5446,(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6913,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3102,(R Z7572 u88 88),Z3102,Z3102⟩⟩,⟨⟨Z1007,Z4558,Z1007,Z1007⟩,⟨(R u107 Z1818 107),(R Z5633 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2637,(R Z7119 u30 30),Z2637,Z2637⟩,⟨Z3433,(R Z7708 u31 31),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3741,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1267 29),Z5207,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2008,Z5834,Z2008,Z2008⟩,⟨Z2787,(R (R (R Z7335 u16 16) u31 31) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4202,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1403,(R Z5322 u112 112),Z1403,Z1403⟩,⟨(R u107 Z2228 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2979,Z7448,Z2979,Z2979⟩⟩,⟨⟨Z904,Z4430,Z904,Z904⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5476 u112 112),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2510 113),Z6961,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z1037 u88 88),Z4585,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1858,Z5664,Z1858,Z1858⟩,⟨Z2666,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2666,Z2666⟩,⟨Z3491,(R (R Z7758 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R (R Z7768 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4596,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1864,Z5671,Z1864,Z1864⟩,⟨Z2671,Z7200,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1301 u93 93),Z5214,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2022,(R Z5845 u112 112),Z2022,Z2022⟩,⟨(R u23 Z2802 23),(R (R Z7340 u16 16) u88 88),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4208,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1410,Z5340,Z1410,Z1410⟩,⟨(R u107 Z2238 107),(R Z6740 u31 31),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u106 Z2986 106),(R Z7455 u30 30),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z921,Z4436,Z921,Z921⟩,⟨Z1625,(R Z5483 u112 112),Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z6971 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7611 u31 31) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R (R (R Z7816 u31 31) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1108,Z4636,Z1108,Z1108⟩,⟨Z1889,Z5703,Z1889,Z1889⟩,⟨(R u113 Z2713 113),Z7251,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3816,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1328 u30 30),Z5248,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2057,(R Z6072 u31 31),Z2057,Z2057⟩,⟨Z2840,(R (R Z7367 u16 16) u30 30),Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4248,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1426,(R Z5377 u112 112),Z1426,Z1426⟩,⟨(R u45 Z2304 45),Z6796,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u107 Z3028 107),(R (R Z7503 u30 30) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z956,Z4468,Z956,Z956⟩,⟨(R (R Z1677 u88 88) u128 128),Z5588,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2549 113),(R (R (R Z7015 u31 31) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3237 u31 31),(R (R Z7653 u30 30) u88 88),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),(R Z4699 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z5767,Z1956,Z1956⟩,⟨Z2749,(R (R Z7298 u16 16) u30 30),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z335 72),Z3861,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1349,Z5276,Z1349,Z1349⟩,⟨(R Z2096 u112 112),(R Z6316 u30 30),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2887 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4308,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1454,Z5412,Z1454,Z1454⟩,⟨Z2329,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z996,Z4500,Z996,Z996⟩,⟨(R u106 Z1772 106),Z5616,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2604 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3337,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z139,Z139⟩,⟨(R u23 Z1205 23),Z4730,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1986,(R Z5807 u112 112),Z1986,Z1986⟩,⟨Z2776,(R (R Z7323 u16 16) u30 30),Z2776,Z2776⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3884,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1384,Z5308,Z1384,Z1384⟩,⟨(R u43 Z2214 43),Z6545,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2953,(R Z7428 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4352 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1560,Z5453,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3113 45),(R Z7588 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1017,(R Z4571 u112 112),Z1017,Z1017⟩,⟨Z1833,(R Z5643 u112 112),Z1833,Z1833⟩,⟨Z2648,(R (R Z7137 u30 30) u31 31),Z2648,Z2648⟩,⟨Z3454,(R (R Z7733 u30 30) u31 31),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R Z7776 u30 30),(R u65 Z23 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4604 u112 112),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1873,(R Z5682 u112 112),Z1873,Z1873⟩,⟨Z2675,(R Z7219 u31 31),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1306 u93 93),Z5220,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2041,(R Z5864 u112 112),Z2041,Z2041⟩,⟨Z2816,(R Z7350 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z531 43),Z4220,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1414,Z5349,Z1414,Z1414⟩,⟨Z2242,(R (R Z6771 u16 16) u31 31),Z2242,Z2242⟩,⟨Z2990,(R Z7459 u30 30),Z2990,Z2990⟩⟩,⟨⟨Z926,(R Z4450 u112 112),Z926,Z926⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z5491,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6978 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3202,(R (R Z7631 u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,Z7834,(R u1 Z40 1)⟩,⟨Z1126,Z4648,Z1126,Z1126⟩,⟨(R u45 Z1905 45),Z5707,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),(R Z7260 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3828,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1335,(R Z5253 u112 112),Z1335,Z1335⟩,⟨Z2066,Z6209,Z2066,Z2066⟩,⟨Z2850,(R (R Z7374 u16 16) u31 31),Z2850,Z2850⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4262,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1430 12),Z5381,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6819 u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z983 u87 87),Z4480,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5593 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3255,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u23 Z1151 23),(R Z4703 u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1965,Z5773,Z1965,Z1965⟩,⟨Z2757,(R Z7303 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z383 72),Z3868,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1353,Z5283,Z1353,Z1353⟩,⟨(R u106 Z2196 106),(R (R Z6397 u64 64) u128 128),(R u106 Z2196 106),(R u106 Z2196 106)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7405,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z758,Z4320,Z758,Z758⟩,⟨(R Z1462 u76 76),Z5431,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2337 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3080,(R (R Z7560 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z1000,Z4508,Z1000,Z1000⟩,⟨Z1780,Z5624,Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3357,(R Z7689 u31 31),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3716,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1214,Z5196,Z1214,Z1214⟩,⟨Z1990,Z5811,Z1990,Z1990⟩,⟨Z2780,(R Z7327 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z437 65),(R Z3955 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,Z5312,Z1388,Z1388⟩,⟨(R u43 Z2219 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2964,Z7434,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4364,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5468 u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6937 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7596 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1024,Z4576,Z1024,Z1024⟩,⟨Z1843,Z5647,Z1843,Z1843⟩,⟨Z2659,(R Z7149 u31 31),Z2659,Z2659⟩,⟨Z3460,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1095,Z4616,Z1095,Z1095⟩,⟨Z1879,Z5689,Z1879,Z1879⟩,⟨Z2679,(R Z7234 u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1311,Z5238,Z1311,Z1311⟩,⟨Z2047,(R Z5868 u112 112),Z2047,Z2047⟩,⟨Z2827,(R Z7356 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z557 107),(R Z4233 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1418,Z5354,Z1418,Z1418⟩,⟨(R u43 Z2250 43),Z6779,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,Z7474,Z2999,Z2999⟩⟩,⟨⟨Z932,Z4456,Z932,Z932⟩,⟨Z1654,(R Z5501 u112 112),Z1654,Z1654⟩,⟨(R u49 Z2525 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3207 u128 128),(R (R (R Z7642 u64 64) u88 88) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R (R Z7845 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1130,Z4668,Z1130,Z1130⟩,⟨(R u109 Z1925 109),Z5757,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R (R (R Z7271 u31 31) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z314 23),Z3842,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1341,Z5257,Z1341,Z1341⟩,⟨(R u72 Z2079 72),(R (R Z6261 u16 16) u31 31),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2859,(R Z7384 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4276,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1440,Z5389,Z1440,Z1440⟩,⟨(R u109 Z2317 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3045 107),(R Z7522 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4488,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,Z5597,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z7055 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3262 u128 128),(R (R Z7665 u31 31) u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3654,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1158 23),(R Z4707 u112 112),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1970,(R Z5782 u112 112),Z1970,Z1970⟩,⟨Z2768,(R Z7310 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z390 72),Z3876,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1357,Z5290,Z1357,Z1357⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R Z6457 u30 30) u88 88),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨(R u113 Z2924 113),(R Z7414 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z772,Z4330,Z772,Z772⟩,⟨(R u29 Z1484 29),Z5441,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6904,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3099 u128 128),(R Z7568 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1004,Z4555,Z1004,Z1004⟩,⟨(R u43 Z1804 43),Z5629,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2628,(R (R Z7110 u31 31) u88 88),Z2628,Z2628⟩,⟨Z3378,(R Z7702 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3733,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1254,Z5204,Z1254,Z1254⟩,⟨Z1994,(R Z5829 u112 112),Z1994,Z1994⟩,⟨Z2784,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨Z1395,Z5318,Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R (R Z6669 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u106 Z2975 106),(R (R Z7443 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z883,Z4368,Z883,Z883⟩,⟨Z1605,Z5472,Z1605,Z1605⟩,⟨(R u113 Z2507 113),Z6956,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3139 109),(R Z7600 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1031,Z4580,Z1031,Z1031⟩,⟨Z1850,Z5651,Z1850,Z1850⟩,⟨Z2663,(R (R Z7176 u16 16) u88 88),Z2663,Z2663⟩,⟨Z3465,(R (R (R Z7747 u31 31) u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1101,(R Z4629 u112 112),Z1101,Z1101⟩,⟨Z1885,(R Z5699 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z7240 u31 31),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3803,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1321,Z5243,Z1321,Z1321⟩,⟨Z2051,Z5872,Z2051,Z2051⟩,⟨(R Z2836 u87 87),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u12 Z568 12),Z4240,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1422,Z5362,Z1422,Z1422⟩,⟨(R u107 (R u106 Z2271 106) 107),(R Z6784 u30 30),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u43 Z3011 43),(R (R Z7488 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u23 Z941 23),Z4464,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5505,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u49 Z2529 49),(R Z7005 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3211,(R Z7647 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R (R Z7851 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1140,(R Z4695 u112 112),Z1140,Z1140⟩,⟨Z1943,Z5761,Z1943,Z1943⟩,⟨Z2742,(R (R Z7292 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u72 Z328 72),Z3854,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1345,(R Z5272 u112 112),Z1345,Z1345⟩,⟨Z2087,(R Z6267 u16 16),Z2087,Z2087⟩,⟨Z2867,(R Z7389 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R Z4294 u112 112),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1446,(R Z5408 u112 112),Z1446,Z1446⟩,⟨(R u109 Z2325 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,(R (R Z7530 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z992,(R Z4496 u112 112),Z992,Z992⟩,⟨(R u106 Z1768 106),(R Z5612 u112 112),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u49 Z2578 49),(R Z7061 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3321,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1167 23),Z4720,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1981,Z5786,Z1981,Z1981⟩,⟨Z2772,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3880,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1362,(R Z5304 u112 112),Z1362,Z1362⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z6469 u88 88),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨(R Z2942 u105 105),(R Z7424 u88 88),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z776,Z4344,Z776,Z776⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R Z5449 u112 112),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6916 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3103 u128 128),(R Z7574 u88 88),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1008,Z4560,Z1008,Z1008⟩,⟨(R u107 Z1819 107),Z5634,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2642,(R Z7128 u30 30),Z2642,Z2642⟩,⟨Z3434,(R (R (R Z7711 u31 31) u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3756,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1278,Z5209,Z1278,Z1278⟩,⟨Z2017,Z5836,Z2017,Z2017⟩,⟨Z2795,(R (R Z7336 u16 16) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u106 Z495 106),Z4203,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1404,Z5323,Z1404,Z1404⟩,⟨(R u107 Z2229 107),Z6721,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u106 Z2982 106),Z7451,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z906,Z4431,Z906,Z906⟩,⟨(R (R Z1620 u87 87) u93 93),Z5478,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2511 113),(R Z6962 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7606 u31 31),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z1038 u88 88),Z4586,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1859,(R Z5667 u112 112),Z1859,Z1859⟩,⟨Z2667,Z7191,Z2667,Z2667⟩,⟨Z3495,Z7759,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3514,(R (R Z7771 u30 30) u31 31),(R u65 Z20 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R Z4601 u112 112),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1866,(R Z5675 u112 112),Z1866,Z1866⟩,⟨Z2672,(R (R Z7201 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1302 u93 93),(R Z5217 u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2025,(R Z5846 u112 112),Z2025,Z2025⟩,⟨Z2804,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4214,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1411,Z5342,Z1411,Z1411⟩,⟨(R u107 Z2239 107),(R Z6766 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2987,(R Z7456 u30 30),Z2987,Z2987⟩⟩,⟨⟨Z922,Z4440,Z922,Z922⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z5485,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2516 113),(R Z6972 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3189,(R (R Z7622 u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R (R (R Z7817 u31 31) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1111,Z4640,Z1111,Z1111⟩,⟨Z1890,Z5704,Z1890,Z1890⟩,⟨(R u113 Z2714 113),Z7255,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3817,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1330 u30 30),Z5249,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2060,Z6117,Z2060,Z2060⟩,⟨Z2841,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4252,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1427 12),Z5378,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2306 45),Z6801,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3031 107),(R Z7506 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z960,Z4474,Z960,Z960⟩,⟨Z1678,Z5589,Z1678,Z1678⟩,⟨(R u113 Z2550 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3248,(R (R Z7655 u30 30) u88 88),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z4700 u112 112),Z1146,Z1146⟩,⟨Z1959,(R Z5769 u112 112),Z1959,Z1959⟩,⟨Z2750,(R (R Z7299 u16 16) u31 31),Z2750,Z2750⟩⟩,⟨⟨(R Z352 u87 87),Z3863,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1350,(R Z5280 u112 112),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6320 u31 31),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7399 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4310,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1457,Z5415,Z1457,Z1457⟩,⟨(R u45 Z2331 45),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3076,(R (R (R Z7545 u31 31) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z997,Z4502,Z997,Z997⟩,⟨(R u106 Z1774 106),(R Z5620 u112 112),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2605 113),Z7069,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3351,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z141,Z141⟩,⟨(R u23 Z1206 23),Z4732,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1987,(R Z5808 u112 112),Z1987,Z1987⟩,⟨Z2777,(R (R Z7324 u16 16) u31 31),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1385 u31 31),Z5309,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2216 43),(R (R Z6565 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2957,(R Z7429 u88 88),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4358,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1563,Z5464,Z1563,Z1563⟩,⟨(R Z2456 u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7589 u31 31),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1018,(R Z4572 u112 112),Z1018,Z1018⟩,⟨Z1837,(R Z5644 u112 112),Z1837,Z1837⟩,⟨Z2651,(R Z7140 u30 30),Z2651,Z2651⟩,⟨Z3455,(R Z7735 u30 30),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R Z7777 u30 30),(R u65 Z24 65)⟩,⟨(R Z1091 u87 87),Z4608,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1875,Z5683,Z1875,Z1875⟩,⟨Z2676,Z7223,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨Z2043,(R Z5865 u112 112),Z2043,Z2043⟩,⟨Z2818,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z551 107),Z4221,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1415,Z5350,Z1415,Z1415⟩,⟨(R u43 Z2247 43),(R Z6772 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u106 Z2991 106),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z927,(R Z4451 u112 112),Z927,Z927⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5493,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2521 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3204,(R Z7633 u88 88),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R (R Z7836 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1127,(R Z4656 u112 112),Z1127,Z1127⟩,⟨Z1913,Z5753,Z1913,Z1913⟩,⟨(R u113 Z2725 113),(R Z7263 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3829,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1336,Z5254,Z1336,Z1336⟩,⟨(R Z2075 u8 8),(R (R Z6245 u16 16) u88 88),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2852,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z657 109),Z4264,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1431,Z5382,Z1431,Z1431⟩,⟨(R u109 Z2313 109),(R (R Z6820 u30 30) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3041 107),Z7512,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z984 u87 87),Z4482,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5594,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3258 u128 128),(R (R Z7661 u31 31) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1152 23),(R Z4704 u112 112),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1966,(R Z5779 u112 112),Z1966,Z1966⟩,⟨Z2762,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z384 72),Z3873,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1354,Z5284,Z1354,Z1354⟩,⟨(R u106 Z2197 106),(R Z6401 u88 88),(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7406,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z762,Z4322,Z762,Z762⟩,⟨(R Z1463 u76 76),Z5433,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6880 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3087,Z7561,Z3087,Z3087⟩⟩,⟨⟨Z1001,Z4512,Z1001,Z1001⟩,⟨Z1784,Z5625,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z7098 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3359,Z7695,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3719,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1216,Z5198,Z1216,Z1216⟩,⟨Z1991,Z5815,Z1991,Z1991⟩,⟨Z2781,(R Z7328 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z440 65),Z4189,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5314,Z1391,Z1391⟩,⟨(R u43 Z2220 43),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨(R Z2970 u42 42),(R Z7435 u30 30),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4365,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5469,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2490 49),(R Z6938 u31 31),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7597 u30 30) u31 31),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1025,Z4577,Z1025,Z1025⟩,⟨Z1844,Z5648,Z1844,Z1844⟩,⟨Z2660,Z7164,Z2660,Z2660⟩,⟨Z3462,(R Z7741 u31 31),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1096,Z4618,Z1096,Z1096⟩,⟨Z1880,Z5690,Z1880,Z1880⟩,⟨Z2680,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z244,Z3795,Z244,Z244⟩,⟨Z1315,Z5239,Z1315,Z1315⟩,⟨Z2048,Z5869,Z2048,Z2048⟩,⟨Z2830,(R Z7357 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z558 107),(R Z4234 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u12 Z1419 12),(R Z5358 u112 112),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6780,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u43 Z3005 43),(R (R Z7478 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z933,Z4458,Z933,Z933⟩,⟨Z1657,(R Z5502 u112 112),Z1657,Z1657⟩,⟨(R u49 Z2526 49),(R Z6993 u31 31),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3208 u128 128),(R (R Z7643 u30 30) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R (R Z7847 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1131,Z4672,Z1131,Z1131⟩,⟨(R u109 Z1930 109),Z5758,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2736,Z7281,Z2736,Z2736⟩⟩,⟨⟨(R u23 Z317 23),Z3843,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1342,Z5268,Z1342,Z1342⟩,⟨Z2081,(R (R Z6263 u16 16) u31 31),Z2081,Z2081⟩,⟨(R Z2861 u64 64),(R Z7385 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4284,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1441,(R Z5392 u112 112),Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R Z6839 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R Z7523 u31 31),Z3052,Z3052⟩⟩,⟨⟨Z989,(R Z4493 u112 112),Z989,Z989⟩,⟨Z1754,Z5608,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3263,(R (R (R (R Z7666 u31 31) u64 64) u88 88) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1160 23),(R Z4708 u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1975,Z5783,Z1975,Z1975⟩,⟨Z2769,(R (R Z7311 u16 16) u30 30),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z392 72),Z3877,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1358,Z5295,Z1358,Z1358⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R Z6460 u30 30) u88 88),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R u113 Z2928 113),(R Z7415 u31 31),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z773,Z4331,Z773,Z773⟩,⟨(R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31),Z5442,(R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31)⟩,⟨(R u109 Z2363 109),(R Z6905 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3100 u128 128),(R (R Z7569 u30 30) u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1005,Z4556,Z1005,Z1005⟩,⟨Z1807,Z5630,Z1807,Z1807⟩,⟨Z2633,(R Z7114 u88 88),Z2633,Z2633⟩,⟨Z3405,(R Z7703 u30 30),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3735,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1255 29),Z5205,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1995,(R Z5830 u112 112),Z1995,Z1995⟩,⟨Z2785,(R (R Z7333 u16 16) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4196,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1397,Z5319,Z1397,Z1397⟩,⟨(R u43 Z2225 43),Z6677,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2976,(R Z7444 u30 30),Z2976,Z2976⟩⟩,⟨⟨Z894,Z4422,Z894,Z894⟩,⟨Z1608,Z5473,Z1608,Z1608⟩,⟨(R u113 Z2508 113),(R Z6959 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3143 109),(R Z7601 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1035,Z4582,Z1035,Z1035⟩,⟨Z1853,Z5652,Z1853,Z1853⟩,⟨Z2664,(R (R Z7179 u16 16) u30 30),Z2664,Z2664⟩,⟨Z3467,Z7754,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R (R (R Z7811 u31 31) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1102,(R Z4630 u112 112),Z1102,Z1102⟩,⟨Z1886,(R Z5700 u112 112),Z1886,Z1886⟩,⟨Z2705,Z7246,Z2705,Z2705⟩⟩,⟨⟨(R u14 Z264 14),Z3810,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1322,Z5244,Z1322,Z1322⟩,⟨Z2052,(R Z5965 u16 16),Z2052,Z2052⟩,⟨(R Z2837 u87 87),(R (R (R Z7362 u16 16) u30 30) u31 31),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u12 Z573 12),Z4242,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1423 12),Z5373,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2276 107),Z6788,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3016 43),(R Z7489 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u23 Z953 23),Z4465,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1674 u128 128),Z5506,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2530 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7648 u88 88),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),(R Z4696 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,(R Z5763 u112 112),Z1946,Z1946⟩,⟨Z2745,(R Z7294 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u72 Z330 72),Z3858,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1346,Z5273,Z1346,Z1346⟩,⟨(R u72 Z2088 72),(R Z6269 u16 16),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2869,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4295 u112 112),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1448,(R Z5409 u112 112),Z1448,Z1448⟩,⟨(R u109 Z2326 109),(R Z6849 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,(R (R Z7531 u30 30) u31 31),Z3067,Z3067⟩⟩,⟨⟨Z993,Z4497,Z993,Z993⟩,⟨Z1769,Z5613,Z1769,Z1769⟩,⟨(R u49 Z2579 49),(R Z7063 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3324,(R Z7679 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u23 Z1169 23) u31 31),Z4724,(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨Z1982,Z5787,Z1982,Z1982⟩,⟨Z2773,(R (R Z7320 u16 16) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3881,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1381 u31 31),(R Z5305 u112 112),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2210 43),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R (R Z7425 u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z811 72),(R Z4349 u112 112),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R u29 (R Z1492 u13 13) 29) u31 31),Z5450,(R (R u29 (R Z1492 u13 13) 29) u31 31),(R (R u29 (R Z1492 u13 13) 29) u31 31)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3104 u128 128),(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1009,Z4564,Z1009,Z1009⟩,⟨(R u107 Z1827 107),Z5635,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,Z7131,Z2645,Z2645⟩,⟨Z3437,(R (R Z7726 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z1283,Z5210,Z1283,Z1283⟩,⟨Z2018,Z5837,Z2018,Z2018⟩,⟨(R u23 Z2796 23),(R (R Z7337 u16 16) u88 88),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u106 Z505 106),Z4205,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1407,Z5324,Z1407,Z1407⟩,⟨(R u107 Z2230 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2983,(R (R Z7452 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z907,Z4432,Z907,Z907⟩,⟨(R Z1621 u93 93),Z5479,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2512 113),(R Z6963 u31 31),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7607 u31 31),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z1040 u88 88),Z4587,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1861,Z5668,Z1861,Z1861⟩,⟨Z2668,Z7192,Z2668,Z2668⟩,⟨Z3496,(R (R Z7762 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40943 ok40943)
