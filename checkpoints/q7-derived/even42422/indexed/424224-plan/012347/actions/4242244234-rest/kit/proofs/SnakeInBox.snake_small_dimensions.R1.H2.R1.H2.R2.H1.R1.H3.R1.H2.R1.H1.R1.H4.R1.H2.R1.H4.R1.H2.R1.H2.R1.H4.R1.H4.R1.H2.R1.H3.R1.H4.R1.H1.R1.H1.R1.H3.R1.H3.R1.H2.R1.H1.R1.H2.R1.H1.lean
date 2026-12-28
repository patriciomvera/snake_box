import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31881 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 37766680) (lf 16798742270020) (lf 3589)) (node (lf 15967659051144) (lf 15416273426456) (lf 15967659051144) (lf 15967659051144)) (node (lf 104011) (lf 7473268886903872) (lf 104011) (lf 104011)) (node (lf 65920747) (lf 17616115622932) (lf 65920747) (lf 65920747))) (node (node (lf 11564235426948) (lf 15415081746462) (lf 11564235426948) (lf 11564235426948)) (node (lf 16380782791822) (lf 6415534129699870) (lf 16380782791822) (lf 16380782791822)) (node (lf 28105872017) (lf 29978816560) (lf 28105872017) (lf 28105872017)) (node (lf 126583) (lf 11704603792422) (lf 126583) (lf 126583))) (node (node (lf 76309) (lf 14595952257100) (lf 76309) (lf 76309)) (node (lf 31748649) (lf 7261747114709032) (lf 31748649) (lf 31748649)) (node (lf 31765065) (lf 25268609032) (lf 31765065) (lf 31765065)) (node (lf 199949) (lf 14317562913840) (lf 199949) (lf 199949))) (node (node (lf 85667) (lf 23391694894) (lf 85667) (lf 85667)) (node (lf 34544647865) (lf 7893829671742510) (lf 34544647865) (lf 34544647865)) (node (lf 124647) (lf 23903887372) (lf 124647) (lf 124647)) (node (lf 213321) (lf 15968199823416) (lf 213321) (lf 213321)))) (node (node (node (lf 83603) (lf 26894737480) (lf 16799288580200) (lf 83603)) (node (lf 6588487181) (lf 15417615608856) (lf 6588487181) (lf 6588487181)) (node (lf 5984586550283113540) (lf 14183087250504) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16317982808236) (lf 6485353923890212) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 13904191757451) (lf 14044990838828) (lf 13904191757451) (lf 13904191757451)) (node (lf 32527697042) (lf 8949358694788126) (lf 32527697042) (lf 32527697042)) (node (lf 108227) (lf 32804532280) (lf 108227) (lf 108227)) (node (lf 13237654827085880) (lf 16243073013798) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 12528190825606) (lf 17484854656096) (lf 12528190825606) (lf 12528190825606)) (node (lf 42160645162) (lf 6415536008748076) (lf 42160645162) (lf 42160645162)) (node (lf 128733) (lf 13081969196040) (lf 128733) (lf 128733)) (node (lf 200993) (lf 31724722224) (lf 200993) (lf 200993))) (node (node (lf 5299825134215644166) (lf 17480554708032) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840189336398889988) (lf 14042158635054) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 26511909) (lf 32797388812) (lf 26511909) (lf 26511909)) (node (lf 218453) (lf 8319479455993912) (lf 218453) (lf 218453)))) (node (node (node (lf 51726981) (lf 26218093592) (lf 51726981) (lf 51726981)) (node (lf 31724755626) (lf 14183613110296) (lf 31724755626) (lf 31724755626)) (node (lf 6020685853485732934) (lf 17482160599116) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17486886587566) (lf 16239836553252) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 27821153931) (lf 26218131502) (lf 27821153931) (lf 27821153931)) (node (lf 25684176563) (lf 7895339352758302) (lf 25684176563) (lf 25684176563)) (node (lf 45651) (lf 34420663912) (lf 45651) (lf 45651)) (node (lf 34560931575) (lf 32793714730) (lf 34560931575) (lf 34560931575))) (node (node (lf 58030741) (lf 11566116261918) (lf 58030741) (lf 58030741)) (node (lf 17062723103) (lf 8949360573836332) (lf 17062723103) (lf 17062723103)) (node (lf 59095765) (lf 17623360262152) (lf 59095765) (lf 59095765)) (node (lf 207147) (lf 16248963387440) (lf 207147) (lf 207147))) (node (node (lf 7661178405) (lf 28491968596) (lf 7661178405) (lf 7661178405)) (node (lf 27038279) (lf 8950049110786102) (lf 27038279) (lf 27038279)) (node (lf 61198023) (lf 34396987406) (lf 61198023) (lf 61198023)) (node (lf 200035) (lf 32800602180) (lf 200035) (lf 200035)))) (node (node (node (lf 6977933276680327) (lf 31491608) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14914706987) (lf 6766965536346142) (lf 14914706987) (lf 14914706987)) (node (lf 8389164117101710) (lf 67216908) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 25303558692912) (lf 32798492708) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 7259957204161670) (lf 15418957791267) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8668436843023510) (lf 7189454224644136) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108231) (lf 16787452209160) (lf 108231) (lf 108231)) (node (lf 34560655552) (lf 8316591358901290) (lf 34560655552) (lf 34560655552))) (node (node (lf 15281266963598) (lf 15415749165096) (lf 15281266963598) (lf 15281266963598)) (node (lf 25683648159) (lf 14041890199596) (lf 25683648159) (lf 25683648159)) (node (lf 34553049809) (lf 14315683858444) (lf 34553049809) (lf 34553049809)) (node (lf 215355) (lf 16380515114034) (lf 215355) (lf 215355))) (node (node (lf 14105727497) (lf 12529507520536) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877871624) (lf 14592988194870) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31332864681) (lf 8314801699702804) (lf 31332864681) (lf 31332864681)) (node (lf 221561) (lf 17618542561342) (lf 221561) (lf 221561))))) (node (node (node (node (lf 69253) (lf 21244167710) (lf 17624181300292) (lf 69253)) (node (lf 12342795) (lf 13217510218776) (lf 12342795) (lf 12342795)) (node (lf 53843595) (lf 14594330372160) (lf 53843595) (lf 53843595)) (node (lf 61707947) (lf 16243068295188) (lf 61707947) (lf 61707947))) (node (node (lf 13766481744518) (lf 11842341328936) (lf 13766481744518) (lf 13766481744518)) (node (lf 12868137) (lf 7259959066123294) (lf 12868137) (lf 12868137)) (node (lf 30253882001) (lf 31703737904) (lf 30253882001) (lf 30253882001)) (node (lf 31780407) (lf 12254360133670) (lf 31780407) (lf 31780407))) (node (node (lf 55913107) (lf 27431596108) (lf 55913107) (lf 55913107)) (node (lf 16257413657) (lf 7262021992618024) (lf 16257413657) (lf 16257413657)) (node (lf 56994505) (lf 16236078456840) (lf 56994505) (lf 56994505)) (node (lf 208141) (lf 25281196080) (lf 208141) (lf 208141))) (node (node (lf 11817509) (lf 14043238668342) (lf 11817509) (lf 11817509)) (node (lf 34410429628) (lf 7190829419495470) (lf 34410429628) (lf 34410429628)) (node (lf 120515) (lf 31165800460) (lf 120515) (lf 120515)) (node (lf 211277) (lf 8175855748545592) (lf 211277) (lf 211277)))) (node (node (node (lf 3412485) (lf 27700043854) (lf 34423820392) (lf 3412485)) (node (lf 14641550861) (lf 14044563013656) (lf 14641550861) (lf 14641550861)) (node (lf 31863445189) (lf 15420037840968) (lf 31863445189) (lf 31863445189)) (node (lf 122479) (lf 6274522567693348) (lf 122479) (lf 122479))) (node (node (lf 9434640309031940) (lf 26217607212) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14961173) (lf 7472302250819614) (lf 14961173) (lf 14961173)) (node (lf 11969020535546948) (lf 67205215) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 66975467) (lf 17618536269862) (lf 66975467) (lf 66975467))) (node (node (lf 7656974857) (lf 22586347544) (lf 7656974857) (lf 7656974857)) (node (lf 50690733) (lf 7259960945171500) (lf 50690733) (lf 50690733)) (node (lf 108187) (lf 32798478344) (lf 108187) (lf 108187)) (node (lf 199973) (lf 15968447265840) (lf 199973) (lf 199973))) (node (node (lf 31050257063) (lf 15420044132424) (lf 31050257063) (lf 31050257063)) (node (lf 27567426181) (lf 14179597589550) (lf 27567426181) (lf 27567426181)) (node (lf 61196965) (lf 64059404) (lf 61196965) (lf 61196965)) (node (lf 218455) (lf 8390123078604856) (lf 218455) (lf 218455)))) (node (node (node (lf 10228231) (lf 26222821400) (lf 10228231) (lf 10228231)) (node (lf 8468586027) (lf 17482160576536) (lf 8468586027) (lf 8468586027)) (node (lf 6020685853350202382) (lf 15420843147342) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 29153897) (lf 8315765919867940) (lf 29153897) (lf 29153897))) (node (node (lf 23529857679) (lf 13770115551286) (lf 23529857679) (lf 23529857679)) (node (lf 25684176551) (lf 7895476791712798) (lf 25684176551) (lf 25684176551)) (node (lf 42567) (lf 34421712492) (lf 42567) (lf 42567)) (node (lf 34560929471) (lf 7330604299346986) (lf 34560929471) (lf 34560929471))) (node (node (lf 57768090) (lf 13215383715870) (lf 57768090) (lf 57768090)) (node (lf 16539167) (lf 7472304129867820) (lf 16539167) (lf 16539167)) (node (lf 113365) (lf 11289867855884) (lf 113365) (lf 113365)) (node (lf 203057) (lf 32811046960) (lf 203057) (lf 203057))) (node (node (lf 6587436553) (lf 34129116280) (lf 6587436553) (lf 6587436553)) (node (lf 52792967) (lf 7895067696074806) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 8316175283941390) (lf 62770855) (lf 62770855)) (node (lf 213361) (lf 16383202090064) (lf 213361) (lf 213361)))) (node (node (node (lf 9808654857) (lf 13423424854046) (lf 9808654857) (lf 9808654857)) (node (lf 32123999911) (lf 7892865451577374) (lf 32123999911) (lf 32123999911)) (node (lf 21274189) (lf 28362956836) (lf 21274189) (lf 21274189)) (node (lf 65923827) (lf 8387371615160356) (lf 65923827) (lf 65923827))) (node (node (lf 28089589385) (lf 25812594752) (lf 28089589385) (lf 28089589385)) (node (lf 14970393) (lf 11842330056744) (lf 14970393) (lf 14970393)) (node (lf 126663) (lf 12941309003784) (lf 126663) (lf 126663)) (node (lf 199939) (lf 17618537318442) (lf 199939) (lf 199939))) (node (node (lf 25443865) (lf 12530067991596) (lf 25443865) (lf 25443865)) (node (lf 13219822918814) (lf 8951009841290284) (lf 13219822918814) (lf 13219822918814)) (node (lf 17622443342032) (lf 32792135692) (lf 17622443342032) (lf 17622443342032)) (node (lf 209815) (lf 16793100385330) (lf 209815) (lf 209815))) (node (node (lf 31317118629) (lf 14178781253656) (lf 31317118629) (lf 31317118629)) (node (lf 28104297097) (lf 17479207809078) (lf 28104297097) (lf 28104297097)) (node (lf 16042568028328) (lf 11702187873300) (lf 16042568028328) (lf 16042568028328)) (node (lf 212349) (lf 8389849006002238) (lf 212349) (lf 212349))))) (node (node (node (node (lf 99973) (lf 26218143790) (lf 16798745415760) (lf 99973)) (node (lf 31587130027) (lf 14591904996376) (lf 31587130027) (lf 31587130027)) (node (lf 105037) (lf 17480549986368) (lf 105037) (lf 105037)) (node (lf 55885) (lf 17617726241812) (lf 55885) (lf 55885))) (node (node (lf 11278859) (lf 22591369256) (lf 11278859) (lf 11278859)) (node (lf 91699) (lf 8948808938970142) (lf 91699) (lf 91699)) (node (lf 15421268400272) (lf 16247773780018) (lf 15421268400272) (lf 15421268400272)) (node (lf 66973427) (lf 34403278886) (lf 66973427) (lf 66973427))) (node (node (lf 8139287) (lf 27700031566) (lf 8139287) (lf 8139287)) (node (lf 25818393768) (lf 8950871865464872) (lf 25818393768) (lf 25818393768)) (node (lf 47691) (lf 6697281033626632) (lf 47691) (lf 47691)) (node (lf 211225) (lf 16242520911920) (lf 211225) (lf 211225))) (node (node (lf 11842341913732) (lf 24465436726) (lf 11842341913732) (lf 11842341913732)) (node (lf 36419) (lf 8950048037044270) (lf 36419) (lf 36419)) (node (lf 100003) (lf 25279620108) (lf 100003) (lf 100003)) (node (lf 213327) (lf 8317005554812984) (lf 213327) (lf 213327)))) (node (node (node (lf 9705989) (lf 37810243) (lf 34423823470) (lf 9705989)) (node (lf 14641547789) (lf 25801293848) (lf 14641547789) (lf 14641547789)) (node (lf 8318658068976836) (lf 7895482965728332) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 33349167) (lf 8315216164049956) (lf 33349167) (lf 33349167))) (node (node (lf 10611334663) (lf 13424771230766) (lf 10611334663) (lf 10611334663)) (node (lf 41353758740) (lf 7191377027829790) (lf 41353758740) (lf 41353758740)) (node (lf 29181184661) (lf 34418293822) (lf 29181184661) (lf 29181184661)) (node (lf 194652) (lf 17623904999462) (lf 194652) (lf 194652))) (node (node (lf 15899) (lf 25807585304) (lf 15899) (lf 15899)) (node (lf 17071663) (lf 8948810818018348) (lf 17071663) (lf 17071663)) (node (lf 8811378329097370) (lf 17618528405512) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 197927) (lf 34409577520) (lf 197927) (lf 197927))) (node (node (lf 31052357287) (lf 14595947276364) (lf 31052357287) (lf 31052357287)) (node (lf 28642216581) (lf 8951422426589230) (lf 28642216581) (lf 28642216581)) (node (lf 64342725) (lf 34414305292) (lf 64342725) (lf 64342725)) (node (lf 207763) (lf 17624178154552) (lf 207763) (lf 207763)))) (node (node (node (lf 39654023) (lf 27431573528) (lf 39654023) (lf 39654023)) (node (lf 6589009423) (lf 17482429013016) (lf 6589009423) (lf 6589009423)) (node (lf 32132931215) (lf 8952252160589908) (lf 32132931215) (lf 32132931215)) (node (lf 29151793) (lf 7331015810904100) (lf 29151793) (lf 29151793))) (node (node (lf 27824823947) (lf 13769707917376) (lf 27824823947) (lf 27824823947)) (node (lf 33200369319) (lf 8951420279105566) (lf 33200369319) (lf 33200369319)) (node (lf 36375) (lf 18266200072) (lf 36375) (lf 36375)) (node (lf 9024756340341950) (lf 7331016616210474) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 8140303) (lf 14589773260830) (lf 8140303) (lf 8140303)) (node (lf 17062194719) (lf 7261747651579948) (lf 17062194719) (lf 17062194719)) (node (lf 65119) (lf 32787933196) (lf 65119) (lf 65119)) (node (lf 214325) (lf 67233840) (lf 214325) (lf 214325))) (node (node (lf 7663276581) (lf 13765120637976) (lf 7663276581) (lf 7663276581)) (node (lf 14114132549) (lf 7895342573983798) (lf 14114132549) (lf 14114132549)) (node (lf 119401) (lf 34409094158) (lf 119401) (lf 119401)) (node (lf 219505) (lf 16386423315560) (lf 219505) (lf 219505)))) (node (node (node (lf 9293627408781828) (lf 13426109218846) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 25681546895) (lf 6767240414255134) (lf 25681546895) (lf 25681546895)) (node (lf 13040392777) (lf 32804522020) (lf 13040392777) (lf 13040392777)) (node (lf 65922739) (lf 17620146364452) (lf 65922739) (lf 65922739))) (node (node (lf 27955371144) (lf 14045667956808) (lf 27955371144) (lf 27955371144)) (node (lf 16257413687) (lf 11979769011240) (lf 16257413687) (lf 16257413687)) (node (lf 111193) (lf 17614233421832) (lf 111193) (lf 111193)) (node (lf 218023) (lf 17623369175082) (lf 218023) (lf 218023))) (node (node (lf 38679886872) (lf 14179335445548) (lf 38679886872) (lf 38679886872)) (node (lf 17480430476446) (lf 15416279744556) (lf 17480430476446) (lf 17480430476446)) (node (lf 54887) (lf 22829618188) (lf 54887) (lf 54887)) (node (lf 217409) (lf 8388198127935538) (lf 217409) (lf 217409))) (node (node (lf 24874666633) (lf 17477328719896) (lf 24874666633) (lf 24874666633)) (node (lf 29180138121) (lf 7895069038252096) (lf 29180138121) (lf 29180138121)) (node (lf 28628555) (lf 12251944214548) (lf 28628555) (lf 28628555)) (node (lf 219517) (lf 16799277570110) (lf 219517) (lf 219517))))) (node (node (node (node (lf 99975) (lf 25812607040) (lf 17623916009552) (lf 99975)) (node (lf 16103487915146) (lf 13218583964696) (lf 16103487915146) (lf 16103487915146)) (node (lf 14651005509) (lf 14045648296008) (lf 14651005509) (lf 14651005509)) (node (lf 31871310509) (lf 17623900280852) (lf 31871310509) (lf 31871310509))) (node (node (lf 44899979) (lf 13217267744812) (lf 44899979) (lf 44899979)) (node (lf 32662972051) (lf 7260508821941278) (lf 32662972051) (lf 32662972051)) (node (lf 42563) (lf 15967641970232) (lf 42563) (lf 42563)) (node (lf 17487962426550) (lf 8175441015762982) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 48049811) (lf 28505337940) (lf 48049811) (lf 48049811)) (node (lf 50426536) (lf 14591109146664) (lf 50426536) (lf 50426536)) (node (lf 12180264743113754) (lf 7331012052807688) (lf 12180264743113754) (lf 12180264743113754)) (node (lf 220441) (lf 25550683184) (lf 220441) (lf 220441))) (node (node (lf 15691169481860) (lf 14182019800128) (lf 15691169481860) (lf 15691169481860)) (node (lf 104131) (lf 8950597792862254) (lf 104131) (lf 104131)) (node (lf 27576901) (lf 34406425612) (lf 27576901) (lf 27576901)) (node (lf 211285) (lf 8317830188539960) (lf 211285) (lf 211285)))) (node (node (node (lf 43324037) (lf 21918923800) (lf 43324037) (lf 43324037)) (node (lf 31859235499) (lf 14595394670616) (lf 31859235499) (lf 31859235499)) (node (lf 16247378252996) (lf 14595940984908) (lf 16247378252996) (lf 16247378252996)) (node (lf 34288291503) (lf 12666410131492) (lf 34288291503) (lf 34288291503))) (node (node (lf 9505146761122822) (lf 14594747181102) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 5586648824694721558) (lf 13765133242398) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8600134121530564) (lf 34415157328) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 26267916754014) (lf 25277521962) (lf 26267916754014) (lf 26267916754014))) (node (node (lf 79499) (lf 28491950104) (lf 79499) (lf 79499)) (node (lf 8740695583) (lf 7260510700989484) (lf 8740695583) (lf 8740695583)) (node (lf 49757) (lf 16795505303560) (lf 49757) (lf 49757)) (node (lf 208167) (lf 34411153456) (lf 208167) (lf 208167))) (node (node (lf 8104935117636742) (lf 15420849438798) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8036632260609156) (lf 7050093003833398) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27577895) (lf 34422184972) (lf 27577895) (lf 27577895)) (node (lf 217441) (lf 32799029310) (lf 217441) (lf 217441)))) (node (node (node (lf 43851399) (lf 30107549720) (lf 43851399) (lf 43851399)) (node (lf 14911036943) (lf 30096277528) (lf 14911036943) (lf 14911036943)) (node (lf 8389164252632262) (lf 29973563404) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 28615217) (lf 17616925126692) (lf 28615217) (lf 28615217))) (node (node (lf 27829018247) (lf 14044563015232) (lf 27829018247) (lf 27829018247)) (node (lf 8668436978558118) (lf 6133923054114856) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 114393) (lf 34395396104) (lf 114393) (lf 114393)) (node (lf 34560918209) (lf 17616926699562) (lf 34560918209) (lf 34560918209))) (node (node (lf 25677346447) (lf 11842336348200) (lf 25677346447) (lf 25677346447)) (node (lf 34276212407) (lf 8950597524426796) (lf 34276212407) (lf 34276212407)) (node (lf 130783) (lf 12254091692044) (lf 130783) (lf 130783)) (node (lf 213303) (lf 16792295075890) (lf 213303) (lf 213303))) (node (node (lf 14107824677) (lf 15414394371096) (lf 14107824677) (lf 14107824677)) (node (lf 14114132489) (lf 7895480012938294) (lf 14114132489) (lf 14114132489)) (node (lf 31773225) (lf 17623898707982) (lf 31773225) (lf 31773225)) (node (lf 214393) (lf 32811087980) (lf 214393) (lf 214393)))) (node (node (node (lf 22720877189) (lf 14044987168798) (lf 22720877189) (lf 22720877189)) (node (lf 13080233331854) (lf 7470927861274654) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105874121) (lf 32804525098) (lf 28105874121) (lf 28105874121)) (node (lf 64349396) (lf 16799270754340) (lf 64349396) (lf 64349396))) (node (node (lf 40708755) (lf 15420057501768) (lf 40708755) (lf 40708755)) (node (lf 17068585) (lf 12529524829224) (lf 17068585) (lf 17068585)) (node (lf 23374361) (lf 11700577260552) (lf 23374361) (lf 23374361)) (node (lf 200969) (lf 34423788586) (lf 200969) (lf 200969))) (node (node (lf 20003) (lf 12530336427054) (lf 20003) (lf 20003)) (node (lf 17068593) (lf 7049404735319086) (lf 17068593) (lf 17068593)) (node (lf 124645) (lf 13079533868044) (lf 124645) (lf 124645)) (node (lf 202053) (lf 17623908145202) (lf 202053) (lf 202053))) (node (node (lf 12667110115464) (lf 13766999693336) (lf 12667110115464) (lf 12667110115464)) (node (lf 8177095005538440) (lf 7473131447949376) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773995) (lf 34398560276) (lf 62773995) (lf 62773995)) (node (lf 213375) (lf 34423798846) (lf 213375) (lf 213375)))))) (node (node (node (node (node (lf 5637) (lf 42803224) (lf 8390124689217604) (lf 5637)) (node (lf 87595) (lf 23116929048) (lf 87595) (lf 87595)) (node (lf 20748875) (lf 7895481355115584) (lf 20748875) (lf 20748875)) (node (lf 62772939) (lf 8316176089247764) (lf 62772939) (lf 62772939))) (node (node (lf 13763258682500) (lf 15419376713758) (lf 13763258682500) (lf 13763258682500)) (node (lf 12869165) (lf 6767377853209630) (lf 12869165) (lf 12869165)) (node (lf 30253883025) (lf 49325616) (lf 30253883025) (lf 30253883025)) (node (lf 31780467) (lf 6274522836128806) (lf 31780467) (lf 31780467))) (node (node (lf 22293011) (lf 14595960645708) (lf 22293011) (lf 22293011)) (node (lf 31748633) (lf 7895065817026600) (lf 31748633) (lf 31748633)) (node (lf 23368217) (lf 13487288901640) (lf 23368217) (lf 23368217)) (node (lf 203021) (lf 16241715602480) (lf 203021) (lf 203021))) (node (node (lf 87715) (lf 17478138788910) (lf 87715) (lf 87715)) (node (lf 34544646841) (lf 12530330135598) (lf 34544646841) (lf 34544646841)) (node (lf 118467) (lf 24710766604) (lf 118467) (lf 118467)) (node (lf 214345) (lf 16243077732408) (lf 214345) (lf 214345)))) (node (node (node (lf 99987) (lf 27418204227) (lf 17623922301032) (lf 99987)) (node (lf 14642600491) (lf 24459111448) (lf 14642600491) (lf 14642600491)) (node (lf 5984586550283113484) (lf 7895894745720904) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 31871047852) (lf 8174203796737060) (lf 31871047852) (lf 31871047852))) (node (node (lf 18422728758276) (lf 15416291016748) (lf 18422728758276) (lf 18422728758276)) (node (lf 14968357) (lf 7050089782607902) (lf 14968357) (lf 14968357)) (node (lf 124627) (lf 34415145016) (lf 124627) (lf 124627)) (node (lf 13237654827085880) (lf 32798493734) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 6565385) (lf 17484863044704) (lf 6565385) (lf 6565385)) (node (lf 42160645146) (lf 6767379732257836) (lf 42160645146) (lf 42160645146)) (node (lf 113307) (lf 14318919786504) (lf 113307) (lf 113307)) (node (lf 203041) (lf 31993158704) (lf 203041) (lf 203041))) (node (node (lf 5299825683971458054) (lf 14045654587464) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5840189336935760900) (lf 8950872670771246) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62247653) (lf 34408001548) (lf 62247653) (lf 62247653)) (node (lf 221525) (lf 8389848200695864) (lf 221525) (lf 221525)))) (node (node (node (lf 13491068014725) (lf 24470383640) (lf 13491068014725) (lf 13491068014725)) (node (lf 31724755620) (lf 14595931543576) (lf 31724755620) (lf 31724755620)) (node (lf 6020121941324106766) (lf 7895895551027278) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16455422287022) (lf 32792141860) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 21378702983) (lf 13218609922102) (lf 21378702983) (lf 21378702983)) (node (lf 24878343847) (lf 14040011151390) (lf 24878343847) (lf 24878343847)) (node (lf 45639) (lf 32811046995) (lf 45639) (lf 45639)) (node (lf 34560931567) (lf 34404327466) (lf 34560931567) (lf 34560931567))) (node (node (lf 49362068) (lf 11840994170910) (lf 49362068) (lf 49362068)) (node (lf 16543279) (lf 7050091661656108) (lf 16543279) (lf 16543279)) (node (lf 59095757) (lf 16799263414280) (lf 59095757) (lf 59095757)) (node (lf 216365) (lf 16386402865200) (lf 216365) (lf 216365))) (node (node (lf 5513169417) (lf 17483239062612) (lf 5513169417) (lf 5513169417)) (node (lf 19172871) (lf 7191380249055286) (lf 19172871) (lf 19172871)) (node (lf 61197991) (lf 12943189632014) (lf 61197991) (lf 61197991)) (node (lf 207203) (lf 34411214916) (lf 207203) (lf 207203)))) (node (node (node (lf 70153) (lf 51179544) (lf 70153) (lf 70153)) (node (lf 14910508559) (lf 7048440515153950) (lf 14910508559) (lf 14910508559)) (node (lf 107089) (lf 67223052) (lf 107089) (lf 107089)) (node (lf 25303290257456) (lf 34409105444) (lf 25303290257456) (lf 25303290257456))) (node (node (lf 7259959083474570) (lf 15418975371328) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 94777) (lf 7259822969346088) (lf 94777) (lf 94777)) (node (lf 126675) (lf 17612085929992) (lf 126675) (lf 126675)) (node (lf 34560655552) (lf 16793098288170) (lf 34560655552) (lf 34560655552))) (node (node (lf 15281266961550) (lf 22586388520) (lf 15281266961550) (lf 15281266961550)) (node (lf 34275684015) (lf 8950872402335788) (lf 34275684015) (lf 34275684015)) (node (lf 9022690991124688) (lf 15964957591564) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 217403) (lf 32798499890) (lf 217403) (lf 217403))) (node (node (lf 14107824649) (lf 13216704909336) (lf 14107824649) (lf 14107824649)) (node (lf 31327621831) (lf 8951423500331062) (lf 31327621831) (lf 31327621831)) (node (lf 31333140680) (lf 16789602846740) (lf 31333140680) (lf 31333140680)) (node (lf 199555) (lf 8317830993846334) (lf 199555) (lf 199555))))) (node (node (node (node (lf 71301) (lf 21918982174) (lf 34423801924) (lf 71301)) (node (lf 28073515) (lf 13767268129816) (lf 28073515) (lf 28073515)) (node (lf 61710027) (lf 8951424842508352) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 32798484500) (lf 121453) (lf 121453))) (node (node (lf 13766481744516) (lf 13426111840296) (lf 13766481744516) (lf 13766481744516)) (node (lf 17064493) (lf 7471065300229150) (lf 17064493) (lf 17064493)) (node (lf 30253879953) (lf 64071216) (lf 30253879953) (lf 30253879953)) (node (lf 31254071) (lf 12666678566950) (lf 31254071) (lf 31254071))) (node (node (lf 55913093) (lf 17482178690124) (lf 55913093) (lf 55913093)) (node (lf 16255308313) (lf 7473128226723880) (lf 16255308313) (lf 16255308313)) (node (lf 59093705) (lf 34395414536) (lf 59093705) (lf 59093705)) (node (lf 197903) (lf 13081412923440) (lf 197903) (lf 197903))) (node (node (lf 5263725831013024772) (lf 14180677622838) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34410429624) (lf 7472304398303278) (lf 34410429624) (lf 34410429624)) (node (lf 120483) (lf 31703719948) (lf 120483) (lf 120483)) (node (lf 216397) (lf 8316593237949496) (lf 216397) (lf 216397)))) (node (node (node (lf 9703941) (lf 30107574368) (lf 16799558065260) (lf 9703941)) (node (lf 6588484109) (lf 14182002491416) (lf 6588484109) (lf 6588484109)) (node (lf 31864494789) (lf 8952250549977160) (lf 31864494789) (lf 31864494789)) (node (lf 29152847) (lf 6485628801799204) (lf 29152847) (lf 29152847))) (node (node (lf 18427031853572) (lf 17477875334188) (lf 18427031853572) (lf 18427031853572)) (node (lf 41353765924) (lf 7894514719031326) (lf 41353765924) (lf 41353765924)) (node (lf 6128138514200037396) (lf 67223228) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34157225194) (lf 8319477040074790) (lf 34157225194) (lf 34157225194))) (node (node (lf 14955017) (lf 23123220504) (lf 14955017) (lf 14955017)) (node (lf 50428588) (lf 7471067179277356) (lf 50428588) (lf 50428588)) (node (lf 128715) (lf 34409091080) (lf 128715) (lf 128715)) (node (lf 202021) (lf 16243326221360) (lf 202021) (lf 202021))) (node (node (lf 24606232199) (lf 26881355848) (lf 24606232199) (lf 24606232199)) (node (lf 30791799493) (lf 8951010109725742) (lf 30791799493) (lf 30791799493)) (node (lf 64346853) (lf 67205132) (lf 64346853) (lf 64346853)) (node (lf 210267) (lf 16799275997240) (lf 210267) (lf 210267)))) (node (node (node (lf 10231303) (lf 26886311960) (lf 10231303) (lf 10231303)) (node (lf 6589011471) (lf 14596199980056) (lf 6589011471) (lf 6589011471)) (node (lf 32132931275) (lf 8952251355283534) (lf 32132931275) (lf 32132931275)) (node (lf 29153873) (lf 16791486096420) (lf 29153873) (lf 29153873))) (node (node (lf 27824824975) (lf 14182432414774) (lf 27824824975) (lf 27824824975)) (node (lf 25684176535) (lf 14177450105886) (lf 25684176535) (lf 25684176535)) (node (lf 61011) (lf 67233875) (lf 61011) (lf 61011)) (node (lf 34560925375) (lf 8315766725174314) (lf 34560925375) (lf 34560925375))) (node (node (lf 29577262228) (lf 13765139533854) (lf 29577262228) (lf 29577262228)) (node (lf 33324591) (lf 7894516598079532) (lf 33324591) (lf 33324591)) (node (lf 113357) (lf 11702186289164) (lf 113357) (lf 113357)) (node (lf 207153) (lf 34421659696) (lf 207153) (lf 207153))) (node (node (lf 14105727527) (lf 11840967949336) (lf 14105727527) (lf 14105727527)) (node (lf 54365831) (lf 8950598866604086) (lf 54365831) (lf 54365831)) (node (lf 64868007) (lf 17616919359502) (lf 64868007) (lf 64868007)) (node (lf 215409) (lf 32803747920) (lf 215409) (lf 215409)))) (node (node (node (lf 9291426234108932) (lf 13423693290526) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 25681548943) (lf 11566109970462) (lf 25681548943) (lf 25681548943)) (node (lf 13040393801) (lf 29973569572) (lf 13040393801) (lf 13040393801)) (node (lf 64349875) (lf 17618535745572) (lf 64349875) (lf 64349875))) (node (node (lf 38083720) (lf 26222850112) (lf 38083720) (lf 38083720)) (node (lf 31748663) (lf 8948672842192936) (lf 31748663) (lf 31748663)) (node (lf 102039) (lf 6907425195051016) (lf 102039) (lf 102039)) (node (lf 201607) (lf 17620147937322) (lf 201607) (lf 201607))) (node (node (lf 25461279) (lf 13217262764076) (lf 25461279) (lf 25461279)) (node (lf 17480567057582) (lf 7895890987624492) (lf 17480567057582) (lf 17480567057582)) (node (lf 17622443339984) (lf 34402748428) (lf 17622443339984) (lf 17622443339984)) (node (lf 211265) (lf 17617734106162) (lf 211265) (lf 211265))) (node (node (lf 24874667657) (lf 14591099686936) (lf 24874667657) (lf 24874667657)) (node (lf 29178038921) (lf 7191381591232576) (lf 29178038921) (lf 29178038921)) (node (lf 31333126312) (lf 8315214016566292) (lf 31333126312) (lf 31333126312)) (node (lf 213919) (lf 16798740697150) (lf 213919) (lf 213919))))) (node (node (node (node (lf 71303) (lf 24470429750) (lf 17623379136592) (lf 71303)) (node (lf 11980319310986) (lf 15416541862936) (lf 11980319310986) (lf 11980319310986)) (node (lf 10891859525) (lf 7262026287585352) (lf 10891859525) (lf 10891859525)) (node (lf 55853) (lf 17620142170132) (lf 55853) (lf 55853))) (node (node (lf 11279883) (lf 26216558632) (lf 11279883) (lf 11279883)) (node (lf 28211) (lf 6767927609027614) (lf 28211) (lf 28211)) (node (lf 15421268398224) (lf 32804529202) (lf 15421268398224) (lf 15421268398224)) (node (lf 66973415) (lf 6697285060158502) (lf 66973415) (lf 66973415))) (node (node (lf 14430743) (lf 17482447125582) (lf 14430743) (lf 14430743)) (node (lf 50426550) (lf 14178792283176) (lf 50426550) (lf 50426550)) (node (lf 47643) (lf 7330599735944200) (lf 47643) (lf 47643)) (node (lf 213273) (lf 16379960389680) (lf 213273) (lf 213273))) (node (node (lf 15691170269858) (lf 17479212530742) (lf 15691170269858) (lf 15691170269858)) (node (lf 38467) (lf 7191379175313454) (lf 38467) (lf 38467)) (node (lf 8530729332999330) (lf 14317562913804) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 215375) (lf 16793907267640) (lf 215375) (lf 215375)))) (node (node (node (lf 18094597) (lf 51191928) (lf 18094597) (lf 18094597)) (node (lf 10562739784406052) (lf 17480549957656) (lf 10562739784406052) (lf 10562739784406052)) (node (lf 15146256012484) (lf 14183624121420) (lf 15146256012484) (lf 15146256012484)) (node (lf 29138479) (lf 16790412350500) (lf 29138479) (lf 29138479))) (node (node (lf 10615537167) (lf 13426113413166) (lf 10615537167) (lf 10615537167)) (node (lf 93751) (lf 7261745772531742) (lf 93751) (lf 93751)) (node (lf 32940337813) (lf 32804538436) (lf 32940337813) (lf 32940337813)) (node (lf 99670108) (lf 34423786534) (lf 99670108) (lf 99670108))) (node (node (lf 13835) (lf 26881331224) (lf 13835) (lf 13835)) (node (lf 17071647) (lf 6767929488075820) (lf 17071647) (lf 17071647)) (node (lf 113245) (lf 8177086256685064) (lf 113245) (lf 113245)) (node (lf 200999) (lf 14319978842160) (lf 200999) (lf 200999))) (node (node (lf 6415535501558918) (lf 15420581003340) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8036632798268098) (lf 15416548180014) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342693) (lf 34420609036) (lf 64342693) (lf 64342693)) (node (lf 211297) (lf 34423795768) (lf 211297) (lf 211297)))) (node (node (node (lf 43848327) (lf 27700010008) (lf 43848327) (lf 43848327)) (node (lf 14911036967) (lf 15421642156056) (lf 14911036967) (lf 14911036967)) (node (lf 27836386959) (lf 17483234340948) (lf 27836386959) (lf 27836386959)) (node (lf 29139505) (lf 8175440747327524) (lf 29139505) (lf 29139505))) (node (node (lf 27829018251) (lf 13770118172736) (lf 27829018251) (lf 27829018251)) (node (lf 25683644055) (lf 15414400696350) (lf 25683644055) (lf 25683644055)) (node (lf 60951) (lf 25268590600) (lf 60951) (lf 60951)) (node (lf 9024756338244798) (lf 8175441552633898) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 16530971) (lf 15414406987806) (lf 16530971) (lf 16530971)) (node (lf 17062190623) (lf 7472853885685804) (lf 17062190623) (lf 17062190623)) (node (lf 48671) (lf 34398545932) (lf 48671) (lf 48671)) (node (lf 219445) (lf 12944004378674) (lf 219445) (lf 219445))) (node (node (lf 6587435529) (lf 14039999593496) (lf 6587435529) (lf 6587435529)) (node (lf 10890807817) (lf 14043232376886) (lf 10890807817) (lf 10890807817)) (node (lf 31773287) (lf 8389842563551246) (lf 31773287) (lf 31773287)) (node (lf 203659) (lf 32810039400) (lf 203659) (lf 203659)))) (node (node (node (lf 22720877191) (lf 13765814292510) (lf 22720877191) (lf 22720877191)) (node (lf 32128196263) (lf 7048715393062942) (lf 32128196263) (lf 32128196263)) (node (lf 21273161) (lf 34418280484) (lf 21273161) (lf 21273161)) (node (lf 8813030826419378) (lf 8319476771639332) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 54600328) (lf 14183106911304) (lf 54600328) (lf 54600328)) (node (lf 7664849433) (lf 6767928951204904) (lf 7664849433) (lf 7664849433)) (node (lf 25473621) (lf 11425699351560) (lf 25473621) (lf 25473621)) (node (lf 220075) (lf 16799272327210) (lf 220075) (lf 220075))) (node (node (lf 38679904286) (lf 15416286036012) (lf 38679904286) (lf 38679904286)) (node (lf 98881) (lf 8952246791880748) (lf 98881) (lf 98881)) (node (lf 6381115388755739682) (lf 12254897001484) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 220481) (lf 17620150034482) (lf 220481) (lf 220481))) (node (node (lf 31321313957) (lf 11980286482456) (lf 31321313957) (lf 31321313957)) (node (lf 31327621769) (lf 13769696645184) (lf 31327621769) (lf 31327621769)) (node (lf 28628523) (lf 12664262647828) (lf 28628523) (lf 28628523)) (node (lf 221565) (lf 17623911290942) (lf 221565) (lf 221565))))) (node (node (node (node (lf 75403) (lf 25807586880) (lf 17624184446032) (lf 75403)) (node (lf 16103756350602) (lf 13768341875736) (lf 16103756350602) (lf 16103756350602)) (node (lf 10891856397) (lf 8950876160432200) (lf 10891856397) (lf 10891856397)) (node (lf 31869737645) (lf 17624168717332) (lf 31869737645) (lf 31869737645))) (node (node (lf 53288587) (lf 13426112888876) (lf 53288587) (lf 53288587)) (node (lf 24474633362) (lf 7471615056047134) (lf 24474633362) (lf 24474633362)) (node (lf 58963) (lf 16242520925752) (lf 58963) (lf 58963)) (node (lf 25854794584152) (lf 17616925650982) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 41758343) (lf 17483252431956) (lf 41758343) (lf 41758343)) (node (lf 16541227) (lf 8951421621282856) (lf 16541227) (lf 16541227)) (node (lf 114397) (lf 8316174478635016) (lf 114397) (lf 114397)) (node (lf 210207) (lf 26355992624) (lf 210207) (lf 210207))) (node (node (lf 7394316839) (lf 14594336663616) (lf 7394316839) (lf 7394316839)) (node (lf 100933) (lf 7262022797924398) (lf 100933) (lf 100933)) (node (lf 27576869) (lf 25281196044) (lf 27576869) (lf 27576869)) (node (lf 212309) (lf 8388198933241912) (lf 212309) (lf 212309)))) (node (node (node (lf 51712645) (lf 26213891096) (lf 51712645) (lf 51712645)) (node (lf 31859235493) (lf 15420031537176) (lf 31859235493) (lf 31859235493)) (node (lf 16247379040964) (lf 8951426453121100) (lf 16247379040964) (lf 16247379040964)) (node (lf 32138698415) (lf 25275949092) (lf 32138698415) (lf 32138698415))) (node (node (lf 9505146765057542) (lf 15416559452206) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 5588619561984091174) (lf 8950595645378590) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 7755433910044820) (lf 34418303056) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 26267916745790) (lf 13079533871146) (lf 26267916745790) (lf 26267916745790))) (node (node (lf 41760403) (lf 30102568984) (lf 41760403) (lf 41760403)) (node (lf 17062723127) (lf 7471616935095340) (lf 17062723127) (lf 17062723127)) (node (lf 24422989) (lf 17620139024392) (lf 24422989) (lf 24422989)) (node (lf 197931) (lf 15970863194160) (lf 197931) (lf 197931))) (node (node (lf 8104935922943110) (lf 27686662222) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8036632797480068) (lf 7190830493237302) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 67233804) (lf 29150759) (lf 29150759)) (node (lf 218465) (lf 34409642046) (lf 218465) (lf 218465)))) (node (node (node (lf 52240007) (lf 30115938328) (lf 52240007) (lf 52240007)) (node (lf 8468059687) (lf 17484844941336) (lf 8468059687) (lf 8468059687)) (node (lf 7825252091006094) (lf 29975139340) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 27566641) (lf 13081976536100) (lf 27566641) (lf 27566641))) (node (node (lf 27829026447) (lf 14044996081728) (lf 27829026447) (lf 27829026447)) (node (lf 8668436978558102) (lf 6415398032922664) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111303) (lf 7328125834763272) (lf 111303) (lf 111303)) (node (lf 67501280) (lf 14318928699434) (lf 67501280) (lf 67501280))) (node (node (lf 25677344399) (lf 12529531120680) (lf 25677344399) (lf 25677344399)) (node (lf 25954180767) (lf 7262022529488940) (lf 25954180767) (lf 25954180767)) (node (lf 114335) (lf 12666410125324) (lf 114335) (lf 114335)) (node (lf 214327) (lf 17616928796722) (lf 214327) (lf 214327))) (node (node (lf 14103628297) (lf 21237873688) (lf 14103628297) (lf 14103628297)) (node (lf 5912387943877872708) (lf 14180671331382) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27562537) (lf 34423774222) (lf 27562537) (lf 27562537)) (node (lf 215971) (lf 34421700716) (lf 215971) (lf 215971)))) (node (node (node (lf 27015844485) (lf 14182426123294) (lf 27015844485) (lf 27015844485)) (node (lf 16380782793894) (lf 7893140329486366) (lf 16380782793894) (lf 16380782793894)) (node (lf 30253883085) (lf 34418283562) (lf 30253883085) (lf 30253883085)) (node (lf 32946899156) (lf 17623904475172) (lf 32946899156) (lf 32946899156))) (node (node (lf 47000211) (lf 26894725192) (lf 47000211) (lf 47000211)) (node (lf 17068569) (lf 7894516061208616) (lf 17068569) (lf 17068569)) (node (lf 25473609) (lf 7330049980126216) (lf 25473609) (lf 25473609)) (node (lf 201993) (lf 12668289180720) (lf 201993) (lf 201993))) (node (node (lf 22051) (lf 13217531199534) (lf 22051) (lf 22051)) (node (lf 21998972989488) (lf 7190142224722990) (lf 21998972989488) (lf 21998972989488)) (node (lf 117443) (lf 16240641856524) (lf 117443) (lf 117443)) (node (lf 209221) (lf 17624176581682) (lf 209221) (lf 209221))) (node (node (lf 15967659052196) (lf 14041878648856) (lf 15967659052196) (lf 15967659052196)) (node (lf 8177644761352328) (lf 7895343916161088) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65919723) (lf 6697282644239380) (lf 65919723) (lf 65919723)) (node (lf 215423) (lf 8317831799152708) (lf 215423) (lf 215423)))))) (node (node (node (node (node (lf 5639) (lf 37783064) (lf 16799279142980) (lf 5639)) (node (lf 12343851) (lf 17477865592856) (lf 12343851) (lf 12343851)) (node (lf 28088907) (lf 14182013508672) (lf 28088907) (lf 28088907)) (node (lf 62772907) (lf 16792287211540) (lf 62772907) (lf 62772907))) (node (node (lf 7048438653193348) (lf 26213937182) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 12869161) (lf 7048852832017438) (lf 12869161) (lf 12869161)) (node (lf 30253882057) (lf 55408688) (lf 30253882057) (lf 30253882057)) (node (lf 33354359) (lf 8315216432485414) (lf 33354359) (lf 33354359))) (node (node (lf 22295061) (lf 15420585984076) (lf 22295061) (lf 22295061)) (node (lf 8739115545) (lf 13766475419688) (lf 8739115545) (lf 8739115545)) (node (lf 31765017) (lf 14311925768200) (lf 31765017) (lf 31765017)) (node (lf 204045) (lf 32795812912) (lf 204045) (lf 204045))) (node (node (lf 91811) (lf 13218604941366) (lf 91811) (lf 91811)) (node (lf 25953925304) (lf 8949360842271790) (lf 25953925304) (lf 25953925304)) (node (lf 118435) (lf 49307660) (lf 118435) (lf 118435)) (node (lf 216393) (lf 32798502968) (lf 216393) (lf 216393)))) (node (node (node (lf 6836920372497540) (lf 27431608396) (lf 16799557016680) (lf 6836920372497540)) (node (lf 6051088909) (lf 17479207775256) (lf 6051088909) (lf 6051088909)) (node (lf 28105348805) (lf 14595404113992) (lf 28105348805) (lf 28105348805)) (node (lf 16317982808236) (lf 17614509198372) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 18427023725572) (lf 15419380383788) (lf 18427023725572) (lf 18427023725572)) (node (lf 14968341) (lf 7190827272011806) (lf 14968341) (lf 14968341)) (node (lf 108179) (lf 34418290744) (lf 108179) (lf 108179)) (node (lf 25854790905912) (lf 34409106470) (lf 25854790905912) (lf 25854790905912))) (node (node (lf 6564361) (lf 34142485624) (lf 6564361) (lf 6564361)) (node (lf 42160641050) (lf 7048854711065644) (lf 42160641050) (lf 42160641050)) (node (lf 114331) (lf 15968187240456) (lf 114331) (lf 114331)) (node (lf 205089) (lf 64059440) (lf 205089) (lf 205089))) (node (node (lf 24607806119) (lf 14183093541960) (lf 24607806119) (lf 24607806119)) (node (lf 28642218693) (lf 7473266470984750) (lf 28642218693) (lf 28642218693)) (node (lf 64344805) (lf 27966611468) (lf 64344805) (lf 64344805)) (node (lf 210263) (lf 16798739124280) (lf 210263) (lf 210263)))) (node (node (node (lf 69127) (lf 26220194840) (lf 69127) (lf 69127)) (node (lf 89647) (lf 15420568410136) (lf 89647) (lf 89647)) (node (lf 6020685853485732878) (lf 14596209420366) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17486886575278) (lf 34402754596) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 23526186631) (lf 13426115510326) (lf 23526186631) (lf 23526186631)) (node (lf 24878343831) (lf 8950870523287582) (lf 24878343831) (lf 24878343831)) (node (lf 61017) (lf 32811099756) (lf 61017) (lf 61017)) (node (lf 34560931519) (lf 12943196972074) (lf 34560931519) (lf 34560931519))) (node (node (lf 57750676) (lf 11978433125406) (lf 57750676) (lf 57750676)) (node (lf 16543263) (lf 7190829151060012) (lf 16543263) (lf 16543263)) (node (lf 115421) (lf 17623897135112) (lf 115421) (lf 115421)) (node (lf 198961) (lf 32809996336) (lf 198961) (lf 198961))) (node (node (lf 14103629349) (lf 30102581344) (lf 14103629349) (lf 14103629349)) (node (lf 5876288089845695494) (lf 7261748993757238) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64872167) (lf 17616114050062) (lf 64872167) (lf 64872167)) (node (lf 205711) (lf 15970885226576) (lf 205711) (lf 205711)))) (node (node (node (lf 9804452359) (lf 34134096920) (lf 9804452359) (lf 9804452359)) (node (lf 25681548967) (lf 7189178004557854) (lf 25681548967) (lf 25681548967)) (node (lf 10892384841) (lf 34418272276) (lf 10892384841) (lf 10892384841)) (node (lf 124531) (lf 17617730436132) (lf 124531) (lf 124531))) (node (node (lf 7259959083474566) (lf 15418957792832) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 17068599) (lf 7470929203451944) (lf 17068599) (lf 17068599)) (node (lf 108183) (lf 5851894024521736) (lf 108183) (lf 108183)) (node (lf 67485888) (lf 17617732009002) (lf 67485888) (lf 67485888))) (node (node (lf 7824008685366414) (lf 17477333482536) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34275683999) (lf 7895478670761004) (lf 34275683999) (lf 34275683999)) (node (lf 15491736383696) (lf 16239836547084) (lf 15491736383696) (lf 15491736383696)) (node (lf 219451) (lf 34409112626) (lf 219451) (lf 219451))) (node (node (lf 24874667685) (lf 13766462820376) (lf 24874667685) (lf 24874667685)) (node (lf 28104298121) (lf 15417621921846) (lf 28104298121) (lf 28104298121)) (node (lf 31333140648) (lf 17614236567572) (lf 31333140648) (lf 31333140648)) (node (lf 201607) (lf 16795519459390) (lf 201607) (lf 201607))))) (node (node (node (node (lf 75397) (lf 21244184094) (lf 8319482677219408) (lf 75397)) (node (lf 5372023466279846922) (lf 14042147085336) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 54367883) (lf 15418964099136) (lf 54367883) (lf 54367883)) (node (lf 55915) (lf 34409097236) (lf 55915) (lf 55915))) (node (node (lf 71179) (lf 13770111881256) (lf 71179) (lf 71179)) (node (lf 17064489) (lf 7893277768440862) (lf 17064489) (lf 17064489)) (node (lf 15421268400328) (lf 67216944) (lf 15421268400328) (lf 15421268400328)) (node (lf 33353271) (lf 15965226033190) (lf 33353271) (lf 33353271))) (node (node (lf 28493292676) (lf 14596229081166) (lf 28493292676) (lf 28493292676)) (node (lf 25952612009) (lf 7895340694935592) (lf 25952612009) (lf 25952612009)) (node (lf 30121765064) (lf 6486174799520776) (lf 30121765064) (lf 30121765064)) (node (lf 200975) (lf 14318368223280) (lf 200975) (lf 200975))) (node (node (lf 23264053893) (lf 14592994486326) (lf 23264053893) (lf 23264053893)) (node (lf 34410428600) (lf 7894516866514990) (lf 34410428600) (lf 34410428600)) (node (lf 124611) (lf 63987724) (lf 124611) (lf 124611)) (node (lf 218445) (lf 16793101958200) (lf 218445) (lf 218445)))) (node (node (node (lf 18092549) (lf 30102569027) (lf 17624191786092) (lf 18092549)) (node (lf 14642600485) (lf 14594320924696) (lf 14642600485) (lf 14642600485)) (node (lf 31867642573) (lf 17481623728200) (lf 31867642573) (lf 31867642573)) (node (lf 29150799) (lf 12942121653284) (lf 29150799) (lf 29150799))) (node (node (lf 73231) (lf 17480964701228) (lf 73231) (lf 73231)) (node (lf 41353765908) (lf 13215377424414) (lf 41353765908) (lf 41353765908)) (node (lf 11969020535546900) (lf 16243326232126) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 99670108) (lf 8389845784776742) (lf 99670108) (lf 99670108))) (node (node (lf 5047131659050690568) (lf 23391656984) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 97855) (lf 7893279647489068) (lf 97855) (lf 97855)) (node (lf 104091) (lf 7331424369671176) (lf 104091) (lf 104091)) (node (lf 207141) (lf 16380765699120) (lf 207141) (lf 207141))) (node (node (lf 31052354215) (lf 17481628449864) (lf 31052354215) (lf 31052354215)) (node (lf 28641168005) (lf 7895891256059950) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 34409577484) (lf 62245573) (lf 62245573)) (node (lf 212315) (lf 17623909718072) (lf 212315) (lf 212315)))) (node (node (node (lf 18619911) (lf 26894700568) (lf 18619911) (lf 18619911)) (node (lf 14911036971) (lf 15420836846616) (lf 14911036971) (lf 14911036971)) (node (lf 28105873039) (lf 17482429034574) (lf 28105873039) (lf 28105873039)) (node (lf 29153841) (lf 17616119817252) (lf 29153841) (lf 29153841))) (node (node (lf 27829019279) (lf 15417633194038) (lf 27829019279) (lf 27829019279)) (node (lf 33201943223) (lf 7895889108576286) (lf 33201943223) (lf 33201943223)) (node (lf 42519) (lf 67234003) (lf 42519) (lf 42519)) (node (lf 34291441343) (lf 16791487669290) (lf 34291441343) (lf 34291441343))) (node (node (lf 57768084) (lf 14040017442846) (lf 57768084) (lf 57768084)) (node (lf 33324575) (lf 13217256472620) (lf 33324575) (lf 33324575)) (node (lf 49759) (lf 19876816908) (lf 49759) (lf 49759)) (node (lf 211253) (lf 32811572272) (lf 211253) (lf 211253))) (node (node (lf 14107824679) (lf 12528165338136) (lf 14107824679) (lf 14107824679)) (node (lf 8106588688450694) (lf 7262023871666230) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60657319) (lf 15968188813326) (lf 60657319) (lf 60657319)) (node (lf 216433) (lf 34414360656) (lf 216433) (lf 216433)))) (node (node (node (lf 9293627404848132) (lf 13424767036446) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 32128196267) (lf 8948396622106654) (lf 32128196267) (lf 32128196267)) (node (lf 21274185) (lf 16246159497252) (lf 21274185) (lf 21274185)) (node (lf 65924851) (lf 8177090014781476) (lf 65924851) (lf 65924851))) (node (node (lf 27955371144) (lf 17480559688768) (lf 27955371144) (lf 27955371144)) (node (lf 8739122729) (lf 7048854174194728) (lf 8739122729) (lf 8739122729)) (node (lf 126615) (lf 7329637663262728) (lf 126615) (lf 126615)) (node (lf 203659) (lf 8319477576945706) (lf 203659) (lf 203659))) (node (node (lf 25461273) (lf 13767018582060) (lf 25461273) (lf 25461273)) (node (lf 17480567057566) (lf 14591646017580) (lf 17480567057566) (lf 17480567057566)) (node (lf 52837) (lf 11704602217484) (lf 52837) (lf 52837)) (node (lf 213313) (lf 16793905694770) (lf 213313) (lf 213313))) (node (node (lf 31321313959) (lf 15415736553496) (lf 31321313959) (lf 31321313959)) (node (lf 31325522569) (lf 7261750335934528) (lf 31325522569) (lf 31325522569)) (node (lf 31332602024) (lf 16790408156180) (lf 31332602024) (lf 31332602024)) (node (lf 215421) (lf 17623374417982) (lf 215421) (lf 215421))))) (node (node (node (node (lf 75399) (lf 24465409590) (lf 8390126299830352) (lf 75399)) (node (lf 16103756617378) (lf 23385365528) (lf 16103756617378) (lf 16103756617378)) (node (lf 14649955909) (lf 7473132521691208) (lf 14649955909) (lf 14649955909)) (node (lf 28613165) (lf 17623363407892) (lf 28613165) (lf 28613165))) (node (node (lf 19668491) (lf 11980317154348) (lf 19668491) (lf 19668491)) (node (lf 26131) (lf 7049402587835422) (lf 26131) (lf 26131)) (node (lf 15421267873936) (lf 34418287666) (lf 15421267873936) (lf 15421267873936)) (node (lf 66973367) (lf 17616120341542) (lf 66973367) (lf 66973367))) (node (node (lf 14433815) (lf 15421668114516) (lf 14433815) (lf 14433815)) (node (lf 48589992) (lf 8951009304419368) (lf 48589992) (lf 48589992)) (node (lf 42571) (lf 16791478756360) (lf 42571) (lf 42571)) (node (lf 217369) (lf 32797388848) (lf 217369) (lf 217369))) (node (node (lf 8033879178167428) (lf 13769702936640) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 101059) (lf 7261747920015406) (lf 101059) (lf 101059)) (node (lf 117349) (lf 16241715602444) (lf 117349) (lf 117349)) (node (lf 216399) (lf 17618540988472) (lf 216399) (lf 216399)))) (node (node (node (lf 18106885) (lf 34129116227) (lf 18106885) (lf 18106885)) (node (lf 25412589221) (lf 14045636759576) (lf 25412589221) (lf 25412589221)) (node (lf 16245767640260) (lf 8951014136257612) (lf 16245767640260) (lf 16245767640260)) (node (lf 17074789935) (lf 17615046071332) (lf 17074789935) (lf 17074789935))) (node (node (lf 9502945590383622) (lf 13770113454126) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 8470687271) (lf 7472852006637598) (lf 8470687271) (lf 8470687271)) (node (lf 32941386389) (lf 34418296900) (lf 32941386389) (lf 32941386389)) (node (lf 99670108) (lf 12254897004586) (lf 99670108) (lf 99670108))) (node (node (lf 81563) (lf 27418204184) (lf 81563) (lf 81563)) (node (lf 33325631) (lf 7049404466883628) (lf 33325631) (lf 33325631)) (node (lf 25475669) (lf 8317823746088968) (lf 25475669) (lf 25475669)) (node (lf 202023) (lf 15969252575280) (lf 202023) (lf 202023))) (node (node (lf 8104935923207842) (lf 27418226764) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 7473132551373956) (lf 8952247060316206) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60132005) (lf 32811046924) (lf 60132005) (lf 60132005)) (node (lf 213345) (lf 15968469307454) (lf 213345) (lf 213345)))) (node (node (node (lf 52236935) (lf 28496930840) (lf 52236935) (lf 52236935)) (node (lf 8468585999) (lf 28485658648) (lf 8468585999) (lf 8468585999)) (node (lf 32132404879) (lf 34418266120) (lf 32132404879) (lf 32132404879)) (node (lf 28627537) (lf 8316178236731428) (lf 28627537) (lf 28627537))) (node (node (lf 23529856647) (lf 14044563013667) (lf 23529856647) (lf 23529856647)) (node (lf 33201942183) (lf 8952244912832542) (lf 33201942183) (lf 33201942183)) (node (lf 6165082517612825622) (lf 13487288883208) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 9024755801373886) (lf 8316179042037802) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 16530959) (lf 21244211230) (lf 16530959) (lf 16530959)) (node (lf 25954184879) (lf 7895066353897516) (lf 25954184879) (lf 25954184879)) (node (lf 115423) (lf 11704333781004) (lf 115423) (lf 115423)) (node (lf 220469) (lf 6697698987634738) (lf 220469) (lf 220469))) (node (node (lf 14105727525) (lf 14177439071256) (lf 14105727525) (lf 14105727525)) (node (lf 11964549641) (lf 8950873744513078) (lf 11964549641) (lf 11964549641)) (node (lf 31773285) (lf 8390117441460238) (lf 31773285) (lf 31773285)) (node (lf 211321) (lf 34420652136) (lf 211321) (lf 211321)))) (node (node (node (lf 27015844487) (lf 13770109259806) (lf 27015844487) (lf 27015844487)) (node (lf 32123997839) (lf 7189452882466846) (lf 32123997839) (lf 32123997839)) (node (lf 25469517) (lf 34418281510) (lf 25469517) (lf 25469517)) (node (lf 32946899156) (lf 17623367602212) (lf 32946899156) (lf 32946899156))) (node (node (lf 13380115) (lf 14595423774792) (lf 13380115) (lf 13380115)) (node (lf 16255315497) (lf 7260510164118568) (lf 16255315497) (lf 16255315497)) (node (lf 23374409) (lf 7329775102217224) (lf 23374409) (lf 23374409)) (node (lf 222127) (lf 17623906048042) (lf 222127) (lf 222127))) (node (node (lf 38679904280) (lf 23123259436) (lf 38679904280) (lf 38679904280)) (node (lf 17071673) (lf 17477865631788) (lf 17071673) (lf 17071673)) (node (lf 118501) (lf 12667215434764) (lf 118501) (lf 118501)) (node (lf 222127) (lf 17623371272242) (lf 222127) (lf 222127))) (node (node (lf 31317117577) (lf 12530044393496) (lf 31317117577) (lf 31317117577)) (node (lf 8177645701663940) (lf 8950600208781376) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29152811) (lf 16237689069588) (lf 29152811) (lf 29152811)) (node (lf 210303) (lf 16799546006590) (lf 210303) (lf 210303))))) (node (node (node (node (lf 83595) (lf 26222862400) (lf 34423808080) (lf 83595)) (node (lf 88621) (lf 14043220831256) (lf 88621) (lf 88621)) (node (lf 14651005453) (lf 7473269960645704) (lf 14651005453) (lf 14651005453)) (node (lf 31871060172) (lf 34423777300) (lf 31871060172) (lf 31871060172))) (node (node (lf 44906123) (lf 14041878648867) (lf 44906123) (lf 44906123)) (node (lf 32528492194) (lf 7893827524258846) (lf 32528492194) (lf 32528492194)) (node (lf 42515) (lf 16246164740152) (lf 42515) (lf 42515)) (node (lf 25854794584120) (lf 13081977060390) (lf 25854794584120) (lf 25854794584120))) (node (node (lf 48053911) (lf 30107562080) (lf 48053911) (lf 48053911)) (node (lf 16541211) (lf 15415742873640) (lf 16541211) (lf 16541211)) (node (lf 113363) (lf 16792284065800) (lf 113363) (lf 113363)) (node (lf 217375) (lf 27966611504) (lf 217375) (lf 217375))) (node (node (lf 5298136284355380230) (lf 15418970390592) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 11428729413) (lf 7473129032030254) (lf 11428729413) (lf 11428729413)) (node (lf 28625477) (lf 14318368223244) (lf 28625477) (lf 28625477)) (node (lf 214357) (lf 16795517886520) (lf 214357) (lf 214357)))) (node (node (node (lf 43330181) (lf 23128201240) (lf 43330181) (lf 43330181)) (node (lf 25278370980) (lf 26875039768) (lf 25278370980) (lf 25278370980)) (node (lf 106063) (lf 15420574711884) (lf 106063) (lf 106063)) (node (lf 34288279215) (lf 14315683864612) (lf 34288279215) (lf 34288279215))) (node (node (lf 21378702987) (lf 15419380908078) (lf 21378702987) (lf 21378702987)) (node (lf 5588619561984091158) (lf 7262020650440734) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8600134121530516) (lf 16248963387475) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 26267914648638) (lf 13491852304426) (lf 26267914648638) (lf 26267914648638))) (node (node (lf 41760395) (lf 37810200) (lf 41760395) (lf 41760395)) (node (lf 8740691487) (lf 7893829403307052) (lf 8740691487) (lf 8740691487)) (node (lf 47701) (lf 8319473013542920) (lf 47701) (lf 47701)) (node (lf 199979) (lf 32803692592) (lf 199979) (lf 199979))) (node (node (lf 86569) (lf 17482433756238) (lf 86569) (lf 86569)) (node (lf 101959) (lf 7894517940256822) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 17612087502862) (lf 62771943) (lf 62771943)) (node (lf 220075) (lf 14320007159876) (lf 220075) (lf 220075)))) (node (node (node (lf 43855495) (lf 31475224) (lf 43855495) (lf 43855495)) (node (lf 6319525391) (lf 34124394520) (lf 6319525391) (lf 6319525391)) (node (lf 8389164252632206) (lf 28368203788) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 25303559753808) (lf 15968194580516) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 6132957785691270) (lf 14182435036224) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8668024526163094) (lf 6767241756432424) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 126681) (lf 7328538151626760) (lf 126681) (lf 126681)) (node (lf 67501248) (lf 16243074062378) (lf 67501248) (lf 67501248))) (node (node (lf 15277104901262) (lf 13216725893160) (lf 15277104901262) (lf 15277104901262)) (node (lf 34276212399) (lf 7473128763594796) (lf 34276212399) (lf 34276212399)) (node (lf 115297) (lf 25275942924) (lf 115297) (lf 115297)) (node (lf 210235) (lf 13081980206130) (lf 210235) (lf 210235))) (node (node (lf 7663276553) (lf 17475986537496) (lf 7663276553) (lf 7663276553)) (node (lf 5911824443228325896) (lf 8951011183467574) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16267907625) (lf 5992633124538388) (lf 16267907625) (lf 16267907625)) (node (lf 217465) (lf 34422225006) (lf 217465) (lf 217465)))) (node (node (node (lf 27022135941) (lf 14590448019486) (lf 27022135941) (lf 27022135941)) (node (lf 16378768215182) (lf 11840987879454) (lf 16378768215182) (lf 16378768215182)) (node (lf 28105874065) (lf 29977240624) (lf 28105874065) (lf 28105874065)) (node (lf 32946899156) (lf 17624172911652) (lf 32946899156) (lf 32946899156))) (node (node (lf 47001235) (lf 17481641819208) (lf 47001235) (lf 47001235)) (node (lf 31752761) (lf 13216719601704) (lf 31752761) (lf 31752761)) (node (lf 31769177) (lf 8315212405953544) (lf 31769177) (lf 31769177)) (node (lf 206089) (lf 25279620144) (lf 206089) (lf 206089))) (node (node (lf 26147) (lf 13767287017518) (lf 26147) (lf 26147)) (node (lf 25954187961) (lf 7260510969424942) (lf 25954187961) (lf 25954187961)) (node (lf 117411) (lf 32793711628) (lf 117411) (lf 117411)) (node (lf 209223) (lf 34423792690) (lf 209223) (lf 209223))) (node (node (lf 15965644998792) (lf 14179318126616) (lf 15965644998792) (lf 15965644998792)) (node (lf 8177645701663880) (lf 14044574554176) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248651) (lf 8315763772384276) (lf 62248651) (lf 62248651)) (node (lf 217471) (lf 17620154753092) (lf 217471) (lf 217471)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 51191832) (lf 17623912863812) (lf 4650039322884967428)) (node (lf 6320051723) (lf 12530312829976) (lf 6320051723) (lf 6320051723)) (node (lf 54368971) (lf 7895893671979072) (lf 54368971) (lf 54368971)) (node (lf 65918635) (lf 17616920932372) (lf 65918635) (lf 65918635))) (node (node (lf 13766479907972) (lf 17480961031198) (lf 13766479907972) (lf 13766479907972)) (node (lf 17064495) (lf 7189590321421342) (lf 17064495) (lf 17064495)) (node (lf 28105347729) (lf 49331760) (lf 28105347729) (lf 28105347729)) (node (lf 31780455) (lf 17615046595622) (lf 31780455) (lf 31780455))) (node (node (lf 22292997) (lf 15420594372684) (lf 22292997) (lf 22292997)) (node (lf 16257413673) (lf 8950596987555880) (lf 16257413673) (lf 16257413673)) (node (lf 59093717) (lf 15961199501320) (lf 59093717) (lf 59093717)) (node (lf 206093) (lf 34406425648) (lf 206093) (lf 206093))) (node (node (lf 84517) (lf 13768360759350) (lf 84517) (lf 84517)) (node (lf 17618139969720) (lf 7050091930091566) (lf 17618139969720) (lf 17618139969720)) (node (lf 124651) (lf 26324525068) (lf 124651) (lf 124651)) (node (lf 218441) (lf 34409115704) (lf 218441) (lf 218441)))) (node (node (node (lf 68101) (lf 27686640707) (lf 17624190737512) (lf 68101)) (node (lf 14641550885) (lf 13769684058136) (lf 14641550885) (lf 14641550885)) (node (lf 31864494795) (lf 8951425916250184) (lf 31864494795) (lf 31864494795)) (node (lf 31869474988) (lf 11704335356964) (lf 31869474988) (lf 31869474988))) (node (node (lf 18427031853578) (lf 23128240172) (lf 18427031853578) (lf 18427031853578)) (node (lf 13388309) (lf 7261196016713758) (lf 13388309) (lf 13388309)) (node (lf 109141) (lf 67205203) (lf 109141) (lf 109141)) (node (lf 66975475) (lf 17617730960422) (lf 66975475) (lf 66975475))) (node (node (lf 14955029) (lf 21244165144) (lf 14955029) (lf 14955029)) (node (lf 42157495322) (lf 7189592200469548) (lf 42157495322) (lf 42157495322)) (node (lf 108235) (lf 16243065149448) (lf 108235) (lf 108235)) (node (lf 198949) (lf 67205168) (lf 198949) (lf 198949))) (node (node (lf 23532490375) (lf 14595410405448) (lf 23532490375) (lf 23532490375)) (node (lf 30789702341) (lf 7895478939196462) (lf 30789702341) (lf 30789702341)) (node (lf 61196997) (lf 31724722188) (lf 61196997) (lf 61196997)) (node (lf 214359) (lf 17623372845112) (lf 214359) (lf 214359)))) (node (node (node (lf 3936775) (lf 25812566040) (lf 3936775) (lf 3936775)) (node (lf 6589011495) (lf 27411912728) (lf 6589011495) (lf 6589011495)) (node (lf 6020685853485730830) (lf 8951426721556558) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486885526702) (lf 12943195399204) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 27821153927) (lf 13768365740086) (lf 27821153927) (lf 27821153927)) (node (lf 33200369331) (lf 7473264323501086) (lf 33200369331) (lf 33200369331)) (node (lf 45591) (lf 34421659731) (lf 45591) (lf 45591)) (node (lf 34560929519) (lf 6697285597029418) (lf 34560929519) (lf 34560929519))) (node (node (lf 29577262228) (lf 12528188943390) (lf 29577262228) (lf 29577262228)) (node (lf 33324599) (lf 7261197895761964) (lf 33324599) (lf 33324599)) (node (lf 58043085) (lf 34423771144) (lf 58043085) (lf 58043085)) (node (lf 201009) (lf 34420609072) (lf 201009) (lf 201009))) (node (node (lf 7663276583) (lf 17484849675360) (lf 7663276583) (lf 7663276583)) (node (lf 54366919) (lf 7472855227863094) (lf 54366919) (lf 54366919)) (node (lf 62770887) (lf 8175437794537486) (lf 62770887) (lf 62770887)) (node (lf 211313) (lf 16245763135568) (lf 211313) (lf 211313)))) (node (node (node (lf 9804452357) (lf 11841668929566) (lf 9804452357) (lf 9804452357)) (node (lf 23533014671) (lf 7470652983365662) (lf 23533014671) (lf 23533014671)) (node (lf 13040393805) (lf 15347303339044) (lf 13040393805) (lf 13040393805)) (node (lf 64875251) (lf 8176265381054500) (lf 64875251) (lf 64875251))) (node (node (lf 7259959083209862) (lf 15419385626688) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14970409) (lf 7893141671663656) (lf 14970409) (lf 14970409)) (node (lf 114327) (lf 11288260397064) (lf 114327) (lf 114327)) (node (lf 199555) (lf 8317003675764778) (lf 199555) (lf 199555))) (node (node (lf 17055257) (lf 11980312173612) (lf 17055257) (lf 17055257)) (node (lf 34275679903) (lf 14179329154092) (lf 34275679903) (lf 34275679903)) (node (lf 17622443342040) (lf 16377276024844) (lf 17622443342040) (lf 17622443342040)) (node (lf 220475) (lf 8316592432643122) (lf 220475) (lf 220475))) (node (node (lf 22726658697) (lf 14041341775896) (lf 22726658697) (lf 22726658697)) (node (lf 31327621829) (lf 8952248134058038) (lf 31327621829) (lf 31327621829)) (node (lf 16042568028328) (lf 17614505004052) (lf 16042568028328) (lf 16042568028328)) (node (lf 211325) (lf 8319480261300286) (lf 211325) (lf 211325))))) (node (node (node (node (lf 83589) (lf 26213949470) (lf 8389851421921360) (lf 83589)) (node (lf 23533541003) (lf 14179586563096) (lf 23533541003) (lf 23533541003)) (node (lf 8247326714725514) (lf 8952249476235328) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 55909) (lf 16793092520980) (lf 55909) (lf 55909))) (node (node (lf 3938827) (lf 14182428744744) (lf 3938827) (lf 3938827)) (node (lf 10700453750265896) (lf 11978426833950) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 14390073069712) (lf 67223088) (lf 14390073069712) (lf 14390073069712)) (node (lf 31247927) (lf 16240104988710) (lf 31247927) (lf 31247927))) (node (node (lf 77335) (lf 15420862808142) (lf 77335) (lf 77335)) (node (lf 25818393768) (lf 14041353328680) (lf 25818393768) (lf 25818393768)) (node (lf 47699) (lf 12943188059144) (lf 47699) (lf 47699)) (node (lf 206095) (lf 15967641956400) (lf 206095) (lf 206095))) (node (node (lf 30781297317) (lf 15417628213302) (lf 30781297317) (lf 30781297317)) (node (lf 35395) (lf 13217524908078) (lf 35395) (lf 35395)) (node (lf 124579) (lf 67133452) (lf 124579) (lf 124579)) (node (lf 210255) (lf 17617735679032) (lf 210255) (lf 210255)))) (node (node (node (lf 5511685) (lf 30115962976) (lf 34423822444) (lf 5511685)) (node (lf 14642600461) (lf 15418957791256) (lf 14642600461) (lf 14642600461)) (node (lf 31867640517) (lf 7473270497516620) (lf 31867640517) (lf 31867640517)) (node (lf 33349199) (lf 6696735035905060) (lf 33349199) (lf 33349199))) (node (node (lf 10611334667) (lf 12530341407790) (lf 10611334667) (lf 10611334667)) (node (lf 21173128153108) (lf 8950045889560606) (lf 21173128153108) (lf 21173128153108)) (node (lf 32940337861) (lf 34409588286) (lf 32940337861) (lf 32940337861)) (node (lf 194668) (lf 17623368126502) (lf 194668) (lf 194668))) (node (node (lf 79387) (lf 24465402904) (lf 79387) (lf 79387)) (node (lf 17071671) (lf 11980305882156) (lf 17071671) (lf 17071671)) (node (lf 128667) (lf 7331836686534664) (lf 128667) (lf 128667)) (node (lf 208165) (lf 32798964784) (lf 208165) (lf 208165))) (node (node (lf 24607805063) (lf 14183630412876) (lf 24607805063) (lf 24607805063)) (node (lf 30791801541) (lf 14591914453038) (lf 30791801541) (lf 30791801541)) (node (lf 62245541) (lf 34411153420) (lf 62245541) (lf 62245541)) (node (lf 218459) (lf 16799544433720) (lf 218459) (lf 218459)))) (node (node (node (lf 37556871) (lf 27423184920) (lf 37556871) (lf 37556871)) (node (lf 8468586023) (lf 27680349208) (lf 8468586023) (lf 8468586023)) (node (lf 28105870991) (lf 15421648453716) (lf 28105870991) (lf 28105870991)) (node (lf 29151825) (lf 6697697108586532) (lf 29151825) (lf 29151825))) (node (node (lf 23529856651) (lf 15419383005238) (lf 23529856651) (lf 23529856651)) (node (lf 24878337687) (lf 14589766969374) (lf 24878337687) (lf 24878337687)) (node (lf 60999) (lf 67234015) (lf 60999) (lf 60999)) (node (lf 9024756340350174) (lf 17616121390122) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 81439) (lf 14177456397342) (lf 81439) (lf 81439)) (node (lf 17062194735) (lf 7191378906877996) (lf 17062194735) (lf 17062194735)) (node (lf 48719) (lf 16237689055244) (lf 48719) (lf 48719)) (node (lf 212277) (lf 34422185008) (lf 212277) (lf 212277))) (node (node (lf 14103629321) (lf 13215362726936) (lf 14103629321) (lf 14103629321)) (node (lf 102985) (lf 7473130105772086) (lf 102985) (lf 102985)) (node (lf 8671741968485542) (lf 16243066722318) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 218023) (lf 16248984361064) (lf 218023) (lf 218023)))) (node (node (node (lf 9293627408781830) (lf 13216058474526) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 32123999887) (lf 6415396690745374) (lf 32123999887) (lf 32123999887)) (node (lf 25469519) (lf 16247770109988) (lf 25469519) (lf 25469519)) (node (lf 64874163) (lf 16795512643620) (lf 64874163) (lf 64874163))) (node (node (lf 54600334) (lf 17480969944128) (lf 54600334) (lf 54600334)) (node (lf 8739122713) (lf 7893279110618152) (lf 8739122713) (lf 8739122713)) (node (lf 8670640303869078) (lf 8174062599686152) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 206083) (lf 8389846321647658) (lf 206083) (lf 206083))) (node (node (lf 38671498264) (lf 14041896491052) (lf 38671498264) (lf 38671498264)) (node (lf 17480567053470) (lf 8951422158153772) (lf 17480567053470) (lf 17480567053470)) (node (lf 54885) (lf 22292745228) (lf 54885) (lf 54885)) (node (lf 215361) (lf 8177091893829682) (lf 215361) (lf 215361))) (node (node (lf 31317118601) (lf 22580056088) (lf 31317118601) (lf 31317118601)) (node (lf 31329723081) (lf 7472856570040384) (lf 31329723081) (lf 31329723081)) (node (lf 120427) (lf 17615041877012) (lf 120427) (lf 120427)) (node (lf 217469) (lf 8390123883911230) (lf 217469) (lf 217469))))) (node (node (node (node (lf 83591) (lf 26220240950) (lf 16799282288720) (lf 83591)) (node (lf 8245123388097674) (lf 17478134029336) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 10354461197) (lf 7895344989902920) (lf 10354461197) (lf 10354461197)) (node (lf 28613165) (lf 16799266560020) (lf 28613165) (lf 28613165))) (node (node (lf 40705675) (lf 12530072972332) (lf 40705675) (lf 40705675)) (node (lf 58931) (lf 7190140077239326) (lf 58931) (lf 58931)) (node (lf 43603) (lf 25281209912) (lf 43603) (lf 43603)) (node (lf 64868023) (lf 6697697377021990) (lf 64868023) (lf 64868023))) (node (node (lf 41758355) (lf 28496949332) (lf 41758355) (lf 41758355)) (node (lf 25818393768) (lf 7895890450753576) (lf 25818393768) (lf 25818393768)) (node (lf 38427) (lf 17616112477192) (lf 38427) (lf 38427)) (node (lf 218393) (lf 34408001584) (lf 218393) (lf 218393))) (node (node (lf 15690632610948) (lf 14044580845632) (lf 15690632610948) (lf 15690632610948)) (node (lf 102083) (lf 13767280726062) (lf 102083) (lf 102083)) (node (lf 28627557) (lf 32795812876) (lf 28627557) (lf 28627557)) (node (lf 218447) (lf 8177092699136056) (lf 218447) (lf 218447)))) (node (node (node (lf 39129733) (lf 34142494846) (lf 39129733) (lf 39129733)) (node (lf 31855040165) (lf 14183076237336) (lf 31855040165) (lf 31855040165)) (node (lf 16247379040970) (lf 7895895282591820) (lf 16247379040970) (lf 16247379040970)) (node (lf 34288293551) (lf 12254091698212) (lf 34288293551) (lf 34288293551))) (node (node (lf 9505144613639174) (lf 14044991363118) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 8470160935) (lf 7895064474849310) (lf 8470160935) (lf 8470160935)) (node (lf 32939281045) (lf 16246171031632) (lf 32939281045) (lf 32939281045)) (node (lf 130687) (lf 12667215437866) (lf 130687) (lf 130687))) (node (node (lf 79507) (lf 27686640664) (lf 79507) (lf 79507)) (node (lf 8740695599) (lf 7190141956287532) (lf 8740695599) (lf 8740695599)) (node (lf 25475661) (lf 8388192490790920) (lf 25475661) (lf 25475661)) (node (lf 207143) (lf 16244131530800) (lf 207143) (lf 207143))) (node (node (lf 8104385361822854) (lf 17482165320780) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8036082504795268) (lf 17478134067246) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118375) (lf 34421659660) (lf 118375) (lf 118375)) (node (lf 215393) (lf 16243347216446) (lf 215393) (lf 215393)))) (node (node (node (lf 39657095) (lf 28505319448) (lf 39657095) (lf 39657095)) (node (lf 14914708015) (lf 17483234322456) (lf 14914708015) (lf 14914708015)) (node (lf 32132402831) (lf 28362950668) (lf 32132402831) (lf 32132402831)) (node (lf 28627505) (lf 16792291405860) (lf 28627505) (lf 28627505))) (node (node (lf 27824823943) (lf 14044585826368) (lf 27824823943) (lf 27824823943)) (node (lf 6697699689188502) (lf 17475986583582) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111315) (lf 14311925749768) (lf 111315) (lf 111315)) (node (lf 8989227831901374) (lf 16792292978730) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 5155429569463331854) (lf 17475991305246) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25954184863) (lf 13767012290604) (lf 25954184863) (lf 25954184863)) (node (lf 114383) (lf 22024308748) (lf 114383) (lf 114383)) (node (lf 210231) (lf 8316180115779634) (lf 210231) (lf 210231))) (node (node (lf 7661177353) (lf 14589757504536) (lf 7661177353) (lf 7661177353)) (node (lf 14112033289) (lf 7473267544726582) (lf 14112033289) (lf 14112033289)) (node (lf 31773257) (lf 16799264987150) (lf 31773257) (lf 31773257)) (node (lf 213369) (lf 16386960186476) (lf 213369) (lf 213369)))) (node (node (node (lf 27022135943) (lf 14040692201502) (lf 27022135943) (lf 27022135943)) (node (lf 32128196239) (lf 7259821627168798) (lf 32128196239) (lf 32128196239)) (node (lf 25469513) (lf 29975142442) (lf 25469513) (lf 25469513)) (node (lf 64349412) (lf 8390120394250276) (lf 64349412) (lf 64349412))) (node (node (lf 39660179) (lf 15420049113160) (lf 39660179) (lf 39660179)) (node (lf 16255315481) (lf 7893828866436136) (lf 16255315481) (lf 16255315481)) (node (lf 31765077) (lf 8174200038640648) (lf 31765077) (lf 31765077)) (node (lf 198921) (lf 16799540763690) (lf 198921) (lf 198921))) (node (node (lf 18979) (lf 17477870353452) (lf 18979) (lf 18979)) (node (lf 17071665) (lf 6767929756511278) (lf 17071665) (lf 17071665)) (node (lf 120549) (lf 25277518860) (lf 120549) (lf 120549)) (node (lf 200005) (lf 16799274424370) (lf 200005) (lf 200005))) (node (node (lf 31321313929) (lf 13217241782296) (lf 31321313929) (lf 31321313929)) (node (lf 7614145052117128) (lf 7262025213843520) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28087851) (lf 32787947540) (lf 28087851) (lf 28087851)) (node (lf 211867) (lf 17624179727422) (lf 211867) (lf 211867))))) (node (node (node (node (lf 99979) (lf 26881331267) (lf 8390129521055848) (lf 99979)) (node (lf 6588487205) (lf 14592978742296) (lf 6588487205) (lf 6588487205)) (node (lf 14649952781) (lf 7895482428857416) (lf 14649952781) (lf 14649952781)) (node (lf 31871060140) (lf 11429457447972) (lf 31871060140) (lf 31871060140))) (node (node (lf 53302923) (lf 14041901471788) (lf 53302923) (lf 53302923)) (node (lf 16654588003474) (lf 12528182651934) (lf 16654588003474) (lf 16654588003474)) (node (lf 109267) (lf 16247775352888) (lf 109267) (lf 109267)) (node (lf 25854794575928) (lf 14318927650854) (lf 25854794575928) (lf 25854794575928))) (node (node (lf 48049799) (lf 30115950688) (lf 48049799) (lf 48049799)) (node (lf 16537115) (lf 17477328760872) (lf 16537115) (lf 16537115)) (node (lf 113355) (lf 17616917786632) (lf 113355) (lf 113355)) (node (lf 218399) (lf 31187849264) (lf 218399) (lf 218399))) (node (node (lf 5299825684777029154) (lf 25807614016) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5840188786643076100) (lf 7895341500241966) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625445) (lf 16242520911884) (lf 28625445) (lf 28625445)) (node (lf 217429) (lf 17620151607352) (lf 217429) (lf 217429)))) (node (node (node (lf 51718789) (lf 26217568280) (lf 51718789) (lf 51718789)) (node (lf 31720821924) (lf 17481623703576) (lf 31720821924) (lf 31720821924)) (node (lf 14919441935) (lf 8952251086848076) (lf 14919441935) (lf 14919441935)) (node (lf 17486886587598) (lf 15964957597732) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 23526186635) (lf 23396675630) (lf 23526186635) (lf 23526186635)) (node (lf 5588619561984085014) (lf 7473126884546590) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8600133718083732) (lf 16386402865235) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 13449173378055230) (lf 16240641859626) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 49624725) (lf 34129116184) (lf 49624725) (lf 49624725)) (node (lf 17062723119) (lf 12530061700140) (lf 17062723119) (lf 17062723119)) (node (lf 47693) (lf 8389841758244872) (lf 47693) (lf 47693)) (node (lf 203051) (lf 34414305328) (lf 203051) (lf 203051))) (node (node (lf 6587436581) (lf 15421654745172) (lf 6587436581) (lf 6587436581)) (node (lf 20746823) (lf 13218598649910) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 17614234994702) (lf 64869095) (lf 64869095)) (node (lf 197987) (lf 16244152522820) (lf 197987) (lf 197987)))) (node (node (node (lf 52252295) (lf 42790936) (lf 52252295) (lf 52252295)) (node (lf 14910510631) (lf 6063278089326622) (lf 14910510631) (lf 14910510631)) (node (lf 8389164252630158) (lf 64071180) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 25303559741488) (lf 16243072489508) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 7258857692533894) (lf 14594751899712) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8668436978551958) (lf 7048716735240232) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111255) (lf 8313700577454088) (lf 111255) (lf 111255)) (node (lf 34560655552) (lf 34409108522) (lf 34560655552) (lf 34560655552))) (node (node (lf 15281266963606) (lf 14591115438120) (lf 15281266963606) (lf 15281266963606)) (node (lf 34276212383) (lf 7895341231806508) (lf 34276212383) (lf 34276212383)) (node (lf 12391577405141072) (lf 13491046991884) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 212283) (lf 16243076159538) (lf 212283) (lf 212283))) (node (node (lf 14107828777) (lf 11842310131736) (lf 14107828777) (lf 14107828777)) (node (lf 5912387943877872648) (lf 7895892329801782) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31333388969) (lf 11289871009812) (lf 31333388969) (lf 31333388969)) (node (lf 219513) (lf 67233980) (lf 219513) (lf 219513)))) (node (node (node (lf 27022140041) (lf 14594742986782) (lf 27022140041) (lf 27022140041)) (node (lf 16380782793870) (lf 8948671500015646) (lf 16380782793870) (lf 16380782793870)) (node (lf 30253883081) (lf 28368203824) (lf 30253883081) (lf 30253883081)) (node (lf 64342228) (lf 34423785508) (lf 64342228) (lf 64342228))) (node (node (lf 47003283) (lf 14183643782220) (lf 47003283) (lf 47003283)) (node (lf 14963225) (lf 7191378370007080) (lf 14963225) (lf 14963225)) (node (lf 25473561) (lf 17615038731272) (lf 25473561) (lf 25473561)) (node (lf 198925) (lf 13080607614000) (lf 198925) (lf 198925))) (node (node (lf 84643) (lf 15416554471470) (lf 84643) (lf 84643)) (node (lf 34544647869) (lf 7471617203530798) (lf 34544647869) (lf 34544647869)) (node (lf 120551) (lf 34404324364) (lf 120551) (lf 120551)) (node (lf 211273) (lf 13081981779000) (lf 211273) (lf 211273))) (node (node (lf 15967659052168) (lf 14591636559896) (lf 15967659052168) (lf 15967659052168)) (node (lf 8177645701662856) (lf 8950875086690368) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248619) (lf 16791481902100) (lf 62248619) (lf 62248619)) (node (lf 219519) (lf 8319481066606660) (lf 219519) (lf 219519)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149864587dcfb63ce61f32a88d6235da1ef3f4a1eb3f58ff182ae0aa3f44e3f3de8e3d879cf763de8fbd313caaa31361e309e82bd0c5c06a0c561df2848a9225d4e632a3874a25d4def0368b9b3988fc637b4b972e68b96277619734a8da102fc3022e680bd847cb0e2c5a11d689cfbe38bcf7a38b59db2d8a19539acb462f2433339a9a260cc854667661db2d58c3d875cb4a2f261d32f2a1cf2c08ced872cb0e33b59bb2e199b969cc13a2985a332c38c3d66ec0b20dd4e6b39a9a320cc99da15499ba69ca1770c2a175871cd9636e61c306ea1bf02b89dd86ec1f686dc30a14d61b304984ba10661af2a0897986ac21a869ca920a461a31c7883e1d1616b0c28cd614f60f72d18c3969bca3e0a459eb2d58ced66dcb4a33b59af1e4804939dc1220544e6b68283326768e6a0df99ea0de858618a4e6b39a85868694e6b682830a67a8e7612284a283d84a666d8e6a69b4e77682833267682ee39d8fc6393a1aa85a831601899ad39dd9ea6828e7686959f7047814539dce76398830a0cc99da0bb8566868833a2b88b76002809669b99b686a841a67d8c0a137813210d61ab0cc99da11599ad869c30a14e8cd669c61a30cc99da0bb856616199ea0df833d867cb4a859619b28489dd85acb2a85a619725b8cfd02fc0be0dc60c701fa0c5380cfca38061933fb8fa939fce7e376a129862cb0e3205a472de9a4585fce623f18e8a1474dd3374800d85bcb5e30f5abf3038a6138cc2fe6af485f21788522984deb37a8e310cbc2fe2d4832d69acb5e699c2fe0cb5a5f02d89dd1ddc72a1dd5a5b02f89dd691cd963204f8b02c836d39ece023f28e8d39ac1323234dd72d983270bf8325373cdfe05143330cc8dce69c8e7a39a4dcf0cc82fe0c98b5e6994333375833268c8f8a689913a69c433337582fe69c8b660cc801a44f9a266918dce67d863669686fa1954dcf0bf8b660cc801a44f9a2601e99ba66b80820059a0a10c8bfe69a845e3734e7b11d9a45375da723759a260c7a165375da7285b843a697852667d9a4666b812211d9a6a18d9a5a0c79a0a85f99f62f9837a67aa0f61068e7a3758e6633b833e0ce8b022c38b760259a6e86299b5863cfc6398616f0bd99f6697a16d85dc1f644f616f0be9a260bda16e67d606b0bf80822da832d699da6a68282fe0c98b5285d5a5f11a9a4539acb6669a9a0a32ba06a6998b7a2f24dcf69799ae69a886a20f8dcd376cdda39a4f8b0bf854a66ea18e69c4e4b3e28e49863c07a2d9833122bc72e02d88ae2e38799862c4ee3208d9669d618730ea1832fd8bfa298617f0f4a17585ec282298617732b9a6585cc23e16f616f0bfa16e2bb8af2150803610c616f0bf8332005801a1508b0e10c616b69ca1673358ced44ec2fe44e6163399a15f3f28e79856c2fe0058331855c2fe0cc615321d8dfd853c72a0208b6a1db614b1ca80822da8771851c2fe2d4832521dcfc639d486b21d8a3e21a614382e8295383cf62383613f284a13b2a4897984cce063bccfa63bc513f33585410c8c2fe0c84e573e98e55373d13e152854e68c99da0cc832668283e60f28dce699612f304813e10c513b2d98cd6150801a0cc4dcf84c99ea0e58b72122913a44f801a01399ae84b8dce67d84de3289a6d84dcbfe3124dcf048a1363738e620cf85661498536689613737f815184cd9ea44f964e83d84a212999b669b8132302842d84bc1da4b74c4f2a08a0e2b24c473118aee313612b0bd809612e834138dcfee38d61272de8bc5845cb4e2f141cb2968865071c1c600981c94f0ccd633d534b4d288e6845534b84588d24d2460f18385e218493c1848c30a847c26e150610b842a051846c8e62eba019845d35e2369345844c0922dc8341843d5d22ed96ad842e05e324a061841c30a82e804a07d8289840d7e617d9479531c3fe0fc8b522f14f0b09c813e2984de704c8bfe10d4de34f9820a5954bdb2f694c62ec9571268cfba3ef8de23798f0a38b87be268825983fcfba83ecf9e3c260f767a9a0a12399f583ccaaa28589162b260ef4e88bae4ed60eb061a0dd2f6cbb62eb94d52f5cbda2ba8bd5839caaa24f8a0e27759df0e5837e67760e32aa88f620388b5837c26a0ae60db2aba09d835c4d2834cc0a32160cf8338cb632c9f41833de1e32a9e21832cc0631f47ff09e80491fcc7fe26d87f1831c72a25b8b621dd60c30bf8b6a0cc4c073018c0229860bf3338ced82ec26e09c804982dcf6a82ccfd63cd60af09e814182acfd63da60a72208f2f3798f2d828caae1e3880e23c88b5827c78e22f609b1e38aaa23f88b5825caaa2428a862b14c8f3028435322cc8e2bf8c89824cd2a1b7608f04e8431822cb4a2f16087172865e820c52615e607f149855981eca0a17b8d3d81be06e556981a0b4946181be06e56982ce52c607709a82bd81ce07217d85d25df607351885ca511606f0b682d64ed606b69b9a6a3269a09819cb162bb9abf01e8331675c2ee0c559ab675806201599a9675dabe01499d5) (ReplayFast.packedGroup 6 0x3df8ae53d6cf862b94f573e08ae528ccf5e28c4f533d58a313d3cf5a28c49ab3d389a93becf5226a478b3be87890d1c2f20d1627b2a6a2798cec42a2c384268cdc03615049732848a8e25c4d7f2a88d7d81ecd1281e625f2aaa25d877c93e87759bb0c099b93e2c3023e260eb2ada0e9837cab68374de70c18de544fc30a44f60d72e4a0d5323c30632347671ca87651dcc72a1dc608f0c1a08d0cac2fe0ca43730c083710ddc3020dd44270c184252b4caaa2b44acb2aa8ac92b1caaa2b1436f0c0836d0dac3020da43670c0836525fc93e25f497724f8975207c732207476b1ca87691dbc72a1db48b72ab88b52b5caaa2b5479b1cb879910dc30610d442b0c1842910cc30610c442f0c1842d22ecaae22e48b32ab88b122fcaae22f48c32ab88c136bcab236b4d9f2ac8d9d369cab236945430c2854114fc30a14f453b0c285390b1cab60b142bb2ad82b90afcab60af4da32ac8da136acab236a62df285a2dd339cd22339612f0c1a12d825ca1682563332a28acf2aa8a162b341cb072a2bd8cbc076219632b08082898c9c26a08e86c20b2cab60b260772ada0758c8ca420a362bf2a58289377c8de8af8ddd8c7c02a086631b203886d8c5c2d2538631388680490b0cab60b0630f8a58d3d8c1cab28c1630b2c08bc98c1c23a1b2a0758c0ca72342a2d98bfca9208582898bec9a609662f73089f058bccaae1e389dd886cab688662ef30588698b7caaa8b74f1b3de8f198bacf423f862e72d48bcd8b8e1fe1ed4f373cd89a63f58e26096418705e818601262df2a1890a2b262db27e8fd18b5c5b235862d32a1a2cf23d88613f4cfd235862cb3eb8d353c1cfb63c161eb3518faa3facfee2a88fea35d4ebf87a8ebd891cab61e3890289162c717aa2c33448d458afc1965a361972ad86ca865609f2ad81b6827495724b89558aecaaa2b362b32698d458a1cbb27a3626b1df87bd829cfb23ed8f95377c8ea23b88de5a29686828968d003c00e3d88ddd0f1c3c66784e2b83e8e293d0cf7a3d04f1f3fb8f1d3e3e2163e3497324f8971398c93e3984f9b3e78f993f4cd3e16cc5b23f455d735895d38818ed9573e2ba34f55cb2eb87bd571c9d627485b5570c80e29855bf2eb87b552fca7a52f55bb6898d3d16ccfd63eb45af16b89da16c54bf342892e27ba2bd4efe26a34d495b24b89594acc15a0754537574853652f93be0b48a0a57395c228395ca24b8a7a4ac8fd63cd820a25652b3574853652f93be0b495ce8ac92b283c95be0b395ba2eb8aaa2828fae3c08d36352899e342825657587be36c88c62b455c314d94be4ef82d2573a2b24aca0f256f8aaa0b395ba2a98ace2b28db2231891224195d657095c68a188061df8c5e8298fa18afc95a3cd8f423f58f7a3eb8ff23f88d3635c8c9235662bb82c8fad8ade0ba0a262b314d94be2a295ce0b493bd14dc5365748ab609aa27e08e82be56e865a1b295d62a88d0a35d8fea3fb8faa4efa2ab282861234f628b17e8d3d864cd0a87c613f24fa13d56dc57a3acc6463ac91133f58ebd14dd1125738a8a2aa853652fa28a57495b634493be28292b283c95be81e8faa3eb8fee3f58fea3cda20e5758db22b48ace2448a0e57095ca29f95b324b873a254511356d853652f822a5748d1227e85d6149868a34fa19215e4eaf3fb8ead14dd5b6574a28a8aa95d689393be17b8ab609a86be0b0822e44492b206495b218a85361a1a2af1499ea98aad3be57495b68a9cd1281ea2a33ea8fee3faa2658a7c6fe0a4629b3fa8fee3f38d6131bcc6e34961938648ead8a5e2163ea4f4b3fb8f4a26a4d273488d262c9628f2aca24e1af89da368613b24fa1393b9ceea3b9628b56ea28a52f82ce4ef628b56d95d256e85e28a395ce8a292b18a4cffa3cacf9e3ca628b2a2826a2ad95d256d8d1283c95be280a28a3138aca57289be24ba0de4ef819608995c62a7877e26a8f4a3fb8faa81e628b5748a022ad88c6241891257195c22eb8a9e1df88063518faa3fb8f1e22188820568c6631782c28a295b18a3d5ba0b693bd8a2c6ce575608334485d6820628757488c6244891624195c256f95c63088bae3178cb98a0ca022eb8d4588acaa21a9a22989fc26a888627b27d88ee2af62772e18bcd89ce0ba0a4626f067804989ac99e1ef62672a88d1a1a38d75878cab61aba1e202782c5878cab61aba2228788276012626331484fd86bc93e86b625f2a189122b2625b15e8eb73ed8eb5895cc2281762532ac86be3688a5e0af624f2ac86be81d624b3548d4e2c94ce72518d4e339624706588b525ec93e25e49731d28971890ca9623e880e219623f2d18c3d88ec93e25c4f773de8f75045c7922774113044801204562372dea2332d18bcd88bcc6e31c8b2588acc6235e62271748579888cab61ab823a0af621f09a829183ac23683a621b09e817a0ae62173fb8fe9884caa2346867635d620f2a88d1a1a88d75882c78e1fe62073f58fd13cecf3a3588fb63f662031f0a1ff3cd8fd63c061fb)) (q (ReplayFast.packedGroup 6 0x94dc9ee28294a52e0ca7625647c71f787c62774b7f2e08b7e277653329a895994bd4aa27f989d94acb6633d652754fa5230b49445947c2d2501651b23c8865945c5265f1647b91e8abd944cba20fe650f2ad8ab21b8650b29a95cd941c226820650307d821993fca7657364fb1ce895593dca7a29f987193cd4aa62782d256764ef568a30f8c38d7593ad43e0b49535939cd0a34497c5938cf762af61e78798abd937cd0a3449449936cd0a34497cd935d27a4aa82d24e264d327b8a7a2568f4687d8eaa3f685621168d69922ca960a4625b171a1ba922a25a3ceca7a27c8f39922ccf292264cf896a4cb29e8f3b3cea395931c7068ae64c327ba4bf29e95cd92ee07e899a2163a664b792b94ae5f1a4b381ea07e3aa8fc192bc9ee92aca7a929cf3a25664a381f895a927cf423a9649b1a3a0818c8ca5e8c864978ae86fa26f82bd924e25a52a648f2978289896d7c2629a2661a382261498d1a8968ff5922d4ba511868e149a4877b486fa7b1615f8578e8d920ca5e290828991fe30e899475b1d68216877645f91787e991ecfea3d964772e183758cfc15a8cf647300581053c5c9ea3c5646f20b8ed191ac132012616f2ffa16d919ce3a22364631528645917c0761dd645b1cc8a61915c736219645327682c9913c6968d6644b3428d3d911c34a0fd64431ae8da190fc4ea321643b84c873d90dc6162ec8d4990cc3a678b4e5f3bd8e5d90bcb5a1db4d4334485d6350642b09e81a20ae642734288061df8c5e8a464231e689dd907ca8a8ae641b3f38d593becefa3ef641708aa20e904cd1a903c9aa3fd640b2d2a1ce8224ecf1918ece3f964072048871900ccd233b63ff1758d3d8fec78e22c63f72ec860235263f33d48f0687863ef137a0d18fac8063b463e7296886d8f8c77e86863df06380498f6ca96890880e8f5c7722d6886d8f4c2ca8f3c19e06a80498f2cbba8b163c73468d7544ccf063d491318f0cb6a1dd63bf28e828d8eecf2a3dc63b78858f1e3178d72267888d8ecc0a60fd49d327488c18ebc6ca0af63ab1818d3d35fcf2a3fe8d7d880c73a29da20225555cf57389598e9c22617482598e8e2ea35652d72a882263468efa3ff8d71377cdde4b56293220a29235c639f2a282918e6c9da0af4be32f8a3458e5ca7a08289598e4ca5621c638f34a86ca36b638b02781058b0cd0a8b04e3b3ca8e39045c0ae045638727f820a82d63732288dad8d6cc6235e63172698d3d8b0cc5e35c62b73428d7187fe20e8a5a0795a5c06e041569387f895122acc0622a881d5a3c5ee8b0568b1e388b55a1c81221956471df88854fbc0761da51332eb93bd377cdde44c93ee5a288e65a194e32a2a0f13e7c23e3e753ef37791324fba25e2318c4e5a48a862b489e226d89ae8b796862aa88da5a3880e83888b2056819606694e2591822236e8d86298825e5a58f3238d86920ab569729e895a25482028dc4ddf4fb969644c8dde8c5569b2a5a2b544ce35a44c89165a1969a244968a4fb86062818a7e3088bae352a3633eba3138818d59599cae637f4f171ce89562108f163cf51334fb96960b494e28d891325a651373aba08144cc26a27f913244d8a7282d8abe5a48f6e8bfa3563d482128c4a07a599638305688898dfc88e8a48d798b8ca761cea2e2255637b09a82893cbc88232e8f2e3e8637708b80498dacd0a35d631383a823a8c4635f2d8876d8d6d3ee8d686065a6635b4fba35a5a6a36a8d693ee313a35d8dcc7361ce81ca5a2636f20388b18dacc4e5a489f229e895a82c8fae2a2a0f286c968533fcc662234cf333f8af233c63672a28ac98d6d3ee44c91365a5a3628d694e209aa0ea8d996928d5a2fe084804a05e81dd8d9c9fe82d63634fb969608082d2538a3568d7c20a5a460b729a8abe82d89598d6c2d24fb635709aa3532a482898d3cc06321634b3088d658d1c00e3d6634334a8da18cfcc520d2850185cc35685c61e38788d358b6cbae1f062873028431830c08283061e326787b586ccbae35261a32018881844c07e1db59df20388b53fbc34a16b4fd72138a613f2cc5e2204fc73968e0e0554fb701b807625d4fb308f8fa702a89dd3e7c2320124f132348c2221088823c78f113e1ca728b64f8308ea1e1268ca062684f7f146a2853dec5ca81f43172d083153d8c2f286c4f5f2cea1a13bac392677441b0e7a1110cec2f20ce43430bc83410cfc2f20cf42f70bd84191cfc71e1cf47431c787411d1c71e1d148872a78885254c92e2544abf2a68abd35dcaa235d42af2a982ad35ecaa235e4d732a88d71224ca9e224488f2a7888d220ca9e220488b2a788893b3ceea3b34eab3ba8ea928ccf7a28c4efb3de8ef93c3cf7a3c34df73e98df53d5cfca3d54dd33f28dd13bbcfca3bb4e533f28e513c5cf9e3c54e873e78e8526acfb626a4f533ed8fb13a8cfb63a84f4f3f58f4d3a7cfd63a74ed33fb8f513aecfee3ae478b3b487893bdced23bd4e1f3d88e1d37ecf6237e4ae73f18ae5385cfc63854ae7) (ReplayFast.packedGroup 6 0x86d868633c9ed1967d4423acc2623ac659b09a82c2965c26a17186fa0a38a663f4659381d9ed208ba1b5963c26a0a1658b8d88d3d960c526510657b2288921222c806222653b2958da58ddc2368dd4fcb23988061df8fc9820c1920b057c72a197c53acc5261a28eb282064ef2418ad1933c9ee2809471894cdb2894588f6238c665d864971ad81920b162538e6a2ba26e89be8944efb3be8d45923c48637984798e6ca4629086be8e686be368647f28589162b557c72448ad1345c1b60b04be35f18be291f8d15820c22a820647f34485c6919c9ee29e8fd175dca76430c9ee3f44d175f18bc21868d1633c8a8a0a68a8a2aa87062b4a2ba244890626ba57a14ea1b62c38ce200d8d4309b881e2984d172f897c62f0a4962a2861a1718d4214990c28ae89ba75d95a233ca4661be8d15919c28e7b19ecf09ba1b575dcbc29258d424eb97c68a98be1707e53e92650c34eb8a0a3448db293b95a1350d7c62f08a8a1868d421c087060a3826e86d8ecb149868a7ae4d432a28ace4d397c62f8868a08a8d12171852615e8eae3ea8a8a8ae89e22eb8d412f8cbe24e08be21718bc22a2a4965f190c2629861a3b2a2ba26e8ace6128ad2231959e1a2852694e89122419872622877e70786fa1948da23118d4e308853a7b35c1f098828e1c48a5e1ae8d9e5d78c520598d1d430d59e1a28262149a53a34695b542ed1121914ecb36ca4912f8c61a2f08be25f14d1f91982ad2f8e4961718cf204a89f22f885c6925812a0829c39345e48e3684be336ca4cd081c26e0a3412b24ba53a43090ba4ed8526098868a2a98a7a1918ec23b28eba3a88eb638f8a323f3a07e155857215e82ae35a820e0818d16347812a0258b3e2f857c72f0861a5f194465f0820a70786fa33c9c15707c61a5f197c251189f22f0a49654f9c1e1a697d236c9d7686cca7a8e8a395707c61a5f197c2511820a2f08cf270757c72f0a496186a1b254da47e1c0870636c97c633c869a7dc647f1868bc286c8a8a0a68a8a8ae89ba92595361be8cf291f97c695f8a5e368657f2a28289925ca8a09a828e1c1a49591fc69a7fc61b32f08cf229e89ee35d861a2a2829a2a285c61c18ace50d8d623f69b533d4a1b135dc20a705870670e4bc335d861a2f09b5291fa48694d8cf208085c695f944229ea3963d1a1f63aa8fda1588d6a0c38c16960967a961c652121658393484626c6657f29a895a87d8fda928ca6a358648793a97bd91fcbc294d9b5233c861a86e82021718d12928a57e3a9a47e921657f171a4c1820c68a82064a3344a53693099975668ea729c8fd135ddb522f08d7633c861a86e82022a28db22b48ace8ae88c62788ea6244890695ea4a22a9826292a979e5eb8a7e2018d62665a54728c8fe1928d53254a9536951952d3a9cd7636c8a8a8ae89e26d4861a080a4a24a385c681f8ea63d092a28e5924d928ca8a35d8db233c861a86ea4a295f8526921c68a921657f4c6a2ba278a4c9928cd7636c8a8a8ae89e2080861a928a4aa50f64a335d8db22a2a2ba2788202171927229ea4a195ec5267be65472eba54595dc2ae4acc0c64ac6573073890606e64c3344a4c18a3e28e290a21d95bc42610c84de92ecd5236b649f256a49e156625b6c6844a7605c8f13784256d4cd761af826a0b0a24e276822e086807a723807e0138cf2186a1ba0dea25a2a582823119ec66d49f827309fb20be846220f81560c5a4b73958e05896cd761af826a0b0a24e276822e086807a7238cf2953a21e1c1a28e3548432896647f14997bd896c7061af861a86e9efa7fc863677c4bc31868bc25118f3a5f05d77511953e0b497ca4c88a8a2b4891230897a52f0c5262f05c5f30b8d656bcc40a7179d761159af12f0cd7633c861a86e82021718bc294ea25a52a959e098868a0b486466278ec23b28db23ad857a2658a8a5678aa62b49382244890693d9872622880628c625b1718a7a81f9ec63a986fa3d09ed2256868a27c93b52f0cd761af826a89382c2276822e086807a2f09c8f194847a12182923798a421378dad2f0c2021718bc25019c8e5b64bc335da24e08b821a01e807e01b802200786be953861a86e82021718bc2109a25a5d7942a723c9f295a5b23927a07d2f0cbc26c89dfa1159c8d2f0c26a1af82c206481b689389da26f87060a0a2ba8a38daa2958c7213aa24a0fe8b462f088724d289267b9625b1a1840a7634d77186a25a91f820218685c692d8d0a9308d76282a4ba50f4d77171820292d8d0a9308a8a34fa4ba3eaa21635d865a1a6953609aa21e0af870692fc9be8ae647f186820294d85c692da302342a47e92f97bd95ae07e927a39593bc68e93b6567959a56e95a9d7195bc43e1159aed95ac44a6c2656771d9c5a1109ab9958c43e1159af9957c1ee090631f004a31d956c07a955cb6685565531a386961a69501953c01600d8219952e06610c653727ea535951c77e8b8654301f8775078c19a078652794997c994fceb63fda26594ec22a08993b5))) (q (q (ReplayFast.packedGroup 6 0x9908c3a2fd8d9d9c3c9e62af670b29ea3a225667072a089759c0c96e1dc4c032de8c022c95c8f04c9c8d9bfc2d249562a3282a2a25a366fb0b494559bdc68a4c9441b004801607342f30bc84199bcc2ce4f666ef0c184322c480499bac2ce0b594019b9d902117993d9b8c5922e183699b7c3aa115853563dd91e631844263d66db2d483ea01c83299adc3de9ad66d737e8e599b4cab22aa8dc19b3c4f22e48c7d9b2c7e604266c71aa87099b0d5521ce95459afc6664ab66bb1a2955d9adcb869acc0a60dc66af2f982f59aae6a21a58ab22ad869255766a702c83659a8c6622ac8ab6199866a548436f029836d35ac08e0354bef2fba54635a669f92d81459a6cab22ad86d99a5ce0e05166932ac8ab6541869a5c86687024a68515ac56a0cf668f2fa82f5131c096131a6859a2c25603566872dd83419a0cbea7a6667f30c8b2599ec0b216f667704c8c8d99cd28299bd2c20b49251857c1267fac4967a6e15e1475def2e48f89130c0b207344af12b9e5e76084c27a6457772b9f4a0ea9e2912bc4ae7fa849a77144af12484ae77b457315d89a615c666b04c84ce10b6667019873e84c8149998c056675643f2fc8b92228a43d997c062675665b1f4a14d857e15e0bd6657048848e0bd52071ada081480d2064808049994c9da3678da22e484e6169837596ccb0282264432c4a5b29108c7d0adc2b61c5664f154854a71b664b99285521529c91992dcaa1539ead609c8ea609664723488da60b582723788ee60966432fc8c3998fc8b2230a63b0748929235c9f62358abd98dc1f204b804998cc9f698bca722af63f308e86ae0b163bb2808bae8fc49872378c5e2618d72262899e2afa3ba22049873fe8ffe3ca8f7622089862af662b3178fca3468d7d989db0a71d846279047db01d8b4e1f6876d988df327868cae7cb65f32ff8b5e11b8c418a5cbb22eb9605763c46e9795d1374494b217497c9744c5d61819441741cd0a8a54f733e68f71679c3060c0830a7449d8e741849e75a59cf1e78bc5672d9ce0ea83960f099c9673d9ce0ed838a67959cf97c99cd843c5362eca10d987c06e0435c5b9879c5a6bb844e6ae5c5b1149c59987db4e72f844a76e661b48f8bae47c511b2e88032008872a44981021fd8bae446512f149912d985cbae7ea5c5b1189c59984c12a18a65f7134a5f5983de0e78b854a1519ea26fca55a722660b7199cf21119c85981dad273c845e72166037229ad61179cf597fe12e302a5fb8238a616d6ddca79884426d661e78798d4597dcc0a10a65f30e79c3d77fc52654f5d2714997c9714dc527499e0610f9c91749c4461139c6d714dd9675a845a7145d13749849212d9d11749ddfe1239d25725c5d6181940d6ffdeb272585526ff65ef97b9ab210f9b0197bc44a1109c6d97adae675a845671465e72d78325978e4b667565df2a08a0e8ae65db23a9269975ca6e2af65d32be8b1e33b65cf2bd8b1a33b65cb1af8185971ca6e970c8ea2af65bf0c082fe0fe65bb01e897d96dc07a020897596ccb062c48c8596bc0f207965ab2a4a239969c8c607965a329f8c22965e2c28c4e3123fc659333599e989bc2768d5a07609a82c2085823689b658f33b8b6225d656b2d78c3e3118b0e8198a8e2158cee25f629734fa29635c6517275823622d881a0124e632848e610a6ca92085829993cca92887418709d818567cd9f20929bd193acb460fe61a782ea1a5061c1861ffc2760b182c208d87fd939cd2636a64df05f818a012649309c826e921c0f203980490a1c28629182998e6c90e0794da78928c6f3688c6e3695ed32bc8539688c19607759972a5828d3a9c3e20754d7726f89d61fd4be303f890e1fc4bc31e5818e22d412b3a9812a2f08cf235d412b7b48ea604a8be294d85c6665870629a8cf23589e4a3f88fda3dd8f522af8cb635259971869ed204a8be294d8ea66658bc26888d029379bf79208da1688ca6a1718fd1665c6fa1c08eab33c9fbd3a9cbe204a9ed21868eaa94d85c63a986be6654ea7171a4e63a94eab7b4812a2f88bc218685c63aaa58e665e4ea3448a7294d99960b49a2250f4eab7b48a7204a8be294d861a1718eaa9219a233448fd13aacbc233c812a7b48706171a302186826a09da1b67bea39a945412b04a861a2f097c252a922e48c85c63aa826a149938283aa4921af82760b0a1b6064817a5d7804a1a180f26fd824a6884eab04a8be293c427709d822e0af412b7b48a6a2798bc21868cf204a820a8e58f4687d8eaa3f685c681f9c161588d6a1949bee116967d04ac5c6511812a95a86fa1c09fbd95ac26a51185260b0a5921a1942a06492797b4cbe218685c67b497ca52c989e27c820a95a5ed32f88bc2186a5367b4a5965ef8d12171826a8af986e966ca7e3f4639b8e68289965cbe21869ed2960d7be3ac9599934ce5e1cf5ed31868bc22f89ed233c820a70585c66fba4c2194a4d259e5ed32f8a5362f0861a5108d12960927696793b2965a59a81d819208b9426) (ReplayFast.packedGroup 6 0x8f7e53625694a5836c19a8364183060a3dda15c19a077685329fa805a13cb66699684b009a1a5a11c6060888a0a3588fe23f68e2e3a88f52096856234e931e0ed861a4b068431a686925da630f342a30d966c5ee2828d12966683f2a4a7ff84fa7fda0ecb5633a68372a48a61a0ccaae1e3a19993fc60693f658f2a4a13b963a139a0bc132140682b06c80498ece3b210068271948285912cf529126807a018d616fdcd2a6fd682335080492e0c20a2e063b38ec8105a07c2d2497681b065a0dda05c6be06582c1950cb5a95067171e3a7158ffcd128ff68130298109a03cb6633b680b22e88c21e3892992ee64292e8c39a01e2ce3f34c2f30ba05d822c35a822680308082859ffe14e25f64e3231a4e19fec40a19267f79aaa7f316c8d393b8c50e1988c661bd8cc23e68ee19fbc6f65748d5d222cc66222620b28588fe88267eb15085c19f9c21208580498d8e36234d67e30d28f9e10784f19f7c4f213f834e0d4a0ba83267db09c82919f5df6e76e86367af67d310c8aee85567cf1cb89422774d4300d894a35062730c285422c6a27196fcafa2c28bc696f67cb1e58919982c3e61f3808579be60a79b845a10f9de579bde921139d8175edd7a11784427735d7b79b845275e67c709c881a05067c36a79a921169a99271c9c6251854216e67bf7c39eff1bc9e4d1badefe1ba86f278c5eff7bf86ee7846777199a7759eec9ee34f569323a88d24dc50bb42e8ff1037ca0229f873a5a487b5000c0de00080e134ecd3a2628d49880c8e62eba2019edcd0a29fa1f19eccd3e3eaa2169db67af3ac978d9eac2623b467a727ba7099e7c66a9e764bf0b082c6291a4bd1f0c8e61f0568b342868287c495706689025a247c329d873a282a2822eb8fae3eea0b283e895609287c1145c5161bd6263308a26235767a33088bae23988061df8f2d9e7cd0a29da1f19e6ca1623f8ac993fca0a082a4fd898ca022398fda3f78f523e68c222eb8d4a1bc8cc5266caa62018a3226689920ab8882056a2619e5ca7e9e4c73a358a78f8ba89519e1c9069e1a78b26d8ac99e1c19a31e88bd83fe7061cd8d4a83f87b59e0c23a1b0a0759dfc9062b289b626f88b629682b993eca7693e677b2ec8bae4f26777197866a550677349382d649d662306280e607560cf833a6219aaca7e8d2656f04ca56d90dca0a90d620327aa2018b8c9ea8b866939aaa691995c4429956647237a64594be53694b568f282968d1e2c7221e264ef2a2a4ed9c3ca6a9c367032d8a7019aac48a9aa665302ea651933c0a295763af282a4cd5a1ca965a1639708ea3ad0c5c9f28e542ef0bb83153d7c0663d754bf2a894bd9c1ca0e9c1676f19aa3699dacc5e35e67673e68cc5866c93e86648ab298813622a4f132018a7e3c4674f1ca8b1a2bd8a929d3608309aa0819d4c26a4815af31a49af19cec652120671b19487198b4c2922a28db5815cb122bd8c3e47f52379388fe1480ca6a279a4a5450cc22309914147fca969ce50532c68af633e42472c68af633b920209199ca2c48b062a2923647f8c222b38db231f9052815906d800e2de41252372a28246672872a1cc887241252036728b062bd92162f1a0024809235800d21647f597f1ca87328b452031caa03e008804600f80322a2997e48091e227b8bae814a00236ca71a9cdcd0a34d8faa8b3e216801c69a8da597f1ca87328b352371ca87328b4921147fc72a80f99ca30891fe47d92321cea009485ca1623fa36547fcaf62c18bc63088246672a04247ecbae4104247672a75236c8b062c4924a31fa7622bda7562f18aa647e9212478921647f8bae3428a022368c5e1dfa2c265f8ff63c189aa89a824642851fb2c18b1231f8af62f1872a30891fa973a03e48c91ea48d921a2eba00580fca0e2a0a239801cc5e80f51fb2c68af62538cea47e524b1cc8b121cb8b06241a73622d51fb3088af62c18bc61ca8b1231f91fa1ce9ffe8018bae4928c5e48851fb47e91e6815cc5e81567631ca87322a18912218675f1caa75b2c68af62838a829d367571ca872e2c18af628589161fa87ee03f8bc99d4cb1a2c18af697797c691f8cea2f1a25648491e22eba0519d3ccee88e674b2448865903cd5629859cb2bd8b1230f8c3a1ca87322c186522a582922198a5e9d289128b788f69038db28ae89ba672640f4038b062c48c7e2bd8bc62a9822241b906641090523178a0a3428bae8b0877e65fa40d9d2c72a2c48af630e8a961cc8c3e21986529d282d267b890e2c18af62f1a61a2c68af633b9fa59d2c72a2c48af630e8a961cc886623199ee243909a42d8a729d1e6329d0cf6a9cfe206358673b1ca873221c67370668c8222c673324388656f1dbfe70285466f1644332088c167bd05e0b4900d672e4423674eeb4318bae426438767283863ba9c460e999ed9cbe72a76a845a75b672b10f844e78867276c19b3e1119ae90e1d9ca6839c7e0e19d199c8ca9225d671f0b490c59c6d21647e873a48d6717060881a22d6713)) (q (ReplayFast.packedGroup 6 0x80bdfbe57a9fb5808c0e23088a7e20887121948c466dba05e663a8a2831882e80359872fb85c60388c2229f998699b8202846598780b80e236d8bee1c087061718212085998618a8d2a2ac8a9224f8c22208a3727f8a08a0aa8a126eba74e88e811681aa1a689c84862c5a0218dccd2a3119f3292ea7da1508aee2bd8afa2d782923e7847a29785c210d84d236b59872fb861a80b87021c180e208482162a48c22208a1b66618a129d3a23a1d59fb230ea6422c58bfe12ba1a69888eb25c0602f0388bee1718c220808a7e80ba66e846c61a3aca846510602f03889669d3a1ca20895ea2fb87021c18216308a02ea138486085a176808e7d60c1a021822cc2229fa296a25602f03889669d3a1ca20895ea2fb87021c182120858a92308861a85a998603fa02e121a73a9f6829207582fe10d818a82e602f3aca7d6466a023a128431661c7021c18a7e3b2a8852fbcc222088bee6619d13817a71a3115987038882257a8c222fb99865715a871a6a311661e71a956a17673d85467bc55c77d695ea7d94bef0388db62a48c22208a8b674486b22fb95c66618a1288e87561c2865238c8c466da9e9273c84564b95987208892aa328bae239a02ea2fa021571cbee038a8b636d9d121ac8c2220899861c289669d3a1ca8319a8636d9d1234a86b20858652357a1769568fce57185ae16d8e360c0834a0878f9e10aa08a0f787ea248a7c605682620ab86921819425822c4021fb8b4a248a4028dca7c5661c82257a892aa32a40a8464bef038a8b66a1837a36d9d1234a86b23088a7e1b98aa6208870a194a08a3119b6a7f899867a482a60aa9bae95b9de61108bee12481227a6608b36d9d121ac9a861c2827e34a8ab20858a9224f882283189669d3a17616b85b60c08f9e82280fe35d81d666d81363538a61822da86744a8ca308870a1948d5e9568fe23f6a08a3c38f5203193bda32c60651d53bf2808bae23993bda2dc0e23088822a2d9f5631186527c268c711ea8c32ff8c39874cb4a87468bf2d18bc6a2ecafe30e68b720895ea64d88228319f2229fa8b36cf882ea2868af121847a1c48bfe1ae843530bcbd681488223118c2e84368ab19494e21dba14e2d68485a1fc9ba26f85b5822c3f28228401a1eccd235561cb2bba1c9802cb0e10d55eb7cc99e94f4ccd23558aee90040e34f480e257aa0099bdc69a9bd68770278101802c2863088a8a2088652311a00a1c1a05d802cc228028db2817600b3089f56357998670b8fce7d4855273ca00a9e6a875802cc22208a14e802a85252b873a51f61ff36c86b28d05f5370b9c530939f5566fc24e09599bd6e4df160aa9b91701c3fe0d5834e1b85a8718186024f6562b16b85be08c85410bade227d08ca27d440e320893d23088cf2a098c46817a87a20893d230880e257a962a49d82ea7d5562ba098c4557ad3d233c42eb093a7a64df420f7cca839038cc224f48822a098c460388cf281740e320893d21b98c2233ca826311a87e7d59c2e1e7824e0ba94a6391820e1808df64f680e203f9a854f4ca927148a0e4f4a4c60a153d30a18c221948a0e2a4a1ae9c18b620a28cee3338cd62c7a5de208893e9d3a8aa1cd8c4e2318db229f8d5e3f88f1a21088067018aaa82e876e855a79a1e487d21f389de100823e02e838658a95ea87f93d1701ca9296d9bfb9929c066f085466fe68ab2d89f3233b68a734a8da9a28e7aa906689f78b9f623289f4d8c4e3128da689b26c8a6199be66e2eca8979fc8d59a22ccd6a0363bb2d58b5a25f5f332bc8b0e30e5c53714828568ddc060929a35714cc2271488221948c467cc9c32a229f5a1be9fe69aa868a3f6931e3d4861a34e8bb299b5f331949c5236d87062ac92762088c463088a927cca13e877875a1d5872a33ba1563578b1e333828a3f6a0ba3d4879281ea436866823e02e80a20fc95ed7ccc82224a86067cc88e64d45c5329f88227148a0e9778c4e86ba70653888c624187362d8a14e33b876e96c829a01d87061008c223578fe23f68f1a3d4a3ba2108806a23d46e90d9601714c822a098c463089c5270c8286308a88a7d686fa7a59fe60aa9bb2a239a8a09294021448eb2a24d3da1869441a23c8220749b6e80c883632da00e1f6a045a22c54a154a05e7bc913a73d5c53714a87b1c18285714dc520a165ff1819f05714e88a84fa1de1d58cee3338cd6900875aa09a15636d8ab230888223118a9224f86fe36ba5fea1e94029929c5270185466f0688b3088822a098c4629fa87e1c1a88a3aca885a22cbd68a59f9da21c5c61869792a20cd622eba7f1a1fcdb63088822a098c4629fa88251d8d622eb88e63f78eb23e6944232e86b2314a87da20c28630886fea1ec606a1e687f34aa48236b687b2089c067c5824a0aa9a366e481d26cfa0ce7cc87da20d9f219eacaa69ea687729f8aa6098a8063b48806528687327b8a02611686f027817e9f9686b34485d63f468672ff84299d0e7422af68631818fd1a17c8ce975685b2d7a155) (ReplayFast.packedGroup 6 0x8185bf77449bf5657cea608080e2a358a7e657a8eaa3c834a088a511657cea6038995d6fde3de0b3980d3a9c0e2a358a7e571a53633c9bf6196a1de0988d623f48fce2698e363ae82ae191815a3729c3a7d9854e3a99cfd6fdc0e26fd96897f0c6666035bf73729bf5657cdca29f88227fc995e358a0c657a8fce7f09fe620aa7a9944ca0a3588fe23f68e2e3a88f52096856234e80c60c3a511a3fe4027fc68fb2d9a401a3cc66651755c703895c65a288220a18dca18c8a9234a86566fd85821b1a1de920828a3678272323a8f2a0fa8f773f9c3a1539ef9a3cd5ea872a1ce11f8c860f8a8ef07988a207568eb199a8e71a49719a38c02a0d5823e44f85c1571c0e2a3588223728c2257166f38488289873caea87361df4ce829e0b3a77184fe6f257d4757284a1de84f87569d38cee2c78cce1d6a35209ca0baa36cf9e73c568ba368a7e5a2a8df0b394b5a36e85260768d717e86065174ecf3b38d61a2ecaeaa2e4d332c18b1a34ca7cd903cb1a2c4873290368d32bd8b062f14b7f2df8bc5a33cc227f859bb0fc99ba10064432c1872e2c4873291068cb87d8fda9aa68c70c49c9d2c2c19a24643f72be8b0a0c082fe2f183f5573c9ee57358cb63998ca1539929a2dc12a1c663c3020a3c1a2ccbb2a2568af1da807e0a168ab2ff8435880c24e095a201a25cd0a1a6a1e9a21c07a699684b1e58049a11c7e62f541e324081e19f7c0fe0ff4de71358de59d9c07aa1666df2bb8af2355666f07d854197fc4566d355bb28295ba822654b853a03d931ccce33b8aea34c64bb0aa888585aca0e86ba35e9c1610f7d59e2a32b9f49822ca0a0888259808c13e10d5cf31e4a199701e12e2985baf2ff84316a1c0e60d583f168dc2fe0c18479661c61a10056371948c454efd9be68d4c2f9d98fdd2fbc71a1c286b236d435f0d785c1038c0e22fb998633c9cf22a28c2220893be36ca2ba2b3a05e26e8c2e9c486529f68b5ea2b53bf29f8c226a193be1719cf230882026eba31e3088202538a61e079a7a6231963652b984e2eca43603489a14efccf230882024ef882229f8c2233c9c0673c8202311a71a36c8c2229f870a196a312808a7a658d861652b60233089bae5388bd67d2a7a62ec96354efe05e7d58db23088a7e6a18c226eb94e24ef5cf32088a7e308812a33c9c061c6870a36c8a7e308865a8c4820229f9f0a3588fe23d09d1218194ad701c2021948d5e9538c463f89f566da8f427a49d1270184561109cf29529de5744c9ee2565c0718193fd6ebe7a64e153bf3088a7e9e98d5a61394ae3f88fda0958f0e3d493bd661cbee0388c220808a7e661a7a635694a658b9b933f68f5290d4e6b2d1a8ba39a59872fb80e2308820229f882204a9b926eb99863119f563578fe23d086068f7598736d812a194870a1ac8d966619e2a7d78ca2a255baf04a9d116e4cbee33c5987661a7a65ef598717ba7a65294bef0388c222a48bee283a5de661a4c61c09b927019fb20858a92a13848685da1ca3089bad701d9866e48a92283a4c63089c067ec489b2268a61701d9861869b9297787022a48a0e9318db23089c06308a6f67db5c078728a92283a4c69d38212085a022084861a85aa5de1c08a92283a4c68729baf0a4827210ca7d56e4e5de1c08a92283a4c636c8aaa24f8c2229f882231195ea80f8b5a7c8a64230e8bfe2fd84ae298a11e11ea06a18683ca13d9a863b29709661e5de36c8aaa2a4893e30899866e49bae7ec9bae24f8a920858aaa9778db26619c066e48c22a13848629f9a868225baf24f8a920858aaa9778db26619c066e4882231195ea69aa03e2d6a8c56e4cc22208865209f86fe3578c463f68f526e493d26eb5b932088c463088a7e6e45f232d68bfa30e5c07843a5de36c8a0e9d38c4e08482162a48c220a788227c8a03e7ec8b5a9f68c3a1db870a2c587ce1f49c060125f2336c8c2229f882283195ea872870a196a312822a7da7c8848210d86aa8dcc60617594497c8cc2229f9936a2c9f2189cca026d4611b3d48d49822e1ca822610f661a5de36c8c2220886521bf8c468439baf7d59fe21a69bad843cc223578fda3d48822311827e2aa8a9224f8a7e4f49b936e49a866ebc60649f5b936e48d3a22a8ba20ba59872088c2224f8a920858aaa9778db25388c4e2419bae6618bd68469fb25388bd6872a84e121829209c8432716853684386027d0611b194827e0c8a11a7a4a0426daa6de73c611b87293d2298881e009813698781d5661c8220859bae9778db2283a74e0848a923088a7e661870a196a3127eca1ca808a08b956829209c8432959a5fe5026023121a73a9f682fe10da6220125baf31195eaa2aa03d661d4e29778db231382163088822194827e1bf8d5e3118fce3f88fda8858f0e3d4998680f9fe21dba14e0aa8b4e6eb81d210059872088c4631389065388a0e9d38aaa2a4893e308a1ca4f48a6284b881e00e81366e481d69f780c64ef860651fa44e5054bef6618bee308882280886fa)))) (q (q (q (ReplayFast.packedGroup 6 0xa3f8ff2280a20651d8d5e1d2890e8bb6513a44a512a0869170b39489a44e9120c7a9161b9a3de8b7a3aea3f82ce49f6917a44a5120b39269a44c6e60c7a91236e97c5a3fc5faa3f69131b9831e8f785fa94494e28eb82ce524a8ff1a0a30d821ceae8214edb1d28a1239c80ea1fb431f3b6831ea3f690f1d287f1a3fc2ce0b5a59da3cc5b23574edb0c785fa0b3a5121b986263b68cf27d98ee6a3c8eb249768f32449f3a78a86ee3299f1a3659f5d3b6c2ce9448eda3b9ceb250e4edb31385fa0b38aa68b7891223d925e499926e344822a2808bae1dfa2723be8be33f68a1e35845171d28e625a1a8a10c7ceda0b382d61b98dca0c78cf21b9a8f27fc86c67a8850e509431f9448edaa0886e637285fa0b382d649d831e8d88d3a4f68ba22eb94761d28be10c7c2ce0b582621b9a8f234a8faa3eb8fc23aea2063b9864a357a90e1bd85161018c16509851a9ba847e1b193da0c7a8fe6fd68230b382d6522677b3f6a3833d4a3617f2e86a2214edba08a3828b785fa0b39fcaa438eda3b7a2063d48d3a2eb94727f5ca7a3585fcba088cf28e0a2de17e82ce1b9a77a7f586c67f29272a4292657f5d422a4294157f2e25e26f891234a834a16f86667f29e5e32d9fd60fb81e59dec6329de8bd67d268238e0a2de31388c624488f6a0868532f59f69a08c5fa0b3926649ba272199877e3b78f263f686f6a1aa85235763838e082ce944a8220b385fa521946aa42ca7aa20682353892699e2cbb22eb95fd8e0c5fa0b3a512313a5de2a088c69e2a90a3b78f263f6a86a3578c26a4386661bd851a326941a49a909e42893f64f386c69e1a8228e09481a43c67a14386f5a42e27251a678b313891649a636f2a188f69e2a36da36c8f62b268d72458c4da28c75aa36a7e5a1aca22358679734a835d9e4ca7e35965773578cba3e68fdd266c98e26665130b5800d917cbae9cd6363180881d8d2c73a8d2488b29d88898d2c9ee29d8951222c73a2eb88898c5ceb24c762632ac8755882cb5a1d9488b2808889878cfae485e2069aa500357486f53d6cd129624e470008df63914f3f7b59c221539cc9316ca029e54ac73fd80e33d48d35003c0e20038829260cdda381493b0d283f924dca1623f8ac5222c9523cfa0b283e8fae878481f2ec8d39058cc12207400f22294e25c5921649b94e240290022348c222018a7e2a98262358a8a23f38fe23f68982264899624d893a3c78ea63c68f5234d88863168c5621088462ea815e0588f5a019800d485d21622254971a0a3694accf061ed499b3d4a315222ca7e5c58c22222a20a26692b251c946e24ba8d54ace3ae2eb8a7e8d2a7964ac9495882e3ae29f92729e49265266c88a88297162a2a4ee36ea7868eb8c22199899a505850e17ea7ed266ca7e8d28fde3e68c222eb88e69e58cc61439421222e20a5c5a3de8d88c4e231981629f8aa609886668d28fce3f88e363ae8f1e1928406898946e201888a3b49416260899a1b1a86a50d63638989265882d716498971629f8a8a538944e2808c222eba20a8d894129e1945635892b31df88062398fce3f88f1e3c388864aca2698d8d716538944e2398bae3088a7e1a482622808d623f3a3629448e36269a575882d4e25138a025198d0a8d861af2eb968d66bca0e86b4e731cb99ad1e2c3421e28e711e3c8fe1e38a16917a2095c5c2ce5c5690734a86c636b69032eba7f5a08e6220d28a8a2aa995e0758502107842203c8d86a0862f334a8a8a2aaa2f21e388fe08f8f9e2b1a0ba2068a6236188b1a14cc9a2206513356a3623f8899e3c387bd5c5ca7e2828a8a5c586063588fd23f38fda265a7aa3d488069448d495c5cc225c558172418c4d5c5d816a4086065c55b53356a7a63f69b525f7571753882222828a8aa148d5e241a7863f38fe207981de38d8e2e3d080c6056a08a080828a09782ae0c586925c5690328286065388c4e241a85329fa58a35789963f68f52352a852a35c806a2868532eb97d9605cc2260565134cca79a2eb9329605e3de605820a9e963df36ea5dd605e85260561df3d4a13f34485e234f60a72d18bc57f0ca7e7174def0bc809237b568b5a280496fdcdca368595f0d284f1222c8d205988895a2cf9e0d580e606387960304e3b23481660ab8e3a22255c7323a02209c8a613f9cd3a8298cb93a9c8063c78ed2264a1a122ac6661a6981d20ac0e220a8eb25de82ce510482b038a8d629f882a18ca13e22a8d623f88fda3f98e2e3a88f523b98d3a3a995c608085620ea83b61bda08a5174ea7a358cf23729f6522ae6aa038a8f20888a0aa35882a84f8fe23f68e2e3d08ea23d4831634e9fc2571820209683b6158482b038a8d65a28ab229f88223a98202657865a87782623588fce3f88fda3ae8f423a88f52192856234e830e6fd893e2a482160848dca20aa51222aa3dd20aca7e208994e7efa7aa83195ea7e1882a7ed48ab09f8a6222a81d607780fe2258919944c30e2978d9a86aa3df101865611f95ea7a88ca2) (ReplayFast.packedGroup 6 0x1a9970d425c2d25144fc32bf8c3d3b9c54e73f4cc729c8d623f88f7689e4bef3f88d6120acf763d08abe25488c6915475723a88de5fb474f180949516dcc26817452f2ffa08d078c74e078882a5228a96967852e16d88c623e890e52694761df8a022eba73652d86b234a87560808bee1949402309a7a652982160848cc52fbcd2a1ac82922fb8a5e171861a36b8d3a2f58c523ea9f6a3c782aa2234cc72eb8a0242c90b63098d5e3f88fda3f78f0e3d48f9a1efa3f634e8cc603193da1718506075a172a4894251d5e826920940236b8c26314a57516dc74e078882a52290b242d852e07981de0278d3e922a2be08085b694da4aa52945b7194940202790b242da86e9f994265a181321a4840a6769df21bf9dc5078c74e14b882a078875629c89fa3ac8d62a018fe23f68f763d08f522af88c607981de0278ee6080806e744821a50f94ae07d81ee1ac8d2a8fd85b604a93d53b9e826815a2be9e390aa34fca96296a32e82e4cc3309a8f11d5c52e1d3882a07887562a58a7227e8eb2358a8063f88f762af88c607981de0278cc21948292296a93e21ba61e6728ee69244cc307781e608482168158cc225c874a34fa1ca21a8afa30f4cc33308ee789e9095330c09e0848216a1b804a5a181321d7a15689e8cc134fc90e1d2a39a03a96860124cc351f94364fc94161ac9af11d5e8268158e628af8a7227e8d623f88f762afa27a23190961d54a3329682911d5ca32079809e07741e329c89fa358a8063b98fe23f694923dd8f423d486b22af88c689e946a1d58cf25219d12080a8264fd8c468fd88de3099fe24f394821a480fe07894191d5cd2a1ac8ab2428909e1d5875aa28802686986524fd875a428909e07981de03fa86e95b83226bc94191d3ccc214b82d220a8a0a3f0874e8c7a54e0808a9618182220a793be34f86520a4826e086807e01e806e890847a8e681d607384d657da6121c24d3f92a96d51d3e8268afa0562968a9634f890e8e680ea03d886e219a0ba1d38b1630f4d3f2a586062828d3e30993be357820a3f6a27261151c32eb8d393f0e4ca61b4cc314b82d220a8cc247082022a4860648286520a48a5aa4f9606031a08a37a8fc234ea61a2eba29647ba491581c82a14b82d23308a92470920a1948292296a93e0978216181822207581e605688c623e95f6581a5be5ec818a82e8eb246757b30888eb25ec97925c0877e60bc6923198d1d581e2962f5862a7c055f707988c6075815a19482922978a5a0978bee186a29634e8faa38d82ae196871236d8d2a36b8c523f98c16121a06a21c520b08093be81592094efc6062828c263578fe23f68e2e3a88f52822856234ea07a8fd80c60c38ba22eba39a5e49986581520b08086062828eb233f967a5b9920a031a08a37a8fc234ea3f62eb853603f96a9482cd2a1ac91460858a928e681d634f8a562968812368a48a9f98f9e1c1a679472cc169c984521179d6d470c82a14b82d23308a921818a0aa09a2be398a0562968eb234f8c263578fda3d48d3a2e88bae8a5979247ba49218693be100a56a0794d3f5aa8bae34e8fae3eea20683e8d5e305886e21c88c623e8736a3f96c9330c6062828eb25e88cc233f987e2ac8d2a08086062828d3e5af8c263578fe23f68e2e3a88f52822856234ea3f6031830e2e899865864d3f080920e4828a9218186529f68beea28861a60b961a8d880d23ef8e2e8224cff1a6a30d330ceb25e8a8265af8c263578fda3d48d3a34f8bae342982e898987d2b9c77e33f4a332a58a5a82e8762219452f20a831e14b945e51489fa28c945aa4ba9325134a3327e8a720c78d623f88f762af8a9689e88de5139456203a93d14bc31e28282d214ba4ca603452f0c7882a0b4860609897f628282222a98a322888dca33082022b98d5e14b863257d9f662eca1ce8759f4d2b9cfe23f68e2e3d4a08a34e80c62e88bae5f8890ea43452f0de82020c7860647091ca3098c1a307a8eaa508d3a3ea8fae3ef8f1e3a78e2e1568562822852e01599d60318e4e07581e68e68ae605688fa5f887822219805a50cbae32b97e22439e7da3acc162318cb221a99da7a84cc30c78eb25de8a96098a2be9208e6229697e22eba73634e981e3ea8fae3ee8d2a6fd8d9e38d8eba8818f9a5c6a8ea3148d5e0ab864a305849621b88c63304a332a58fd235889963f88fda28c8f522008d3aa4f8bae5f8693f243a93b1d2886520ac82aa4dc9fa970ca7e3588fe23dda5c186fc0b686f693329c89fa4808d620808fe29e38f76231a631a4bd45e514945a29c890e9e38202480678f2a5a78e8af692b3cc8c169ea880221b678f296886635887369e363cb280a3c9a49cc528db692305f80498f5e3d6219691f2448c4da46caf60125bf734a86c66fd691320388fa21b68ff1df87b5a37cc2635763e3232a3e1a08e22ea4165130d28d2a1b185bd8bbc202744ca7a74454972ee8d390c7c31ea44949694da8fe0b5a8dd525e512a44831e0a782d60b3a77252d9496)) (q (ReplayFast.packedGroup 6 0x1df8fca8f8888658f8c6605695e21b3a421448dc5e58e93de0a995fa53882ce535a0ea09a8a8a44991220a2a61e0808f4e587960a3c8a0b293e963205ee7e605e81d53d3d3de0a995fa0b394d609aa2be0809c5e58ea91e58c94e25828a0692a42a74f79c5e58e94e25828a063d3865214d8c260a99c5e58e93dea47a1b258c4f4f717963a2a28f4e98ac91260ba48a0a18a5a01f88653d3dc5e58e82a758782a657ca62a3d394d598ad4e2582a77e894a752589963e578869e98a4f4f717963a30882a657c94e2582a97a58c9816a59962658f86a298a42a7717963a538960a239a27e5358c22a5e9632605a966589963e3178fca3d38f2a0a98ffa35e697b4f78a0686c582fa47982d717ca724f792c60b494d60b695fa9d495e289f95f24499122a5e865214d85261a1840a1908ec23aea1f63f38316717963282b961da5ed3de0b695fa0b494d689f95f24b1a0ea27f9126448a1a658c820a0c58f4682c8dea3daa3a69c380c69694befa5e8beda6cca728a6a265a6bc26214995b5a6ac1b68c94f4f317877e2a888063f2a2923c8899629f8f4d9dfc9069df69a71be8625a68c58286d699f49582ce4a15c0f70385521539eb5703dc0e1519c019dce772498699b7319c1a1539ec9a65da561eb9f85205c81623069933288cae8164d7f2348d7da63d61e58594be588698b201892e951698723788ea55e45eb34485ea3e166d79b582ed879c9fa879698304c8435a5fd2163c8403b00f803a009a1a5a5ecf769c3691b0bfa91a699697701c832da5cc1321094c9fa5c9e8e3279e7da5ccca6328a025a5bccd614e60af2a4893e2ad826a83aa21e9d4a2be9f9865205e881282ba95229868730238eef01480d90bccb320bc873e3bb8e6572fdcbe1218de611e5cbf01e9a6a69984822bb813213584356aedcbe6ae682f10aa82e10c4de3378a8724b3456b0e38569a5adec673085467c2645b2ad826a916696736ca5dda58c8b222e879606e695f0eaa65d989c096128834197fc0a60f3810d729dc727298396710642309a82c172fdcbe97fa62572fc4621169b096aedcbe6aea6252e5cb96908695b1b985fa81c6957346857da54cc0e10a694f2a78a6e8fa694b70e9f661549cfda51c93e2518cf9a50c6e6032693f34a8dada4cc99e35c692f34a84363038d9d9dfc1969df8a3e291a92b22da51727582b9846c01a005846a10c8b0e15056531eb873d593c46ea1647c32a2a11a5988d0a593a0f259293e694596522418c4e1f09655846d64e308a92a5958c4e977891636c964a3778a022eb93e6184a11a3f68d5da4ad64e31694e259269233089f6d304cc1210b6417175a4151c3cdb21c3690f29c89fa342a36a91ea3123fd8caa0386873313a91e241964e9689651378d65637894bda08e24aa0866a329ca399984e61218963db279a3d97c8c9faa1c48532149f2193ec9ea93e66939a8a691808cc128086517234a425446c72e446513327a9131869c29a869650b08ba515905c9ee9424dab2a8a415274c9d236a562b0d29629a3fc1126a3684b1cba849a3ac48269a84796aec45e6ae686f0118022086682b2d48e319e5c96e9e5680731ea4559ecd6869f960ff23ba0fd9e5e1da21c678f00c803e1cb81ba22d653327ea53150cc60617594319c5df2a1eb9f4d9c0c9029c562db1cea2d999ec9be17065bf29c8d61916c942916659f29c8d6595dc8ee4ca656f2eb8cb995adc6a73d84526b5645706688fa8fec80e22e63f782a8d658f6ca6a254639b3098d658d7ca121fa55c32ab95c18cbc76225d62c7398a17625c6263069a829880ca9630d84862da887187acc7a878c80e23ca3f985ce4de0755af36bc8ff183fc8de5f66057296828935fcc5e35fa1a1771cbb28b147c388087c16d4c34a0fc5af34448649677c60618093c560bd4e260b59871ce94a5611c8c6077582f244a48a296a3d55ecc07e9c040c30d580c15c8c00e4fd497b25da35e25e561b00396195c3cd0a87a560701e832157dc8fa8f654b707581e624081cd525c1d6079815a23188854efc00e51a51b3342a7b146ac3929a14c1f08fa795078c07aa1340cb03289ee29e8c1e078891246a820292951ab29ea78d032cc1e032831e516a91e0784e2b878a361352e0fa89a4c1f032831e51481e2306caba00349a3234980521acb5a2d5a239156c25a38aa26914ac8da1df816660b415f8298b463f040cb032815e078a25e28389128b78a86282831e1818a7a24ba78e080895aa4a9b51057c0ca181831e078a25e283a2de5f78bae2448a862828d4a3eb8fba881a0fa3578c1621a886e1cd880e60088daa3f40cb0c782d207894e200397d62eb80ca4ef8a0a0338fae1818d49033e0b20c540cb0788c4e2418916231831e0b4800e5f597ee181877e2eb91aa46c8a0a0888aa689ca0fe3c98fda0808d623528d5e2878a223eb89a23078c1a3be88863a780ce0328d0e341815e156852a8d1541728285ee3448ef94efc00e5fc520b23e99dd42ac6925c8509f) (ReplayFast.packedGroup 6 0x15f8366173868618a9d2d15fc53617386be19685360cd914e502822687796ea15f8a0a3ab8faa8ea514f19685360cda2663fd8eb61498571179c53641e8226179914e344a99e44a8336727865a1af857e94f9155727e99e44a853641e85e60bf83029658686a798706727699f0c1830206486b613c65970cd868674d9d4e1be9d49951c3a2748565f03385ea59764770fca476100641b2c1837653164171a396a334696a1889cbae5c361df3468d125ba5da72eb8ee15accfb23ed81015abc38278756a724b94155a8e2663fd8eb65a7c226149a22559bcd12905566b2348c2290652db951a6a93e4dda64b69da659b8dde3e4969e89796ae03294e6a4796a627897c636ea3067f5966a8778fd93e4dda659b8dde2ae8c22965a99e539a77e5a888d25ac80ce319850e32f92163e456b3769a99e539a59659b8dde94e966a9aa8fce885a2125aca9af1b3a081a67dda64fc966ea6b65974b69da7769a5953d6c9ee3d665975389255769d66e2858a8a2b288c69e694e28b792de30892e229f9da64bba41b317937f4dfa419769cddea678a7e308a3064ba92d21849b8f2828f5959cc31e4e5566f6e39da6894a2de89f96725b0966e4fda2a65b156737698a8a538a79a4ba8a7e89fa25259c940a5a08a0a34485ee3f4567329fa27e342a5a24fe96722828fd1769ca168b79da653a8a8a9078a7e9e694fa3088db253ba59653f5da78b79da653892dd769caba5389d3300392e96e3d3f22ae96ae28292da6e394e6003969e5f1a91e36c96a65ac94be1a6824e8c35b8f5aba25289f96b28a9966959cd67217b93f9696d4fa2eb94e512edd326e384ba7694b976968b95256ca7a25666ff9bf92859f3c2da50156530169651090c03201182429f35b2308283161749b21745dd320ea9d15256c9ea25669e70cd868674e69e341e82d243369df09ba9db01b82191dac07e1da66a70b68ddd0dac6b689b43670daa6a60d98b0600487fd2f4cb022f44deb37a8259a6bc2ce3774673346822a19ca9ada75ca8a2b469d350282d253f69cf0b39405a58e5de04a4c2b0b394f9071ce1e39b412f0ac812ea5881c50bcc7ae0168c2a0bc43470248b720e78345a72ca8e96e66f399ba6f195fc07690b4c4b8728c494d1c8364d163df09aa57d8cac31e562826a52482da61f8a8a8caa3de92b98758f7c6e6a72a3de61f69cb0b69491a71cb421d08e5f39782ed5a5d6960a24f333cca4f996ec08296e638f8e58a5e8e3653b064a3258dfe3762774c6b31aa37d3cccf328f8cf1e8f849d394e89d1a70ca829e669bf2a188f621969bb1179a4d929ca7a27aa4a5a6de1e213ba0a13d3ca963d35c9f7279d2e0df9e15a5ec8a2322612b2a58a3221c45af0c2830216b56532cc9651449cb762fa84be4494f63863887684a8ae23d8694f1b381b636b8a5629788c227582c9a4cca7a86455cf18195cd97ee12e2ffa5f9a3fc92225c8925a36c5467bb66d7280a4a9854c15285482f554dcfce0808ed20978289222d536222952998dc68a86c61f729f89ea1ce895287d8fda9e462ab8aa933d941cc9a3575fcb080a4a956dcefe3c08f1e8819fc944dc31e4a3499b19785fa1498d122668a263588fd23f3898e44d499b344864656d899a3b062ab4a4800e4cb5e5b04d81c1540c66619786625405e537949e5a3249e55713e13205456ef1539cad596d8121ce97e5592e78a0a98bb660c538720fa6654b3c4527134fc32ba8fc1378c7ca02a8799226d5061a296ed1f0c2b222640cf59687c203397c64b340cf59787c23788db237780ce595a91e4b340cf4f986121f0a2de5928bae34e80ce3eb4de337896611f0d65e1f092cd4dfcf1e885a93286853372a1a8d94c6e2de31152a387ba6a949ccff2444a7f9310e0aa975457b4c692a215e8c420b49271310d3824df92721818a0a3108cfe4e14c434e09272181934e4cd8db287f8cf22909f6604a8ace310a8fd4c6c57a4d3a27e4cd457b15e92a24c68eb24e0457b4c6927208985d2149a2aa4e1868e346a53e15e62ab4c692724d39336174a25298d937d42ec52642ea2658a0e2828aa86fa78b62ab798a2831c186fe78553638658a5e8e5534f4d392a20c793814d3d34e4e0826a8e59386342a76e3fd8f528aa92714d3d31a4e0865e4d393629aaa2823f3534f4d393824c6865e3eaa2833aba50649c534f4c6938234485e29b5a2828b7934d926e3c63fd8eb6089a4999b5d31a4df85ca98dd382914cd123e161b31498ecd730c23a81d5c5f9148dad25ecfb625e5c172a08fb685a563b233a5d6a538f6539fce7e3d852bf1338b863e24c4349c92be034934d0dcc43a31040bf26f859e02ec0be0dc80ba277563311ba6d9589dcc2705854e7b147df1f78bd5578c05a9b580d9449c34200282f5448ca5e0b240eb07981de0a4828603d80ea98d4edb243875a398874a5a182123b6a7e50a9c2a64b14f4f194a21d345c6b634542a7717963a4f782a657e82ce53594e29df960a5898f4e58791222328806))) (q (q (ReplayFast.packedGroup 6 0x46991169d591968b7902e4128d12178a75e75d934d445d1064648ab609a91168c1899a46751979d5919640751a700391929d5a001464d05e489920d42bc41642b900f0b6900d42bccc610580de429922642b88de27ea5d60b690a142bd1925be90ad464cf6a881a4a1445d2462508d6e9e7a40e2a49229426ca1296a4cc71058cc6419d11648f4cc703794e241940df10580de372919242d8cc64265193a34a5ce81482da986518b089941543cca9e20192d9037caaa2508a8a03790f243fc26a90350f310590f244282ce43150f32c48b060378c7ea3490a643f90ea44388da2eb8c5e909a01e43c891240750ff10580ca0b3900d037c416037909a47d8a0a9d791ea0b39fd643a8fda8c18f5284f9191037c416429877e46291a69d788da477a7625a880ca2eb90fe03790f15a8ca9e44292324848a7e9aa8262a6251df2a2872a1cc8b122bda74a30e51bb73d9b6e1129de9469e75e2a2a45a0088046086a481462d0a61df8a8a2a7803e00c918a465a45a9d791a607086ce81d821e403906615e902e2eb96a5469e0de90889be362a41d462d00e0b3901d445c2da43150af0b690ad424ddbe79384467ed441740e841647591de47391ba5a8911647590a69d5970a2ec91a64628a02236a3ca3eea0fa89a80d242451bb47591de47391ba5a851df47590a65c188de5a891de29b91b609a91e5477d1d64778d0a27ea47a1a386965bc570747589fa105911642988de5c18a722af8f6e3d49dc6462970b2c48b0694e8c868e357075a891d55beca129d356f3462a53a4594417105909146fc9fa371ca729d04417475841646285ee0898d1246f8a0a40e90a62a78dc6a3491a61df8efa1899931371d1d6429a75647388de29ca1e5105d1be40e837a47590a62c4803e2c18dc61e788daa3496a294e916610d8c863199dde807840a10584127a19fea124848e6e99fd275681d21649a7e0959f455bbe706956a03d14ac26214a4dc74758a0a40e91a6371a3065a84dc7429a75647388de2c491d62c191de31f8dc6317a2b680d8ffe2438f7697591b546fd03a47590a61ca872e2e88bae469a75603f91ce1fd88de284a38646f56a303290e1597cd62881a2c9448c6ca865823a44852271ca87322a5a731479cab625091e5488d9ca47f521f09fa179486cc5e3c451e72a5a40d46ecb122c68d562a2a459465c23a00f80329e081c2837511f089a41289948631ca87322a5886143dc5261979ea9429d222479922644791ba42990f68c1899a46550a7429911e0b391b9479d0a644791ba479921a5978fda3d4921e488565f4799fd648651e71caa75a429911e47991b9487c612342a7b9479c2da487511f597921a2c68af65a8919633b92221caa03e48789fa96f8a723f88fda3dd8f522af88c644791e618190a5479d22234e8cb678a511f488872a1cb85c61868d3a4478ba22eea35e47956a397392221758d121caa03e3e1921d598dbfe6f1854a5bb565f48889ee93290a5507c3eaa5d541b2ffa6694f8c6625da530718086064f84f131df873a3c4515720f9b55453c3e2a134bef2f9a6552bacc462fc8c3e2ba8b5a8908c852b1ca722fb43671af86b62b183661ab91552b1cac645343672b1836645352fb8819fd50d9c6be0d986b64c1865aa434acf27ba3fd2b1cac64be8ace1ab86b61af865a597941a50b970a9669745506cc4e23f941a92696f696896f9506d41a968941d597d2fa2b386ae1ad86be597970a5d8974629e8c223568fda3d4a07a50b565f2b38ac64be86b6196a36a3fca2067f5973a2a2a5a29e697492b1d2fa2b38ac61ad86be19697329ed97254becac61ada2de0d992f92b3cac61ad826a2a2972e8a78acd590ca7a8a655db27a91632eb8d352b1c3661ad86be4c1865a2b186ae1ad9706346a2663fd8eb650a86b61ab9706196969d2b1e36a2808d0a2eb8ac5457db066ad843e6ba476b1da8289455d76ea6c9705453c6ae1ad86be5c0976a5d9a2a650943671ad836645597661af86b60d991565da914e1ab9702196a499455e77e45386ae1ad86be1968c8a457970a5be8c5e35e8ff63fe8f523ca970645586fe09aa5a292296f5457e77e45386b61af865a538915e5a8976d457d14e1968a0a17ba30e344914e17b8a0a08986b61af97565cc8a9e1df8bae5058a1e3f4515791f97c645791565bda1ae5c9515f5bea1ae5ca51572828c5e3f296f217b9dc67d8a962576514f1af86b650b86ae503865a89990ba179cff2289a73d0d9c6b61af865a0d98a72179942e8a6a3c5179c6be1ad836645385d2179514f0d9865a5a843671ab86b650389fe458915e29ca4ca5bf826a83aa1a68bfa0ae19496f6590836682a9fc10d9d1624578abea1788c60d996f9179e4525db457f7b49a650cdc26a92240bb0cd80ba19686be1ad857d0d9e81a065a50902ec33614d85665978ab606492069258366294827a26f89da02e8afe2e4843213f457f4f996a25984367064920613c850209ea2850cdc5e614d85661228336) (ReplayFast.packedGroup 6 0x170432f01e832d756cb5e93a5b876e1a9827625d3b3ae8ed50b2c23a06482c972ddd3a78c837e0e5839272d9f6a69080727054c2f3088c2e9aa5d2f1499ea5746c4d6a5c5d17293893e28ea3c285287ce21b5ca7134836d6f1c3966f149830e589826f1456b1278569727c6fe87143772e484e60dd5c7f0f3836d718cae29955c5f70f9c479a58e81710c49a9a05c3f126a68d2fac49a2faa1513bdc94624fa529384cef63848155705c3e60cb5bff2e18b522f25bc72dca6256eaca528ef5ba7036800a05151ab12991a933dcb6233d5aeb24f894aa7658f324f8cf263c5acb2fc8c856aac08e0365a972d2a94569fca5228e829168ac9462528541677c9aea2659cb3808149670ce6e3878171663c43a1118e326a5597f7909b0a1149d71472d1ca9c9844276a595b4729e21636d8da115845e1109c61636d82e6b2843e6bd582f111845a6aa57ff115845e636576385381e288e516f45b97fd5d5c9f29c2412f22c812e22955b32d5a9454d1c93ea0d41bb00c803e06e518327a95b145eca968f5483320c9b5e7fe883a80351731e99345229caae27088a6298483320ca03220d9b6d20cc83220f9b6145be32a620516b82486d1457cbea12f915d459cbea12f8122457e68685882f5435c50e4bf5083457908271c84427155083115844a75b502342090d645b824640850d742080de4608a8a9d7a79a45c8c5a45a508345e90d645982da42050d75d590d645e82d2420575740880de0658366908574740e850e408534f30892dd02fc9da02f489b5408899479c8e64d3406b01a91e535ac05235a519313b91915cbc46a43a467317286715cac06aa7157272839c155c2c5d69145227115a95d3b6d2263b657072a1982d271c94a27151eb2d091e9465c44646556fb11ba16d5bccbf288f56af16085395a9c07297f56a30f6a6e1488c7324884c1f1b18c1d58ee442037524b49280dd453c072453452f11c852d058c13e0584c1304f8c11571d97e037482b2798829505ca168bc455b2818559302cc0a571534f27ba2d93a9ca9e3a9534b0fba6094b6ca0a8ea49c727289c53c5ca763c552239e380dd47dc5fa67751eb01a87450d8c36216f47772a58a921dd51e72d0a4d20bb51bf13a9ded469cb3e675519712581269ab5193365a97907fc1fe44f51432a3a32d0e6dcaa1179ab50e2d1420e29ca60e3839a71f51434509d160e883b274651437109c3e0ef9c450e2c37e0e296ad446c30609d90fe9bb842600c81aa1ff51172ad8a6227282bd443e5da49d50ff0c1801600f81321ff50eb0c983222bb801610c50e3a5c842609e82c142bda3a670854a68a50a72cfa66141dc37e1478e923958dda2b6d9d62b6a62541bce1637f5053137a6753d3caf28c24f4b19fa359360cc7aa5349d31b38c7a06d89d2a538d827174eeb032831e40e4e3b2a3a79534cc00e4834cc73fda2c1264cd120898f49218c86243849430598c666ea48630b69075105cbb689a42471ca87322448a8621941030b49109037c102091923e42980de48490c627fa85e4858f69037c10203792224428d3247f4247037810210581020378a8a2c48b1a355a45a091441789482470919109040c862105810203790a6331894226489fa2c48af636d8c3a0b48262428908a1a2822a3088e3a58e90821ae9959264c9424298cc623789fa2188416040826203799ca0b48db642886b23088806971963a3d989926568f1e92e49430409222037486321884160408cc627e99ee42988de0988b122bd8eea4898c3a0b489413bac0dea34a0264888919331c41604080de0039222483486310581022188cc60039191331d0a6037810209889fa67282d247f89434288c226639639218c102105a61a0b48ee9105c10209180dd0adc3e6a21410303789420408aaa2a282b689490fd0adc0de040a75e4298b122c68b062bd8cea0ad90eaa348bae8148db231f910e317a0490ade7564074103429810244188de46f4103037a27e33182b61afa74e040812a1c28b1a2bd8cea011853e0088652855a86e598410303782b61afa27e040862a1c541032bd8b062f280de0ad8d328938cc61ca802200c84160408d7624988624d28f4e80691421949f893d3cbb2446441703782b634c8cc69d386be0118b1a89f853e2c4803e9d484361054d332c48af630e8f4e30f44172bd8b1a33a80de00891fe9ce91420caa7d61c1a86e7d49e6e41f42b72c182b62bd8ab63318b1231f8b1a09a8942903a74e33a8a9610542b7331a74e037a27e2ad8cc634c8b122c18c7e2c6826a00889422bd803204a8cf636da40e2a58c3a414a7529c683760ada15684283f207787e62f1505304aa5364298716196905e237906e342a47a29a8579331c0de89f80222c4803e2c18af600c89be893a0de81d8c7e1ad83760708cc640b8a1a04a80fe0fc8db69c6a15540bc9be893826a2ad894240b4cc709a8ab62508cc640bca929034cc7414826a47984172bd8b062f28b1236d8c3a84240df10580de33190ae)) (q (ReplayFast.packedGroup 6 0xa35a91e2a08d1e3308c4e24188c6a598bb65ea979651297ba2018bae1dfa2722879fce3c9a4ba5504bb71718942a35a91ea598d122ed949251f8a7e2808fd12edc942a3ca079250e8d6a47a966977988230889425f48bb68539e6e80f8cd638887061c094ba2878eca56b4e233138906a598a82a35a91e2ed9e6e2c08b0e31f8cc2347988230889425f482ea17494b92ede8d62a0a5dea47a9663138cc23478906626988230889425f48bb6616963e10080c65c9820252e8a06174822609682ea3888c528f8563fa59a8d6a478a8234796d2330924a9778706961803a86996ea0399c5a0fe834e1094bb76208c22616963e2ed85ce3cbdf421c19f9d250e9663138906626a91e6208806a35985a1df8a823478cc22318a0e24f8aaa250963e5d88bb63cb9ce63149e820df83a275582ea587c5a21678b95250e8d6a478a8234796d2330a9664928c4e2418a0e18689428539e6e5bb8b0e194a73a9f6a6c610d4943186894210095ae3ed8f81347ca82283a40a2d395e5250d89a7778402322976e074894131acc4e231a91ea3597b65d4937e60c948e1df8d1e561a53a8fc9742056869631a4d1f1df8c5e088869a098852a7538d1e5d08ff23fd815a1aa91123c1864a1058406657961d1a9c6a60598c695d4d7b6a478c4e2419866636a6aa3f3a21635ea44e1a6975294e9595636cc4e241a91e6198c225ed8a82a358cc2318975294e86aa565869a098a6aa7959f6e3f38ca23ae86527f396ce90298d95ede91ea358c4e24188c675b949e90597b575bcc5e4df97a660c948e346877e281a29228a92d54dfcc5e29f8c224df5d4f1a6a769105ca0603484155d8e5b65d8a84e9ff56d32bea5d25794cc328395ea21a95e5287e77e5388a8a9d4826a0a4a27e19496d22828a1e5e58f92330a3fd5b4d7d25db96ea1748686141a281287c65289f86062eb8a1e34e8cc25b44a1f1df8a9e2eb860634e8fae8818d62a378a1e462968147acc669e848a702d89c229888a67964e5f39791e9589c30a0bf96254f7da5673183b67ea45f347d85f617c93dd72aca5a9455c937a89cfe0e99a8d722dc8a71b845aa365c8b151a60519fc67e7be5c6f6ac9c6e1179c912f4caf22f4467f19f9f6571ce5ee97a5c5742099ca151993d124ddbe1109b550e3c38e7538492743438f123849e77243830e39c569ad838278b837e74d43830e0a5450e3dcb272283ba0e399e29ad9c49715dc5668f83a26855c570eba4316cdc72e1cc88b203751837849b361179f0529dca764605aef6d59cc61159e4d546e842546869656a597f65f9aee71584426d35c5776e9aef11784466bb5be32c08d2e9fa58fb63e9be11ffe3ce1ff5be375b9c713afc2621a68ebd0c4c3121449c713afd8da3afa369636dbe219252cf63692cd703c69a53c5c071109bed0c8c0720f383216fac45e75a5bdb76b9bda1529d996bedd826be845e7795a9f6a784421149be96a7da9a1119a9d6f9c42a1098aee856595b8a6a11a85551cb47299596f8de5e1119fe110fc43e1159afd6abdc8a761844a6c752cf7019aae11892cd6abdaae1139ae163ee72e63e593f6b4844271958fb715844672a58df63798fa62c59237039e866f259031169b2a1519b3d63ed8fa1169922151993d63ed90215198f9637e6e66f898de11798d56f8c54611899216efdbbe6f89be61539df56f8c5521519be16efdc729939bbd8abdad6722844271a58ff11798fd8a9c39a71c629f1179ca98a6caee2bca33610c62870f4a14589ac0720c861e714ea1b62c3803610c5d6f9ca9d6d3c5c8063c561df980845a1159b6d5cacbae5ca4daf3538cce36b61c78cc891d536d4da52f94cd09eca8e2ad827a204a1522988c32a1e618b2c0a18986bc00e0a9617b01ea66e2bc9a6585bc5d68ab41a3068a375230ca5636688c1858cdba2b461532a3a40584fc18684ec26a8bf4f8f35c8f8e32e611323d8a862b45c076369c8275f844a6c5550329e8612430cd0a43050f7199865e54f489b17290f519fc54673f460f8239c05182d50222686861a49525176c67e183860a1769445672de2a7828546721573333596ad57cc23a1b0a3d1579e03e84499ad4f1e7724f182da0b392a54f1d33a0b49291070c4de02788a207481c11a0cb3a019873d070c132070467f19f93c618393dd19fc67e57985ee57e467f177860e57c467b19e867e1a0950919ed73219e95752e6c0d62e6a68537cd9ca37c4def0148ded82bca8e57060ab2a3a319824c5962774da70378c863698c7d812c3d246f4e332d7847638c601f278a13a800e52e94d89e627c94b17fad48a38a93d97d4c4ce0755f474fa970a50159333538d5288ba4e53bed9323be5ed31a195197b0c5ce14d5eab7dd9eca18d9dbd7a1dcb21529c99310cc429aa5e6fa03a54977ee77a96f5def8fd8abd74bc5d274b5ddf186a44558ac61a58a5dab7fc9f1a1c19f71702c61a9445b87181820a702449b7b09dfa12684b26e14b4f2d38b4a88e5d8b2eb855975dc34a) (ReplayFast.packedGroup 6 0x84d57979128fd95dbda66121516328091615d4cc7e22884f13fac98a3fa8fcd5d2d58a31695755cfcc225fe573b1189e955cdcf9ea0c570f14392895bbc50e5cf56bb0d583f92eec65e2ee56b7266931d5acc93e73ca7ca277566b18c91be16f5647204a3d54accc4e2318a82283a23a1cd89728979336499926e2808bae1df92b2331563f236877e591a33e220562329f966917cc6e617c45db1b985d9585c45e60b522727ba30d02fc9ca02f468320f86810b2c6c20b24b372cd9225584ca8ea4e482b29a88293d6ca7a3d647c32ab87c142ec68e42e499328289914f8c66a4f84c4b2d58c49573c20a573560f0c7924d2e5caaa8b793362e556032d38b7d57fcc9a7f9557f83096ed528c6ce31b548352095ad521cb4e2f15483561966a565542f565877e55c4c6f64c8c6d4c1c50e9fb45bb16985b94b5c93e5ac4ecf1528ecd301e11e301520b3398be1462c93e21aa185287cc222874fff8608c3d3e3c5f64ed4f83037a4dd3dec73a7e14f2f2a7a3e93bec06e91d4ebf06da3f93a6ce1e05a4e3f30da67d388c73a55c4d831df88ca8b84167236816535bcb5a1fc40fb03e83f91ffc6ce352827603787fd352c6ce36081b627682c532fc472a194c6b1249e4d2b5cb022b54be331e80de88b4bbb19892f12edc5263dea49e3a6898e262a0852b9c50e4bc4ad72c38c8528ac19648244172368415287c8ea32f41af90a81ae01248af1b2823a34a8ab2242a3968e382c62948a5e22ba1962b089dd250e1ee913488f6238c5e31897491d3e80a24846af236a56d1a8ca7277b461719785261bd9d3a19143830e08389059c1662b9455b1a6826242e4513144986e156957e0b49485156d486156851261b987289f970a5e7455b144986e0b697f1144c512185987236c86ad144c51255f98761a897f289f855a52146a31b98dba185d48618597f261c8a0a184874e61d86a25e7a33219da22660a474f61c86161abd7f2144957e8c1899a5e74617521851255fa25261d86162b58ad261c8a16291982a8888bae8a8979d185c51255f86165ce836692f819206da1c5185c51255fa25261d94861ab861692f46af144957e8949876318848aa5e94861a59fee185c6ae156e4165e7451352198721d397f215e894291f982a22396162ee861603482222f59e8e14496baa098a8a93b82022b4985e2318559250c88e585874e5fc8db261d98722828616a2c488f1d397f215e822204a94e261c982a2eb8a0a2238db261d89421c2865a8da970e3ff85ee38f979e1aa973a098852a0ab985e0568906077494361c86fe194963633c8ebe5ae488f61c8cf21819f651a8c88e1a89739223c57a94e888d1a8c6a2223d57e1d3c31e61c46a315e8c621a8888e61b46a3521a77e61794e260a877e2508ffa3ca8a061d388c61a849438848d7a5e7865a730488f0b694851d3c8822238a2a05692d6837823a5e746a335b8a8a1b9a161138c4e23e245ab121847a21aa8c1169c5a616a8b95061ca022ee874e0348d4a3ee40e33138906231a91ea35894231a8d0a06186a228786022ed8a7e4df8d5a5808fda2808bae0384bb7342a78a5848c5e3e34a1fa358a82a4786a2061894231a8d1e3308c4e24188c69778a1e9e28f2d287ca7e4df8d5a3f68f5289ca88d1a8c1862508c6a342a8d6a478a823478cc23138906231a5dea5986a23be87021868a1e29f937e3568fda3d4a2724b6946d287cd0a3888a0a4b69d063ea8c62317a2165cd979a820a20e55e46a3061894231a8c4e24188c6a47a8d618186a22eb946e9688e211a8cd0a3e38c5e3888a7e3568fda3d48d36280946d061c94231a8d0aa35a91e2a08d1e3308c4e2418a0e3088be23e0818617597862ed9799061e8d6283a91e31389062a08d1e2508c6a3088cc22f88f825b4a96649281862eb8c925e19d062639c1d061cc222878d3a96d8faa885a2c28da979a19686a206195793e0c61a3888a0a1819d063268f273249e1d388cd0a520946a2edca022eb8bb52f8cc2234297629e28a1e180961257f8a022edc0e23314a1f3088c2634e8faa885a2c296196b5250e91e2a0a8d6330a96628389422878be23088bb660d8bae38897629614e23a35a91e347a966186949218186527c04be32878942a35a91e2a08d1e3308c4e241a9662f8861a3be8606524947e5288bae9e8a042319942e1aa9ddea228fed2f8e8d62838a829778c4ea47a9663308d1e2508a1e5b4924a241893e2aa97622f897263ed8f8238893063bee10e0baa1ca8738c7d388c20203185c61c1a61e1219aba3ec940a53f8d0256e4be3a358a0e2a0a91e5d8a9663308d1e2508be24c19622a40960d2f8cbb27a09a7a0e99ce52edcc2630896c5287c942a35a91e2a08d1e330a96631389062878bb6524947e5128c222eb85d67d04bb72828606843a1ca8738c7e0ba8c2261a97aa60d8a9e34482262eb877e3be4a1f2508c4e241a966a47a8d61718a1e308986a5ea98365248a9e2eb877e89c8be24624a1f97787021718942))))) (q (q (ReplayFast.packedGroup 6 0x230df861e2e20a0a6a42d1e1ccaa7ea478320e88367eda57e7e145db30ea0f635b43777ee81c26e8436717e8f8d0b8d54642797e90b2d6060a14177228a3ed026c1921b3a4bd017c05e09aa39e02640f3303a981026c05e0d9809a59680f205d910e0b0c1920774177596a9ae7e68176793850e5bb88d25d341c7991983e239986105dc9a25fd40f3017826a026965a03c82ca8e5910d03cc09a596805e24680de0d9829e03c879e176837a03f9a5605d825641d417739182e103ce0ea0d991c68698286603820261da7a6606409b017826a026a81a06589d669b88b6017809a065826a0b0865a6e8a81a08b823a087a0ea21e83660a7994e65489020dd97b6122878a23089da2e98a067bf9e4e146817683a919e46695ee869828607580f20864177346a2663fd8eb626aa9561e0878698981c605d4ba79059791276d0b642ca1a6a2b964a7e148c349196191e2d7f647191ce5f8a1a6a2b8f790ddc9026e889da275887a65588c29948d9e75288960259346a2b8e8e7e1843a6d58066047814641b816d026c09aa6a83665da9339026c3760d9878a7e6933a5ed81b6122887a09a809a23993651e2c3660dd892a1e793be2e981b6a6a848a21e826a026dba265399520b082ba4e2865a087a4da49d8a0a4e3931e9db8ff63d48eb626a809a1e24ba7a6a977a517a416607478b08985ee5a39dc6a558ba61e253bf0dd836609a97b608e82ba4ef92fd5edc6d67dd93e25f386965c6437709a89d20d983765da97f50ddc36609a89d24d883765dad0d679343775de981a5178d1217b8a0a61d8a7e96243670dda7520d9a28e443cc8a7ee8c634438c625ed510f6258c665da43670dda75283aa27e09a8196a05a42258e910e2408366586d24261fa1a6a2b961a7e1510f065a81a27588b628fa21d0ddd65a89fa28e0dd9f9a443985e4e343778a3826a345a27e4e383667dd86965f443670d98c627ee88a26e882ba08d837675284a2793585f905931d5f4c68e5c057cf5f386865da565b2489f9a5a493654efe57a7ee8c624e3462f4ef9479176c5da18b9f0d592d48a6619475586d8a21ce9855582d61a0a954830349351388d586388959d4f7d45200394614dbd27a0039269455d2962eb92a93decf7a60350771899f0d394c00e4db43972ffa02269c8435083e11e298405f017820e39483964ec986a3f68f521c495a61ac8a0a8ff9539394c20e01783961c486b21968e5200397ca098a6aa3f38eba87e4e8f311985e7ed4e531c486b25e88eb261e46e34d9800e9354397977a33290789ba0e586e27eda8be9c48e52a2d8b5e41d4e53a2fa8b63944ad324a9f99083cad24f794820838e8e80b420f977a47ea2b820e7e193a64eb873a4e8420f91fa5dea2b9f86582820e4559fb5083e5de083560b14495625619fd62eb86129fc54834f78ad203282ce5f4a06d4f7cad24f7964a55553df2b4964a5fd800e6064ad34f1a5de2b493de8cc929a4aa857a31692954f7c2ce4d3d60e49e4ad34f1a5de2b4a332a2b96092b4d32e977a332a2b9f860039659017c05e2b4934e977a47e592987293b93de520988f5d295a1520c66a29f9622520a93256353df56293de561a932144587303282ce5f4e47e977a8ae7e1947a523873a52a564b91fa5dea2b964a7e180ca5f4564b91fa5dea2b9f865f997fa1ce9811582d7d27e155df30895494f7d16e1a6866a552534f017a5de4d3820f0839fbd4d3e3322f7dfb62f79fb67938cae3269faa7ee8b7a2f18b5212150777ea81122f693de86b4e535929fa92b4c05e3948397793871a038812a91f8a8a9078ad21f79faa2f6964a00382a60f083aa0e59a5673196a67524e5301786e27ed9e4e977a8b68cca8aea2f81127ea9a562f6964aa6583c200396092f7cc264d346e3977a8b68cca8ae2f59f867ea9156592405f0178e523118712793843a1b9a8266d586e2122907697c8b5e6269dbe30ea8860018bde0de9e9941dc48a6d59e4e10e9cc611e806213584ca6e8907675246e31c687127938c461b8861a1648e6a72f9d4a7ea9ba20e584a2577586b9aa9581394c05e7ed8e5261758378089abd3a3cc225604e537939fb69c6a586a09807a61c405f60d986a6238c4610e848a6d59e4e017a5427e18066626847a7318bfe83d9faa0ea8b363968e523838e8e67d851e6e886ee1359f75017de4e6d58c46706805e626847a2ff8c3a2d59fbd626cc4610ea5f22d79dbe99081227179fb9623d3c60a1988e2599fbd623cc4668d8a920a4829a16a886a69a8c3a9888b1282e586b7ed985e61a9fb661d985e0a69e4e12198729ef587730897f561cdc1661bccae7ea586b7ed9b56121a3c27e1883e5fda916560585f3098c225af58371b7951a7dd574b5d295ad60ccaf268c582f3038d5560acd0a59750ff43f9bad5fcc0ca4e757d39b095495eeca0e4cd49eb27a94063428bae5974fff21a8ffd5edcc5e5d3579b115a29d34bc43a5e6436334b83615eae2ea8d2579f1519b015e6daba959886a) (ReplayFast.packedGroup 6 0x75247430368172015805e6d588567e18066793882218f9dbe58c8ca27ea463f0488be905cc0da0179aee7319b562159f860199e4e208863e05c9fa918fc0da0179aee6d588567e180660159e4e20887e63f18a31036de4e7ed986e03684ab5078055124c7e61e243776d5806205ccfc62cd40db7ed9e4e1e19fb67939cc66d584860369d4a05c986d036c062793845a015837e4698e4e39688763838bee036417301587e67319e4e11680a69ad83de14d83a27c38586987a999036d9f6326837676f4057793805e2089a5601584aa036843a05c9f9a6d584922ff863e7ea83c21ec87426e89c8e99a9fba75284a637b4743014811e37ca87118fda56793805612a80da10e81721d09f9905cc43a2d782fe01788222159f866d584920168bfe18f9fba7239ba2023811e0528e0637f8ef238596527ea887e2de9d4a128817221e8da61368c8518fcbfe328a23e7ea40db12a80566959e4e0369f9a18f882d1cfc3ca46f463f017805612a9e4e69580da6d5805220881563818dda37f887618f873e76f8c0e2b8887e75280920e4848e0d0487f2de8bf22d782fe81283d288da0a2321883b1398da51cfc4aa5be805518fdb566959e4e7ee91aa7528a3e7ee9f9a11b941a6e881da8fe887e4b840db01788222159f866d5805a0558e0637f8e0e3768ef237d88763a596527ea863e75280920e491aa7ee80da76f8c0e1238ae20d0463f6d588567e188222e183d288c879e1cf8ade3039d8e76f44ab0159a56793805e2089fb66d5805211781563818dfe3838df621d8e9618f9dbe12a878732c9f9918fc45e2f98c0e61b44ab1178c9a7ee986e036ce160148b7a05d9ba2023811e0369d4a0e484a2035851e0b38169036cb7a2d4a0d60f4a0a22f340576959e4e017882273180560369b566bb84aa7e181562158e067e68e562cd9faa7ef863e1d0cca65bc9fb918fc8567e6872a7939a363299fba2de8e3e33599daa6640db6959e4e73183a6015805e2089fb611691a63968e0e0559b55022cb3a4e140773dca5c5017c63e7e1805e1f69faa01d87d27e68cb6793405f18f9f8602287420209e4e59384926d58076022863e7e18742020964e76f81226959e4e014879e0179f9a1f39faa05180da381405f022874218f9f860209e4e1e1805e20bccb67ea47870de9a69017da566d5863e7e18742020805202280761e7805e1e18e0637d8eee0249a6a0f49d491e1c8ea055474318f9f860228b5a7efa0c6a668cd684882962a48cf9022c63e7e180767ed808a1f487da1e19f99022dfb618f9f8601d9e4e0229f9a1f3986d022da566d5807618f9f867ed8742793845e20b9ba22da80821dda3c20bf80521ca879e20e81563818df6699a0c20de84823bb8132022a7e685048c310ea0c120bc63e7e18b6a0209b5601480761e799f63818df6a1c837a699474369580521e79cc61189e4e0e990a63968e0e37e9ba518fc0766d588c22d080727938eb67ed8ba601d88c21e78b426d59e4e3ad9fb635b87e67ea88c60178aba97c9dbe3a38b320488e1220b8a6e019994e65499f63818dfe3768ef221d9bc61d09c3e752a70e7ee83ce2e4836e3d984e63b4863e7dd4d6f7939b567e68d6e20d806639181562b78b3237f9faa21d96323039dbd3adc79e1a04b432309b5601980761e7805e2ae9cc62d09e4e6bb8e467e687e67ea8b363968e0e67d8e8f3289ba27ee81d295e4e47019883690e8155384c066713873d35be5f231a40db0f08df632880da6aa9fba0249ba290f9d49230db5601d9e4e1e79a5623086827ed80666264c0f048a6560bd9d4a12284962e183d23e29ba11a0c066117883e3848681230db5679380667319aee0e982ee5788e5a002a6951e0c07a0a1416f20da66501ddb56793816e2309f8685380761f69cc66bb9faa0188b363968e0e67d87826e89f9a2f7c1d28e24ba710ea8592b4c11e6f180966704a3f76f812270f4a3328c9cc5230c8c26d5806605b9e4e6269b560199e4e0178aba7319aee28c8e5a38399f66e8878298e9f991e0c7820554a330bb8b360de837e7ea9d4a2d1a275230c8c27e69b567ed883e2ce9e4e117806605b805e2ae892a07481566e88286381811e0808ef29998f5e27da0b51e2cb7a1e248c37ed8cb2793478b0faa2e505bc16e7e1878a6959e4e05b9f868539cc60e99aee1ca88c26d580527ed84864298e5a38399f60519ba2046812276f8286a2b830601f8212937842505bdb567939a5628c816e7ed9f9a014805e2ae891a21e8a3e97c9dbe12481220518dfe21d8e1670f9fba2289ba2023849605c4a3f1cd9b5669580527939cc66bb83a62d099d63968e0e37e814600281220369dbea658bfe83d9fa912adb560149e4e7319aee0e98b42978815505bdf9a014805e2ae845e20f81563818dfe3bc8df638596523269faa7ee891a21e88a26e8808e047816e05c848a12884aa7529f765a89f0e0ee82d235a4a3396988c3695805e2ae8bde2b49b5645c88c1276ca3e28c49a310e8c45)) (q (ReplayFast.packedGroup 3 0x5481c2752837e208817276f9b5601881563818dfe3958876675832b2b7a655070cb7a2d18bf20c083de88d836e46fa0a220e41730548056793805e2089b5601881563818e5637690526e88172752837e2b641732de83de72941530429f9a7938ca67ee410b015817203680722e980da05c8b5e01580720179b562159f860199e4e20887427ee8bf21249faa2cc81c276f81220548e12381879e376810a7529bc62f79ba1042c0720bf80a60f38b920db810a13988fa36941c301581721d09fba1249faa0368b5e01c805e6d588567e18066793846e070832a6e883ce67d8982) (ReplayFast.packedGroup 1 0x5f0188e75015de4e0429f9a20b84aa6bb9cc679380567ea805e2088375015dcc60368152015843a5bc4057793805e01580da))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(3,16265550367),(14,55933067),(21,131260),(23,9434640316910093),(26,2678969353654309),(29,49551814733),(34,7500104735242),(38,9024752966254225),(46,3482842190580051500),(47,8107686178672279),(48,3573301278731210887),(50,25807876639),(51,11980299590700),(55,105667),(56,30254924433),(58,3970499860182942865),(60,33734350479),(62,8176609665828997),(64,13421535871513),(68,26887659657),(69,4439367835581750919),(74,28504847017),(75,605588865926377632974839951),(87,31870783660),(88,27702433451),(89,22962927590943),(91,3524013168269834),(93,16454879893135),(94,1968078747975618465926),(96,3735817411837107844),(97,4262817203245593),(104,3735817413583511172),(107,1912738515754624294532),(110,13423693340815),(113,7895482993000529),(114,15146256009364),(120,32927468181),(127,64317083),(129,29577259155),(131,4511883240118260915),(144,8670640299928734),(145,30252828305),(157,49888915),(158,1201744657267633807507083),(161,96404),(166,55933061),(169,44101672),(171,10066995192540174),(173,16042288302741),(174,21381065870),(175,25543128214),(176,27963244177),(177,25543126158),(178,25278107813),(184,2346346144440864768063),(186,8390129540454456),(187,20075359784997),(188,1967268544432590345),(189,10492233332577802),(196,12666410129961),(197,89172505),(199,31752735),(200,23129311881),(201,30646816933),(202,10491890137583117),(203,31316855445),(204,14311925772808),(205,53835935),(206,10347922430381574),(207,10351222040580135),(208,10351220965264902),(209,20217633197577),(215,4438239663630396551),(216,8140671397224086),(217,21223469598),(218,7507628783387807),(219,15828877659785),(220,16317982808109),(224,9019868109686825),(225,15965241806889),(226,15967658264617),(227,9020278815875631),(229,4511953608862424235),(230,4257883250225338916),(241,4617465615406617124),(253,26891866787),(261,22550610727449),(262,14179607584389),(265,23399061130),(266,31452649643),(267,16103756617354),(268,31452124810),(269,31452649098),(271,17615015926309),(294,4295672931523519535),(299,16799546037295),(302,2143142954645827121199),(304,7259960295104138),(305,20218434833935),(312,15831159361167),(324,28507678796),(325,1163753587777460918382242),(330,5438648892950),(331,31859234459),(333,23129511976),(334,63532211),(335,32528492178),(336,63530642),(342,33320479),(346,10351223251427879),(348,10911423485731878),(349,8600954447360041),(350,55648340),(351,12531013864068),(361,2051487105161052909223),(362,3970782161135557284),(363,25549696675),(364,195449),(365,34423822381),(366,305071034699898886679158416534),(374,8354804513477256),(377,196123),(378,16265801257),(380,44073529),(386,13218612853823),(387,4511848055746156715),(389,4474296623130),(395,7191368705261080),(399,2002275620002470404),(412,17062719007),(414,4582706074240451135),(415,17624983495844),(416,7500104753677),(424,14520987728),(425,4473923434995231),(427,12956178777677385),(440,7895339365351455),(442,25550745665),(451,8987502718843064),(463,16448829082255),(465,11406619798702596),(467,4295322534408691854),(469,7262025218826816),(470,55939717),(473,15696548434117),(474,7755157821557402),(475,15695473642116),(476,15696547383940),(477,30659676804),(480,49367685),(483,4187377981426866377),(486,15833181032070),(496,2309813579994122501775),(497,4439755275993715350),(502,31326309001),(503,31329723048),(508,15970888681608),(511,17546997218948),(517,16386830994574),(519,50497613865),(522,15109241478627925),(524,17623916054605),(526,1211134429008790000848546),(532,62232261),(535,4511953607518947994),(536,13426109235742),(538,16317309628629),(541,199467),(544,11759150178276422),(545,11757088458443790),(546,1002989652963721070537758),(547,8951426734153300),(548,11759150042745870),(550,13081443336759),(553,2309849959943228694671),(554,8952249468354079),(555,8987504870256287),(556,16383207118022),(557,14321487285390),(558,16383207117966),(559,16383207115918),(560,51726893),(565,24202299088457),(589,17622442811081),(590,8175373521340552),(592,99941935),(596,23376993233476),(597,14252096446097),(598,45656347156),(604,32805067465),(605,15147331848340),(606,3970782161138690185),(607,16797136160916),(609,8740416822858),(612,7444210364093853209),(614,31752759),(616,62232621),(618,7588219999861902358),(625,28368268966),(628,17551295594138),(630,104124),(634,3102951292505708568),(647,25303556856368),(650,14252498304657),(669,45656349257),(687,24202299093072),(689,25471568),(690,30256771280),(691,50497628727),(692,1894259597957144077),(693,32677665966),(697,6415532253539377),(698,16455810242705),(706,4042592845553279631),(717,20080192932365),(723,16042431721685),(735,4205392174315573398),(736,23376455571993),(741,4439473388699078294),(742,1024624368480483019780),(745,31852922925),(749,3242812126555668),(750,12530336432703),(752,14321487258247),(756,32676090024),(757,61182120),(758,13766485398046),(760,8988677133917858),(763,10492439893397005),(768,4530145099213014178),(769,8425243860378803),(770,4512023977606601899),(772,27291900075),(774,30230747679),(775,17548075163271),(778,6062585799792665),(779,13979654704),(784,13042229325),(785,62232748),(786,32945576108),(787,59091664),(790,16262666825),(792,8952251367874144),(794,34409108525),(795,4620673727438872226),(802,34154060974),(803,32123737738),(807,34420662383),(815,31859236011),(816,8354187651160264),(817,56404800079),(825,34289608370),(828,125652),(829,32946890949),(831,8743636987935),(837,14250881662618),(839,16041893009608),(841,8989020060222626),(843,3970782161135552557),(844,7895344325378079),(846,50497638456),(847,3754221039612924550),(848,4511848055745124499),(850,34279874207),(858,9291426235685385),(860,51304524910),(861,15969947823752),(862,51304520766),(863,4476534776958014),(864,3665026476184084),(871,17626477227246),(872,17626477227198),(874,4474473593466399),(875,17556413734078),(881,25473104),(883,26669065966596),(884,7081983121665035268),(885,32928518309),(886,203559),(887,25814925356),(888,15833585258121),(889,31859758735),(890,7803334631001434120),(891,1894048284760873481),(893,203529),(894,207625),(896,201485),(900,1804118820301838858),(903,207631),(904,3826243861049543198),(906,31758889),(907,219929),(908,31859231381),(909,211743),(910,4421775442708093077),(911,4367838968524921506),(914,204577),(916,4582844745862397983),(917,203557),(919,2960719208271909),(920,28642218644),(922,31870785704),(924,7085755747341444),(926,156429),(927,1913118077396995599),(929,217901),(934,14252835822375942),(935,213813),(936,215861),(937,7443823198295857690),(938,67217596),(939,211767),(940,31747615),(942,211771),(943,8388202045202079),(946,13081980202527),(947,6330528314389),(948,14537617673065498),(950,14664815953041),(952,3664682875645999),(953,17624978187797),(954,26222850591),(957,64333477),(958,1700385209026390330501),(961,215881),(962,8811378329081483),(963,219977),(964,7570571696713),(965,1948551218833166868),(966,219981),(967,211791),(969,8175433635098672),(970,217935),(971,14537478891149850),(972,3876132708717076),(973,6147102886848636936),(974,43545),(975,9020279889143870),(976,219989),(978,51304497711),(979,63820456),(980,215929),(981,7083676930625537058),(982,8329574510647),(983,22279762250253),(984,13689750181400079),(989,220001),(991,17623356310057),(992,3717134510257938052),(993,16271327800),(996,30244114476),(998,217969),(999,6838365632402564),(1001,4439367835568378503),(1004,4439367835577029255),(1005,15147331818117),(1008,62246572),(1010,22969371630153),(1012,8330918539320),(1013,2310120247737570400922),(1017,4264882688008248),(1018,51170292286),(1019,6697699689193129),(1023,2189946124637596899482),(1024,26190861070384),(1027,26210255425),(1032,51207214),(1035,14940766044831),(1044,62740111),(1049,30115950657),(1056,12667243753517),(1060,17623910798381),(1061,7190819084730399),(1062,32805065412),(1066,4582424594966674975),(1067,8597655103016968),(1070,33320474),(1072,8743638051384),(1077,7893275889402417),(1080,13080099640991),(1082,23130362021),(1084,6333218462234),(1085,12528182657599),(1087,16312062531231),(1092,213819),(1093,8811238468959898),(1094,13079830937220),(1095,2291142000018746905),(1096,17626459618958),(1097,5378642594998538279),(1099,12530072970796),(1100,14820947135599112),(1101,6414432756597302),(1102,32930355365),(1103,64317074),(1104,14872049166469),(1107,32931924617),(1109,13765139550750),(1111,2001149307240846345),(1112,50497645641),(1113,2001149307240847881),(1114,16999530716318),(1115,17482177903692),(1118,7473408101683332),(1120,16243077705773),(1122,4277238524682803354),(1124,17693038444175),(1125,20493046666767),(1132,8743636992568),(1134,9023439911311405),(1136,50497622584),(1138,16242537164845),(1143,31868683921),(1145,11548800530551304),(1146,8325680108079),(1149,25813905977),(1150,13770105614953),(1151,61971139),(1152,25471508),(1153,13286388872337),(1154,4602273061310914210),(1157,213581),(1158,8738802801225),(1159,8811376984816277),(1160,14319869312144),(1161,8743636204600),(1165,26195163918416),(1170,34150385297),(1180,26327893432858),(1192,196173),(1196,4403444384830124568),(1199,16034633436815),(1203,31720032301),(1205,1163753714160272794525833),(1206,50497645593),(1214,213589),(1217,7430443921455),(1222,31868687020),(1229,30255718093),(1233,17209721459866),(1234,4204722223965350021),(1235,21244183064),(1240,34426678943),(1243,14038125788696),(1247,17066663501),(1249,3841978187127306),(1264,32943220915),(1265,30115183760),(1268,66713333),(1271,7190818947350040),(1272,8952247052436031),(1275,14595962014345),(1285,1206282502160742568772740),(1287,61164169),(1291,7261745783541278),(1292,13218598912057),(1312,4042272049042043401),(1313,8213793760979656),(1317,11761562876154950),(1320,4620673727434933407),(1325,3627027058324476038),(1327,17077414420),(1329,8106174216227976),(1334,2346561471693562330132),(1336,59085457),(1344,8743636206105),(1350,8952247068704831),(1357,6871232865972556821),(1375,30254913701),(1388,64346835),(1389,22619466009614),(1390,2183897828011812872),(1391,5912986078203382852),(1392,8811239547181722),(1393,31734471363),(1394,5912986078203382792),(1395,8330918537753),(1396,195393),(1397,164444),(1398,25854794574409),(1399,7190827280662558),(1401,8600685085300936),(1402,64346828),(1404,1792636978496113550468),(1405,7473339381654148),(1407,9023442581748785),(1408,2153052636490177810582),(1409,23129574037),(1410,7895340694917151),(1411,10877036429848),(1412,14665219675337),(1413,11704351351341),(1415,2051487105161051336359),(1416,33332813),(1417,32798492308),(1418,4440069939786505897),(1421,31863177917),(1422,34142510222),(1423,3084035446815000925257),(1424,196181),(1425,3970641080187164292),(1427,31854512772),(1431,8330921687128),(1432,16792295131284),(1433,4849891515449771042),(1434,2273261730790788639887),(1435,8328098115092),(1436,6062585934010392),(1441,27971127435),(1442,979322498721404693058692),(1444,15420849431117),(1445,7754326462239366),(1446,7226149638835332),(1447,21318891761177),(1448,16037322251431),(1449,26887408265),(1451,32530854579),(1452,1163772196933147022142599),(1453,7893825651785793),(1454,8175372714709127),(1460,15490524221603),(1468,32140284588),(1470,62215845),(1473,15489446257284),(1474,31769143),(1475,6132957765198366),(1477,7929694120066585),(1480,3680997335886741016),(1481,7931148401453193),(1482,2183442360425271333),(1483,25412063397),(1484,32933507763),(1485,1163670469095689225311364),(1486,9023423505517069),(1487,14044574571072),(1489,13426113454129),(1490,4582848598449367582),(1492,1201689696041742892881062),(1493,14517809684),(1496,3970782161138700453),(1499,8319205132030084),(1509,26199198052408),(1510,4257883250225338893),(1511,12239729871372),(1514,26198383303241),(1516,32935873173),(1518,30254931661),(1521,34418825873),(1532,6766276611702808),(1535,8318033647131149),(1541,30254931601),(1545,14183645102673),(1546,8743641200728),(1547,34157225131),(1548,63822508),(1549,4241209726848292506),(1553,38083665),(1559,7893825653358617),(1571,4583130353949539358),(1586,17622163343508),(1591,8318860999084077),(1596,55399466),(1597,34418283565),(1598,8316179056717869),(1599,7436561538898445),(1600,4257884211357436428),(1608,17616928852116),(1615,8596691125295652),(1622,13012051252901),(1623,6697629893874318),(1631,31724753965),(1635,2105997085067906918412),(1637,27563996308),(1642,13491064834053),(1643,32808217236),(1645,64349417),(1646,3321064861379665544),(1647,8313700577473049),(1650,16792295131184),(1651,31333140553),(1653,10280714513697284),(1654,64326293),(1655,17209454072986),(1657,25544123439),(1658,64349421),(1659,30115962911),(1660,5991532003873817),(1661,18422729284100),(1672,27971632785),(1673,193305),(1674,108211),(1677,49371811),(1681,9058839049895598),(1686,7048715401713694),(1687,4439367835568381575),(1689,30645766788),(1692,4511425704497862283),(1695,108220),(1697,6486522854449799),(1701,64344787),(1703,16237672551956),(1707,17615046074413),(1710,31724750893),(1714,16455824940206),(1722,55388809),(1723,34409105453),(1724,51421664282),(1726,16799272294954),(1736,22310425),(1741,62496963),(1748,6486523661076616),(1750,17617732009005),(1761,8597651069381145),(1763,4264743088975385),(1764,51168694809),(1770,55408788),(1771,31854777994),(1775,12668317542448),(1777,20217631886863),(1782,8597655108790314),(1784,8140671258537106),(1785,23399061157),(1786,3212551775088563213),(1789,8989224867032751),(1790,8316180130506860),(1791,31316856485),(1793,8595163323312141),(1794,8985302349468310),(1795,3825115070754487852),(1797,31321311876),(1799,17077399062),(1807,10492577332614666),(1808,2001853407537418250),(1809,20553032537092),(1812,8601229310571029),(1813,4401999415704839725),(1816,10492027576536589),(1819,8315765904661028),(1820,12254926890029),(1823,15828877396617),(1826,4403829002220102189),(1827,32123213455),(1828,17624978231337),(1829,12530330399278),(1831,34556706493),(1834,27298446990),(1837,6697974832331817),(1839,6733157594376847),(1840,49901215),(1857,8743642771512),(1860,45665790484),(1861,16249124653733),(1862,25680762511),(1865,15417621921843),(1867,12944004378137),(1868,6061620509038623),(1878,16317296233608),(1885,4438239663630406294),(1886,8317003665267213),(1890,572145639899968516401160),(1897,2182562408068050991),(1898,16793506184248),(1918,31769129),(1919,12528182650398),(1940,8390129542003760),(1947,8530108569718949),(1958,978832084612458237962),(1962,17617736787114),(1968,11842313547308),(1971,47802011),(1972,4041358217446190622),(1992,15421669438041),(1996,63822540),(2001,12530055665688),(2004,12048903512712),(2032,99654189),(2034,39104597),(2037,194645),(2042,7895340701499416),(2048,58828889),(2049,51304526367),(2050,32660608650),(2055,16660235888729),(2056,53304491),(2063,32808217284),(2066,16455271533199),(2069,57775764),(2073,31586339477),(2074,51728549),(2075,30115183736),(2076,25817575481),(2077,49888918),(2078,50497613337),(2079,41353768468),(2080,25547325073),(2082,5048292744135714824),(2083,31452124827),(2084,2272956331817466426039),(2085,34418825929),(2086,15489718391438),(2087,8388202044153503),(2088,27836912270),(2089,31870799048),(2090,16246439517901),(2091,8810758510844570),(2092,213845),(2094,13353362459780),(2095,64875236),(2096,51730597),(2098,2347050046295766572186),(2099,16248989642808),(2100,16454879108267),(2101,32132126375),(2102,8388202044153489),(2103,41757838),(2104,15489719176334),(2105,16935246204054),(2106,41755271),(2107,13765129288728),(2108,30256763537),(2109,31871062732),(2110,217929),(2111,7261750340919872),(2112,13769696645177),(2113,7753917499247748),(2114,17624997681384),(2115,16799288619064),(2116,34418826957),(2117,31333126341),(2119,61695643),(2120,63530651),(2121,32139233480),(2122,31729223868),(2123,53303467),(2124,166669),(2126,55918213),(2127,7507628377325201),(2129,31317905573),(2130,28506688165),(2132,16246438725771),(2133,30646815364),(2135,1911781414990008335),(2136,17485003858112),(2137,64342195),(2138,7931148401453188),(2139,6697699003104311),(2140,3500961728144150660),(2141,64317077),(2142,24069098133),(2143,10383794401466408),(2144,8354875116201114),(2145,4277449768890374298),(2146,34155126446),(2147,199463),(2148,17077418046),(2150,8670639898856598),(2151,64344755),(2152,11759150178277958),(2153,14663336150150),(2154,12939970290820),(2156,12364312090),(2157,47802002),(2158,47802005),(2159,8670640303840903),(2160,595841864647956746922434186),(2162,125675),(2163,125671),(2164,64344744),(2165,32944540840),(2166,32945591468),(2167,17623904444973),(2168,31998188233),(2169,24474638507),(2170,17551303479983),(2172,17076631614),(2173,14517836361),(2175,17557080081079),(2176,15764327856301),(2177,213885),(2181,211839),(2182,21380014731),(2183,57768095),(2184,25952075418),(2185,4476742142295096),(2186,51304488479),(2190,16797136956100),(2191,31871062700),(2192,27836909713),(2193,14252096437905),(2194,8989294401258658),(2195,34276195990),(2196,34284602015),(2197,34423822413),(2198,16790381943333),(2199,30255717009),(2200,3735818307338051204),(2201,100204087),(2202,23129574025),(2203,7507628380734623),(2204,56537420344),(2206,47270115401),(2207,50687647),(2209,31317905061),(2210,25854794575937),(2213,7895065823597152),(2214,30782871723),(2217,8316178223094308),(2218,7190827289854016),(2219,17615046072868),(2220,13237652943826967),(2221,51304526446),(2222,34418833624),(2223,53818516),(2224,51304526415),(2225,28642218675),(2227,55465275935),(2228,34560637082),(2229,193116),(2231,59087561),(2235,45673149013),(2237,16243077716536),(2238,5048224577770235912),(2240,17077420600),(2241,66940575),(2243,8743636991032),(2244,8743642249278),(2245,7893825651785759),(2247,55650951),(2248,65894548),(2249,24607800974),(2252,67224265),(2253,63530635),(2254,24070674603),(2256,17626477198519),(2257,276136600307031751799606276),(2259,2208537054542600690842),(2260,55915668),(2261,55918228),(2264,98628137),(2265,59093200),(2266,51304526398),(2267,32002907853),(2268,17479207809593),(2269,6836922120737924),(2270,57753236),(2271,595841864647958121852769412),(2272,110424617),(2276,17280321821380),(2277,34273574554),(2278,99661869),(2279,59078810),(2280,89446492),(2281,9857678887364616),(2283,28506649177),(2284,4186389995727167620),(2285,28398210555406),(2286,16317309627028),(2288,28507736741),(2289,51304496183),(2291,3500961729889246852),(2293,3970641080187719812),(2294,45659499076),(2295,59063956),(2297,16247379040923),(2302,16383207119502),(2303,50497630263),(2304,65923812),(2305,16247378249867),(2306,64344776),(2309,33320473),(2310,1848193701535111516294),(2311,67224280),(2312,49888910),(2317,50497606169),(2319,16455819415183),(2321,8175443316134564),(2323,100204079),(2324,16265801783),(2325,16383072362129),(2327,8743636996639),(2328,21586252149781),(2329,16271321656),(2330,3500820990655270020),(2331,3810949247288495846413),(2332,13763259208326),(2333,3321064861379661958),(2336,128660),(2337,3500750621911618697),(2338,53835930),(2339,12942660946063),(2340,6837403560780425),(2345,22319636),(2346,23112212),(2347,31762964),(2348,8322587308564),(2349,150285),(2352,8326479900180),(2353,34156178102),(2355,12528190827145),(2357,30106263672),(2359,3500961728144154244),(2360,29508732500056),(2361,2365785303046307806370),(2363,34418826897),(2364,55933087),(2365,28507697245),(2366,23376050819604),(2367,8330916698649),(2368,28501158532),(2369,99671601),(2371,29980716206),(2374,7754814358917828),(2375,11835881576479),(2376,12523076348959),(2377,15417631895606),(2380,23380887906836),(2381,30120407641),(2387,55650955),(2388,12530340134463),(2389,32928516740),(2390,32928516757),(2391,12528190827142),(2392,16790382205477),(2393,25277581357),(2394,9023439911279140),(2396,4060605176832922758),(2397,7050087910122048),(2398,8424486197076111),(2400,4042696881189732436),(2401,31726066340),(2402,4265432440680504),(2403,32537422484),(2404,64346803),(2407,99670113),(2410,32805857988),(2411,27961664133),(2412,32947163848),(2414,16797136145029),(2415,194657),(2416,25473101),(2417,47270113357),(2418,4600510672747176580),(2419,125635),(2420,125603),(2422,14038126076440),(2423,67224277),(2425,31854776485),(2428,31863166629),(2429,32123213479),(2430,4511953608862423211),(2432,17623904442916),(2433,16799270722084),(2435,17616928856112),(2436,55669430),(2437,17623373902409),(2438,15420057506400),(2439,13766483055238),(2440,23532479111),(2442,15491464001681),(2443,47270113360),(2444,47270109257),(2445,12362464794),(2447,2199205067248520760457),(2448,32140282060),(2450,8316180130486293),(2454,14389802781321),(2455,10280714513697293),(2457,3523669570886154),(2459,63530645),(2460,15415752859688),(2462,8670293209736358),(2466,9292596612697092),(2468,29980974143),(2470,29980982966),(2471,20140715676676),(2472,99664429),(2473,13217250433049),(2474,194637),(2475,10492439491008010),(2476,15829951401609),(2478,4582423495455047223),(2479,8947707548303935),(2481,13288140271279),(2482,4204719950711295108),(2483,2347050185929707574414),(2484,67485376),(2485,16262664724),(2486,31317904009),(2487,66713317),(2490,15416265299999),(2491,6063482661833860),(2492,63551667),(2493,17479212498463),(2494,7261187829432351),(2495,11840994198060),(2496,27835835019),(2499,47270111824),(2501,4619862286484664329),(2503,26203963935),(2504,29046966420),(2509,8743641198623),(2513,13043277897),(2515,56732355),(2516,25949978257),(2517,30251779729),(2519,59091651),(2521,31854774933),(2523,51304526401),(2525,17479216169535),(2527,30253334161),(2528,48062111),(2529,8987506347171473),(2532,99670093),(2534,30256766665),(2537,16268700180),(2538,28393513456671),(2539,3826101881635115039),(2540,1968332465031415933574),(2541,17077410366),(2542,25854794574392),(2543,34409115713),(2544,8314801683179532),(2545,27827707019),(2547,11835881587244),(2548,11842744554628),(2550,57768075),(2551,8176611679882385),(2552,469962158677922367705783428),(2553,7507624615810182),(2555,7430443921456),(2556,51168727096),(2557,16267647544),(2558,21586249538074),(2560,96277),(2561,17551303466641),(2562,4295322396969738382),(2563,64349349),(2564,7048441742037636),(2565,8986265760117905),(2566,27824827537),(2567,12526297574431),(2568,2356327461936969899682),(2569,50682516),(2570,31317904021),(2571,8389986461243046),(2574,32946903764),(2575,16796194261652),(2577,31327604873),(2578,7296861979874436),(2579,32927468164),(2580,7049956395372606),(2581,27971640977),(2582,31854774916),(2583,24202298039885),(2584,8330918539289),(2585,31855302827),(2586,194635),(2587,55674517),(2589,11564237001348),(2590,34157226730),(2591,14937676148402),(2592,16264499768),(2593,30645766805),(2594,64317093),(2596,4042028575939383320),(2597,4476744293707807),(2599,17624190775352),(2600,1163753587530411975191178),(2601,17626474052791),(2602,31855302282),(2603,14595962014396),(2606,62246604),(2607,31870785736),(2608,31869474987),(2609,3429220919596309033),(2610,174669),(2611,16799277554238),(2612,61182147),(2613,30254928529),(2615,194605),(2616,8672217355080327),(2617,4041992635655683615),(2618,12942525943940),(2619,32132375176),(2621,17624981915796),(2622,65923749),(2623,8600408595733648),(2624,16260567608),(2625,17557083483823),(2626,16262664760),(2627,17077420606),(2628,16247378778769),(2630,5922332856618116),(2631,30254930577),(2632,16243347200574),(2633,30253357679),(2634,7332601479902350),(2635,4620674413153048202),(2636,17077414462),(2637,31769165),(2639,17557083487415),(2640,19493323295),(2641,64342227),(2642,17624983488660),(2644,33734351019),(2646,47743545),(2648,17622435721897),(2649,34284612289),(2650,16792833582244),(2651,64318643),(2654,17486880005263),(2655,171597),(2657,7262020655424030),(2659,4583130349633032212),(2660,17624191783473),(2664,25684174482),(2665,25685226166),(2666,27831131807),(2667,34271477393),(2669,14252499107503),(2670,4258022062627756552),(2671,15489719178436),(2672,30254931657),(2674,16796194523781),(2675,11835873187871),(2676,8948671500042796),(2677,67224272),(2678,28493292681),(2679,28494867081),(2680,11841668956716)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31881,get4 s31881 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31881 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1948ae60fc957e038893e2a28aaa0c48b4e87293d2876860e63e92ed2d3da3a78a9cae0e992c90c4c6522b980e255f83f20c48d0a2d38a0a4b68f2e7418fae872a1ce8758c52881a1da0baa5063c94f2f2828d0a4b69e2a7418f133cb8fad2d3c6522b980e255f83f20c4893e2a28aaa2d3a1ca4f4a1da18398fa3e48f124e54b4f0388aba4ac8e590c4c3124e443f355f8c4e283893e2a28aaa0fc8b4e10043130c4869a4b1a8c64ba431353e83125354b4f2d3a03e33ba1ca4f4a40a60c860e1e791ca3e44ae71948aba33c915e2b9a7523bca422a5e90e2244963647284ae0334ae745794e233c86522b9a3ae76a93163d696de473984d3d6cf5a70353173938f3a491d40a51f91cf3098bae7d5815e7d24ae745786522b948a722993b52b9ccf276a8ae63099f564308c45457d15e15e8e4e3e2927d457cf8a49e50278b7a8824ca4f5b5e5a8dd3cbe2069414f131a68a028894ee39c097352edd546a4095490fcc4020fc87ce2e1a1152b9d4fa1a696e9260c68e54948a71a694b9226cc663c4484b523a9424e946173088c2653a831e5b041a31b98f2e0688dba099d0c21b9826a8e58626a56a9ae9df94e22a2865610e828a080a1ba229898229f861609988d2239983a6c89789185c84a2ed8899099cc2229f863a2b99b8e5d7988a612850e1498ee218582652b9d78e5f097ae76996fd260c7c2247cf3a14448a709a8a8a0a2a77e037a0ea5389125206c26a0a2a0ea88691cd068cf2e09a8a8a1b98dba8e5a95a068a2de0a282022068f8a212889a29e8bb5226c99a52a484b511943e9b59435206cf2e09a86e636ea3962a28656068828a86e924603786262aa8c4e1f2a03e2129346362881a226925d206cf2e1b98dba09aa39619581a22a2924603787ca0a2a1ba18988191f2cc4e09a8a8a0a2a2de2aaa5d25ec88a630d884e1f248a709a8a8a0a282161ff8a0e24f8aaa8548ada8dd8742229a0763648981206cc4e231a2de09aa3962aaa03e1cd884a4d18d8a908815a22693224c393162828bae1df95b61ed41a306886e63cb8dba09aa396a56881a1f08c2215e925e3d69279206c57a1ee863ba328315068c6e63cb8dba09aa396a5686262a28aaa283918a068a79a1d6863a8f747c3523899a50e463b86e87ba3089eae64d85263088a7e4c5902643c87fe18e8ae69fb41a3313a75e09a8a8a2aa891e5b4828a08587c281d81a290847c324f826a36293461f0881a1d047bb4da899a4c446171eb9a19099c65e1498a061df85f618586f628b82663b58ede3ab8eba3c78f0615c8642220841645787b93cbc6e62658dba4308a7753886e62ae8f2e44d80ca18b948e9aa8fce3f88f1e3d0910e527981629d94a944dd3a60d993b683ba7f53cbd4e20b381e617d88c62418e8e29f8c2244d95725598a0a9aaa58a2018fce2678f2d44dc5f6a40942e565a6aa2018fce3cbcf1e5254e8f17d91a6558957a2eb81862668d3a3b894ca54b8faa3eb950e1b18f1e881a86a58f49974d389968b786e636e85f63a3831e45592962668d3a3ce91363ea8fae3ee857a3c7a20683e8a0e313a86a4cd88c64a78ee2105928a4a08f1b1b1963d265caba2108e59211d67250148432a286e617d865610e8e8e0c78a0a404901a4a6a6aa29f8c223ce8fce3f88fda962857a3c78f1a3d4899e2658d0e3418c4e34e88c62ea91569e6929e2018f2e22088422118266315806659981454b7d2de74c92854dbcbda7d2524720388f64cda36e8588d8667751bf46f8fe1473d18a9f982fe0c1847d46fcf4229d51ab610988a93e9865469c2ce5615173166a0912e0ca0a2e051275b48179443c8061df9495430c91207950a703295465548c5a552507728290764cb509f1968eed41dca7ea18506f3ce98493f1cd0a8b5a2893e9e9329ed85113e3d47e50294ae5ea9fc13e2cf3a15e4f7b29f85113bbcd0a3bba3693dcd3de4e74ef32a2a07626f8ac93bbcff63d492d93add27a3a3c2ce4aa4e7f0b395024ab4e774d580d249e4e5b4db924d393ca7a4304e4723a932d385e17e0d04beb2fa88e223397d920ecb920c08c7a20e4c0b2ac8d9a3024e0f2d78c3937cc57a4bc9b2249641fb07ea1b5071d8260714da701c9a6535bc02691c4d53006a1b5303e826a77a4892fad7e22329805010c01e01082192f7cccea0342ef0bb9c7668083b678f4bcf0f487e601ca8112d0c6966074b332de88a28344ae30288fa52b6ca428e44a6f291a3e528fca96a444a332a5a7da32349831dba1c123cc122384487f47d85f217f946120bd34633e47cb90093451e2c8f22f1442b10e84291e1e0de4f1476f2ada37d1d0e37683744e71f287e227744cb4d18cf1112ccd260b414f0208871001c14e001815506fc13206f844a69744ab354a24a939835a0d486d1124c6c6a29446f09b8219112c0ae06f43df21d91250dde40236742ef0bb99d20f09cb90bbc3aa0e99a49070c4ca5a841731e7876d017c44a0174153017a4b60bb410b2f9845239f40db04ea489) (ReplayFast.packedGroup 6 0x8283163cd95cd27ad4ae568971662949537859f1632b9f11229e2be2968d3e00791791cdc41e9f146a79b384fd17fc90a14543330728db9028c0a202aa0e508bc28a08ba9d900bc26a00b80325a5402f09a969635b801200b809e1d042e7236913109dd0e255241cb09d865236c87060cc82e653880e28eb8cf216f8c263578fe23f68f423d485fe74481ca58d9c5227a41cb2a2891207245ff52b984e18191c1072ca7a7448952080873607245bf5028f3a5b742e71948a8a36c87060558aaa0b9833209d865236c87061bf8aba33c92ee30985be58d9f568dc8f8a89f8e5916fcf8a8b78cf23b392450ccc2761948a8a36c87060558aaa52e8f3a62980e20b9ca0e55f91aa4c682e509dc1561bf83323f280e233c94e219487062ae85fe8eb86a6309827658d910e1819f5509dc6520cc80e205586fe3f285fe538a3ae1a98c263428db22a2870624481de09da8de3f68f5234d92da2eb947109dca7a09da31216f819a95446a73428f922eb965e29e8a2117fc1561bf83323f280e2538865236c85fe30988a658da4f63598fce3f88f1e3d086a53f2e4220748ef11a9cc261a98316144984a56788e63f2869a62289067f148a736c924a03887061bf8156244a25e07789e202788a652a922e9058d3e5f0a2bea1f911f01ba501229e4aa3ce820242f8d3e8af45ff22994050ccc65236c87061bf81560cc85fe447a2de58d91aa15e511f2a28aaa4578579288cf9291794f117fc94e3938cf217f8c461818ecd0ccc6fe1c18db21948156447963628891aa52a8332905a27e5f051ab2a28aaa24f8a0e313957e0b9879e1f48f9280fa1ca4f4860e4b343335b6959e309869a0cc511f2a28aaa8b78a22447915f283957e0b9511f45894a9288cf3a49e45ff27b8a7a7f5982a3f38bae8858f928ad8c263289e910ccccf27f842e73ed893e04481068ec80a2580427729e89ee7f5982a3f38bae885a2c28019565068ca7e8e8a4f9055d11e17f94e209d81560688dba3e3a3062888f26181a10223982e624182560cc42e73e3a3063c994e22888606a5f82e5447d0c217f50e3551955a31695510fcc3f24984aa32a8911d17fc27605581a217f860649845ff09d81a24cf427705586fe36c865217f94e203890c258d82764388aba8dc9cc2623800e1448f3a52450e34308cf25388aba4389cc28eb8606443cd0a4578c267a48d5e3f38fda8858f528ad8ca234d50e333c94e2443a77e8209c9632290e212b510f181a3ae4438a7a7f5982a3f3a2ce83b427743094e209d9077620985a5ba98a646f9fc109dd0c209d9cc21a990c293d88a63098d663f381e607588c6241815a8ed8f3a62248a73ce96d91a9ccf2229a8ce523427743091aa1a98a8a171826a820a42209d90e20a2821a01e92ce66e9ec259f46a743094e21a98c2666f820207981d6231890641d51ab33c948e5118c221a39fe141dc15a93d86a63098d663f38fe28ed8f4246a46a753e855a59f45ff1bf81561a9907617f51cf4ee800e52450771818aba41d9cc2396515f5c8939517fc6a636c8a8a17fa79a449d36a4dd96224e445ff05585c619486a649e85fe3ce857a4b1957e34784011a9c65236c86fe05591261818db24e486fe36c865205585c6449915e7308a8a16f8f8a31388c655fa2de17f92aa4d593764b1877e1a99b524c051633ce9381457c1561bf8db2194912618181561bf8db219491261749321449d126730927a49f924e342a0063fc8ff68818f52a3791623e44ecf8b79126730927a8eb8ece4eb94ae917947116fcaaa4cda36e26b89b626e89bea1fa0e216f8c062e484ea3204ecf29ea3ae49f982a83b8a7a52f869a0988ecd449d07649e510f175943d41dc5d64974f8f50ca071390d5fa03294c127ad4ba3e394911f2c9ea3e443f3181933d08dc60655641571f294e208d81a20558a0e9d3a91e0fc826a83a91268d443f3a478f2653898169aa8fce3c782e60328bb50b9d7e64439809055c7ca53883f208d8a8a0688aba33c90760a7826a8c1862668e82e63908e02457876a1959f2610e805a6d08146055883e0489f5611c9dad457c8221959b4210e800541dc1a208d87ca2888f1b41d8f19226d8125f9971e602889a5fe507753880ca551a90a5544a235fc94611f2ca220fca30608d81a240e933e498930a344915e15e8626195907614987ca66ba1ba7ac515f3448a7a573502700385113c6cf3a6044a2308d81a22aea2aa06882360fc92628b792924cf932a3ac8bae4c28ae634e8a0e3138faa4cd90262318f1e4cc8a2206181664ae8f1a4bd511b9fc9fd5445c69a1a595053ffe6de3504f5b133a571130c13213384c11e6d4e224187993cbc27e4624f275fe80ca55243130c4a6ba5e04e9715d93412d3c93e3ff4ae715e8f3a49849833a5851d15dc69a4a443f308d8db90c4c69a26042371bf870636c86522a28ae69d7957e0fc831281d82362d399ae085911a4208f9214d879e2f585752d3e42209aa5d24f4a3569f981364454313)) (q (ReplayFast.packedGroup 6 0x938c261f242a3004a5de0a8815e2ae833245b89ea00392ae53897490ccc2a20578aba0cc94e2429a3ae0fdc5fa46c4333396857a39f8ae50a8c26a2a2801290789be0ae82a20a28202064a4ee285815e283876a33c833245b8c8a805a0626dd888e20fa7a50ccc26a004a41e26f82be1968a0e0578fa50a8c01290789be09a82be1968a160578a8a283876a15e8cf280582a21cea93245b43135238a8a907826a2838a161da8cf252a947a1cea015057c0125f180128258332194a5de33c831249e92664958bae309a052057a05d0ccc3320438ae50ccc31249e960e0c4927a004a096499a9d6907826a26f8a0e0af857a1968baea4c911a49f85e222b925d0c4c0120bae41e2838f890a8d356a4c9359091c6c631b41cb9848f8e7d941639dd8311055cf06105410f97780130a8801205581ca058810e538944e5148aba3dc94623f2a77e19694561df8246a6b91ea50442479df94565198d0a35f4013043816207281560a894e2897a91e2448246278945a7f280110a8c10e0728162498410f0588a8a07282a2538810e0ba829e0328f265cf97e629f88e60d998126058d1e330980a9aa82623f390f21f08ea50bac10e0a894e205881ca0ba955a08d8bb50bac1ca04381560a883f631394e260597260cc8a8a330865608088c63478a0e9d381620318aaa3f2a3062069c9e3e3862608782ea5cf8c225f59d8a5fb43f707281620cc810e0a894e22a281562aa827609a8fca9dfa3063628f8e18983f60a2410f0cc82a253881622a281ca05580c6897a91e244824626e89be2788012080806e94095f6591862e0a780ca08897e6604a31e256810e4398f463e38de918bc2a2a478162072862e08d8f1918bc1560a88912a4794e2091801201ba31e04381ca195843a0de833233c816245e8fcaa6ba306727a0223e386266d09dae78a9f5e0489c410a8c1620728aba0a8862e0a7a2a918bc2a20588a8a07281564cb929200ba79a4cc96224d0862e2a28a0e0558fb60a8816207280c62aa826a8c1802e313918a3e386269e6a3de1f487e6080a03e974a1ca87387fe32187ba30882e91eecf8e5fe8ece5dd479b29e8f790a8c1622a281ca05580c636e82a218b8a0e3eda2de04180a23408d2a3488f8e963933e08095b918bc1620728156031933e15e83f218b42a305582a205881ca4a4462f2828a7a28845bb2419ff50a8ca8a8b7802d058c1621ee94e22a28aba16e879a44d884aa50862e29f8c2223987be6058cc234792165278f221df880622088860a890f21f0d97a32899111efe1f652a479b07281621ee85ba36e81565388a8a8978912091a91e00489ba26f8cf2953806e8c7a61e84195f64398626a56879a51e8f36527479b53880ca4e88f364ea45bb0728dba05587ba05894e22a28aaa09a8fca9dfa3067278d8a189a95a0a289960fd8cc234782ea30887c112ecc220d9c20a068422f09a822e83741630b387ba5388a8a07281560318dba058836612e8a0e605a74ea4796d2313897a08488c607482021958e8e29f8c224858f0238985ba55c942e56588a6281a3a61ef8c6654f8bda547a4861b1841e65745bb282a2fa96244bb05882ce12e8f3a56744bb1ee94e212e81568c7a61e0728dba05882ce0d98cf2438806e940821a07b80c6080894a2aa8ece20d88c62b089061e69e2a1bb8e8e7c6888a36485b91e6c9062b0894a2a28aaa18983d634a85c22778d8a1e68afe350483705587ba05882ce0d98cf243894e24fb88b26d09f3a7c9883624748b31eea36626e89b653884ba055a31e98781ca36e81620b38366438806e940821a07b80c6195a54e2a286260f883d643985c29e1865a72788b2808847e3058d5e9fb8fe21438f0e545950a479950d12ec1561ee94e243881620b38366072865612e9572561959e308a1f512eca8a0a294e233c84ba43b8906037a492a1186324db50ef2a2828a53893ee33c90ee6d09f3a7c988366e1851143bc1de18c83e292491de6cd905211f50e305882ce33c83660728dba1ee94e205580c68978912091801226e89be080806e8c7a50295395f698790e618990e27ce8ece55c88da56550e707781ce1b19d75438c62654c952a3cdc8da7ce44bb43b90e631690f9058c1ca36e87ba5388a8a05580c62aa826a3f2a77ea6ba3067278d8a189a95a195828a08089960fd8cc23138d1e4d181d20ba8162308847e5a984ba6199742319850e78944bb3b396f65e18bae12e43f783aa61e0fd806e037826a953821a1d0894a35081d22bb8afe8608bc68334ecf0898a0a3b34997a56a91e2448cf22659e293b3c25a35bda268ff49977ce8ca67d748a7565942e561a97e86840138af88a6296801245e47bb1ee899517fcaaa17f49a73ed8e6202881051eec3328c187ba49e899a49747bb0cc81562a2802e285a2de072a306a56862609a80c62aa87ba30889a64c89b22149857a8f7918a86e9ead269e2de8c187ba3088a7ea56a6aa2828fe29628e2e269825a080a3dd34dd0027f54a23) (ReplayFast.packedGroup 6 0x89861a33ca86e14240eba09a31ea1b865268d9a7e186a48a30380ea292a0ba0798a1a2f5807a23e961e0e1450b2ec8f3a38a9fa614480ea2f54113034a826089861a19485c60448aba0388a8a538a3ae8c782929878a5e430a1fe1e68fd23428bb5044c0d2a0982021949a36089861a04493da27e8a7296f8fe2480a5c23dd93d64f3a27a3b693c9044c0d2a09865268d822618681120a6a8ea1429dfa4ec450b1018a920a4825e0848bb20a68c0a77ea3627fa850a42d8faa3b694263ae8bd6937864a0aa9b99044ddfa26340d316c8a0a15882261868652171862aa5980d24a08cfe4b240d328280d24ab8bb28d89d063c48c09034cbb22828abaa2589968b781122f5935a0349a4918acf8a16cd24e1588226186865216ca96697787022ae9252396927e2eca2de1a6a85116cc22618685c615e8cc2494456318a8226158861a16c92a618685b218686521718a0a2a499ee99c86e29f690562eca436922a7363ef8286292938e38b820234aa08aa28948116ce5be6e4a671158c62a2a48226186856619485c616ca8922079fea3eb8e9e88182860a48d5e0808c16158a12a29b830e2cc45b31718226186a5be16ca67118ac2263e2861a18a898f15985c6a248c66529462b29c8d623f6a38299c4227194a612089898ea09829a00e80e268d8202084a1ba949862a1498d221c08eca7ae910a1a1a48685c951d263c2264c88226984898e269a966350a41656b4d4397787022a486520818ec9269e9664ed855a52e498f935822798486521718226a09803a0389a36080821218a898e27a8a0a350953a4368a7296fa4862694d430898652984803a0389a36a09821218a85c6080898e27a82d229e919e3b6a1a69219792015a6220758bae1c08d4292383e67da49eb422944296fa48627e8a72269cfe293881e5263e4b25c28d51089e6121718226263a9662698a0a27a95423428fd27418a7e3148c5e54ba36e54c49eb1718a0a9bda30e4c949a72ae939a512800e801943a3fda2de89c9435263c2264a389ea089e6122a4865239a898e3ac8206089a9662838d1217192da3eb8e9e8818526707a07e3589ec6080824a29fa4c668789a6562498f984a9661718eb226393b939ac41a171a45103aca9624380e9394d0c62379846060949d081e1ba081a1b5389cd123aca4665664def4c88deb29c92aa098a635354d3b25108eb252c457f354857d350cd4254e86925c04d7f1c19fd9350c68a7b44d237b2a1ba7064d037cc8539330d27a319cbb2446498f1a39c1e263a30d302de4a8749e3d16cc5b2207441b8c592a503dc0f607581e62408419301c50a4bf4bb747394b92ccc8561214ae752c93b2003948929ed7ca00397a129dd60a5344a230b4928d275c9d633c93224bc93122888c2239a9e9128acd0a4b64a232ec850a7a249eba07931d275c50a4bc499739492ad06ec1ba58e497ba6e9a010d8c362a08495b238a631247d2b65c292c522cdcbe07548af24fa0ad229c31a91d489b23788ee51b457719a8575223c3d26ff488b1368c0921fc37a21f463f110863d1f2c45e1f24887a568f8d212c4de2cc40c308f80c1210c012372470f004870d20dc492a4b40bf27380bd206c0125c147ff00482851f9ca82330427b24f8279126c48a126412f04b88b91f2d98e58547c31aa96291efda2a301439f0e78ded1eee56264f476b06d80de8f3462f0e5847916fd82e29845b70b3958112ee9aa601443f877a6025ce9b1d0d9daae10fa2ad0ccc66a44543136bf846271a424f19786625034247098824d043c24604380dd0baca96570a34d0b9e81a2758a2909dca729a888de48d426700493c5093c6929fe41cb29f90f1057cbf2a4f409b1109de9004c24e05780120268652a598cf231181ca8178c221448f3a4fd41cb0268652057824e004a9663118cf216d410f31e8491026c15e043827653881ca02698125fe94625f9973e0d9409b057810e09d809a07294e2099884a51e8c221ef4267043827602681ca05794e246982ce30895720d9959d072c09a0438276538815e429809a004810e09da9d6231a4ee5388cf2093815e0c785fa7d986267a886ee7fc86c629d91363a3a6aa14380c63f6951254582e6542409b004810e09da4ee538824e057809a072889a0438276004a9d690789be83781d2099824d072c01204381ca093427709d933e0ba8eb609dc2ea0578aba0c483324cb800e09d4333057831e21091350c4c0128cc42eb004824e0579362189833281c826a8cc8a8a1da831212e82ea41b44bb5e99b2214443330938012072d3621898cf20728cf200485fa7d942eb0ba873a15e42eb33c9f250a8da6266c883e6a2424f004815e09382a2a7588c6977a4ee53882ea19490760cc85124df98890cccf3a523949e48694790bac2ea45b94ba62984ba61642eb0ba8f3a144962262242eb523962252742a3004824e0ba9279093c2a2004a5de33c865205796360cc824e16d85bd0cce256144424f9778cf21e68e4e92ba05e))) (q (q (ReplayFast.packedGroup 6 0x4aa16e5b641f30b693fd073d3fe9a996de4ff815e53ca27e9059675057c2d24ff41575b5811640996d9045ca8a004a629044e8e655540f71149d8503aca8e22b87be32140ab2ac8b4e21a8a5e0578c3d029cb52849403b19480a600e870a1af871a09aa2d1028c19a3e0403b07c822a02880a61c2a82668d871a36d8ab21ac86ba3658d9203d80ea24f8a920a6803a084829202aa1ba0ab83869f9a48607581e602b80b602c88c627794c627889622bfa12a044811503ac0a2029870a1c68db61ac8ab236480f628682421ae822a196a82668d9a7e8c7a54e86e80ea95784e6277a8ae073a4920a48a660eb815652c8f3a62743af33c9dfe3889ed9055c26286ca521045dd26126976503dc0a2029870a1c68db636486ba1ac8ab2a0980f603aa31e953815503dc0a2029870a1ae80f61c68d921ac8ab268da82624f803a04540eb69fa31e95780e908ac22a07cc0a6028a8262a2829207c94e2038870a086807a01ba58643088b2a2f840108ac0a2029870a1c68db63648d961ae86b22aca82668d9a7e0eb8a920a6803a084829204580aa0ab838608aa7e692181d607980ae02d88c627789e22598dc613393b10abc2ae07581e6246818e90681810abca5a924872e98f80dd08ac0a2a0980a61c2871a36d86ba36583ae0a6803a68d8ab21ac8d9269f811602a8a920a4825e08483869f9a48607580ae02c80b60ff89de90289e20289a360e1a48607988c6075815a029870a1ac865a08a84ce354422b0b4a62e3d98e360ab822a27a43871caa24203740ab0e19cbe22ca8ea077a61e10d891a02a8815045c2122848e729d3a19a9f9a4ce04581d50ebc3ae0289a7e029870a1c68db636486ba1ac8ab2a09a5368c7a54e960a55e03a81561398a1a14489de23a877a9718f6e3c181ce03195ca9eb9569073c1d6079889e07344e7a09a31ea1b9a36029a48a30388a682e43afa0981bb080a4ad055c0fe52d40eb72f88b207784e698740d329a95cd028c1ba02880a603480ea055865289f870a19692aa3bb92ad06ec0a2034a27e49341571ac870d028c59e034865202980ea9b18aba89f870a1ac80a215681564c085624da41571818155028ca8a9f683869229a360a18a5a880a2de08880a24c093563ce852a15e97ba4dd40a3080a2de06e9a7e2aa8a0a0eb8a0e9f982164cd85a608f8b7e8ec83fe0288bde133459f19480ea03480a61c286b2167927a49f9266280a45d167caba89fa2de39645634a8a2290e1ca9692282860e18a522928a5e01f807a18ba129133c6067c243af92a857903ac65202983ae19480d202986b21c240d3034932203a80d213380a615886524c9909e1c244cf49780d303a8a8a194a21e034435f0bfa5d259840d30298652034835e1678d1a1c2865a8f18ff63d492da133435f194835e03a40d303a8562034459f4e48eb24ab4563194835f36c835d156c9964e4450b0829755140e6aa3faa5c10d7c0a61c640eb194835e2a4a21e03a44cf905939103ae4d60d78a92194a21e03a970a288841b5c2925d0d7c35e19480a60ebcdb61c6435f19480a61c286ba1af835e0eba48a0a1826e8c7821a0c68ef90ebe0020eb8ae6133841a14243af0eb8ded0d7c652029870a1c68d8a1ae8ab269f835e2a583860a1807a18b8485133ca7a54e441b1758e250ebc9fa5c2a5c24c4435f33c870a1af83ae29d835e3019e290ebc70a1af891e27585ea37a43872a5a48a9f6a8ea29684362ffa2025db435f18085ce5f242ef60d84350a9c1ee277422773a9f4e0eb9a81055ca0a2658d0a8c38fd21a68a7e4a640eb1069389034d24e156927d029c652029a27e93ca611029c0d2089861a0a980a60348226186865203a86522a2a7daa0980e25389a360a4a86e8c78bd682ea61e01e81d6079847a3d6838503ad27a4589a7e2a292aa9778702a598a0e2aa861a4e4869a72d859e1688b964b59126690a9c239d40a7034822618682a603482261868652935a82669f84ce03a8a920a6803a0a4a8ea158825e2928a5e101835e2f5a5860bb8c160e5a61e02986aa062805614081de36d8d8e31e88c63078fb214889e219386a23b09852055989103ae00203a850b3ce989e9708511133c226034a826080865268d861a52c920252a829a00e8212a3a8562394835e51ea58627d811330586a1034c112034a826080865268d82261868aba0388a8a538a54ea1ba31e0a48bd682ea61e29790c201e81d6079a1fe11ea5721338386a63800e536411304480d2a09865268d8226186850a3ce862a0a6803aa3a85622f585b22f682d28a5462b58b82d2533450b04480d2a098202194822669f861a171850a2a4829a00e8292a3a8a4a297835e9618bb218a435f084861a81aa84ea21a91a85ea5aa2bb823e26e84361aa835d18aca0a30583961aa871236da93e314905207581de03188c632e8fa23e58e2e3d4a2b209645b37e99faa973a1ca85d8db68698c1e10d45632a49a363b68a1216aa06aa139099142c112034a8261949a36) (ReplayFast.packedGroup 6 0x378b12571828ea34a75623f821e4889b366918ef10a3c07657180122c68af633a828e3089fb10a3caf601d80de1e380122c68cea48491e22eb9fa5087caf62c48c3a01d8012037873223fa09a6cd84de073407700f8076087831646d407700f8dca2bd821e2c48c3a01d90222c68cea03787327a8a05e32b8c22814904a255a8d101dc386314821e0a3836a27e850e0b690a201d8a1d0e1db3600f8dca2bd821e2c48c3a2c68cea0378b060e189022f1a1090e1c28e29c836a15e89fa6cd88c62af92fa3da436b087828e48c92120d7c9e6970421f47f8c160a380de1ca87328908a96087835e48c882a3f88d5d0d7cb1a2bd8cea2c18bc600f8dca47ea0510a3d22a0a3905d0c5cb1a2bd8cea2c48c3a372a2550a3d23e03787320e1828e483a24631691f107cca7227e8abe3daa2069a8403f00e803e0088b122bd8c3e01180329bb81f10abc28e0ab80ca21842af9c791090a3d23e34c9105096de421bc9f05087c0de1ca87322a5a519082e4b601741f300e80c60088af685592cd073d97e12080b9055c0de1ca8732a6f40e3199866254840bb03180ba07340c7038a27e02e80c64b4970a4ba40e307c80bb05580e2031820a02e8d2a7d140bb082821e4fe940602e815608284e60318a7227ea5be3f88f76a1788d60da421f02e8156082907e13980c6087825a145a936501425b8af88fa890880e1d8828d087c0ba05580e2082907e1398212085818208793f623e8a3e8fea8062ba421f02e8216082940602e8156082907e13980c65c2a5be4fa8fe23b88f7625693f1082c15603182d243489fe0388ab213980ba29c8d623f88fda3dd8f5298b88c60828d2a087860634e9a5a1e7875a0eb8ee2a1794ed082c0c60b4831653740e3038a9d2031415702e80e2031a13a0558dde89f820a5a0970a5ba420b082a27e09a92061afa5ca44b99e644a420b09a80e2037a816456415702e86e6195a4f102ec0c602e8156195a80248040bb05580e203180ba50296ea0b4820a53f966e12f40bb33c8156096a6120ab80ba0c280420d742af055907ea1b9b86454425b031892e29c8a9a89f8f3a4e5a5be2b182623f38fe23b48f42200a3da20985364fd40bb055825a03180ba972831502ec0c60aba70e23180ba0c5d70a08740bb96b80b90abcf6a3dba0b23d483160ab45372a58829145c0c64fd82d253a44e7a7880c512fe27e5a0449b02881d50ebd0ce43494ea14594e50dad3f63b693f105ec26a34580de0da40e305e83ae377849a09aa22203880c61008179126c0c605e82d253e840334286063e1417b05e869a10080c505ed07a41f83ae377817a05580c64e5826a888836a4fa93e61a78403a4394050ebc0c61b982da0b5817a055907e41e9396495865608a417b05e8dde19a80c6a4ca7cd073cdde03182da495417b05e81ce0318d0a098869a8018ff23fd911282c8f5294ca4629ee417b05e81cd0a3cbc282e41cf0a3a27e07342af2b394050a3c2ae096cf3a4fa421f05e94f907ce6fe03141cf3ce939505ee51e03140e3905967d031c0e20318f922808a0650140e307380c63e4817a07e80e207c800e2eba7365b141cf0318f9205e81164bb92ea34281ce5768faa3d4a216331a2b6a4992e107cc0c63e494fa53a8c5a07340e303181f23778f921e7817a00496ea4ba811603896c2311a8ae05588e630896221ce85ba5b341f308781f2a73421f07c94fa07e80c507cc21e07c80c6073817a2a280120b39fd653f8fe209a8f428bb828d087c1f2031950207341f305e80c6502866a07c417b031817a37781fa2118c2a3e481ce0c78c5a53a81164a14187004a39d05ec0c6057e96636c80123aa40cf14985d23ab8eba3c7969e15c864226784be2248a2e19140c75b880c653da6ea37792e600396be2a594022829146181817a59e8f3a0558eda5aa8cfe5b986b234a815e1a480cea0196ca236818614d861a70287c23fb89be2c098323359486843415f5b8817a59e940228280c653da6ea37792e600396be1818cfe5b986b24518f3a0558eda5aa9daa872815e902a1da2eb8d7e254415f0a189da057417b0318eb253d40c70eb9402181840205e80c60808a0a087823a0968d6e59e417b0eb823a59e94021818402080817a930815505ed14645292e6100a0ea05e440309a94028af96be0eb823a59ea352344a4fe05543af81d865a5008eee5b9a306893967a2668ddd0abd64289942431a69af28da41f3a4c81cf05581ce07c422b83aa1a507cc1562838f929778c4e07c89124cd928649592e20c78606377a27236c8cc64bb41f33e4879e0048aba4b780e23118d1e3778bae1859f9d073ca82073415f8728e39055c15607c815e5b581fb2a281cf004a21d055c15e5b581ce5b78dde3e496da280815653ca27e4ff96761a385ee88941570578155073c15e5b581ce377a25253c81570558579073c1ce53ca3065b6899a59d41f353c81cf0c796d9057c15e53c857a073a306a6b9676595868607c8dde89386be02e81fa)) (q (ReplayFast.packedGroup 6 0x5583861518b56876827e2fd8bfa20b839e14c98b1006c01a00e98320268a960048c168308b5e38c8c3e2fe88662318d5e3f88f76807a62d006c03a60c809a01da0c238c8536006407700e80c605298320268a969bc99ea055401b00e9832a0e814a0318076008803a60ca83a031814a083801236d809a2a586fe3f0801ea168b5e38c801a01c8c3e892828a1508bf209aa93e6f6851642b824a354414b00e8bfe30f8b5a2caa1da14b96fa083809a20880c60048db62ac9bae84ba29a04685a6253934636199ca168845616b8066052a1321d145af7338ca273445a700e809a6eb852e2a5a54e0a245a36b4859f6d085466cb420f00e983267a820d156ca625708ab231f44bf63998c6115991d083c09a00e8a960839832031836614b855a0a2420f00e983202696fa2d78c3e2fd8bfa00e80c663d8a96083a60e12f84426dd457363c991a11098c1158c67e99ba949156e66e19f45372a399ea25f453311098d50e1dc726ef9082151854a0e145177019aa1139e28613d420f2a59a2a08344bf63c8a62487a1226f6448376b854676642e319e82e10ebcaae248810665d439f62d98ce11598ed0e1dbba1109a910c1c4526c6409b0c180990dac36a0e1854a1f29bd10e1dbea6b9436b6a78446114854a6c0423375e84427959d1e6849e8212d82310c8dd7e7739dc274299fa776836a6bd42331eb839d026c03a08ca0c258d832280383ae7d686fa7a59fe602683e60f883850c8c03a08c963603187060c8a55a955913a005a1ca10c8363472844a15283610c8c70608c963600e8322120995a11fc47e7d5448300e963611880c511fdc2e1529eed0c8d63600e80c60c884637a49b6a1109de5112de066ca8442765432308c803aa0aa06658d801284b9be610c81320c8844aa02874e041a02a79e8ca2806444b0048db60048ab231e8d86248810665b921d0c8c03a08ca06610c81326f9a82a58186fe1c180120c881dea0ba7de11289190c8c3227d4444b31e8db50ebe05e956913a0e6dc321529ef1026c03a03190ea02643870f29b6e6a2a046758836b1eb849e0e7409b0269b6d0d8da9e6f542af71b9e061159b2908cc03a0ab836a879836208c963600ea29a859803a0a380c50d8c03a1aaa3390c0ca36292828908cc0220ab803a0daa29a879963600780120c0870636d838600d823214c8362109438700e80c644fa6050dad6360c5c03a4b380c50c2e35233c42af00e80c658d82ae4b3430700e8c2603142af0ab87060c0c03a58d843e03142af58d803a031830a0c082ae00ea12e58d80c60c5828209f98de0c187162988cd260b99b6361836a3099c810dad63600e80c60da845e6b38c926b1436b73b8ca2739431700e80c66ef8316992845e6ac854a6ad431700e80c66f0845e9f0430b0c28316118979e6c143177818546788430b11599010c0c6fa0ab803a84b963603183020c2831663784c90c5c27e6ef8456116a64a9f0430b0ab830200e86fa1bf963603198de71b830a0a09bca6ef854a0e6430b00e80c658d8306872860d0c0c03aa5486ba11242af00e9636031821e0ab83010c1d8d25ff98ad0c0d63600e80c61c1a6010abc03a03196360a3c28e11584627a4428f6da845a6c6421f6729c8a5e69b41055dc5671c41075a481062379365041d6924d740df740845e6b640771eea25a7214043008a0ea886a7e500fc47e02e401f00f8042474803e010908e181801e0b490de01da30247640778c1970a461404729c89fa3f14043010801e0b6807603790862668a720118106172917e14395d61bd4107a6b900501dc04200782da01190caa4390bd011c65e19a90ca0379085010c07600782da41c401f011801e010810644080de466899a48e41070c79239037cd2a0c0830a1b2823a17040430118012007803e0bf830a9748042a5a862603780770b38075037cafa8c19016a35a91e579401f00f903200f91c600781fa437401f00f91c6007881a03791ad010cb1e2be8cfa010962501dc31e42f404700f804601d83060bf815602e847e3059242471866a171a7ee1439176041919a90590b1055c03e01183060bf8dbe0d941079e090b20b39101040cee670e40df00391d101dc076011c012011407700f91c601d919a36f90b217d85ae0c1830276c9d3678b848e45d82ce1b0910101dc03e0c2804600491c6172852636f9eb5011c3060bf9a3695980b900fcb162be803a30f803a03183060bf92cd00cc0220c1a469008c02200ca75e4178022403802200f9039008c02200f8032037a74e9d789bea0682ad008c0329d3872a037a24226fa75e00f87861ca80de890803e40e810200ca74e284872a037a2429d7803e01d80220118b2204197461da8eea40741072bd8b062f19e8e403a619040c0329d7803e372407700ca75e48f90c601d91d6040803240ba74d01dc0329d7906500cc0de01d815693b802200c8a8a24d81062bd8b062f18b1a33a872a8149a8e80587ae410415708780762bd8b120558c39087c076) (ReplayFast.packedGroup 6 0x3b6959a3ce93b1066c16e01a88c600e8822066895623982c22318012071a0da55b419b231801200e819aa158be9066c16e01a88c6004803a234a0da601416f00788c60b0803a23781de066838205b89560768eda6008f3a515416f237801e23182c200e85623b6958e3ce93a901ac16e01a803a0b981aa14c8c762318476007819e20386662a58866a1581b295d895607b828a09a838b23b929507bca96203807e8f582121a780baa1288b506cc9462a5880e007a0a2a6d96121d484ea06c869e16895c23368ce2334867e0a281ee170a611067cc52231819ea158e45067cc16255838a06795890e2c8c668882da97642e706a803a01a88c600482e62789a224d942e700e88c601a801205b8c52305854260782e655588aa0e242e70b99339150c80e15081b609aa929150c9563148c1600495aa19a838b35e8ff28818d5d06ac16e23188ea2398822314a64229f8b562d68c16004803a0e297e24ce8d6642682c23f8945e60685423d08b81067c1aa967406b05b806a067438b30589560e2839f00495aa0b0938d0e2e79206acfce885866a35e419f2fca8ba31f406b05b8bf231f8b02355816e2fc8c7e004803a37088c611d806a13b81de2c0838a1b0853a873a9a619f406b05b8bf231f8b02004803a11c801e1a9806a172838a2ad81aa067826a0e7867a24f85ee21785350e7c8de4dd80464de438b00485ca25589d6237929d01ac47205b8bf21a98c7e2e48b8e2de8b8a004803a37088222318476064838287389720e781e626f879e00e80fe1f5966a18c88860e280690e7c18a00787ea1fe8752028894a0e78616217416f00e884205b467b004857a3ce9275176c0126218f3a52645cb4ce88de4cc4563a6181c5076c756071c9e223489e905bcc7a2fc88c611d801200e816e2bc86be2d585da071810603f8632158416f31e801e004803a19e864e13b816e07688c617281de27545cb237a6f9076d556237954d05bc03a31e801e19e838219384ee04388c6004895620e953a17289d605b81da03f861d20ec8de0b693a90e0c0121458956004838227a88da55b438323b88de559416f31e8bf211c847600780126d19db204883822ca86be2d681c67ca879e05b438372c8062043864e20e838213b9d366e58f6237f99f5176c6be17681c527ac012564895660149e3004958225597f5275c0124a989564ce49a74ec88ee4e8499742597f5263c72a0a2496f17285fa54f495b0d284f9255c31e0a786e6004a06d254c59213e45f79f185f5250ccf27d943131ca831124dc8c221c491f87284311a3c71221c40b7085893e17b868602d868d08bc22e07548d708591411cde05621c43076be83067a4444b75a844a1149b0110ec43a65640bb1cd80b902ac43a02a48b32cc80b900ec03a02e48a710e9831227c43a55f466719980b9224c43a89a486310ea299211c43aa0a482f10e9be520ac43a8a1427b09e80b9209c43a97d481f10ea1e5183c43a183481b10ea5f9205c43a74647cb10e9bad1f0c43a58147bf10ea1451eec43a312479b10e8dd51e3c43aa54478710e8c111dec43a38e476f10ea5551d3c43a876474710ea76517ac5ea02e474310ea7d11cec43a9b6473310e9c8d1cbc43a979472b10ea5591c6c43a8ce471310ea12d1c0cc3202e447711d80b90c6c31a02e46ff10ea1551b8c43a823447311c80b911ac46a02e442310880b9107c41e02e432710e8325109c43a109443310e843110bc43a10b448712180b91afcc3602e447b11e80b9195c43a19545ab34b85aa02e46b71b1a3411acc3e60f883ca10e812a83086b21c08286956a7667e99a527929d467dc9f827ec849e0bc46b30a1843a9d9807a2a490929f4813a0a443231108321120c48271943df00e90fe1ad8cbd098e18e0f7424309882411a5c6b21a5a44e28992711acc9428e64023008a13d08ac02208a469f008a26117fc02217f44ab00884a91a3c0221db4687008874119ec02252846670088e3d06bc02206b465300895f1193c02231b4647008a485060c022060462f008969918ac02292446170088d3d180c022a2845f7008968917cc02250545ef008a7e517ac0229f845d70088f9d173c02230045bb008a1a516cc02289b45af0088d25169c02289245a3008a0b9113c0222c9404b00880490f1c0220078cf225ba7b10c4d1ba95a844e0c443b700ea0c238ca5e6006983214d81290b2c03a0b243b300e8c45089c2260f183b20ed9a3d0f1c3c672c428f0a3a605150d59a003989d031c03a0318542a19a565150c03a6ae80c514cc01237043330cc90aa557451783f97e22369805139cdc264844af2d593c10e7c0122ac8dc233c999d0e1d1f617c95f9083e5764ce406b72c806a7ca4157370867d052d9426388546649407765298e61519929006c03a60c820e0268a969bc801a88f8bfe2fe99b65bc86fe0318012055a0c2a168e3250784e6219a5ba6f688c642b84ae145824a5098ac6508401b00e983202680c60528a969bc801a4209c72)))) (q (q (q (ReplayFast.packedGroup 6 0xe242f76398e5e65a42e7213801e2ac8be231c85a6251921d017c1220178e0637f8e5621d99d62b782f5082c10200e86be1c08192052884208282c211c82e60d483760eba1b90d4e1ce902a1d624383da13d80120d486250ddc1021af87020b0803a064814a210820a0b9801201a847211d801e18986320e783da13d86c2158821208580a24f142e72de878a31f420b00782090b0c14a06481021c086be01a847211d801e00e8a9609f8842082884220881627389b627759e7e65ca87a018863e570a1ce31fa035082c10e189415700e8841052c192040882201a848a11c847600e814a055820a85d82c1082c2e67289e1a6ce9da20829f2d0b9c2e66b09c7a73686f20ef800639e851d0b9c5467809b267649ede082c20a2cd41ef14ca03a7389f3e85d85467b9415704081921c0806a11d803a213815614c81ee0b0867d07bc53256ca17607b4157040884e06487021af847600e884209f801e043864e86e867e2ac837636684c9052c192040827e1c086be11d803a05295b285d8842055884e07b8ab290082b107bc07607b415700e814a210819285d806a11d9ee673885467cf414b04081921af882201a847211d801e004803a0b0848267281564828ce619982e60529cde167806218f9f361519ee1052c0120558ab2052827e0ac8d8a19f42c309f9a2a99ba1ba33882c214c999e0aca0390b0c0126fd419300e884206442b32168fd5064c1021c086be11c8476007803a12a885a21382b216ba166a5281922c0894633882c27b385590b0c58604385825d4419304084aa21688561af803a11d84721c082b216ba16625fa94a007801219996ae2e28b922de8c762e384f20b08ab6064892614e858a18c861603e89de25287690b0c53a00486320b08939185c01218c8a1a1f8893916bc85a215801e0049922a3d8cee2c08cce33c897626f8632189810e0d28c7e17088fa0d4c6c24f142b304084aa213885a1af847211d803a0d49922a3d98ca56c8cee3348a620048cf2398a5b218c86260d2839e24e84f60ac82c10d4c47211d803a0d48cd6a5283ae189435304086be11c8476007803a1998ceea5283ae5ab835213d44ab04086be01a84767389c26153a03a8599ee50ebc58616084f50d4c352188437700785ae0dd439f25484fd06dc1d213f84fa25681b61b6438b24e86310b0c1d24f141b716b84aa367410300e806a04095ea210a03905fc0120e7416314ca039040c17e04082c206d847211d801200e884219e8616076827e08582120588a12189838a25641632a48012007918a2ac83ae05880a225641631b681622a48f3e6588f2d19ec03a11d806a06d82c22109f32a0e8563004803aa3d82020e7c4ee0e785624eb8ac64ec461f0e785624eb92024ec45630b685410e7c5624e7417f04082c211c847600e817e13f84fa0e78842185d5ea19f439f164861d05fc2c211d801200e817e37281db57aa8f505fc0120e282c211d801e00e839e05f818a17b9f32a0e884207645cb15082da158cf3a55445430048f3a56644ef004895613a82d260389f292a44eb004945a480945d0e7c27e7cc80122488aae067a83a37281db18c867d040e8ba0b0847211d801200e8bf2990a0f62d68b56040a43e13b838a228a57a0748c7e0768d760a98012372862219f42a734a85c1040e6422d5a8ba0b081b611c8476004803a04082a631e891a248839e36584f207580fe9ac439f189867d0a9c03a14c839d040e6422d582c211d803a13a82a621081010a9e6422d58bf2a2e9f320a9853231f8d562ab8896666921d13ae6422d584e90a9c27ea2e80122ac8d2a31e891a248819e0758de201b87e2086894a0a944eb2109ef90e7c1621b69ff10e2cb0a24a42e72de8b8613d42c3340806a11c847600e9f32a2ea66e848a35292082c212b88421ada94a16184f213d8bf231f88a280e42c31b1858214c95eaa5241db13d9d5a99041b706d9f329e0853906dc03a21081da01a81b5083cab69e08626221994607bd92219fa87a48741b706d8192004892257aa039076c03a11d8ab68c9826a837a4221b389ca004853218981566488b560a0a18506cdce2709854e7b9419f2a48a12462416f004945e5de9b22603406b06c819e05b806a231801200e93662758ebe004803a27588c64dc88da4d4867a0078a12235874a398968608481c71da8685067c1c6067816e23781d9071c06a23181c606d88ba72a88bd071c1b2067895605b806a0e2a1e24a641b3067895605b806a23181b207181ee82782da49341ef07188ce067816e076c2da49b41c706c882205b806a231801200e89d6827810506cc16e067801206c895601a88c611c803a2759352232826a4dc89d206d839e13f86c2617927506cc8e206ac2da499419f00e801201a816e066c19e066820d067c8ea4ce419b06685ca8788e45066d7f687885c905bc06a004803a05b819a06797f6915851600e80120078eda6038f3a517419f05b819a01a88c6007801200e89560b095829158382) (ReplayFast.packedGroup 6 0xc68485040c8c21ca8cf29c889b22a48b66900a1caa22a9460408106171860e0d887ba19585c60ed8361040c10230581061ca8b66a228369043db321529aa5041c04e19540df26ea679013c79a037804e1caa35204a40df03791ca040c76e005891d03cd8ba63f9939037cb660378a968728371037c98e013c04e229a80d013c6561db8a46296814e07f8072230879a1caa1ca1b891ca0f2870618683e61be9b5a03c804e1129d7a037823275f40df11480de20f99f215b943903cc0f26db84466bf40f31178321013c76e01c99a21ca9a9a01380161e688c26c3871e6c58b3aa038b0e3328cd66c082fa15281ea6c183e60f29b126b780f20248b72122842e6b88be6103a34503ec3e222440f345388c266882f26c340eb09f823a9e082ba80880f248740cf21f838502dcc8e20d40870218ca632ca059021e032326a03501aded6708854a7c740432598cf100bc03a2108476021802e0768a968de803a11d806a00b808602d81da3cfa8f62d5801201099ea9008cf206c8cce3688e6254688ee0b840b711d808600ba8f656c98ca03a806a007803a01095ea67a8cf206c8a963338e6202d8a5a09a88661b48382257876216589de1e585a102dc02e11d80860c2a8f5021c02e03a806a00e9a2a055808696480b616096ae1b5a50e2c08cde3389f320ba8d9d02dc0867fc80b6189858a0af40b7021860a16380b60a24087297826e09a9ece07fa9a21638da202140b72908a9236884ae021dea27fc86ee0cc405f9a799d5010c0ea02195e900bc04200b828208080ea171806a305803a01780b60338f3a03a85c601a8c160049202509824e4c140cf00480ce5299422198850e1bd95d296740cf25580120b685425ef975a08b866e143815a06586f617680ce3b540b705b84ea27f80b60b486a255488c62379a2260040b714284e9017c06a00e8df20178bba03a85c63059305017c57a3ce84e9010c03a21080ea00e847600b810233c804211c801277c9ea273f9b7604880624f1814608ea0763818dfe1648e5621d9d660caa65d010c02e0a0827e08080ea01a801200e8dca33c804207d863201781e60fb80fe052a3066888c8a327a061017c94a11d803a0048dca33c999e86080ea2318086158a1868c1822e0658ffd010c02e33c803a0048dca08080ea11da9da07981d62318086667821a18c817e08e819681d891a166859203e999a1f1402f03a8472007801200e82160848dca189863202d804200b805e0418eda021819207980e60f1a039041cab2084821609f801257a819e246819280e405f06085f500bc01e00e80ea18980b601086320048dca084821601a86de041805e57a9f3299b801e0108212085828209f8012667819e462819226e816200b891a06081d5017c37a00e801237280ea11c847600788223b6808606481e67389e7e6d89dd60f5838e0174107007803a03a862602d80420048dca08482160a0827e26f89ce08f918a3b680860f18192058404308e804102dc0ea00e86260048dca084821601a801e077a30608ea07683781ae1668c8a02da8fe058819a041897204390d63189e9d02dc01e57a8966676827a02d41df00e826506dcab62aca6921b79961064c01e231838206081dd052c01213b817e17289a5043c2da22640eb01a8476004803a372810e2a480ea052815219f8cce67a4153337a66d043c03a0048dca11c847633ca94a19f9ea2667827e68aa66e3389f322179f6677c9cfe8059b7620883a205440eb0048dca2a4810e052827e064867e7a8999e99b8ce24d18b027cc80ea22b884e829a03aa2786f214541930048dca2a4814a09f893e0078b5657aa40267aa16625988ae01d8ad64d182b2367881207b80b60e0414ba5299228eea165043c012372810ea528e6257a410f2a48a1221a8012372810e33ba6f219f410f2a48a1221a893e0048dca0079f3225ca2c63b6a40201d921e20480b64f1405f018805d021c856208847211d808633c810e8059df273f81526dd410f33c9ea233c837a73f9c920eaa84681440872168856208806a11d894e02189b264798e60bda23a0e9837e0dea1ce62a836e63a408700e8086040c37a18c408700e863200e884e21688561af8476040897e14d8976398a402677a5b2189801e004826a4f1862a02183fa0d5862d040c21224f894e00e884e21688561af882211c8476007921e189a40288e89b626e89be04385a60d69be23668b9e0fb81023979c6a6b59cfa7129166678410f215885a1afa40288e89be26e897200e86262538702208806a11c84760078d568628ce200b9cfe397810366a9e72774a01218f9b5d00bc3d617086de010802d01ac47211d801e004803a04088221af8702064814a0b08856216884e082806e6ba827e01a821a25388421898632194810e0de82f64878d562c093c6890a0ca06d406b00e8842064814a04082c221387021af806a11d803a08382e61248625083c1f600e820e084820200e817d082c14a00e8626082814a11d803a)) (q (ReplayFast.packedGroup 6 0xbcc5a20a242eb3c2803d06fc05205140ab11f80aa11781be78a427709d9bbd02ac0aa6a842e72a588710abe1de0ab9b560409b750abc45e7ed810281740270098dc909dc2766fea2a671b845e152a7c109dc4561169b3e15182ad06fdbee1529e0904dc4626c684466be40ab6cb854a6d040a30048dc2a3d4043058801e2ac863233c862624f896a0858d2a1b1834a01084f285da8e20b985a204d815aa3e8a61010c01e01086321898cf208582121b1896a05881be02880a906fc01e01086321898cf224f821608482761b18d2a25a8ab205881be02ac2ea1ca80aa05342eb0d286c634a85ea85d85c10b9c5d60a9423f7fb95fe79840870219e967a78c9679f42330758232255823d0b8c3ca078417f00482024f1849a0798212231817d0b4c5d6170416387285c605882d200e8706013843d0b4e1ca0588cf2004801e372862618c8216084a7820b4843e00f841e17ba6224f142d3007914e12693c50b0c99655242bf196a93e18242bb11e839605340270048025064c19229842b34c282b207e933e3ac9291076c2b22ae82ba076a2a90aec1fa0ac41db4d0a2de4ca933e3428a020768bae3d483f235141db2a1934233181da4cc42b34cf82974ce83f25c2a3024c282664d04027a478a8283c829a00785ba00987e600aa16a283a1aa16a81ce5d89e6e18a849a802427b00484e509dc26a194424f15da6be3a542471c485bd08cc2324d0423f08c92ad07cd0f6556868a5df41df03181de0b381fa26692a9077c0c607782ce07e928d077c0c69e0817a07c823e4aa86121b98f3a15e81de00486ee79241df2838d2a9e090162a2801287381de09185fe52191567c042474a695ea8bd41df24fa7824aa8d2a0318a0a4049016122801208b86320de834aa3881de4a695ea29fa6aa3089d423f48fce3f6899e3438d063c78f520cf8d3a3998baa4558f561d6880a17c929e2348c5622041df283901600488d6077423f34a90162a280123ce9f7215ea1ce283823e17f94864559f6908fd29a57aa92107cc6e600492ae19a8dba7dd417b0b380c705e926249e823e49f80c6401934e8c186ce49785b21788d12919857905ec03a08f927e031900607c924e894817a352927615e926e279827507cc23e49f80c61ae81f249d801236c870ea75a41e8cca96249e87de985926507ccaba0a7803a08f927e031927a27e8276970926e07c926a87a88ee499423f08f926200e8c2608f926208c80c64018d5e3f3a216899925e1aa870a171927a8018e4e493817a15e423f08f925e093934d08fc23e49d867207e924d076c8f685840c7031927e08c81da498823e49d925a3d28ffa3ca8ff28818a8a9aa926a858a48a8b788f609a926649b816649341db031927e496869600e40c7031927a0769262894927689f8419076d27a031826a266a39649740c7031803a4d39261031d25a141924e2ac925a10282463b18eba3a18fce031926219582d675c990a49d8a8a07640c7496840a309a6a211992760c3801203142678c193c5093c26a08ca782496a44e3fca48a881a6aa49a423f011927908eca522b885a108cc23a08f925e08c84024c8423f89985e642e423b08e823208f840208c82da4cf423f08e823249e8046498423b89f823208e869a0b4a90e49e423b08c924e10092a908cc01249d8232195a4164c7a27e4a9869a3bb938908cc01200e933a19a938a3bb927508bd00a08b823a40d422f418822e08c423b0b68233418905a08c81fa406423308c831e40d4233416906208c902a89f901a003904608e906aa598f8a402423b418a2de40f8a0289f901a2a989321c88d0a402822226a8ff63318d72a49904d08cd05a1c789321c8906208c857a27b823a41aa25236c901a402a332a758aa6264903e2318efe56f423b416906208c857a27b89321c881fa36a901908cd06224c8722a59906a4028a0a2a8422f29c89321c9a5be5c28fce40aa7aa89f901903cc0f208b88c200b9d1600e801237299826648cae646422f03c893e8f08a52922421b12591960238e9a3a040f303c8072086876e2e9998a08e98bd086c79e0868ef600b846a63c996662f998a2ce883e23c41430508049086c21a6ea40f326b89c21fd8b521fb821a08b8a5228e829608c86fe1ef882a4d2809a08f80f2271888508fc09a97c884215c423b117991508cca3a294821a0a589ae27087f62d4879e251893e00b846a33e98f2659998a2ce98be0489385086c93e252807a086422f08c822e2428a4e2708a3a26b88722e987461cb80721fd934a6ea801a5be8dca15c42332948a4e28e887200b999601e8a52665893e252821908bca4e28e8865083c316082c70600641f307ca4d507dc28692281ef01b85a1077ca9605541db1e1878e69c842506fc69e06f41b31d1828506bc6b200e41a72328f15067c4a22b4419b195802d065c03a9a64193338982d060c43a11a40bb06980b905bd2ce00f41631d3802d056e56611e41571688291053daba121414b07387469594107) (ReplayFast.packedGroup 6 0x358866a87c8fe27989fe62628f7632c8abd01dc0a2008809a03a895600495a603f95aa19a807686440ff33c894e255801256985fa00d846a00b803a0078136a298d2a3148da235382ca9008f7e2d88ada278883230888c673d8fe65caa00d03ac03611a802e04d80e9028c022255809a04d8012028953a19785267b5a96e03f4113a56862678b86ee7c740ff04d9ff1028ca72008895625b80a235889fa00d802e04d8fe23f68f763d48d3a98b8caa32d9e95028ca7200d803a0714077289803600b840604d866a7989fe61928c9a4448ff235e402304480a201d803600e80225df80fe5fea5c227f946103fca7200d802e00e813603f8ada0b98802808880e1ad980a261982103fc03600e802e03f8a721d2a7465f940ff23188ea23797fa82a9809008c0a229c8112026803600e801e00489fa96f8fe23f68f763d4a27a2afa36223182960088e4203281e603f9545044c03611a802e04d8cf203ae05e73f8b3e6dd9ea232b8c9a32ca052818a03a4149bb6047805e0dea84672440a300d803a004945e01d977a101981a1818a0a028981e0909d063bb955631784ba05440a300d803a004981a51782f601d977a026802e007813634aa8a63689052448955600389e22b6875e193a4020449ff101dc03600e8012028807651740a30288077174856600d846a00b803a04d862601d8215037ccae7d340a300d803a5c29461026c03611a803a0268cf202880de0808136666999e03a81f1037c136a528582a3d40a30268cf200d846a9848361026c03611a803a04d809a13680a21248626221807609e40a300d803a026816e135846a01d80a208c83ee18c40a31b0a9a5026ca9224f803611a803a808811a03786d61b7826a03a934602680a1037ca9224f888a037803600b813604ec36e813a0463269e8d046cab62ac86dd037c03600e813606d803611a8076808893e00e8632189858203786de09a80ea4d180a34f480a1037c03611a807600e83ee1898a9224f8136222883604c81d606040630198f5e84c8145017c06201740ab04e817d026e02206482ee2988d4e8cd403719580360ec852e2a587ca0a2a54e026803614b83b22a587ca005964e04d893e12f88a6091409b00d87ca026852e0ec8a960a28cbe05886fa04d801e19388622d680aa2d18b2a0f78016593813204688227a880de0829cea7329ad67359b7e0aa9dfe2eba665082c1361159b75037db321159c9902ac6fa04da8a69538826037a5a9026c01a00dc0360a386fa09d86aa207821e02a88c2082809909dc71a20b821d00dc71233ca1ca24f8a921b8843210a803644f83020d593463538276026430304098de05883010a3c28e0a0830a0dc80990c2c13610f428f04d87160a388c25cb830aa0f81290dcc71224d436304d867e86ea94909ec02e04d821778b9f4e32b9f5905bc01e04d846a13684d6107827a084821617b86861b68372007801218c816e4f1427b00b84da11a827a1b6837616081360d8836e7ba854e73a437704d837391180cea27427b04d86c2a69827aa5ba9490dbe9927a58c9232b9e9d0dac07a705436370c9c363249c290d6c012053889e0d4435710ca87a1c49a710d4c0122a287820cac28611b82910c3c14a9778cf205280127ef43070ab9e4d0badb6e32b9b6501ac13601a42cb2d285cd09dca562b6a4821de8cf506bcdbe052c1ae04d814a0b2814d06bc1ae04d814a09d83e2053427704d870a09d830613681ae0ba803a1ce814a04d803a30982650c1c03a09d882e0bac136052814d06bc136052814e06b803a1f081360a141af04d81ae09d813600e870a0ba881607542eb04d803a05280c6460825625e99a509dc13605281cd099de427e78ca27eb414b04d83b200e82869228a962948a4a297881a052420f32a8cb6790420b00e82821a34137099884200e828208288c20408e3201e81361d0a406026420b082809a210420b210803a083871209d82660a087060828872676821d082c20a210427709988421c1803a85d801a0a342672108706006809a00e8266210870600e820e09d803a21881fe0a34267230830904fde5204f8cae3269fd104fc13e7f341ff4f081fe8d4419368a819107cc01213b861d071c02e255896e07c9dfe3588fce3f68eba3a8864215584060c3803d05fe11e10d416f19196b904dc13611841534f88b425c6413704d845e0c1413f3289fdd01dc152099802e05b807619f8b4a82fa9469008cf2487896600f8212085803a007a02204f81c617b8ae205f4153099828200b803a05b801e004a1ba85d815299b9a2a338999e0ca803e0ba80ea17b86024f19a862f4432b099a66e3389a2a85da1ba0a0827e05b999e2988322808911e6d48f4d0c8c02e00f426705ba94a867816e64841830048266189416f210818200e8706082832205b821e63782761c48b4a6a5a4024874323082832200e4183867884200e820a0ca81820a3432b210820a00e816e0c8c8462308317026830b2a587350bdc0123ce980d))) (q (q (ReplayFast.packedGroup 6 0x1ec3ea017405b000806a0169d420738b92134a0d671fa8ed01ac002053405b000814e01681d6507800207380027e78002790805a6e79bc639b8e1e12880966d3811e067816a21e82aa7db84da3228d967ed405f075805b0009e4201781d269381ce016806a05d884a4648732228a0d62db9f9e7db9d420f086ee024849e385406b000805e0749a4e6d380520539e427eb82662d4888e750806a095824a7c182b6704406b0e480921298b99017c05e018c02e016405f0009f8e0839f9e7908ca67eb94e2029814d016c0027ed404f000833500fc0020e483c275092be7e740370009f9500bc14a3724023000a7bd006c002a5a40130008781002c286000c0a2000803a00285c60138011002c00200e88c2002872a0c5801a000400b002800200e802204d806a77c401300d809a03d872d002c00a04d9b75002c0a2000810200e4003008813600b819a0009b760c4802e04d80026dd80226bf803e66c99da6d7805a028805e078800a0de9b1e0049b4609586f20358dfa1048981017c00200b81366dd819a6db80226bf8be663098c600f99b20a0827e02881e20de9b1e0049b4687382561bc80c67109e9a07581e66dc848a228a34d004c13600b8002066836a0ba40030288002066802e080803e008813600499fe6a380ea04899da69882a22ce8e129298061004c002004802e04d832e078a05232b9ea1004c37a195800200b8202008813601799da0049d8679c812201e8089004c65600b80020de805e6768052008813600480920469dd220f86821eb80067788e060da8df69a29db1004c65600b80020de805e676802204d80120489d0e77483d21a087ae0374013195802e000837a01799da066820200f802204d801274381261a0807b01887aa92a40130148656051802e000837a01799da04d82e20f480129c5808a7ca40133828e4a00482561bc80c60b780ca0a7a06d017c02204d9df27a880fa04881627d98e0637f82561bc8df621d8d6a7108bee6ed8cae8189d66812a051000c19a00f81366a29e9600b802204d80a201e8e320269dea81799da05881e28038e0637f837a3768df621d805e75882e20f49f5a81182561eb8001017c092123810d00bc03e0088136195802e03f810a0179a8a77a9e96758816212383920248e0637f8dda21d810f7188341017c65602880fe042805e18c83e600f81360439a1632b9a81043c0fa0f9837a0088136014810e7619d22048814604d8022761802e3818dfe376887604a81521499732783410f0f98111042c656028802e01781366c7810a0f982e9042c63201740ff01780a20f2863103ec02e00f802204d9df26a39b767a8a05e048816237f88764658bee70f9bb6759873e81840df008813677881226d9405f195805d01ac4427a8405f028802e017802204d80de060810e03f817e04280fa01a854a76781220588dfe21d8bee70f9d2a8129ef501ac10a00b802204d9bde700816e0f48b8618d84e201a40fb0ee802e03f802204d81921529bde03e9b79064c02204d9d9e6e280fb2f980fa255a15d060c05e03781822d481fd060c02e00f802204d9c3a77c9a8e7a89b76817825204881620ee8e0637f8df621d8d6a2fb9c3e6ed9d66812a061037c02e04d80de7a8a05232ba05d037e88a00b80de03f8cae05f410b00f813604299c505fc1366fc854a78340ff04d8399037c13603f9c29017c03e00881367d99a3e76c865600b9f5a6d181220179e2e0588dfe21d8bee4659c3e74d80de6e5405f04d802e7d69cb22cf99220089db26d1812200f81fe2d28226017416f6fc9c320469bcd037df6281280dd058c12206f41536c79e96798812212da6ad04ac0920ce83461239e8d044c052008813632b9de20449d5d049da627549b5e803811b01481132fb8122711410b00f813668f854a68b40ff04d9f4e1529ee903ec12608640f70eca9ca04a40eb00f802204d99fe1149a8900fc03e04d80ea01c941e6c7809a00b82e903ac03e03a81366d19ad615485466dd9aa685d9b31028c02204d80a103ac02204d80ea18c803a03e836503ac02204d83e2028c3660c8403f008803e0c8803e00881360d9403f01c803ea13809a00b8136817803e01ca84e04d9ea2507807200fa84e04d8cae814403f01c809a00b941e008813600f9de277a8cae761403f01c803e026cba600d403f0f3813600f9d225079e8e2dc81220de801200b9e9604e8b2e0428caa6e09e7e07488a295e8926208879e1f48e1279c403f0f8803e0de941e04d844200e802e026848e1bc80a232b8b7232da0321478e923a28dda3d8833e6ec856607482b1028c48e110802e04881368118be67a6409b110802e0f3941e04d9d5e32b9d6100fc02204d9e2e76c844200b803e7d6941e03740770f88da500dc02204d82ae7a580f66c74023026802201d803600e813604440770269cc203a80760288022255809a00d802e04d80fe34a8da29008b622b682da4eda9364e940ff00880760b6809a29c895600d802e04d93ba) (ReplayFast.packedGroup 6 0x77928a19882a903dc17a2a28a0e00781fa06e80ca077928a5c3866203d41bb017a2b9032c0ca01681fa0318612196828234a86c606e857a0b382ab5c38d3506ec05a03186120b3928a5c381ba1bd929a3b785fe3d4915634e428303182ce266928d089ca1600940cb03286ca0a540cb0898aba0a0a2de031821608881c22a2802614a820623d880e032a111089c6c60a5405b0aa805a03182ce08942ab4e2805208942a31378075015c0560af404301580410a6c0560b0424f015824d076c056076429701582b10a4c0560a540cf01580cd0a3c0560cc423701582350a2c0560fc428701588850a0c0568aa427f0158f7109ec05657742770158609099c05645a425b0159715095c0569b442530159031092c056474424701597ed090c0565524233015977508bc0565fd422b01591ad089c0564cf421f0159309086c0564cb42170159291083c056602420b015954d081c0564cc41ff015981107dc05651441f3015946107ac05618c41cf015a06d071c0565c441c301592f506fc0565c741b7015955906ac05655541a70159551067c0564e7416301586d1051c05660640f324f80f2852412f0698f323248d8103ac7f200940630158dca051803a5be8061032cd96362812d011c03e3838075009c1c600980ca17881b5009c1ce011819e8f781c6009815286e852603a41530158625011c0ca01181a904ac15204a4047070816201180c9058c01e032816207e81bd058c16207e819d058c162013946a0d79471071c1c2009952a46381c606781ea01381625e1835e5e341eb009930d071c02607081fa54a41c307180c9009c1c200980ca034947e0b381fa55d40d30158dc201c402703280d20c780ca00980d1074cc2200140d3034a30655c41c307081cf0328046071c31e034c0d251e41c307e80ca06782d60b693a219a85020139469034c2ce032c0565f980d255180ca4ca40d301591a203497de0589329034c0565f981c65fa8d0a070819e034944d071c056070819e5f9a3065c29771070c05607097d607e954630697e5070c056045932906fc2da06741b71779479067c05606781b655b419f01597e206797922669851067c19e8c1985506ee6aa1439001067d85201591ee5f8935206e956e058819d06ec05606dd3525f8a942614419f7c883f5011d572009c046009956e0b693a1011c026067804661581b61968676730979106dceee51d404706780460b6947d067c026266a30606741b30158dca01c419f5e482da50d4027009819e07e8f3a55a419f51c93a206ea3dd009c05607ea5de0099295066ca4229780d5064c0564f140030008329060c0020a6417f00082b9055c002055417700081f5041c002041416f00081b105ac0029f641630008229057c002276415b00084cd054c002081414f00088b1052c00228c41470008c6904dc0027aa412b0009d2d049c00269f411f00086e9046c00216e4113000a1a9043c00278d410b0009f79040c0027e440ff0009e4503ec0027e840f70009e3103ac0027a940df000992d036c00264140d7000829102fc0027e240a70009e3d028c00278e409f0009d3d026c0026d240970009b09024c00276d408f000990d022c0027c3407b0008079015c002052805501ec0da1f24077000815901cc00201540630009aed00ec0020c14007000803a0019fae7ed8d96017c14a36e405b07e92a900ec00200e800201c805a018805e031815e7db933e4bd8d5e3f68f5281e930a73086924a44073000805a018805e031815e2ae80067eb8c7a01c90324cf93327ed8d8e01d8d5e3f68fde3d48f9a81e86ae4c2932a9e0a2aa17f8cf101dc0027ec4073000803b00e9f6d017c0020189f6e016803a0c381d900ec0021bb9e41001c002001803a7e3403f00081cd00ecca6790400700e803e016805e00192ba4b080530b680c5001c00200180520009a4e0168071017c0020019a4e016805e01cdf0609580c5017c03a00f805a01792ba03182ce07e9281017c002014c06a31483e6099403b000814a7ed4007000806a314800600e873a099400700081ce000806a0149d42001800201c83e2a139fb1014c00201a8c520168bce099400700080526d3805e3998e0201d9b9e047800501dc00201a8072314805a02782660faa6c9017c00279084a62dd9f0600f805a15a84c67db9b9e135825a4bd4053000806a790873a3289f9d001c00201a81460018066208a65a7df403f0009e4201a803e69380527c183be0174053000806a00f9a4e01d800201a8c522d4826500fc00200f9b9e7909b4e07384b20de806a02383ba0f083920149f067e79d422d48b8607082b60c980027049f6e0de80be00f9b9e6d3811e01a82fe314805a00e807a108844e022858615f408b0009f6e016822e7af82fa07a8dd2386816a0a7824e36b8ce501ec0028c882c60af824d00fc0020de807a6939e4200f81cd01ec06a016837a01ca875016c002016814d017d41e7e7405b0009e420169fae32982667e3807aa11805d)) (q (ReplayFast.packedGroup 6 0x3481b6083824a07c822203f802e07f804614a811a07681bd012c00206c822628380d20128c5a069404b000803f30681b100ec002003820900bc00200280fe080812d005c00207f825a069400300e80160328f3a00040170188c4e00c801e046a03e2a2816a01181da03ca1ca10d803d000c0d200080820c780b1000c00202b8042021803a2a28129000c086018804a00e802e03480c208880aa061805208180d614a807e07680021688042005404b00e80aa011c186002800209c826e012403b034805900bc0d203f8059008c03a00880d201d402300a802200b85fa022402300a803a00880d2569402300b802201a403b23a803a27e8c4100ec0d2073402b00e807200a804e018804600b402b00a805d013c04e0188072066800a095801e00b805e04981522a283520618ac205f806e00682a2a41404f01c805200b404301c802e0138062283803a80f8a8a010404f2ae8072054805e8c1813a3ce80ca07f800e0694047013a03d010c0322b2403b00e8b4a8738bca0f9805500eccf20108c4e01080f200b8056453803a00980c5010c01e33c81522a4a1ca87380f207a80a6010802e0158bdea2283ca00e810600f80463208c7e02e84da0b440472ac8045010e1ca87382063218c7e0108009029c0f202940472d9a946900a1ca05480461ad8f0a02d40c703180fa03a8cb632c80e103ec0fa03a40570158179016c05601640f701580f5011c056011413b015827d04dc05609e41330159189045c056a2e41130159f3103cc05657a40ef015a641039c05630e40d70158245032c05614440c3015824102cc05652340af015823102ac05608a408701581f5020c0564e9407f01581c5014c01e000800a061805207881ed01dc1aa01ac05608b800e0514057015821606c4057007800201481e205d404f313803300c81ba0708026034804e0868075013c03207581c200983fa0004033009814e01a8b5a05c8182077402b34a8151009cb6a020804e05c802607587da01440270158032013a5f20bf80822da87768f0802a05ca06a03c9f32214807e00980aa05580ee030853e034816202140ab1688141009c07e7cc811a05b815603b80ae00980d69bc8a4a09a96b2099808700b813501fc02a021876a01f8115021e64213e84fe0d3834a16881968614057013a3c22da808205c81e500ccb6a020804e05ca3c2079a06a00f80ca0bf80822da8776013a3c200a817205b80f20398032062818e05580ae02c805606481d600ba0d2021405700f813203483fe01580d604f8ab202a91720a940e70328019015c1ae015402b00a82120bc40cb013a3c22da808205ca06a0bf807f03b8119013c04e00240573228139013c0ca00a8b6a020877681a80f28c78962044804e066815e292821e215807e03981da00f801a052a1be015826600b823d087c0ca81a81e3039805101bc06e078413f0588276323813d086c4c200640ff2a280fd079c07a313401700581060c680766d4a8a9076c18a006404b01b80e6012407f0858c4e2b2886e21982261af807e0764053079805106ec1ba01442172448051081c90601440e70398051062c18a014418f0638051078ca4a08e41df1e78765076c79e1dc40271fe8025075c7ce00941c31f4802506ec90200941932ef802505bca1200941571e4802503ec0fa69d40ff009a0f2014407b01e8025031c7f200980fe05580c668241571e887b268140ff1fc802679d9a0e1e99e6903ee0261eb9ff9033c8fe009405701580cd034c0d28c1815209a80d62a480d28c1818600b828625040d309a818603440e369e87a67ff40cf0a3866a03840a70298005032c2fe2a5801205540c779987ae79d407b2458051016c0ca0318059018c0620d6807a05b807501ec07a26840a702980fe32b80f9000c00200b81ea033808905ec06a2d580f5032c0ca522416701a8de601d4117007849a064401b0758051000c002006805204580f5006c00201a800a2bca66e2d581ea006400300280120789a660048a8a2daa03e00040cb16d822d031caba0b68299029cc9a32480a5016d3a60b581f5014c05a03182ce031805a01482da03292a503dc06aa30807503bc0ee00940cb016817a03d80c9016c05a03181da01481663e2405b0a48059014c1ba1598296070805206e81de19d80c63bb8059077c1fa4e341bb06ea30607680528c181de07641bb08781ba03141df0778059070c1c201641df077831e4a9a3064e3a76e3fd8f5228a80c5077c0c60b381de017a5de03241c307782068c18052070420707780525ad41df07e81660c780c9070c31e4a941bb0b681fa4c741670778faa3eb8fba3c78e9e881a0fa06e8c4e2318a0e253805a0318a0a2a28aba003831e0868252235890a23d87fe009820608081562eb84161df81660a287b60708296a378e5e307852215741df3138aba01681ba003831e086890a0098bae0a28d3906ec0f608540cb07e857a031805a085861203292ae0939225032c05a405857a03280c60858612) (ReplayFast.packedGroup 3 0x94017000811206c8c22005800a03f82020688cee00b80be3138bae5d7402f00181b2034806200ca03e009d4220b39515008c18606c4017005811606c99ce01e401700180e62ff8062008851a03d80262238015008c0022e88c2d005c102024810a026809e04880660988dcd001c1b20018aba0a7813a00b820631380160008aba001829e18e8139001c00200881fa067813606d804205680f2001402f00081b2034802e0128aba00e803e04d804e0698052067804208d80de07240532a28aaa0978132001404f0008a7e2018a9e2a2892e9e99536356403f000803e00bc1b2))))) (q (q (ReplayFast.packedGroup 2 0x74400f000810e036808e91b8095002c00600281b2007804600881da006802a168811e0048165002c002001811606c80d200280ee6b28b562d6a03e00380360338c5a54782ce50a400f00081b22ae80d2545800e5d7400b06c80162d58b5a80f800200181b20348c2200280fe08081a2) (ReplayFast.packedGroup 1 0x1800a1438a7e00480229aa825e0038fcd004c006004800a143806200c80a1004c00200481b1002c00206c800a004c8e603f400b000800a)) (ReplayFast.packedGroup 0 0x2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z638:=zu 12 0 [4,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1478:=zu 28 0 [30,24,12] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3470:=zb 15 1 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3827:=zb 55 1 (by decide)
  have Z3828:=zb 55 2 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3831:=zb 55 4 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3858:=zb 59 0 (by decide)
  have Z3859:=zb 59 1 (by decide)
  have Z3860:=zb 59 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3862:=zb 59 3 (by decide)
  have Z3863:=zb 59 4 (by decide)
  have Z3864:=zb 59 5 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3873:=zb 61 0 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3876:=zb 61 2 (by decide)
  have Z3877:=zb 61 3 (by decide)
  have Z3878:=zb 61 4 (by decide)
  have Z3879:=zb 61 5 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  have Z3884:=zb 62 3 (by decide)
  have Z3885:=zb 62 4 (by decide)
  intro h8 h16 h26 h29 h56 h58 h62 h64 h70 h76 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u30 := (R u62 (R u29 (R u26 (zu 29 0 [28,25,61] (by decide)) 26) 29) 62)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u61 := (R u62 (R u45 (R u29 (zu 60 0 [61,44,28] (by decide)) 29) 45) 62)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31881 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [7,11] [16] 0 0 (by decide)) u8 8) u76 76),(R (zp false [33,51,57] [] 0 0 (by decide)) u58 58),bk1.1.1.1.1.2.1⟩,⟨(R Z1041 u88 88),(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1890,(zp true [31,38,41] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z188 u76 76),(zp true [14,47] [16] 1 0 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1199 u88 88),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2082,(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),Z2082,Z2082⟩,⟨Z2999,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z459,(zp true [37,41] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u26 Z1428 26),(zp true [19,35,38] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3373,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u124 124),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1658,(zp true [22,26,47] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3653,(R (zp false [27,29,51] [] 0 0 (by decide)) u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),(R (zp false [51,53,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.2.2.2⟩,⟨Z1098,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),Z1098,Z1098⟩,⟨Z1964,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1964,Z1964⟩,⟨(R Z2783 u120 120),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z244 u70 70),(zp true [21,37] [32] 0 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1305 u90 90) u93 93),(zp true [14,26,62] [] 0 0 (by decide)),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [27,57] [40] 1 0 (by decide)) u58 58),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z3076 u58 58),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R Z559 u76 76),(zp true [47,62] [16] 1 0 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),(zp true [21,22,26] [] 0 0 (by decide)),(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3470,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u88 88),Z3470,Z3470⟩⟩,⟨⟨Z959,(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),Z959,Z959⟩,⟨Z1755,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z1755,Z1755⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u58 58) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3713,(zp false [27,51,53] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z1145 u70 70) u88 88),(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2017,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z2017,Z2017⟩,⟨(R Z2835 u120 120),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z330,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z330,Z330⟩,⟨Z1387,(zp true [14,37,47] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3238,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u58 58) u88 88),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1582,(zp true [21,26,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3524,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z991,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u124 124),Z991,Z991⟩,⟨bk43.1.1.2.2.1.2,(zp true [26,31,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3767,(R (R (zp false [29,33,57] [] 0 0 (by decide)) u30 30) u58 58),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z139,(R (R (zp true [11,59] [32] 0 0 (by decide)) u76 76) u124 124),Z139,Z139⟩,⟨Z1163,(zp true [14,19,31] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2048,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),Z2048,Z2048⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u58 58),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z349,(zp true [31,47] [16] 0 0 (by decide)),Z349,Z349⟩,⟨Z1412,(zp true [19,21,37] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,9,57] [] 0 0 (by decide)) u58 58),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3314 u120 120) u126 126),(zp false [20,30,53] [] 0 0 (by decide)),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1615,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1615,Z1615⟩,⟨Z2478,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2478,Z2478⟩,⟨Z3593,(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),Z3593,Z3593⟩⟩,⟨⟨Z1008,(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),Z1008,Z1008⟩,⟨Z1863,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨Z2670,(zp false [9,17,53] [] 0 0 (by decide)),Z2670,Z2670⟩,⟨Z3864,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [7,14] [16] 0 0 (by decide)) u8 8),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.1⟩,⟨(R u29 Z1056 29),(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z192 u76 76),(zp true [19,21] [16] 1 0 (by decide)),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u56 Z1214 56),(zp true [14,22,38] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2090,(R (zp false [23,53] [40] 0 0 (by decide)) u88 88),Z2090,Z2090⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1432,(zp true [19,37,38] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3380,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1675 u80 80) u88 88),(zp true [22,31,37] [] 0 0 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3671,(zp false [27,30,51] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk1.1.2.1.2.1.2⟩,⟨Z1105,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1105,Z1105⟩,⟨Z1975,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1975,Z1975⟩,⟨Z2787,(zp false [17,20,24] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1321 26),(zp true [14,31,41] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2176 u58 58),(R (R (zp false [29,63] [46] 0 0 (by decide)) u30 30) u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z579,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u76 76),Z579,Z579⟩,⟨(R u78 Z1559 78),(zp true [21,22,38] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u58 58),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3489,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z969,(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),Z969,Z969⟩,⟨Z1770,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1770,Z1770⟩,⟨bk113.1.2.1.2.2.1,(R (R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u58 58) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3722,(zp false [27,53,54] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1150,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z2022,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z2022,Z2022⟩,⟨(R u56 Z2841 56),(zp false [17,24,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z334,(zp true [26,35] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1391,(zp true [14,38,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3244,(zp false [20,24,39] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u29 Z1586 29),(zp true [21,31,41] [] 0 0 (by decide)),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3547,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u58 58) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z995,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u124 124),Z995,Z995⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,27,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3827,(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z161,(zp true [14,21] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1187,(zp true [14,19,47] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u56 Z2052 56),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,33,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z386,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z386,Z386⟩,⟨(R u26 Z1416 26),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3319,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,21,26] [] 0 0 (by decide)) u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1619 u93 93),(zp true [21,38,62] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R Z2485 u80 80),(R (R (zp false [5,17,57] [] 0 0 (by decide)) u58 58) u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3613,(R (zp false [24,30,57] [] 0 0 (by decide)) u58 58),Z3613,Z3613⟩⟩,⟨⟨Z1019,(R (zp true [11,19,38] [] 0 0 (by decide)) u76 76),Z1019,Z1019⟩,⟨Z1876,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1876,Z1876⟩,⟨(R Z2678 u124 124),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3874,(zp false [30,51,54] [] 0 0 (by decide)),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [7,22] [32] 0 1 (by decide)) u8 8),(R (zp false [39,51,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.1.2.2⟩,⟨Z1072,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1072,Z1072⟩,⟨Z1943,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1943,Z1943⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1254,(zp true [14,22,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2099 u120 120),(zp false [24,53] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [19,37,62] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.1.2.2.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3432,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z930 u90 90),(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [22,31,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u30 30) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3682,(zp false [27,33,53] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u124 124),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk1.1.2.1.2.2.2⟩,⟨Z1114,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u76 76) u124 124),Z1114,Z1114⟩,⟨Z1990,(zp true [37,38,47] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2796 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z318,(zp true [22,26] [32] 0 1 (by decide)),Z318,Z318⟩,⟨(R (R (R u26 Z1333 26) u30 30) u58 58),(zp true [14,35,37] [] 0 0 (by decide)),(R (R (R u26 Z1333 26) u30 30) u58 58),(R (R (R u26 Z1333 26) u30 30) u58 58)⟩,⟨Z2196,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z2196,Z2196⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1574 29),(zp true [21,22,62] [] 0 0 (by decide)),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u109 Z2328 109),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z980,(R (zp true [7,37,41] [] 0 0 (by decide)) u8 8),Z980,Z980⟩,⟨Z1775,(zp true [22,41,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3756,(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1154,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z2032,(zp true [41,47,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2847 56),(zp false [17,27,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z341,(zp true [31,35] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1395,(zp true [14,41,62] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3260,(zp false [20,27,39] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z726 16),(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1591,(zp true [21,35,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [5,9,57] [] 0 0 (by decide)) u58 58) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3566,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u64 64) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z1000,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1000,Z1000⟩,⟨Z1849,(zp true [26,37,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2628,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u30 30) u64 64),Z2628,Z2628⟩,⟨Z3831,(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [14,31] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1191,(zp true [14,21,31] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2060,(R (zp false [17,57] [40] 1 0 (by decide)) u58 58),Z2060,Z2060⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [35,37] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1420,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1420,Z1420⟩,⟨Z2242,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2242,Z2242⟩,⟨Z3335,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (zp true [7,21,38] [] 0 0 (by decide)) u8 8),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R Z1624 u93 93),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3617,(zp false [24,39,54] [] 0 0 (by decide)),Z3617,Z3617⟩⟩,⟨⟨Z1029,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z1029,Z1029⟩,⟨Z1881,(zp true [31,35,47] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk49.2.2.1.1.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,⟨Z3878,(R (zp false [30,53,57] [] 0 0 (by decide)) u58 58),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.1⟩,⟨(R Z1093 u93 93),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1955,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1955,Z1955⟩,⟨Z2770,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z2770,Z2770⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [21,31] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1296,(zp true [14,26,38] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [27,51] [40] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R Z3047 u124 124),(zp false [18,27,51] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(zp false [3,27,39] [] 0 0 (by decide)),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3439,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,35,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3707,(zp false [27,39,53] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1130,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1130,Z1130⟩,⟨(R Z1994 u70 70),(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2831,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z323 u8 8),(zp true [22,41] [32] 0 1 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1381,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1381,Z1381⟩,⟨Z2202,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),Z2202,Z2202⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,(zp true [21,26,38] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3506,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z986,(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),Z986,Z986⟩,⟨Z1781,(zp true [26,31,35] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3761,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u58 58),Z3761,Z3761⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1158,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u124 124),Z1158,Z1158⟩,⟨Z2043,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2043,Z2043⟩,⟨(R u56 Z2856 56),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z345,(zp true [31,37] [32] 0 0 (by decide)),Z345,Z345⟩,⟨Z1408,(zp true [19,21,22] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3300,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3300,Z3300⟩⟩,⟨⟨Z764,(R (zp true [7,19,21] [] 0 0 (by decide)) u8 8),Z764,Z764⟩,⟨Z1605,(zp true [21,35,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3574,(R (zp false [24,27,57] [] 0 0 (by decide)) u58 58),Z3574,Z3574⟩⟩,⟨⟨Z1004,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨Z1856,(zp true [26,38,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2646 56),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3860,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u58 58),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z179,(zp true [14,37] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R Z1195 u88 88),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2076,(R (zp false [20,57] [40] 1 0 (by decide)) u58 58),Z2076,Z2076⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [35,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1424 26),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3352,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,22,26] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u16 Z1642 16),(zp true [22,26,35] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3635,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z1036 u88 88),(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1886,(zp true [31,37,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3882,(R (R (zp false [30,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u76 76),(zp false [33,53,54] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1042,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u76 76) u124 124),Z1042,Z1042⟩,⟨bk45.1.1.2.2.1,(zp true [31,38,47] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,27,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z189 u76 76),(zp true [14,47] [32] 0 1 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u56 Z1205 56),(zp true [14,22,31] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2084,(R (R (zp false [23,29] [40] 0 0 (by decide)) u30 30) u88 88),Z2084,Z2084⟩,⟨bk43.2.2.2.2.1.1,(zp false [18,20,24] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u26 Z469 26),(zp true [37,41] [32] 0 1 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1429 26),(zp true [19,35,47] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3375,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,22,62] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1664,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1664,Z1664⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3654,(R (zp false [27,29,53] [] 0 0 (by decide)) u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [7,37] [32] 0 0 (by decide)) u8 8),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.1⟩,⟨Z1099,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u76 76) u124 124),Z1099,Z1099⟩,⟨Z1967,(zp true [35,41,47] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(zp true [21,47] [16] 1 0 (by decide)),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1309 26),(zp true [14,31,35] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3077 u64 64),(R (R (zp false [18,29,57] [] 0 0 (by decide)) u30 30) u58 58),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(zp true [47,62] [32] 0 1 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),(zp true [21,22,31] [] 0 0 (by decide)),(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3471,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u88 88),Z3471,Z3471⟩⟩,⟨⟨Z960,(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),Z960,Z960⟩,⟨Z1756,(zp true [22,37,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3715,(zp false [27,51,54] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (zp true [11,26] [16] 1 0 (by decide)) u76 76),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2018,(zp true [38,41,47] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2836 u120 120),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u58 58) u88 88),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z331,(zp true [26,31] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1388,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [53,57] [40] 0 0 (by decide)) u58 58),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3239,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (zp true [7,14,21] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u29 Z1583 29),(zp true [21,31,35] [] 0 0 (by decide)),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,53,57] [] 0 0 (by decide)) u58 58),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3531,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z992,(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),Z992,Z992⟩,⟨bk43.1.1.2.2.1.1,(zp true [26,35,37] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3773,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z141,(R (R (zp true [11,59] [32] 0 1 (by decide)) u76 76) u124 124),Z141,Z141⟩,⟨Z1167,(zp true [14,19,35] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2049,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),Z2049,Z2049⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u30 30) u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z350,(zp true [31,47] [16] 1 0 (by decide)),Z350,Z350⟩,⟨Z1413,(zp true [19,21,38] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3315 u120 120) u124 124),(R (zp false [20,30,57] [] 0 0 (by decide)) u58 58),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1616,(zp true [21,37,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2482,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2482,Z2482⟩,⟨Z3594,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u58 58),Z3594,Z3594⟩⟩,⟨⟨Z1009,(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),Z1009,Z1009⟩,⟨Z1869,(zp true [26,41,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3866,(zp false [30,39,53] [] 0 0 (by decide)),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),(R (R (zp false [33,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk65.1.1.1.2.1⟩,⟨(R u29 Z1057 29),(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨bk109.1.1.2.2.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u58 58),Z2734,Z2734⟩⟩,⟨⟨(R Z193 u76 76),(zp true [19,31] [32] 0 1 (by decide)),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u56 Z1216 56),(zp true [14,22,41] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2093,(R (R (zp false [23,57] [40] 1 0 (by decide)) u58 58) u88 88),Z2093,Z2093⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z503 78),(zp true [37,62] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1433,(zp true [19,37,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3382,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z906,(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),Z906,Z906⟩,⟨(R (R Z1676 u80 80) u88 88),(zp true [22,31,41] [] 0 0 (by decide)),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3675,(zp false [27,30,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,47] [16] 1 0 (by decide)) u8 8),(R (zp false [53,54,57] [] 0 0 (by decide)) u58 58),bk1.1.2.1.1.2.2⟩,⟨Z1107,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1107,Z1107⟩,⟨Z1981,(zp true [35,47,62] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u56 Z2790 56),(zp false [17,20,27] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(zp true [21,62] [16] 1 0 (by decide)),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R (R u26 Z1329 26) u30 30) u58 58),(zp true [14,31,47] [] 0 0 (by decide)),(R (R (R u26 Z1329 26) u30 30) u58 58),(R (R (R u26 Z1329 26) u30 30) u58 58)⟩,⟨Z2177,(R (R (zp false [29,63] [46] 0 1 (by decide)) u30 30) u64 64),Z2177,Z2177⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [18,51,53] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(zp true [21,22,41] [] 0 0 (by decide)),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u30 30) u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3491,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z970,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u124 124),Z970,Z970⟩,⟨Z1771,(zp true [22,38,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.1,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u30 30) u64 64) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3733,(R (zp false [27,53,57] [] 0 0 (by decide)) u58 58),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [11,35] [16] 1 0 (by decide)) u76 76),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1151,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z2025,(zp true [38,47,62] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2843 56),(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z335,(zp true [26,38] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1392,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1392,Z1392⟩,⟨bk43.1.2.2.1.2.2,(R (R (zp false [57,63] [40] 0 0 (by decide)) u58 58) u64 64),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3246,(zp false [20,24,53] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u29 Z1587 29),(zp true [21,31,47] [] 0 0 (by decide)),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3550,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z996,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z996,Z996⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3828,(R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u58 58),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [14,22] [32] 0 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1188,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨Z2054,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1417 26),(zp true [19,21,62] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3320,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [7,21,31] [] 0 0 (by decide)) u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1620 u93 93),(zp true [21,41,47] [] 0 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R Z2486 u80 80),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3614,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1023,(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),Z1023,Z1023⟩,⟨Z1878,(zp true [31,35,37] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [9,20,53] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3875,(R (zp false [30,51,57] [] 0 0 (by decide)) u58 58),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.1⟩,⟨(R Z1089 u93 93),(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1944,(zp true [35,37,38] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u29 (R u26 Z1255 26) 29),(zp true [14,26,31] [] 0 0 (by decide)),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R Z2100 u120 120),(R (zp false [24,57] [40] 1 0 (by decide)) u58 58),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,24,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [38,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3433,(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [22,35,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u113 Z2521 113),(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3683,(R (zp false [27,33,57] [] 0 0 (by decide)) u58 58),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u124 124),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1117 u30 30),(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R Z1991 u70 70),(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2797 56),(R (zp false [17,20,57] [] 0 0 (by decide)) u58 58),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z320,(zp true [22,31] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1360,(zp true [14,35,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2197,(R (zp false [33,57] [40] 1 0 (by decide)) u58 58),Z2197,Z2197⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R (zp false [18,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1575 29),(zp true [21,26,31] [] 0 0 (by decide)),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2329,(zp false [3,39,51] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3500,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z983,(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),Z983,Z983⟩,⟨Z1778,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3758,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1155,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z2035,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z2035,Z2035⟩,⟨(R u56 Z2850 56),(zp false [17,27,51] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z342,(zp true [31,35] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1403,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3261,(zp false [20,27,51] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z727 16),(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1592,(zp true [21,35,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3569,(R (zp false [24,27,29] [] 0 0 (by decide)) u30 30),Z3569,Z3569⟩⟩,⟨⟨Z1001,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1001,Z1001⟩,⟨Z1850,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1850,Z1850⟩,⟨(R u56 Z2633 56),(zp false [6,51,54] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3854,(R (R (zp false [29,51,57] [] 0 0 (by decide)) u30 30) u58 58),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z173,(zp true [14,35] [16] 1 0 (by decide)),Z173,Z173⟩,⟨Z1192,(zp true [14,21,35] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R u56 Z2061 56),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2942,(zp false [17,51,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [35,38] [32] 0 1 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1421,(zp true [19,26,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3337,(R (zp false [20,53,57] [] 0 0 (by decide)) u58 58),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [7,21,47] [] 0 0 (by decide)) u8 8),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1625,(zp true [21,47,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z3619,Z3619⟩⟩,⟨⟨Z1030,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),Z1030,Z1030⟩,⟨Z1882,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3879,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [7,31] [32] 0 0 (by decide)) u8 8),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.1⟩,⟨(R Z1094 u93 93),(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1956,(zp true [35,37,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2779,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z2779,Z2779⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [21,31] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1301 u90 90) u93 93),(zp true [14,26,41] [] 0 0 (by decide)),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [27,53] [40] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [41,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u29 Z1477 29),(zp true [19,41,62] [] 0 0 (by decide)),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,27,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3460,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z941,(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),Z941,Z941⟩,⟨Z1731,(zp true [22,37,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3708,(zp false [27,39,54] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1139,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1139,Z1139⟩,⟨(R Z1995 u70 70),(zp true [37,41,62] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2832,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z2832,Z2832⟩⟩,⟨⟨(R Z325 u8 8),(zp true [22,47] [16] 1 0 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1382,(zp true [14,35,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2203,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z2203,Z2203⟩,⟨(R (R Z3234 u61 61) u64 64),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1579,(zp true [21,26,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3517,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z988,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u124 124),Z988,Z988⟩,⟨Z1782,(zp true [26,31,37] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(R (R (R (zp false [5,57,63] [] 0 0 (by decide)) u58 58) u64 64) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3762,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u30 30) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1159,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨Z2044,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2044,Z2044⟩,⟨(R u56 Z2859 56),(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z346,(zp true [31,37] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1409,(zp true [19,21,26] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z767,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),Z767,Z767⟩,⟨Z1606,(zp true [21,37,38] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3575,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z1005,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u124 124),Z1005,Z1005⟩,⟨Z1858,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1858,Z1858⟩,⟨(R u56 Z2647 56),(R (R (zp false [6,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3861,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u30 30) u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z180,(zp true [14,38] [32] 0 1 (by decide)),Z180,Z180⟩,⟨(R Z1196 u88 88),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2077,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2077,Z2077⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1425 26),(zp true [19,31,47] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3353,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,22,31] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1647 u30 30) u64 64),(zp true [22,26,37] [] 0 0 (by decide)),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3641,(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z1037 u88 88),(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1887,(zp true [31,37,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3883,(zp false [33,39,53] [] 0 0 (by decide)),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u76 76),(R (zp false [33,53,57] [] 0 0 (by decide)) u58 58),bk1.1.1.2.1.2.1⟩,⟨(R u29 Z1044 29),(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z190,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z190,Z190⟩,⟨(R u56 Z1208 56),(zp true [14,22,35] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2086,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u88 88),Z2086,Z2086⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,20,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u26 Z475 26),(zp true [37,47] [16] 1 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1430,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1430,Z1430⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3376,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u58 58) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1672 u80 80) u88 88),(zp true [22,26,62] [] 0 0 (by decide)),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk113.1.1.2.1.1,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u70 70) u88 88),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3656,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u58 58),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),(R (zp false [51,54,57] [] 0 0 (by decide)) u58 58),(R u65 Z34 65)⟩,⟨Z1101,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1101,Z1101⟩,⟨Z1970,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1970,Z1970⟩,⟨(R Z2785 u126 126),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zp true [21,47] [32] 0 1 (by decide)),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1310 26),(zp true [14,31,37] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u30 30) u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),(zp true [21,22,35] [] 0 0 (by decide)),(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3472,(R (R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u58 58) u88 88),Z3472,Z3472⟩⟩,⟨⟨Z967,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),Z967,Z967⟩,⟨Z1768,(zp true [22,38,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3716,(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),Z88,Z88⟩,⟨Z1148,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z2020,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z2020,Z2020⟩,⟨(R Z2837 u120 120),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z332,(zp true [26,31] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1389,(zp true [14,37,62] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk43.2.1.1.1.1,(R (zp false [53,57] [40] 1 0 (by decide)) u58 58),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3241,(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),Z3241,Z3241⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [7,14,22] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u29 Z1584 29),(zp true [21,31,37] [] 0 0 (by decide)),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3545,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u58 58) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z993,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u124 124),Z993,Z993⟩,⟨Z1807,(zp true [26,35,38] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3823,(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z150,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),Z150,Z150⟩,⟨Z1185,(zp true [14,19,37] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2050,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z2050,Z2050⟩,⟨Z2893,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z351,(zp true [31,47] [32] 0 0 (by decide)),Z351,Z351⟩,⟨(R u26 Z1414 26),(zp true [19,21,41] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z776,Z776⟩,⟨Z1617,(zp true [21,38,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R Z2483 u80 80),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3595,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u30 30) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z1017,(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76),Z1017,Z1017⟩,⟨Z1870,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1870,Z1870⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3868,(R (zp false [30,39,57] [] 0 0 (by decide)) u58 58),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [7,14] [32] 0 0 (by decide)) u8 8),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1065,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1065,Z1065⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z194,(zp true [19,35] [32] 0 1 (by decide)),Z194,Z194⟩,⟨(R u56 Z1219 56),(zp true [14,22,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2096 u120 120),(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zp true [38,41] [32] 0 1 (by decide)),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1444,(zp true [19,37,47] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨(R (R Z2294 u76 76) u124 124),(zp false [3,24,27] [] 0 0 (by decide)),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3384,(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z921,(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),Z921,Z921⟩,⟨(R (R Z1677 u80 80) u88 88),(zp true [22,31,47] [] 0 0 (by decide)),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp false [5,23,57] [] 0 0 (by decide)) u58 58) u70 70) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3677,(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,47] [32] 0 0 (by decide)) u8 8),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.1⟩,⟨Z1108,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1108,Z1108⟩,⟨Z1983,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1983,Z1983⟩,⟨(R u56 Z2793 56),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z300,(zp true [21,62] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R (R (R u26 Z1330 26) u30 30) u58 58),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R (R (R u26 Z1330 26) u30 30) u58 58),(R (R (R u26 Z1330 26) u30 30) u58 58)⟩,⟨(R Z2178 u58 58),(zp false [30,53] [40] 0 0 (by decide)),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(zp false [18,51,54] [] 0 0 (by decide)),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z589,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u76 76),Z589,Z589⟩,⟨Z1572,(zp true [21,22,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.1.2,(zp false [3,30,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3495,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z971,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z971,Z971⟩,⟨Z1772,(zp true [22,41,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3735,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1152,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨Z2026,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z2026,Z2026⟩,⟨(R u56 Z2844 56),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z336,(zp true [26,47] [16] 1 0 (by decide)),Z336,Z336⟩,⟨Z1393,(zp true [14,41,47] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk43.1.2.2.1.1,(R (R (zp false [57,63] [40] 1 0 (by decide)) u58 58) u64 64),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3252,(R (zp false [20,24,57] [] 0 0 (by decide)) u58 58),Z3252,Z3252⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u29 Z1588 29),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3563,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u58 58) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z998,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨Z1833,(zp true [26,37,38] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3829,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u30 30) u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [14,26] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1189,(zp true [14,19,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R u56 Z2055 56),(zp false [17,53] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk113.2.2.2.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [31,62] [16] 1 0 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1418,(zp true [19,22,35] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3322,(zp false [20,51,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [7,21,35] [] 0 0 (by decide)) u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1621 u93 93),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3615,(R (zp false [24,33,57] [] 0 0 (by decide)) u58 58),Z3615,Z3615⟩⟩,⟨⟨Z1024,(R (zp true [11,19,47] [] 0 0 (by decide)) u76 76),Z1024,Z1024⟩,⟨Z1879,(zp true [31,35,38] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R (R Z2680 u120 120) u124 124),(R (zp false [9,20,57] [] 0 0 (by decide)) u58 58),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3876,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z1090 u93 93),(R (R (zp true [11,22,59] [] 0 0 (by decide)) u76 76) u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1949,(zp true [35,37,41] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u56 Z2750 56),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk1.2.2.2.1.1,(zp true [21,22] [16] 1 0 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u29 (R u26 Z1260 26) 29),(zp true [14,26,35] [] 0 0 (by decide)),(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R Z2101 u120 120),(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [41,47] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(zp true [19,38,62] [] 0 0 (by decide)),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,24,57] [] 0 0 (by decide)) u58 58),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3436,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u58 58) u88 88),Z3436,Z3436⟩⟩,⟨⟨Z932,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),Z932,Z932⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,35,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2522,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩,⟨Z3684,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [7,62] [32] 0 0 (by decide)) u8 8),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1126,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z1126,Z1126⟩,⟨(R Z1992 u70 70),(zp true [37,38,62] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2807,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩⟩,⟨⟨(R Z321 u8 8),(zp true [22,35] [32] 0 1 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1365,(zp true [14,35,41] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2200,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z2200,Z2200⟩,⟨(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1576 29),(zp true [21,26,35] [] 0 0 (by decide)),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3501,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z984,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u124 124),Z984,Z984⟩,⟨Z1779,(zp true [22,47,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3759,(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),Z3759,Z3759⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1156,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),Z1156,Z1156⟩,⟨Z2038,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2038,Z2038⟩,⟨(R u56 Z2852 56),(zp false [17,27,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z343,(zp true [31,37] [16] 0 0 (by decide)),Z343,Z343⟩,⟨Z1404,(zp true [14,47,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u43 Z2225 43),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3262,(zp false [20,27,53] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1603,(zp true [21,35,47] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3570,(zp false [24,27,30] [] 0 0 (by decide)),Z3570,Z3570⟩⟩,⟨⟨Z1002,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1002,Z1002⟩,⟨Z1852,(zp true [26,37,62] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨(R u56 Z2639 56),(zp false [6,53,54] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3858,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u30 30) u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z174,(zp true [14,35] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1193,(zp true [14,21,37] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u56 Z2063 56),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,41] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1422,(zp true [19,26,38] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3339,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u16 Z1631 16),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3620,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z1031,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z1031,Z1031⟩,⟨Z1884,(zp true [31,35,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3880,(R (zp false [30,54,57] [] 0 0 (by decide)) u58 58),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),(R (R (zp false [39,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk65.1.1.2.2.1.1⟩,⟨Z1095,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨Z1959,(zp true [35,38,41] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (zp false [9,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [21,37] [16] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1302 u90 90) u93 93),(zp true [14,26,47] [] 0 0 (by decide)),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [27,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u29 Z1478 29),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u58 58),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3464,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z957,(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),Z957,Z957⟩,⟨Z1742,(zp true [22,37,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3710,(R (zp false [27,39,57] [] 0 0 (by decide)) u58 58),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (zp true [11,35,59] [] 0 0 (by decide)) u76 76) u124 124),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1996,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1996,Z1996⟩,⟨Z2833,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z328,(zp true [22,47] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1383,(zp true [14,37,38] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2204,(zp false [51,53] [40] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R (R Z3235 u61 61) u64 64),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u76 76) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1580,(zp true [21,26,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [3,51,53] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3519,(R (R (zp false [23,39,57] [] 0 0 (by decide)) u58 58) u88 88),Z3519,Z3519⟩⟩,⟨⟨Z989,(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),Z989,Z989⟩,⟨Z1784,(zp true [26,31,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,9,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3763,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [11,59] [16] 0 0 (by decide)) u76 76) u124 124),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1160,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u124 124),Z1160,Z1160⟩,⟨Z2046,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨(R (R u56 Z2861 56) u64 64),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z347,(zp true [31,38] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1410,(zp true [19,21,31] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1607,(zp true [21,37,41] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨Z2435,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u70 70),Z2435,Z2435⟩,⟨Z3589,(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),Z3589,Z3589⟩⟩,⟨⟨Z1006,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1006,Z1006⟩,⟨Z1859,(zp true [26,38,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2648,(zp false [9,17,20] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3862,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u30 30) u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z183,(zp true [14,41] [16] 1 0 (by decide)),Z183,Z183⟩,⟨(R Z1197 u88 88),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2079,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2079,Z2079⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [35,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1426 26),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3357,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,22,35] [] 0 0 (by decide)) u8 8),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1652,(zp true [22,26,38] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [5,20,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3651,(R (R (zp false [24,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R Z1038 u88 88),(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1888,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3884,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u76 76),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),(R u1 Z18 1)⟩,⟨Z1045,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1045,Z1045⟩,⟨bk109.1.1.2.1.1,(zp true [31,41,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z191 u76 76),(zp true [14,62] [32] 0 1 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u56 Z1210 56),(zp true [14,22,37] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2088,(R (R (zp false [23,29] [46] 0 0 (by decide)) u30 30) u88 88),Z2088,Z2088⟩,⟨bk43.2.2.2.1.2.2,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u26 Z479 26),(zp true [37,47] [32] 0 1 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1431,(zp true [19,35,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3378,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z883,(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),Z883,Z883⟩,⟨(R Z1674 u80 80),(zp true [22,31,35] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3658,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u30 30) u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [7,38] [32] 0 0 (by decide)) u8 8),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z35⟩,⟨Z1102,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1102,Z1102⟩,⟨Z1972,(zp true [35,41,62] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1315 26),(zp true [14,31,38] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2155,(R (R (zp false [29,63] [40] 0 0 (by decide)) u30 30) u64 64),Z2155,Z2155⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R (R u29 Z1491 29) u30 30) u61 61),(zp true [21,22,37] [] 0 0 (by decide)),(R (R (R u29 Z1491 29) u30 30) u61 61),(R (R (R u29 Z1491 29) u30 30) u61 61)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3488,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u30 30) u64 64) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z968,(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),Z968,Z968⟩,⟨Z1769,(zp true [22,38,47] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3719,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1149,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u76 76) u124 124),Z1149,Z1149⟩,⟨Z2021,(zp true [38,41,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2838 u120 120),(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z333,(zp true [26,35] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1390,(zp true [14,38,41] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3242,(zp false [20,24,30] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u29 Z1585 29),(zp true [21,31,38] [] 0 0 (by decide)),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3546,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z994,(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),Z994,Z994⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(zp false [6,27,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3826,(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z156,(zp true [14,21] [16] 1 0 (by decide)),Z156,Z156⟩,⟨Z1186,(zp true [14,19,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2051,(zp false [17,20] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,33,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z352,(zp true [31,47] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R u26 Z1415 26),(zp true [19,21,47] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3318,(zp false [20,33,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,21,22] [] 0 0 (by decide)) u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1618,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1618,Z1618⟩,⟨(R Z2484 u80 80),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3596,(zp false [24,30,53] [] 0 0 (by decide)),Z3596,Z3596⟩⟩,⟨⟨Z1018,(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),Z1018,Z1018⟩,⟨Z1875,(zp true [26,47,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2677 u120 120),(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3873,(zp false [30,51,53] [] 0 0 (by decide)),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1071,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1071,Z1071⟩,⟨Z1939,(zp true [31,47,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (zp false [9,30,57] [] 0 0 (by decide)) u58 58),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [19,38] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1222 u8 8),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2098 u120 120),(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z512,(zp true [38,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R (R Z1460 u76 76) u90 90),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3388,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z922,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z922,Z922⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.1,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3680,(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),(R (R (zp false [53,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk1.1.2.2.1.2.1⟩,⟨Z1111,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1111,Z1111⟩,⟨Z1986,(zp true [37,38,41] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2795 56),(zp false [17,20,30] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z315,(zp true [22,26] [16] 1 0 (by decide)),Z315,Z315⟩,⟨(R (R u26 Z1331 26) u58 58),(zp true [14,31,62] [] 0 0 (by decide)),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2195,(R (zp false [30,63] [40] 0 0 (by decide)) u64 64),Z2195,Z2195⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z618,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u76 76),Z618,Z618⟩,⟨(R u29 Z1573 29),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨bk109.2.1.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3496,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u58 58) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z979,(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),Z979,Z979⟩,⟨Z1774,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1774,Z1774⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3739,(R (zp false [27,54,57] [] 0 0 (by decide)) u58 58),Z3739,Z3739⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [11,37] [16] 1 0 (by decide)) u76 76),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1153,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u76 76) u124 124),Z1153,Z1153⟩,⟨Z2029,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2029,Z2029⟩,⟨(R u56 Z2846 56),(zp false [17,27,30] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z340,(zp true [26,47] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1394,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1394,Z1394⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [57,63] [46] 0 1 (by decide)) u58 58) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3258,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z724,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z724,Z724⟩,⟨Z1590,(zp true [21,35,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3564,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z999,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨Z1837,(zp true [26,37,41] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2626,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),Z2626,Z2626⟩,⟨Z3830,(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [14,31] [16] 1 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1190,(zp true [14,21,26] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R u56 Z2057 56),(zp false [17,53] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,39,57] [] 0 0 (by decide)) u58 58),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [31,62] [32] 0 1 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1419,(zp true [19,22,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u107 Z2241 107),(zp false [3,17,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3325,(zp false [20,51,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (zp true [7,21,37] [] 0 0 (by decide)) u8 8),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1622 u93 93),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3616,(zp false [24,39,51] [] 0 0 (by decide)),Z3616,Z3616⟩⟩,⟨⟨Z1025,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u124 124),Z1025,Z1025⟩,⟨Z1880,(zp true [31,35,41] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2681,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,⟨Z3877,(zp false [30,53,54] [] 0 0 (by decide)),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),(R (zp false [39,53,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.2.2.2⟩,⟨Z1091,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1091,Z1091⟩,⟨Z1950,(zp true [35,37,47] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u62 Z2754 62),(R (zp false [9,53,57] [] 0 0 (by decide)) u58 58),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [21,26] [16] 1 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u29 (R u26 Z1261 26) 29),(zp true [14,26,37] [] 0 0 (by decide)),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [27,29] [40] 0 0 (by decide)) u30 30),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,27,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1464 u76 76) u124 124),(zp true [19,41,47] [] 0 0 (by decide)),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3437,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [5,24,57] [] 0 0 (by decide)) u58 58) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3686,(zp false [27,39,51] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1128,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1128,Z1128⟩,⟨(R Z1993 u70 70),(zp true [37,41,47] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2828,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z322 u8 8),(zp true [22,37] [32] 0 1 (by decide)),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1371,(zp true [14,35,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2201,(zp false [39,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3211,(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1577,(zp true [21,26,37] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.2.2.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3505,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z985,(R (zp true [7,37,62] [] 0 0 (by decide)) u8 8),Z985,Z985⟩,⟨Z1780,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨Z2575,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z2575,Z2575⟩,⟨Z3760,(R (zp false [29,30,53] [] 0 0 (by decide)) u30 30),Z3760,Z3760⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1157,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1157,Z1157⟩,⟨Z2041,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2041,Z2041⟩,⟨(R u56 Z2853 56),(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z344,(zp true [31,37] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1407,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1407,Z1407⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3263,(R (zp false [20,27,57] [] 0 0 (by decide)) u58 58),Z3263,Z3263⟩⟩,⟨⟨Z750,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z750,Z750⟩,⟨Z1604,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3572,(zp false [24,27,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1003,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1003,Z1003⟩,⟨Z1853,(zp true [26,38,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2645 56),(R (zp false [6,53,57] [] 0 0 (by decide)) u58 58),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3859,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z177,(zp true [14,37] [16] 1 0 (by decide)),Z177,Z177⟩,⟨Z1194,(zp true [14,21,38] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R u56 Z2066 56),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [17,53,54] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,47] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1423,(zp true [19,26,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3351,(R (zp false [20,54,57] [] 0 0 (by decide)) u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,21,62] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u16 Z1633 16),(zp true [22,26,31] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3633,(R (zp false [24,53,57] [] 0 0 (by decide)) u58 58),Z3633,Z3633⟩⟩,⟨⟨Z1035,(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),Z1035,Z1035⟩,⟨Z1885,(zp true [31,37,38] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.1.2.2.1,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u58 58) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3881,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [7,35] [32] 0 0 (by decide)) u8 8),(zp false [51,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1096,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),Z1096,Z1096⟩,⟨Z1962,(zp true [35,38,47] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [21,37] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1304 u90 90),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [27,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u29 Z1480 29),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3465,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z958,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u124 124),Z958,Z958⟩,⟨Z1754,(zp true [22,37,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3712,(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R Z1144 u70 70) u88 88),(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2006,(zp true [37,47,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2834 u120 120),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z329,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),Z329,Z329⟩,⟨Z1385,(zp true [14,37,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2206,(zp false [51,54] [40] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R Z3236 u64 64),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1581,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1581,Z1581⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [3,51,54] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3521,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z990,(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),Z990,Z990⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3765,(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z3765,Z3765⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [11,59] [16] 1 0 (by decide)) u76 76) u124 124),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1161,(zp true [14,19,21] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2047,(R (R (zp false [5,57] [40] 1 0 (by decide)) u58 58) u70 70),Z2047,Z2047⟩,⟨(R (R u56 Z2864 56) u64 64),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z348,(zp true [31,41] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1411,(zp true [19,21,35] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u30 30) u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,(zp true [21,37,47] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R Z2456 u64 64),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3591,(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),Z3591,Z3591⟩⟩,⟨⟨Z1007,(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76),Z1007,Z1007⟩,⟨Z1862,(zp true [26,41,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2664,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2664,Z2664⟩,⟨Z3863,(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u30 30) u58 58) u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z186,(zp true [14,41] [32] 0 1 (by decide)),Z186,Z186⟩,⟨(R Z1198 u88 88),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2080,(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),Z2080,Z2080⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (zp false [17,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [37,38] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1427 26),(zp true [19,35,37] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3372,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,22,47] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1655,(zp true [22,26,41] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3652,(R (zp false [27,29,30] [] 0 0 (by decide)) u30 30),Z3652,Z3652⟩⟩,⟨⟨(R Z1040 u88 88),(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1889,(zp true [31,37,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,24,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3885,(zp false [33,51,53] [] 0 0 (by decide)),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
