import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 936852087995236394) (lf 57349)) (node (lf 12550627475) (lf 954857689203769368) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 950363984107126792) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 8560027915313891016712) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 22541666230281) (lf 102265520603164) (lf 1098986069003108408) (lf 22541666230281)) (node (lf 31339370061861) (lf 918836583665713180) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560226109437932765320) (lf 1062972117538930708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1071960074803331084) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552868493) (lf 864790088998453300) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 1135017065582231582) (lf 3288670225) (lf 3288670225)) (node (lf 44535523156041) (lf 950367284655325222) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662549) (lf 8707800032884510294036) (lf 16443662549) (lf 16443662549))) (node (node (lf 15944596496403) (lf 1143993478645268496) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 9371810779537410097204) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002143725928598) (lf 122608701374532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980484285) (lf 1099008062188847212) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335431) (lf 3318163) (lf 130849266139184) (lf 1335431)) (node (lf 12886220944) (lf 7600923333064909127704) (lf 12886220944) (lf 12886220944)) (node (lf 125908377215173) (lf 1004393985764278284) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 103363220275208) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 139651063988252) (lf 1062957276816310340) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 1144026463994478620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 14161510560) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 9002812826777043746830) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961593089371192508422) (lf 900827140743299136) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339638579237) (lf 7084360464600666636328) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858316945) (lf 950373881993625642) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800691) (lf 91270202916902) (lf 8523800691) (lf 8523800691))) (node (node (lf 117108257235077) (lf 9371783738148436525072) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816351084699) (lf 9298086856935755857978) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 1044951125180874820) (lf 1007691) (lf 1007691)) (node (lf 2089213) (lf 1098968476816900132) (lf 2089213) (lf 2089213)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 1062977062656868400) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 109955994861596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 116009215311886) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 720654015100207116) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 105564055535646) (lf 9003074071839315427408) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 98967589650462) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 134155385176180) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 1071944682177413140) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361882121) (lf 1144027568137027662) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 9371873823335123632168) (lf 103915996881045) (lf 103915996881045)) (node (lf 396363501956268052) (lf 127558314950704) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 2056315) (lf 127554087092272) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 756688302966538264) (lf 10268893331) (lf 10268893331)) (node (lf 139100905971885) (lf 9371873836529263165504) (lf 139100905971885) (lf 139100905971885)) (node (lf 1663131) (lf 1099009165123027054) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1098968476816965668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 107212584501272) (lf 8707908135768241799218) (lf 2617319431)) (node (lf 11342766215) (lf 105564659515420) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614661) (lf 1071979316391034894) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638012073) (lf 9002749775282748817420) (lf 15638012073) (lf 15638012073))) (node (node (lf 1155085) (lf 139651063988254) (lf 1155085) (lf 1155085)) (node (lf 12819194023) (lf 1144013269854748702) (lf 12819194023) (lf 12819194023)) (node (lf 360331405865566222) (lf 1044957720103157796) (lf 360331405865566222) (lf 360331405865566222)) (node (lf 1990771) (lf 1098959680723877908) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 810727101253779472) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4228276263) (lf 927851485944463432) (lf 4228276263) (lf 4228276263)) (node (lf 974871) (lf 12617146424) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 107764757299268) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307280490633) (lf 918817891967811608) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575611) (lf 950340894362599432) (lf 12953575611) (lf 12953575611)) (node (lf 876611) (lf 738678308946083848) (lf 876611) (lf 876611)) (node (lf 3309861) (lf 9002812839971183280166) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 97860293378096) (lf 155655)) (node (lf 1946370068) (lf 7084360455804573614104) (lf 1946370068) (lf 1946370068)) (node (lf 1663171) (lf 1004417075240370184) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181))) (node (node (lf 79790579942186610048679940) (lf 107215269134364) (lf 1062977062656868408) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 1144016568389681180) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 122606553661476) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 747685508603494414) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401546) (lf 1144013269854748707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959857203) (lf 1135019264605519902) (lf 3959857203) (lf 3959857203)) (node (lf 663631) (lf 1044957720237375526) (lf 663631) (lf 663631)) (node (lf 16980549861) (lf 8781713109969049321492) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004497941) (lf 9371702673355143708688) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949035) (lf 9371900851529957670964) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385241) (lf 127558315638888) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 846768000416923684) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3309923) (lf 114361826410544) (lf 1597579)) (node (lf 319523) (lf 9371846792941266337816) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 122604942196748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1098953083654176776) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 11544059934) (lf 1071971073140834384) (lf 110511187435657)) (node (lf 58827831861259) (lf 1144030862041055260) (lf 58827831861259) (lf 58827831861259)) (node (lf 486432745389113412) (lf 116011631378500) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 1957999) (lf 8707800029585975410702) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 918841539252813888) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412517) (lf 7600896320263237877800) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912791199888) (lf 1062965521945559082) (lf 114912791199888) (lf 114912791199888)) (node (lf 974951) (lf 1044926383753330726) (lf 974951) (lf 974951))) (node (node (lf 954846693886673028) (lf 9298023783451228373008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 9372080998813587701818) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827037) (lf 1099000917779185732) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 7231925407792333471780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 89619861585936) (lf 855781789896474674) (lf 10000343173)) (node (lf 99517145063557) (lf 138546786844700) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 950352989393338382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 720657313635139596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 112161125400606) (lf 5033287691) (lf 5033287691)) (node (lf 103915460059277) (lf 112161729380382) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629957) (lf 122606552743972) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976881) (lf 846766899831537684) (lf 7449976881) (lf 7449976881))) (node (node (lf 360314359609671688) (lf 1144030866671910996) (lf 360314359609671688) (lf 360314359609671688)) (node (lf 846776247694688404) (lf 864790096044884020) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134705007206597) (lf 116010422566962) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 97867272749106) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301641) (lf 864774695634042904) (lf 31337759301641) (lf 31337759301641)) (node (lf 1135012671898681516) (lf 7600977402648716738632) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353237) (lf 7010393326728413020168) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 1062952877159186468) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 9003083062545895768114) (lf 10134560903)) (node (lf 1035920284480454790) (lf 138550008840220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614601) (lf 950350790772703252) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742795) (lf 855760899175481356) (lf 7315742795) (lf 7315742795))) (node (node (lf 42333143965709) (lf 864783491928686632) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583339) (lf 927843783054671902) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967751) (lf 1071979317867429924) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 9002812830075578630164) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233928) (lf 954842291477118992) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 531455545711050774) (lf 1144026467081896012) (lf 531455545711050774) (lf 531455545711050774)) (node (lf 1777863) (lf 122608297689144) (lf 1777863) (lf 1777863)) (node (lf 68727664967788) (lf 130854501482606) (lf 68727664967788) (lf 68727664967788))) (node (node (lf 972865490711134356) (lf 1143997876691779608) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356228145) (lf 1004392885984198664) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 103364831543304) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 1098969576328593446) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 1062947375842476080) (lf 77978150488493595035746308)) (node (lf 17044175241230) (lf 7084387477402337886232) (lf 17044175241230) (lf 17044175241230)) (node (lf 46734143692805) (lf 1071972718918615048) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 74770549178376) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209028) (lf 113262784528412) (lf 882809993186279486) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 954868679756480540) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 122606956314666) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 882793497424855054) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204107) (lf 864793387533336634) (lf 17043571204107) (lf 17043571204107)) (node (lf 133602810945683) (lf 1144027563506122782) (lf 133602810945683) (lf 133602810945683)) (node (lf 663629) (lf 116009885630506) (lf 663629) (lf 663629)) (node (lf 16443547829) (lf 801730904363253796) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509573) (lf 900814493138354192) (lf 46731190509573) (lf 46731190509573)) (node (lf 549473243359428634) (lf 7600923351756606799930) (lf 549473243359428634) (lf 549473243359428634)) (node (lf 14564368585) (lf 130856850522222) (lf 14564368585) (lf 14564368585)) (node (lf 69826908110910) (lf 6567806592340562624548) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 1089541) (lf 3244397) (lf 134153036005424) (lf 1089541)) (node (lf 1368227) (lf 9298113859841822457880) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 950367282910494732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1062952875280138248) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 98966985670686) (lf 1071986466303623276) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 837761893560287262) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724082885) (lf 122609506451536) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 87970862727188) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 954868679756505152) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 7527136365566029725736) (lf 64325255864341) (lf 64325255864341)) (node (lf 679955) (lf 116010422517808) (lf 679955) (lf 679955)) (node (lf 17114783987) (lf 103365502828586) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237015) (lf 7600977371862391160848) (lf 1237015) (lf 1237015)) (node (lf 106115557187765) (lf 9298059838636526469184) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810587) (lf 1062977069569114216) (lf 1810587) (lf 1810587)) (node (lf 3252619) (lf 8781451909986754379812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 864780748316999696) (lf 1098976173398360114) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 864783491727163420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 116011094360078) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 87970325856268) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476770955) (lf 116559171977246) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 139649520484382) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 122606552809508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 765693304271880212) (lf 7315726417) (lf 7315726417))) (node (node (lf 114908697059469) (lf 774702708455309328) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857884217955877012) (lf 954865387127341114) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 950363986925699122) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255266875) (lf 12617777208) (lf 8255266875) (lf 8255266875))) (node (node (lf 396347555212083220) (lf 954846689523630104) (lf 396347555212083220) (lf 396347555212083220)) (node (lf 69823350956091) (lf 9371873843126332932172) (lf 69823350956091) (lf 69823350956091)) (node (lf 2089183) (lf 846754804398145544) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 8560226089090658467876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 10938990620) (lf 127555966140472) (lf 11208351879)) (node (lf 22542605918217) (lf 900818886352863260) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 950357387842568212) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 9002812825677532119052) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797112474236461066) (lf 105564659515427) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16040386703) (lf 900825483422728222) (lf 16040386703) (lf 16040386703)) (node (lf 131405532717199) (lf 116009617195046) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415221) (lf 936830091722686484) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3025491222364862709779) (lf 94567663910928) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3825639465) (lf 7084387492795500675124) (lf 3825639465) (lf 3825639465)) (node (lf 2023635) (lf 127558314950712) (lf 2023635) (lf 2023635)) (node (lf 8389558380) (lf 1044949473497514064) (lf 8389558380) (lf 8389558380))) (node (node (lf 1269787) (lf 7527028270378879615000) (lf 1269787) (lf 1269787)) (node (lf 4362534960) (lf 1004396184519131144) (lf 4362534960) (lf 4362534960)) (node (lf 1925351) (lf 1062937482117349384) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 8560226090190170095654) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 104457765847088) (lf 1335429)) (node (lf 106113677861009) (lf 9297996766251510611992) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681115943859833552900) (lf 1004384090159480844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1044909887320358920) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325703) (lf 116561319460892) (lf 1071961177536184382) (lf 92919001325703)) (node (lf 128104447402121) (lf 927851479636181020) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 122607493185586) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 6567779558648170446862) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789811215) (lf 1144016568389681187) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 864785697729937448) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5436416017) (lf 122608164356138) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 936838893184614436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190675) (lf 6862999522521609830416) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399648939) (lf 9298059835337991585850) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 1062965523287736382) (lf 14564270233) (lf 14564270233)) (node (lf 17114783983) (lf 90163711967268) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 1044942872669356080) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 11542970396) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302181895) (lf 1062972117002059788) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399556) (lf 102265520603166) (lf 8707800059272789360708) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 927833887449874462) (lf 102815948431499) (lf 102815948431499)) (node (lf 112713566560397) (lf 129757338665068) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 882793497827508244) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 1144019869408149568) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859460787) (lf 9371810772940340330536) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728659) (lf 14966816816) (lf 1728659) (lf 1728659)) (node (lf 2007273) (lf 12617777200) (lf 2007273) (lf 2007273))) (node (node (lf 2080563219) (lf 9298113855443775946768) (lf 2080563219) (lf 2080563219)) (node (lf 139100906021045) (lf 9298077853035035983936) (lf 139100906021045) (lf 139100906021045)) (node (lf 1728715) (lf 1099005867393450088) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 936838887815708708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 1144021517400522768) (lf 1098981675117740082) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 1134999473395925020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 3246987285079943315464) (lf 1004417075643023374) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 128108608430249) (lf 936836692819181580) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 138549404860446) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674276) (lf 918833285130780702) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 1004407181514620964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 60480388137040) (lf 103364025516052) (lf 60480388137040) (lf 60480388137040))) (node (node (lf 88520417976457) (lf 9371630615761105649680) (lf 88520417976457) (lf 88520417976457)) (node (lf 7986421811) (lf 927847087897952320) (lf 7986421811) (lf 7986421811)) (node (lf 729159) (lf 1062965522482430002) (lf 729159) (lf 729159)) (node (lf 16980598971) (lf 129753110380600) (lf 16980598971) (lf 16980598971))) (node (node (lf 84122774184073) (lf 94568200781848) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 9372081009808703979598) (lf 4228341791) (lf 4228341791)) (node (lf 827459) (lf 6567707497755597504520) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 103365233475622) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 11544059932) (lf 1062953972912341048) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 1135006070465789980) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 950367283447365652) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 1098955282677432332) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787531) (lf 139649520787582) (lf 112709673787531) (lf 112709673787531)) (node (lf 130853293572238) (lf 1135012667535654942) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125297806) (lf 122606687027238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798452) (lf 936852086518841364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013723795) (lf 900799095143383056) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 7527136372163099492404) (lf 3825541145) (lf 3825541145)) (node (lf 1826967) (lf 134155384815672) (lf 1826967) (lf 1826967)) (node (lf 139105067245757) (lf 1062977066146562152) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959660571) (lf 837764098891923480) (lf 3959660571) (lf 3959660571)) (node (lf 12953559201) (lf 116007603994632) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 6567779555349635563528) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 801734195918815274) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 1044938479052324906) (lf 90117)) (node (lf 12550627467) (lf 1135001674298916888) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 1004407179635572744) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 747672308155727880) (lf 1876069) (lf 1876069))) (node (node (lf 40133852274697) (lf 102259078152220) (lf 1044949469739221048) (lf 40133852274697)) (node (lf 26940786647049) (lf 927843783054671900) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 1071972719723921428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 7674701295563557027852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 878307492533633076) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477585) (lf 1144024264971190302) (lf 4362477585) (lf 4362477585)) (node (lf 5436465229) (lf 950373881725190182) (lf 5436465229) (lf 5436465229)) (node (lf 16443662517) (lf 9002947938064399990804) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004465171) (lf 6862945479326081286160) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511056563710483300376) (lf 9371846808334429126708) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777753) (lf 116012436914256) (lf 1777753) (lf 1777753)) (node (lf 16980353213) (lf 747687701318516772) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597575) (lf 3162467) (lf 134148203675696) (lf 1597575)) (node (lf 105563922038928) (lf 7822284261949826400280) (lf 105563922038928) (lf 105563922038928)) (node (lf 117111478853765) (lf 950352989259120652) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 936823494652919816) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325701) (lf 92369915805726) (lf 1071964476071067716) (lf 92919001325701)) (node (lf 127554691580040) (lf 954876376337989660) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535388872717) (lf 14966816928) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 936852086116188174) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731956875) (lf 918839882200645667) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 9297969753449839362088) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858284177) (lf 1004417077522071594) (lf 114912858284177) (lf 114912858284177)) (node (lf 974963) (lf 91270202982438) (lf 974963) (lf 974963))) (node (node (lf 117110136316053) (lf 7379562399781945344016) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001260109995) (lf 9371873833230728282170) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 1062965523690389572) (lf 614427) (lf 614427)) (node (lf 2089153) (lf 801730897383931940) (lf 2089153) (lf 2089153)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 1071984262045827120) (lf 4630683653)) (node (lf 99517413531813) (lf 112155286552604) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 122606285078542) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 639588116121894924) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 105557613084702) (lf 8781713156148537688168) (lf 5033271307)) (node (lf 103915460059301) (lf 102266124582942) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960662733) (lf 950350791846445092) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712696983758) (lf 1098966279941685268) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398541) (lf 1144030862041055267) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702859460773) (lf 9371900844932887904296) (lf 134702859460773) (lf 134702859460773)) (node (lf 522465940991524884) (lf 129756532932656) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 8523849851) (lf 129753110380592) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893319) (lf 94568200765464) (lf 10268893319) (lf 10268893319)) (node (lf 1135012671898730676) (lf 9298113881832055013440) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 2056347) (lf 5239505895649074839560) (lf 2056347) (lf 2056347)) (node (lf 3326217) (lf 855787294299766820) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 810737553325326360) (lf 8781695112063214223410) (lf 4764803079)) (node (lf 15503532199) (lf 112161729380380) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 116009215361044) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 9002776796880513089548) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 15944059559947) (lf 810740302842593320) (lf 15944059559947) (lf 15944059559947)) (node (lf 11476983951) (lf 864793387331960862) (lf 11476983951) (lf 11476983951)) (node (lf 495439944778072078) (lf 1062965521542905892) (lf 495439944778072078) (lf 495439944778072078)) (node (lf 7852679219) (lf 801722101290909716) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674566190327676371080) (lf 837748699420655632) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7986470963) (lf 1135017068803883080) (lf 7986470963) (lf 7986470963)) (node (lf 531473140044840982) (lf 14161510456) (lf 531473140044840982) (lf 531473140044840982)) (node (lf 16846250171) (lf 114361827065936) (lf 16846250171) (lf 16846250171))) (node (node (lf 119307817394313) (lf 927825091356770328) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325179) (lf 1004384089891045384) (lf 17114325179) (lf 17114325179)) (node (lf 942147) (lf 747685508200841224) (lf 942147) (lf 942147)) (node (lf 3326245) (lf 103365233541158) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 103366038798384) (lf 155659)) (node (lf 1946370060) (lf 7379508360984463310872) (lf 1946370060) (lf 1946370060)) (node (lf 1613893) (lf 1044951121154342920) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605864921497911300) (lf 109964249595932) (lf 1071984262045827128) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 900825483422728220) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 116009618112550) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 87970460073998) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 1144013269854871604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319405306755432466) (lf 1144026463994478622) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465169) (lf 1062965521677123622) (lf 5436465169) (lf 5436465169)) (node (lf 16980549845) (lf 9003074038853966594068) (lf 16980549845) (lf 16980549845))) (node (node (lf 46731190542357) (lf 810742500590780432) (lf 46731190542357) (lf 46731190542357)) (node (lf 279255615845777434) (lf 9372080995515052818484) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 729161) (lf 129756533588076) (lf 729161) (lf 729161)) (node (lf 69827176611950) (lf 7674593222366639472676) (lf 69827176611950) (lf 69827176611950)))) (node (node (node (lf 1335443) (lf 3342691) (lf 127555966140464) (lf 1335443)) (node (lf 352291) (lf 7822338305145354944536) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 116011094343692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 882808890184990728) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 11543273502) (lf 1098992670905106512) (lf 110512261177481)) (node (lf 1342104577679573002) (lf 1144052852273938460) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 360330306353922060) (lf 122608701145156) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 8523735147) (lf 8781587005880947834894) (lf 8523735147) (lf 8523735147))) (node (node (lf 13892706443) (lf 927848738507571264) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 9297996775047603634216) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912791167120) (lf 1071972721200316458) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023667) (lf 1062940782262845478) (lf 2023667) (lf 2023667))) (node (node (lf 954862087250813074) (lf 9371810759746200797200) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150619963546) (lf 7527172407557188288576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810643) (lf 1044951125986181200) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 7674647265562168016932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 107212047630352) (lf 882803388063350834) (lf 11074084997)) (node (lf 125906229469349) (lf 139646432690204) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 122605076348942) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 6567707499954620760076) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 112163272884254) (lf 5033517067) (lf 5033517067)) (node (lf 130304812884139) (lf 113261241024542) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793800333) (lf 950357388916310052) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 7674584206371291693076) (lf 7449944145) (lf 7449944145))) (node (node (lf 360314359609655304) (lf 1144052856904466556) (lf 360314359609655304) (lf 360314359609655304)) (node (lf 1098981675319574692) (lf 1144013272942362676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134705007206549) (lf 122607492333618) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833459) (lf 103366039699506) (lf 8523833459) (lf 8523833459))) (node (node (lf 31337759285257) (lf 900803493189877784) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 9371873840927309676616) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 7674476113383164837896) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 1071960076413943844) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 954846689523949592) (lf 104466221613112) (lf 11208302727)) (node (lf 1384489) (lf 139649520484380) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 950352989795991572) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 936825693676109836) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887580933094851559428) (lf 878307491728326696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040419471) (lf 954865381221548062) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 1098994318561935396) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 103364025581588) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155217544) (lf 1134986279256293392) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 531458844648587286) (lf 1144027566593523790) (lf 531458844648587286) (lf 531458844648587286)) (node (lf 2023641) (lf 116011630624824) (lf 2023641) (lf 2023641)) (node (lf 8389607540) (lf 134153036365940) (lf 8389607540) (lf 8389607540))) (node (node (lf 972861642219094152) (lf 6641584554839210524696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362584120) (lf 950350789967396872) (lf 4362584120) (lf 4362584120)) (node (lf 1990885) (lf 855771899257929736) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 936852087726800934) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1071954575231434800) (lf 1106053)) (node (lf 34086941048854) (lf 7527109335172172431384) (lf 34086941048854) (lf 34086941048854)) (node (lf 46734412128261) (lf 1098994316682887176) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 103363220209672) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 116553869975580) (lf 936853188714823742) (lf 84122371432583)) (node (lf 57728185999369) (lf 1135012667535654940) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 14161281072) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 936836692953399310) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43431850270731) (lf 878307492936286266) (lf 43431850270731) (lf 43431850270731)) (node (lf 133603213598867) (lf 1135023662652096542) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436448785) (lf 950357389318963242) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 90170691354660) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 918828891647868944) (lf 46732801187861) (lf 46732801187861)) (node (lf 549471593488007194) (lf 7822284280641524072506) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 1777877) (lf 134154580099188) (lf 1777877) (lf 1777877)) (node (lf 17114816759) (lf 765702100364902436) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 872488965) (lf 3309933) (lf 936853181466918960) (lf 872488965)) (node (lf 1400995) (lf 9371900836136794882072) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1004410478438940684) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1071960074534895624) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 98960543219742) (lf 1099008064067895404) (lf 7379454313395251101828)) (node (lf 12550774955) (lf 864783491727163422) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323595) (lf 127557510103144) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291535) (lf 801728704534691860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9346855575561) (lf 954870336271843392) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 7600923341861002149928) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 14160429104) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 936842191719497770) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080579607) (lf 9298077826646756917264) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187757) (lf 9371846814931498893376) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827019) (lf 1062977070374420584) (lf 1827019) (lf 1827019)) (node (lf 3285391) (lf 9002812838871671652388) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 878307490117713936) (lf 855787295239290930) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 918826688060915740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 122608164126734) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 87970325921804) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 116553870237726) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 837768490630152222) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 116011094540324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726385) (lf 9002776801278559600660) (lf 7315726385) (lf 7315726385))) (node (node (lf 88520417992841) (lf 6862873421732043227152) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098981675319459988) (lf 1144016571477246010) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9003002018649834406036) (lf 950367285460631602) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114833147) (lf 107762877497400) (lf 17114833147) (lf 17114833147))) (node (node (lf 396347555212083208) (lf 1134990677302804504) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 4362592287) (lf 9371900864724097204300) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 7010402333927667777544) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 8707800041680603316260) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 4496539676) (lf 129754989428792) (lf 13355835527)) (node (lf 57727112241189) (lf 918833285130780700) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 116008409301012) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 882782497342423052) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797112474035109892) (lf 105564660326464) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040583311) (lf 918839882200645662) (lf 16040583311) (lf 16040583311)) (node (lf 131405532684431) (lf 122606686961702) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329300565) (lf 1062930883168108564) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10134659219) (lf 810727101253795856) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 9297996781644673400884) (lf 3825639449) (lf 3825639449)) (node (lf 1728663) (lf 129756532932664) (lf 1728663) (lf 1728663)) (node (lf 16980599029) (lf 1062963872007028816) (lf 16980599029) (lf 16980599029))) (node (node (lf 2080612379) (lf 7822176175558769311768) (lf 2080612379) (lf 2080612379)) (node (lf 106115691421857) (lf 116007603929096) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990887) (lf 1098966279136378888) (lf 1990887) (lf 1990887)) (node (lf 3260715) (lf 93462246850602) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 114354578456624) (lf 1597573)) (node (lf 105563922038928) (lf 9371783742546483036184) (lf 105563922038928) (lf 105563922038928)) (node (lf 117111747322053) (lf 116009215295500) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 801715504221143048) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370119) (lf 138549404860444) (lf 1098982775300456510) (lf 110511187370119)) (node (lf 128104447385737) (lf 1144024264971190300) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 14161281080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127393965) (lf 103363622862862) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789794827) (lf 1144016568389754938) (lf 43432789794827) (lf 43432789794827)) (node (lf 8929061900174174208146) (lf 954857690277511208) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436416017) (lf 950363986388828202) (lf 5436416017) (lf 5436416017)) (node (lf 134705544077493) (lf 1044925284241702948) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235091) (lf 7084360451406527102992) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399648923) (lf 9371846811632964010042) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777817) (lf 1062972120357503038) (lf 1777817) (lf 1777817)) (node (lf 17114783935) (lf 103365099257892) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1409392645) (lf 3228021) (lf 1044949469739221040) (lf 1409392645)) (node (lf 10773348927599102173218) (lf 98959536406556) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6912794631) (lf 1071979316256817164) (lf 6912794631) (lf 6912794631)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 102259078152222) (lf 8707908152260916215888) (lf 1138699)) (node (lf 129205167038635) (lf 954855485616750622) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 130856044986478) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452495) (lf 936836693356052500) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898505) (lf 1144021520621748288) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 7527172394363048755240) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 122608297689136) (lf 1744981) (lf 1744981)) (node (lf 2007257) (lf 104464342564912) (lf 2007257) (lf 2007257))) (node (node (lf 188435) (lf 9371900831738748370960) (lf 188435) (lf 188435)) (node (lf 139100906021037) (lf 9371864829330008408128) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056403) (lf 1071986467847127148) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 1044925280483213348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 89620398440472) (lf 8707718984583891894322) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1144006672784883740) (lf 1368103) (lf 1368103)) (node (lf 3837283095438648967176) (lf 1044957718626762766) (lf 3837283095438648967176) (lf 3837283095438648967176)) (node (lf 15638241481) (lf 1062937482385784844) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 138546787147806) (lf 11476885643) (lf 11476885643)) (node (lf 1062944631225090188) (lf 927840484519739422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 950367284521107492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 60480387940400) (lf 1044916484390125588) (lf 60480387940400) (lf 60480387940400))) (node (node (lf 114908697043081) (lf 79166850695184) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228325415) (lf 954868685662224448) (lf 4228325415) (lf 4228325415)) (node (lf 729111) (lf 1071972721737187378) (lf 729111) (lf 729111)) (node (lf 17114816755) (lf 130852622024760) (lf 17114816755) (lf 17114816755))) (node (node (lf 88520954929289) (lf 810731499300306968) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341883) (lf 9372081013107238862932) (lf 8523341883) (lf 8523341883)) (node (lf 876647) (lf 666607515399782408) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 936839987327270950) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 13087637532) (lf 1098982770468175928) (lf 1122313)) (node (lf 31338833174537) (lf 1144013269854748700) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906121) (lf 1044951121959649300) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 936852085981970444) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 139651064365182) (lf 112711552835723) (lf 112711552835723)) (node (lf 130854635782286) (lf 1144019866924613662) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092566125265038) (lf 116011094556710) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724904574675183108148) (lf 1062952876085444628) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013756563) (lf 927820693310259216) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 7600923348458071916596) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023623) (lf 116011228954686) (lf 2023623) (lf 2023623)) (node (lf 16980549869) (lf 1071984265401319528) (lf 16980549869) (lf 16980549869))) (node (node (lf 2080595987) (lf 864785696656195608) (lf 2080595987) (lf 2080595987)) (node (lf 106115624304800) (lf 122604673761288) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925283) (lf 738665109437841416) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 9002812842170206535722) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 1062952877561839658) (lf 155653)) (node (lf 102264984453258) (lf 1144008873553674264) (lf 102264984453258) (lf 102264984453258)) (node (lf 1614019) (lf 950367282642059272) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 747672308692598792) (lf 7315726437) (lf 7315726437))) (node (node (lf 40134926016521) (lf 107214866432028) (lf 1062963868517138488) (lf 40134926016521)) (node (lf 57727649128485) (lf 954865381221548060) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 1098994317488193556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 7674728317161321299980) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 1135006073083625524) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381381648) (lf 927853678659469342) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523155985) (lf 1004417077253636134) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664576181) (lf 8707908119275567382548) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190509587) (lf 7084306408210998558736) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 9371864822732938641460) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 122609506680912) (lf 729173) (lf 729173)) (node (lf 139104664527037) (lf 6567788577942053109796) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204363) (lf 3195235) (lf 104466221613104) (lf 1204363)) (node (lf 105563922038928) (lf 9298023787849274884120) (lf 105563922038928) (lf 105563922038928)) (node (lf 125908377247941) (lf 122604942131212) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1044909887320424456) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 107213658325022) (lf 1044949475376562256) (lf 110511187370117)) (node (lf 127554691563656) (lf 1135020364117164060) (lf 127554691563656) (lf 127554691563656)) (node (lf 59928820162573) (lf 116011228725310) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 1044938477173276686) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113809185431691) (lf 918839888039215168) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864371) (lf 9371756729744811786280) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724066449) (lf 1044951123436044330) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 103365234393126) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 7527136352371890192400) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010609527555859234970) (lf 9298113878533520130106) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007643) (lf 1062972120760156228) (lf 1007643) (lf 1007643)) (node (lf 2072769) (lf 846774597486788644) (lf 2072769) (lf 2072769)))) (node (node (node (lf 4630814725) (lf 107215269134371) (lf 1071986461069115440) (lf 4630814725)) (node (lf 95119098552453) (lf 113254932398108) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 950349690858405902) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 7010402336126691033100) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812062219) (lf 107215269134366) (lf 1812062219) (lf 1812062219)) (node (lf 95119232770189) (lf 105564659515422) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1004393987374891044) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976937) (lf 6567779561946705330196) (lf 7449976937) (lf 7449976937))) (node (node (lf 44533509398537) (lf 1144030864524427348) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702859460757) (lf 9372080988917983051816) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 130856849883184) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615731) (lf 130852622024752) (lf 8389615731) (lf 8389615731))) (node (node (lf 83573018345606) (lf 810731499300290584) (lf 83573018345606) (lf 83573018345606)) (node (lf 1135012671898730668) (lf 9371900858127027437632) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9224371956932425629850) (lf 720652915320127496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 936852087592583204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 837753097467224088) (lf 8781713126461723738162) (lf 2617368583)) (node (lf 127004935774343) (lf 113261241024540) (lf 127004935774343) (lf 127004935774343)) (node (lf 110514274869385) (lf 122606285127700) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 76969572433932) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932939) (lf 864783491727163427) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040419495) (lf 900822184887795742) (lf 16040419495) (lf 16040419495)) (node (lf 495439944778039310) (lf 1062972118612672548) (lf 495439944778039310) (lf 495439944778039310)) (node (lf 16846332147) (lf 846774596413046804) (lf 16846332147) (lf 16846332147))) (node (node (lf 936828446616682632) (lf 864770297587531792) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7986470951) (lf 1144024268058640456) (lf 7986470951) (lf 7986470951)) (node (lf 1777875) (lf 14966816824) (lf 1777875) (lf 1777875)) (node (lf 9372081034555501134010) (lf 127555966599272) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 720660063086346376) (lf 954846689523646488) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139650863194298) (lf 122606285029384) (lf 139650863194298) (lf 139650863194298)) (node (lf 106994141370981130044981282) (lf 87970057420808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 936839987327336486) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3227961) (lf 855781789896425520) (lf 548875)) (node (lf 15944663597068) (lf 7822230218754297856024) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734412161093) (lf 1062965519663857672) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 765686707202113544) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869319544422404) (lf 112161125400604) (lf 1071986461069115448) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 918839882200645660) (lf 31339370061833) (lf 31339370061833)) (node (lf 7181295691) (lf 122606687879206) (lf 7181295691) (lf 7181295691)) (node (lf 13429788191944845590604) (lf 87970460139534) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918828891648401540) (lf 864793387331960867) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816485367955) (lf 954876376337989662) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436448841) (lf 1071972720931880998) (lf 5436448841) (lf 5436448841)) (node (lf 16980549813) (lf 747687708834709540) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801155093) (lf 837764098355052560) (lf 46732801155093) (lf 46732801155093)) (node (lf 549473243359494186) (lf 7379562422871689527354) (lf 549473243359494186) (lf 549473243359494186)) (node (lf 729113) (lf 129757338894444) (lf 729113) (lf 729113)) (node (lf 69827176611902) (lf 8560036937906308562980) (lf 69827176611902) (lf 69827176611902)))) (node (node (node (lf 1597587) (lf 3178857) (lf 129754989428784) (lf 1597587)) (node (lf 417827) (lf 9371864807339775852568) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 122608164110348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 936852085713534984) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261243017) (lf 13087637534) (lf 1062977068025610344) (lf 110512261243017)) (node (lf 1342130966965346338) (lf 94569274605598) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 486432745389113356) (lf 114359947386960) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 8523735143) (lf 738678309751390228) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892706439) (lf 954868679756480547) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 9371783751342576058408) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912656949392) (lf 1098994318964588586) (lf 114912656949392) (lf 114912656949392)) (node (lf 2089207) (lf 1071947981517602854) (lf 2089207) (lf 2089207))) (node (node (lf 954862087049461892) (lf 7527172381168909221904) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 7600959383852160712768) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810635) (lf 1062965524495695952) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 8560090981101837107236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 810737552788455440) (lf 936846584397103154) (lf 13221568645)) (node (lf 99517413499013) (lf 94569274605596) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 950357387439915022) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 666609714423037964) (lf 7047274569) (lf 7047274569))) (node (node (lf 9597722763) (lf 113262784528414) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 116559775957022) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1004400584444756004) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944113) (lf 9002749779680795328532) (lf 7449944113) (lf 7449944113))) (node (node (lf 79724190736521) (lf 684626310076760080) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319574676) (lf 864793394579767354) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134704470204565) (lf 116011094655026) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833451) (lf 936846589766008882) (lf 8523833451) (lf 8523833451))) (node (node (lf 252215324504653832) (lf 918817891967795224) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 4362592315) (lf 9371900862525073948744) (lf 4362592315) (lf 4362592315)) (node (lf 138553297895628) (lf 720654014831771656) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326221) (lf 1098981674178215972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 1144021517937393688) (lf 107764756545592) (lf 13355786375)) (node (lf 26940786663461) (lf 837768490630152220) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013061) (lf 1004396185324437524) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960491) (lf 1062926485121531916) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000833945388945089052676) (lf 918841537642201128) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819161231) (lf 1135009369000722462) (lf 12819161231) (lf 12819161231)) (node (lf 131405532717255) (lf 1099000915631702052) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 855765297222058004) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1143993478645252112) (lf 1204243) (lf 1204243)) (node (lf 531458844245934102) (lf 1144030865128407124) (lf 531458844245934102) (lf 531458844245934102)) (node (lf 1777815) (lf 116012436029496) (lf 1777815) (lf 1777815)) (node (lf 8389607532) (lf 936853186835775550) (lf 8389607532) (lf 8389607532))) (node (node (lf 972865490711134344) (lf 6862945483724127797272) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362584112) (lf 1004393985495842824) (lf 4362584112) (lf 4362584112)) (node (lf 1876163) (lf 936836692550746120) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 1044938478783889446) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1098976173398310960) (lf 1138821)) (node (lf 34086941048846) (lf 7600896311467144855576) (lf 34086941048846) (lf 34086941048846)) (node (lf 97926681079912863791333380) (lf 1099000913752653832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 855758700152225800) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454791) (lf 116559171977244) (lf 1044939579771912254) (lf 92918464454791)) (node (lf 92919941079177) (lf 1144019866924613660) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 14966587440) (lf 15772278987) (lf 15772278987)) (node (lf 139104127590605) (lf 1071944681774759950) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17043571204103) (lf 918841538850160698) (lf 17043571204103) (lf 17043571204103)) (node (lf 837768498751226002) (lf 1144030862041055262) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5436448785) (lf 116009885696042) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461525) (lf 103365100175396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980840614172431630340) (lf 927836090902626320) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559987) (lf 9298023806540972556346) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 1004417078864248894) (lf 14564368537) (lf 14564368537)) (node (lf 17114816751) (lf 9002776810074652622884) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1098982770468175920) (lf 1409359877)) (node (lf 1466531) (lf 9372080980121890029592) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 1004417075508805644) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 7674701293364533772296) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793297612932) (lf 107214463729694) (lf 8781587032269226901566) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 900812289282998302) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 127558315409512) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 87970862792724) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854093) (lf 1135012670153392192) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996995749) (lf 7822284270745919422504) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728707) (lf 14965735472) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 1044928582776586282) (lf 2023669) (lf 2023669))) (node (node (lf 1677910023) (lf 9371864802941729341456) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472891) (lf 7600977398250670227520) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056415) (lf 1071984268823871592) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 103365099323428) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 918841536031588368) (lf 936852088532107314) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 927833887449874460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 950363984509779982) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 103364831576076) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403045515) (lf 116561319460894) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884109) (lf 864790088797028382) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 122608164306980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315529777) (lf 801722100888240148) (lf 7315529777) (lf 7315529777))) (node (node (lf 114908697059465) (lf 7084234350616960499728) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228325427) (lf 900825490133680192) (lf 4228325427) (lf 4228325427)) (node (lf 9002984002601856041108) (lf 950373882530496562) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599027) (lf 114359947362360) (lf 16980599027) (lf 16980599027))) (node (node (lf 396347555212066824) (lf 1143997876691763224) (lf 396347555212066824) (lf 396347555212066824)) (node (lf 8523358271) (lf 9372081008709192351820) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 7674485120582419595272) (lf 876645) (lf 876645)) (node (lf 3227925) (lf 9002947946860493013028) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 13086474268) (lf 130854501072952) (lf 11208417415)) (node (lf 31339370061863) (lf 927840484519739420) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 116011094409236) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 936825693676175372) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797112474236461060) (lf 105564659540032) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 104465014505614) (lf 927847081589604382) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125297862) (lf 950357389050527782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329300533) (lf 1098959680723943444) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10403094675) (lf 837748699420672016) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 9371783757939645825076) (lf 4362543145) (lf 4362543145)) (node (lf 1827015) (lf 130856044576824) (lf 1827015) (lf 1827015)) (node (lf 16980599021) (lf 1071971071261786192) (lf 16980599021) (lf 16980599021))) (node (node (lf 1946378259) (lf 9371702677753190219800) (lf 1946378259) (lf 1946378259)) (node (lf 12953575613) (lf 122604673695752) (lf 12953575613) (lf 12953575613)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 103365501911082) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 127550328602672) (lf 1138823)) (node (lf 10805772432) (lf 7379562404179991855128) (lf 10805772432) (lf 10805772432)) (node (lf 125907840344261) (lf 122606285062156) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 7674647250169005228040) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111943) (lf 138551552344092) (lf 936856487249707076) (lf 110512261111943)) (node (lf 92919873962120) (lf 927853678659469340) (lf 92919873962120) (lf 92919873962120)) (node (lf 1679437) (lf 14966587448) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 855761998687109134) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43432789794823) (lf 1144021520219095098) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089973376418857106) (lf 1135001675372658728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 663569) (lf 950367284923760682) (lf 663569) (lf 663569)) (node (lf 9298262528114529304756) (lf 1062939682751217700) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 9371756716550672252944) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001394393267) (lf 9298077849736501100602) (lf 138001394393267) (lf 138001394393267)) (node (lf 680011) (lf 1071972722542493758) (lf 680011) (lf 680011)) (node (lf 17114718399) (lf 936838887815643172) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 1062963868517138480) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 102258473943068) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 1099000914021089292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 107214866432030) (lf 8781695128555888640080) (lf 1006739467)) (node (lf 12550758539) (lf 1134999473395925022) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 130856850292846) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 1044923084413141012) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398543) (lf 1144024269602144328) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 7822338313941447966760) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 116012436029488) (lf 64327135043605) (lf 64327135043605)) (node (lf 1908953) (lf 107762877497392) (lf 1908953) (lf 1908953))) (node (node (lf 253975) (lf 9372080975723843518480) (lf 253975) (lf 253975)) (node (lf 106115557138605) (lf 7822347334334842257472) (lf 106115557138605) (lf 106115557138605)) (node (lf 1728667) (lf 1099008065611399276) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 1062939679261130788) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 107212584484888) (lf 9002893911361545863218) (lf 1105927)) (node (lf 6912532487) (lf 98967589650460) (lf 6912532487) (lf 6912532487)) (node (lf 3837319128084159971336) (lf 1062972117136277518) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 15638241449) (lf 6567779557548658819084) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624500363) (lf 138551552344094) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674252) (lf 954862082686615582) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1695823) (lf 950373881590972452) (lf 1695823) (lf 1695823)) (node (lf 60480119504944) (lf 1062930883168043028) (lf 60480119504944) (lf 60480119504944))) (node (node (lf 114909770817677) (lf 756683904920027152) (lf 114909770817677) (lf 114909770817677)) (node (lf 4228325399) (lf 1135012670757371968) (lf 4228325399) (lf 4228325399)) (node (lf 974919) (lf 1098994319501459506) (lf 974919) (lf 974919)) (node (lf 17114816747) (lf 134151156957240) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954912905) (lf 837753097467183128) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705567) (lf 1004379691844468744) (lf 69823216705567) (lf 69823216705567)) (node (lf 843843) (lf 7674512142180183867400) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 1044926379994775590) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666164743) (lf 107214463729692) (lf 936856480001851448) (lf 22541666164743)) (node (lf 57728185999399) (lf 864793387331960860) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 1044957719029415956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 1044938477039058956) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 864790088797028387) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635749518) (lf 927851479636181022) (lf 130854635749518) (lf 130854635749518)) (node (lf 8781650092016033906830) (lf 122608164323366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101521842143284) (lf 1098981673104474132) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7748434236364146507923) (lf 954842291477135376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 7822284277342989189172) (lf 35737953542169) (lf 35737953542169)) (node (lf 1630359) (lf 122608298721342) (lf 1630359) (lf 1630359)) (node (lf 16980549821) (lf 1099005863165591656) (lf 16980549821) (lf 16980549821))) (node (node (lf 2080595979) (lf 918828892184739864) (lf 2080595979) (lf 2080595979)) (node (lf 1597507) (lf 116011094310920) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 846766899026231304) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 936842186350592042) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 7674701312056231444522) (lf 90119)) (node (lf 15944663597068) (lf 6862999526919656341528) (lf 15944663597068) (lf 15944663597068)) (node (lf 1630403) (lf 950373879711924232) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 846767998537875464) (lf 7852597349) (lf 7852597349))) (node (node (lf 40134926082057) (lf 105564055535644) (lf 1098992666072973368) (lf 40134926082057)) (node (lf 31338833158153) (lf 1135009369000722460) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443753096) (lf 116009483894820) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501035) (lf 720657313769357326) (lf 8389501035) (lf 8389501035))) (node (node (lf 918813498284261508) (lf 1135014320561684532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 954875276826345502) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 1044951123167608870) (lf 5436465225) (lf 5436465225)) (node (lf 134706483601589) (lf 8781695095570539806740) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15944596496389) (lf 7600815242275805528080) (lf 15944596496389) (lf 15944596496389)) (node (lf 34638576115755) (lf 9371873829932193398836) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 127557510332520) (lf 5973385289) (lf 5973385289)) (node (lf 9335178535360133824700) (lf 747687701855387684) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3228003) (lf 107764756545584) (lf 1335435)) (node (lf 303139) (lf 9371810764144247308312) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 116007872430092) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1062924286098341896) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 11543011358) (lf 1062963873886077008) (lf 92919001391241)) (node (lf 1400875) (lf 1144027563506122780) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 122608298491966) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 1062952875682791438) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731956871) (lf 918839882200670272) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 7084387486198430908456) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912791199944) (lf 1044957720505810986) (lf 114912791199944) (lf 114912791199944)) (node (lf 1040503) (lf 936839992696242214) (lf 1040503) (lf 1040503))) (node (node (lf 810731505810817156) (lf 7822284257551779889168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 9371900854828492554298) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67075712827418) (lf 1071972722945146948) (lf 67075712827418) (lf 67075712827418)) (node (lf 17047716032) (lf 7010564478907416199204) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 9463472261) (lf 107212047613968) (lf 103366038847538) (lf 9463472261)) (node (lf 125905692598437) (lf 116553869934620) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 950350790370050062) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 7674485122781442850828) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 109964249595934) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 109962706092062) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 950352990869733412) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 738671706507608084) (lf 7449976913) (lf 7449976913))) (node (node (lf 360314359609671692) (lf 1144030862041055299) (lf 360314359609671692) (lf 360314359609671692)) (node (lf 134702322458773) (lf 837768498280611892) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 134154579509296) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615723) (lf 134151156957232) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253401) (lf 837753097467166744) (lf 1253401) (lf 1253401)) (node (lf 1135011022429913260) (lf 9372081002112122585152) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832804045) (lf 630578717843881992) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 1044938478649671716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 864780748853870616) (lf 9003074055346641010738) (lf 9597689991)) (node (lf 15503515783) (lf 116559775957020) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035271) (lf 950349691261059092) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 103363488645132) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559941) (lf 864783498371137576) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819193999) (lf 918836583665713182) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967755) (lf 1071972720797663268) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 8707664924895688933396) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155233932) (lf 900799095143366672) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 531458844648685590) (lf 954875282731991116) (lf 531458844648685590) (lf 531458844648685590)) (node (lf 1827033) (lf 116011227922488) (lf 1827033) (lf 1827033)) (node (lf 2072701) (lf 129754989854828) (lf 2072701) (lf 2072701))) (node (node (lf 7969714099905612644488) (lf 1134990677302820888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 950349690455752712) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 87970057486344) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 1044926379994841126) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 1044932977064558640) (lf 548883)) (node (lf 1946320908) (lf 9371756720948718764056) (lf 1946320908) (lf 1946320908)) (node (lf 55531042054213) (lf 1062972116733624328) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 7674611221371986198536) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869320014209030) (lf 112163272884252) (lf 1099008059235991608) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 927847081589604380) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893214411) (lf 116009886548010) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639757) (lf 103364831592462) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 864793393975787578) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 1135020364117164062) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448841) (lf 1098994318696153126) (lf 5436448841) (lf 5436448841)) (node (lf 16443547861) (lf 90170691289124) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004465157) (lf 864785696119324688) (lf 29139004465157) (lf 29139004465157)) (node (lf 549473243359494170) (lf 7527136375461634375738) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 5973286937) (lf 130856045215854) (lf 5973286937) (lf 5973286937)) (node (lf 69827176546366) (lf 9002758795676143108132) (lf 69827176546366) (lf 69827176546366)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 130854501072944) (lf 7158066364012550996100)) (node (lf 1351843) (lf 9371873814539030609944) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 1004407179904008204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1044938476770623496) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 98959536447518) (lf 1071984267280367720) (lf 6198790635083801870468)) (node (lf 1342130965958639626) (lf 810740295393411102) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 486432745389064204) (lf 116012436684880) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 8523735119) (lf 765699907515662356) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 954868685058244672) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325255864357) (lf 7379562412976084877352) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 1099000916034355242) (lf 696403) (lf 696403)) (node (lf 2023655) (lf 93469226237994) (lf 2023655) (lf 2023655))) (node (node (lf 954862087250813060) (lf 9298059812248247402512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227823600260169882) (lf 7822320312737077985344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 1062972121565462608) (lf 2056413) (lf 2056413)) (node (lf 3227907) (lf 8707664933691781955620) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 878304191582781456) (lf 1062947375842525234) (lf 10000375941)) (node (lf 125906229502117) (lf 837761893560287260) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 116008006647822) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 9002677717688710758412) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403029131) (lf 116553869975582) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 138550008840222) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 116009483042852) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449747505) (lf 6567806583544469602324) (lf 7449747505) (lf 7449747505))) (node (node (lf 88520417992845) (lf 684626310210977808) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098977826827436180) (lf 918836590108311610) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406084) (lf 122608164421682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833403) (lf 1098976176351641650) (lf 8523833403) (lf 8523833403))) (node (node (lf 396330512580509704) (lf 927825091356753944) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 35738356244511) (lf 9372081006510169096264) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827023) (lf 639585917098639368) (lf 1827023) (lf 1827023)) (node (lf 3162383) (lf 9002866882067200196644) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 2349056028) (lf 114361826410552) (lf 10134610055)) (node (lf 31338833174565) (lf 864790088797028380) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 116008409235476) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181262891) (lf 801717703244398604) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887797105876965343236) (lf 1144021519011135528) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040583335) (lf 1144016568389681182) (lf 16040583335) (lf 16040583335)) (node (lf 113813078204559) (lf 950352991003951142) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415253) (lf 882786895388934164) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422724115) (lf 756683904920043536) (lf 3422724115) (lf 3422724115)) (node (lf 4362543157) (lf 1144052855360962684) (lf 4362543157) (lf 4362543157)) (node (lf 1728711) (lf 127557509644344) (lf 1728711) (lf 1728711)) (node (lf 68727664967788) (lf 936856485370658884) (lf 68727664967788) (lf 68727664967788))) (node (node (lf 972865490711117960) (lf 7084306412609045069848) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738289111088) (lf 950352988990685192) (lf 35738289111088) (lf 35738289111088)) (node (lf 1876131) (lf 1044923083607834632) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 1062952877293404198) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 12616925232) (lf 1204357)) (node (lf 34086941016078) (lf 7822257240352062128152) (lf 34086941016078) (lf 34086941016078)) (node (lf 97926681115941660810297348) (lf 1004380791624548364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 936823494652854280) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 116553870237724) (lf 1062953978281427006) (lf 110510650499207)) (node (lf 128104447402149) (lf 918844280247222300) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 116010423418930) (lf 13893197963) (lf 13893197963)) (node (lf 139104127590573) (lf 1098966279539032078) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43431850270727) (lf 1135014320964337722) (lf 43431850270727) (lf 43431850270727)) (node (lf 1089973376486105250) (lf 1144052852273938462) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 663625) (lf 116011094589482) (lf 663625) (lf 663625)) (node (lf 139104664461493) (lf 855774099891798052) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840616371454885892) (lf 1144008873016803344) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105016045559979) (lf 9371810782835944980538) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777865) (lf 1044951124778221630) (lf 1777865) (lf 1777865)) (node (lf 17114816703) (lf 801730896981262372) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 936856480001851440) (lf 2483101701)) (node (lf 1351717) (lf 92361661333532) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 1044957718492545036) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 102258473984030) (lf 9003074061943710777406) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 918826688060915742) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 129756533358700) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 103364831641620) (lf 17114718443) (lf 17114718443))) (node (node (lf 44531361898509) (lf 1135014321366990912) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996995733) (lf 9298023796645367906344) (lf 103915996995733) (lf 103915996995733)) (node (lf 1990867) (lf 14161510448) (lf 1990867) (lf 1990867)) (node (lf 2023657) (lf 10737877040) (lf 2023657) (lf 2023657))) (node (node (lf 204823) (lf 9371873810140984098832) (lf 204823) (lf 204823)) (node (lf 103916399665325) (lf 7822338327135587500096) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826971) (lf 1099005866588143720) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 855774093315080228) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 1135014318145765392) (lf 1071960077353467954) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 954855485616750620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 3837319128084159971396) (lf 1004407180038225934) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 15638257833) (lf 855771899526365196) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 138546786885662) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 900818886352863262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132620) (lf 950363985986175012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047094321) (lf 81367618945044) (lf 7047094321) (lf 7047094321))) (node (node (lf 114909770817679) (lf 9297843639466133225488) (lf 114909770817679) (lf 114909770817679)) (node (lf 3825623079) (lf 918839888643194944) (lf 3825623079) (lf 3825623079)) (node (lf 9003002017000365523092) (lf 1044951123972915250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 127554087092280) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954929301) (lf 756688302966554648) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956063) (lf 9371900865823608832078) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 720657313366704136) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 91263223595046) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 92369915805724) (lf 134153036005432) (lf 13356032135)) (node (lf 26940786663433) (lf 954862082686615580) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 950363984912433172) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1062926485121597452) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 107215270019136) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635782310) (lf 954868679756480542) (lf 130854635782310) (lf 130854635782310)) (node (lf 8191291231262545068174) (lf 116009617260582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 855787293226024980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 864770297587548176) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 7379562419573154644020) (lf 4362543129) (lf 4362543129)) (node (lf 2023647) (lf 134154579509304) (lf 2023647) (lf 2023647)) (node (lf 16980598973) (lf 1098992669026058320) (lf 16980598973) (lf 16980598973))) (node (node (lf 1946378251) (lf 810742501127651352) (lf 1946378251) (lf 1946378251)) (node (lf 12953575585) (lf 950357387037261832) (lf 12953575585) (lf 12953575585)) (node (lf 1990891) (lf 738665108900970504) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 936842186350526506) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 129749620293680) (lf 1204359)) (node (lf 12886220952) (lf 7527136356769936703512) (lf 12886220952) (lf 12886220952)) (node (lf 112713432342661) (lf 1004392886252634124) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 9002812823478508863496) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 139648916504604) (lf 1044942878306795588) (lf 84122371432581)) (node (lf 127554691580068) (lf 954875276826345500) (lf 127554691580068) (lf 127554691580068)) (node (lf 42336231399437) (lf 12617777235) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 936826793187737614) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961376916589078724614) (lf 900825489529700416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1482805) (lf 1144008874627416104) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 1004410480452206634) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 1098968479770247204) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 7084387473004291375120) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911276715) (lf 9371864826031473524794) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 1071979319612260414) (lf 679963) (lf 679963)) (node (lf 9408965512754617893054) (lf 1044925280483147812) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 1071971067906097200) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 105557411479580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 950340894765252622) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 105557411520542) (lf 8781713142954398154832) (lf 1812045835)) (node (lf 15772115115) (lf 1144006672784883742) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323589) (lf 134154579869812) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 1062937482922655764) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175837705) (lf 1144026468625399884) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 9371864816135868874792) (lf 134702322573461) (lf 134702322573461)) (node (lf 522465940991524932) (lf 122609505796144) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 135256306680024) (lf 114359947362352) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 188423) (lf 83564897206296) (lf 188423) (lf 188423)) (node (lf 139101174472885) (lf 9298086860234290741312) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056395) (lf 1099008066416705644) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 1071946878650089508) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 89620398456856) (lf 9002947954557074407474) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 102266124582940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 3837319128084159954952) (lf 1071972719321268238) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 128108474212521) (lf 846766899294666764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 139648916504606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 1135006070465789982) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 495439944778072134) (lf 1044951123033391140) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 59380607877168) (lf 1071938082557001748) (lf 59380607877168) (lf 59380607877168))) (node (node (lf 114909770817673) (lf 94567663894544) (lf 114909770817673) (lf 114909770817673)) (node (lf 7986470969) (lf 1144019870012129344) (lf 7986470969) (lf 7986470969)) (node (lf 581655) (lf 1099000916571226162) (lf 581655) (lf 581655)) (node (lf 17114816699) (lf 104466222415934) (lf 17114816699) (lf 17114816699))) (node (node (lf 119307817394325) (lf 864774695634059288) (lf 119307817394325) (lf 119307817394325)) (node (lf 8523341855) (lf 1004380791356112904) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 9002677715489687502856) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 801731996895559718) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852209159) (lf 102258473984028) (lf 1062957271447273528) (lf 40133852209159)) (node (lf 57727112241161) (lf 900822184887795740) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 1062965520469164052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 1062952875548573708) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787525) (lf 864790095440904244) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477609) (lf 954873077803057182) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 950363986120392742) (lf 1712209) (lf 1712209)) (node (lf 16980549875) (lf 9002893894868871446548) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 1134986279256309776) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 9298023803242437673012) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023575) (lf 116011631607876) (lf 2023575) (lf 2023575)) (node (lf 16980484317) (lf 1071986464424575084) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959676955) (lf 927836091439497240) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 122608164077576) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 7674584199774221926408) (lf 1597603) (lf 1597603)) (node (lf 3309873) (lf 1098971775351849002) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p35724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a12ece091c46136c7118e092256097487e42a984561f943f6825f000e0aba12ec25d227e433212ed1411c1e08ac12e913d0f620aa48b747b1a282383c115825d13251eb642187c684bb2c6c12e91411c12383c13587ef0f5a1f9c87d883484bb388c8a08e091c1e08ac2ed85dd0c6e38f488e835704ba0d6c70e8e3522de1fc43d887af1c5a0b3c8b48dcb02da05dc0608011007637728b7d1411c1e08ac8b7511d9c1218dc71e8b1b1c464474028824913160bcc895511d845e2c6c151861f04b24474704516f855e031c41a4993855e19ac4c9516d8fe21fa487d51699636090c704822f062a0e548b48e34a2bf0fe46f647a98f5200428a0d16d1c6a457c8a0911d9c460d5c88e5167826a0c128a0d141045e459c30f825900a2262c173916d1c69262e6e586671c2e37540b28135131545b658d9167052e45ae704916986b6388a8b3cb1b1c2e38e415182e52209459610083a8a2ab0d6c0328e3522aa097a8b1c6250d3d4586114825f06c2019471a82e71ba9455631b9154a2bf0b847044831907e20c2218c405099a10c28aec3ff0c2614f420c515b86aa388a8acc22f00aa0d0412c5157899212dc2e24b1b963638b2401c841100545561748e3ca2a716fc26b51518e6e16028a4c0730b0145162028430a25f01dc2c0512d8c72198a41ec837107943fe1778e34963744b471f8e17045e301c87f83411bba388c8978051059e0954887861f1c6e38e429e828f223e2c6a897d0ff066a38741a08ddd225a38fc333822f1b9600ec8a2910f1c6e0ffc309853d1032106424e912f094e38ec312867704aa1a9400a83b9058144be6e59145221e38dc8968e3f0c2643fc1a08ddd0a7a199c19a8e1d0dc6383c89787ab10721bea897c0c121fe0cd470e822d1c461fb489b82af225e19b41ab8e351c7a0bbc70448198dc61ece40c87b3107a1bea8a2d0ff0682377419a8e1d02de44b471f86e3045a388c33382c305a2383c71d866b01820abc3f887b1100e0c2c89783571c6a382417790cca1ff385c8a2861f0c4a43fa8a2d12d1c7e453c71b861307fe08bc129825705860b3c168803100aa383c6e58e3b1bba08ac060866b094e14f415784190fda2104409512d8c5208bc896913f229143fe87f8e388ccf199c711513b85a243fa4c9d13f1c75199e89d8e1d1326199c1c2831f22a238fc19891451bb9454689d8e1d1326199c1c2831f045e1b9c18b513b93260c2433351399c7a20d61798dd48f731ee441a513590821f924c9c22b1c1e45041168e1d045644e47074667863e44d411786670c4a44fc1294667863e44d48a78e3707fe08bc71d91491c7e1834333913b2282383c4c982570062014402a8dcb1bba0304253910322360ac24c9ce3b1326385a8a7c22f00b218ac12b514d8c1a0ffc01f84a708321bdc346513b9c760c7c70b822f04a6264e30f913a8ccf38ec18f8e17045e199c3358e3d1c1e450488782511c6e01446e584d505d6129c4c951499c76385c36987391c7144d689a8e1d1c46452471682d11c76385c3698e39052e0d5c70447e98f621fa28a5d1430cd61fdc415c5e50f7220aa8a4c31f045e0c8c1928ddd1c7e0154314825889e7101c03984f30c821122883d1071c1d450e33582aca26b44d46ee822f063e01548a182590bd643228a1ce232286385c71682d1072a38ec71a86d31c720a5c1ad8e08a28f1a7433986750b89450e89a8ddd02ee0c7c8a1514582ee450e1178314a2830b0c7165139863e08bc89c85e90bd638b41cc831b004a0b0289cc31f045e096400a8017220e0c6c2fb82c0a26b0c7c89c91351c7e0cc47115139a272388a89fc2d11c5944f689b82ad1b9619ac1698e3aa273385c1988e2d1c7e0b4471d9139052e44ee3698e38a2731ce4151513781820aaa89ac22f0dce18a412c8017063144ce3f3913190861fba897c387223b447470e512d84a60d0c716512b86b638d2404c7b3101144a6420880aa1fb43f47165127a2361f1287ec22f066a43f2892c40500b218ac21651238a7614f471b9121880a0164315842ea23f164c2aa511d866a38b288dc8410fd920164218804a233017413444db86ae387226ac4db0b5a135288bc49309ad20ce34680f310661f2e41087caa22b1f24889c83f102d4446373831aa21f08bc02c862b04a9443629e8a00a21720fc3ee51098c2201041205107873238b2880d10104b144163668e3ca2071f1440980f303261062413c7b1104e1792880c62521ff1b4c71d50fd872a0c5418b80170bd609624c9cdcb1baa059409a89928d4f0b54351c6a30bd21a9a87dc22b00ca097a87cc0610c66097a87bc0dd0b89437e2e790de88e711cc2318580a1eb43d436b86d5211143d680e86d1203d43ce33c86c2a1e30eb4243c7630ec21802240c4870ad21202877c4050a9a189c21846798cf619e42e250ed8b3207aa875c59903d943a624b84fc8f2717442c087930b89439e0d181eaa1cb173c21f848f0a3e13da871c2b305f543863ac82b307760eaa86fc43f09f543763ac8786a1b7380c708827d1c310e9e2cd81ec83df07e41c741e583de15b40f243a5874e170c1d250d98d1e1a5430050d783e6434a86ac6910d2e1802869c3d321a306f410950cf8a2612aa866ce3d1c761b2470b40d3819e034c2e250cb8bf617a402a8258a19305dc18c50c7844e08f2862c04f020d) (ReplayFast.packedGroup 6 0xd34383871b0c0147560d2819d005d474e0fc91aea3a317243c351cf81d2081a8e6c48f0b89472e3428786a3931d0c3c651c78b2a07a28e2c5af0b620ea28e1c595232547060879184a37f027c049802ea37b10d42b151bb8e621ccc3004e098b4a38228dcc5950aa5433e86785a3041546de18183f0a36b062c0e851b3879a0faa8d8c1a30aa538f620684a8963f14dc2e24b1d8c7e198a556c0d3005d29365268e3d163e1e9458e8743155946be0c48208a35b020c8d5c1b7039d46a604181ce955b382455651a78c3e094a8d2c1f323470f7c8684b198b92154a526ca4d1631468635482faa33f3d447b5832f1e2946762c681d0a3371cbc3958600907720fc41d519987aa0faa71eca4d1c79465e3ae875b0c01465629b875b0dd5447e299911ea32714cc8c94a4d949a2ab28c9c5c70aa5293686b8a4ca32341bc1968fc4a31f14cc2a9454f8836153a8c6c3cd07d9462e0de8dd4a313122426c518781c2082a8c2c0e102c1460e3458770a30314cc2a7517f82ee0c528bec1b703a145ee0fc8208a2f307cc8bbc1b3042545be1e691688173110c2c040b7816e004c05c516b86ee0faa8b4c30307d94586360879ea2b707c410451558e021c3c89cc6b70d7a1802883c7030e221802877c7410ed543360c58e349cb73d441f48f389c7f0c248294e3d8f462c6271dc59b03d138de18481ee9c6b14bc2a14e238e8638224c5c52f0dda262a70ec7431c2f1c9c1ea878c9c1f06344c94e098e4e0f7c3c64ddd83fe1d2418483d9071d37561e781ff0425372e35180e90d16396a603c7490ed5264e297898b8b0a150a40dc6ff0e1218023f6c17f04111f963a1876a8fbb080c24c85c4847b011411e46478b8e106c2a846458c8e19142c047ab8462191c3d546a7856e1802154c2a91c6a04348ad8e1c899f00346ff810d099e3872352c8030fb10aa6154800d1bfe385c1408e228553043470e800d1bfe089c1548e0905c20bbc1768e0f1c7a37548af87f1107e1f7435242a9821a38740068dff099e1a9c707800d1bfe0aa43f787d91baa2104179898a8d4f043470e82e91c7a18dc8b087e510821f640868e1d001a37fc352c2a9099f0c8471142a9801a37fc1138239047600c40228041007a184430a8e371bba372c71d8e3f099a43ba086c00d1bfe089c7118e17050204348b791770fb221043f284cf1c121a9471a82a91c1e0b9c8aa8dd485531a9471a84cf1c1204348b791770fb22104711800d1bfe385c14082a90fde44e2352d16b099f133c71a810d22de45dc3ec88410fda00346ff822705c20bbc17691691c1d133e086916f22ee1f6c42187fb0fb221043f68e23001a37fc70b8281044e0fa418284cf1b9604d46ea82f105c638f4707866d22f5133e70b810d1c460fa48b7800d1bfe0a0411391770fb21f6c3f08841108620843f687fb10360c143528e0f099e37541788e3d219a19b436682af1c5a38e400182d50c321ce43c08e3f0d4e45e424e84cd23023772267c131021a45bc8bb87e11042206c3ec88410fda08d40068dff044e301c60480c71c5a0abc3358e3b05aa042424e84cf099a38dc4c98105004a034c374831c932700346ff8045021a08d400b804f062a377419c915d1c7d1a96086823505ca433433b80d1059a0b02086d1071c5a043471a8e17001a37fc71183e9070a0a041138c0718120e741cd86a522ee1f643ed884110861fb43fd913722860c146e58e3b0262441416a81088d4b385c0068dff1c460a041138c0718120c7c196832f1bba38fc4c9917d047a1f6442087ed226e450c1568dcb1c76199488282d50f0a1884352517d801a37fc6038c0922fd45de7168e23001a37fc70b828122ee45f28c0d15d1c6d04361ca8e2c8213042400a810ca2ff185c3088e371c76015c8ab90eea2fb00346ff8227047608e430a89931c7d45ee06082aea2f308d40bb8337063617dc26d5177801a37fc1138339066e38fc6ee8615008208fa8bac59b22e71cb439f51718f020f128b7ce23001a37fc196832f1bba38fc89fc235227d45a671e8dd522bf19b489e47ef80ca089c3f7825f0ba6176c11d912922791fbe11387e50fce210442187d90fde08ec2ea913ca28301bc2c0513f82ee0cfc888513d818e0aba89dc5970cc21cfa895c3ff094e1062894d11b0fb1448e410881aa23b44d43ec51058976133c2e2510182ee013c0d350ff8996171287ec443005d43261ff853d082d2c6e11a90c8932700346ff8031008a010471b8ddd0a9a05dc0d6498b9c7a0aa631b866d055120e605e813501d520b62c885808f63015c2a681ac8f5701dc134425d80ae43ba006ce2d1636003412e82970f61003612e91411c1e08bc006866b0cda38ec71e86250f56096402882f113151eae12e91411c1e00343368e3d1c4638b419a8e1d06aa43fa006ce2d1636097414b8e39001a18c471e8e17045e1eac178898b00a244023d5cb1b04ba0a5c71c83351c3a00343188e3d22b643fa333d1290fd900367168667066a003470e46679c46385c3d58e3507d238b4333915f16911eae12e8b1b052e38e470b82ef2209003658d825d052e38e48a08e0f04560d041a18ddd1c7e1b8c303882d0f561fb441182af001a1792416cb1b04ba0a5c71c860704d6199c41688390ca61bec2259122906b080c100802e8f8f0f841d247b19c7244ec70b44db8f02)) (q (ReplayFast.packedGroup 6 0x20761139108861708b4185425f8452097a157c22b055d0aae11582aa856308ac15842ad84560ab220ac3ff0829105e1ff841688330ffc20c423b844e08ea120c227048114fe297853e847f089c11f4239844e08e23d7c83f0f5d1f5641f87d48f7f20fc3df480d907e20323dbc8430f6d205642188148fb7210c3ed4811902220723e8c8210fa11f0641087c0901f20dc40747d7906e1f5a2f2c8410bc910f6420843c8f5321043d447cf90821f3a2f2c8230bc9207e41485e48f6f20942f2443d903e10f2008c7b700211ebe3d780108a9f16442e3854ea2ff08d48bf515d808645728afc22b22bd444611a9110a1d3173c8744259845e096212bc22f04ad10a62028428885f101421746eb8a6e1baa0bec53902f9094e117825284ab08bc12a4251845e0942134c23104d1155e29985568aa314cc2a845558a66155224dc409093510ae202842a885b101421644f78b9e13da224c40708910b0611982c089f3173c27c44f58b9e13d227dc5cf09f513f62e784fc8f3f17443cf4dff801a37fa18dc23506350c7611a831c863308d418c4315846a0c5218bc235062d46563989194a4b307040f352578c960a2c240910f1e314956095802e815f013405752538d461a2c7ac52518422493e2d184e0a48f49345ac848509061494205924716ad493621f85230909492e28491f902522d62924cb5716b2491e3459245891612a2921c1b71fa716340e94d61891e135a323c52508fd0d962a185930a66477452683651ac22d2438981a30c8e1554887834f1fa61cfc2bf90ed03d202a41104fd396ae2d7423784750d461444345810d210a0a1c7e94d61949a47742a183650b2614cc479831f0792490c6b087350e6e0dc47a8907720e249147758555221e48ea922c1dd03423884128828b1f69490e18f83c916ba164c29983711ea2075c3238b570d461a2c8394d61a3ba0c7c1e483650a86164c29988f3149a35845ac83711aca16043d58fe32486119c284906ea487164c39f90710e1e09cc1298fb49ac3173c21f85808aa71bb439f43658a86164c29991dd16ba2d542c5836516921c4c0d18553232615542d485af16ae102c887850d069e0d4c1e283951ac2458639f864b08ae10d45ac8ac51c4645845af524183d207942bf807b0e7e48fe325845e86cb47745ae83651ac31cb49128b5e86cb477418f83c916aa2d7452683711aca3d4447983650386076c5628e2103e648e48688e23169a0f2c5af875f0f3e1af435482690a2e194436e82771fc50d965aa8d611aca162c2a185930a66160456284330f5607cc0de90d11fc60d942b1523d8866145c328845ca4770cc41998fb4a47307cc91bc3d921a148d60f481ed033646fa913c46b0b01488e37b876aa3ef47749118a4c8a872d6c526854313f647be0c58e6d86f2477a2a1d1dd16b6150c2cb88f311ee20c40bf819316921e9c2e8872d1cda47dc376873f0caa196c8cb8ac5044207cc05490ed036215cc10983cb07b21e7c5a686b723dd47de2a191dd16ba2d6c2c28597106205fc736852f11e614fc2058ac5044207cc05490ed036215f40e182130422120c23f83cb021e192c32a84ff0a4a09a45ab82fd0d16489a736c59723ba29340f481e5036202a4562898f03e608441808119021e47dc7364831a45e2b1240bc831102d150e5ad8a4d16aa150c2cd923513f5150e2a18b5aa3eb1bdc8fa454396aa150c5269235810e062c1bc81cc8a872d542c391dd16ba293432885170a860f145a681f90e9208243b6876b02fe064c29e868b0dda2d2422f845716ae021421a8353131e2d6488785212139150e8ee8b550b0e145c52686510a861e9c2e8872d0ebe2b140f981bd04260f2c3cf86c116b210d410492338a7a115a914d229158a48c60bf922f83e60822913c6a90db1150e8ee8b5d16aa27ec2c38517149a194429785430a7e05fc205840d16ae489c2e8872d0ebe48a43b587710b4a1684342820b01c213545628221037a084c29083cb16b21e7c21a922d8d52137a915c61f0cc548a63af85d103ca07a403d81b1158a11740f98213086a0f2c8b08b58a44f2d743f28b5ea44b388c5625223931e0c04736c98f16ba2d5c35181090d1603a47365221831645ea90fc507240d469e11791a6a3cf0dd48f3521d85fe0e041f8521b82fe463a3aac7570eaa180290cc5b10b861e1a90bc17f22f5201e41f880686ff0dfc5a452158f561602909c74f07b61e32908c1f9241f0f74868478d8e4e1e32906c74f07b638da8c4c6d909be1a148c451b18b2a46c2905c0e10959482607f802e8a8314bc2a05207886a1172900c17f1633164c58c51dda3ba435c9005205845e0d2a901c40d08ad48068ee91fd83e647f28ffc193041147f68d187a116bd47ee3f681eaa3f3144428b850916ae2d548fbd0e516b1156e1a5855b069947d60c98e348f6b004441087b4a3631c648d851f38c3218028f8c1b303a146e629985c9237147be300830f0dd547b6297817f0a85156e02a825483ab18e436141cd83aa156c0e651eb8b4a08228f4c37b23cf0bfc1f84b198a662c622a7c5330a9d47962998646a3c7107426a51e18312477e0db919ca3bb1e845688ac523b629328adc17f22b5476e1ba919896331c2c58c51d986ea0faa8dac589236946c629985c92361436e7ee829321b5475e0c582088e3714cc8d84707a3aa) (q (ReplayFast.packedGroup 6 0x1edc418c17f106229823dbc7b722c329848fe8ac4a28715a42be81ea8f6f29842a181c90f6e029c1104b498e4e472247ac6af22851ede3db88f1826208823dbca610a8607245ae8b5b0b0a2b140f991f5169209ac94a8b550a2e14bc47a88f311e223dc2cd928d25a206c42bc82130796388c1ec8b5f169a1d7c3cf86a90d7a1b0435b8b59220e10d426f92bb22c2158c246864b081e1c8c39487b70dba1fec18252d38cba1802968c59b03d54b3e3159144a59b3dc479382731e314a36396928d07be2d7a965c57f03d913862af84e0a593140c932529596b6298494a8542a58f09240175295839202b42c2866113f605fc71a85410dda102c9215293958a4a161ec927983fe4342928c72b062d48fe0de9250a35b1abc27284e30abe46ae2d182109be31bb495d4dcb881615024fdd28521d907362bd84fc839307345ad8dcb0b9227ec53081c9131e14742c6870b0b2637c48c0840b23562d5c2a78b5501064a4a8d5c0e9253d372e4fd81c9131e14745ae8dcb235a2d5404181cd16b6171c2c68593235648fc2059180a35b07345ad854f23571bb453089fb24f249c26e5cb5d0392263c530929516ae04246e541cd93f61634530818b0392263c2a0840b1c6a1bb40e691ad16a907364fd81cd248601ec8d552c58b7e1e1a961c6a90f154b06029842ca57f1ba458d523fa47e4aea95ec5970cc24aee39f92b98e5a1e9a942c5970afa15fc24192850e7d4ade0c686f71c694ad63859180a56716fc26c52b18b221c3c2109180a55f038426c52ad8cc2197421652ab80ce02c2954c11924a14a9e00f81a6817301bc05c51ed8dda47b2952c7430f154a8e3258482a543013402384d4a53f081c2d184aaa53b1244300529b8b421e2a94cc2bd0755382670491a2a52f1b0427c529583920892949c59316321c2c0bf9181039e102c948c55f08b1486e376921a89e319e4278849aa51f10fc27b528d8e3e1cb48e48b5ea50b1bb4942528b8926134a944c04d08554a1e310869ea50b102c29f528389221712940c12909f149fe0948168a4fb06cc925c1f30421072692581c8a4f702ac2cb8661249949e60c58b5b0b8e37c2400c801060947062068540839327ec2c681c9238201ec0e781b3158947064fd81b7039247045625271a3d61daa8e0ca61043e07cc10891c1040d492634586daa39707cc8e580e1040d472e928810f02c107260e481cd13f623cc47b817f14c2062c0c48b5b1692164c58c8df10e2616b42d885c70aaa472c04a80a1015605540ad912506a60d3c1e28399061a037c01751cb93f6062c5ad9249039616348e581c8a49305fc4fd821f14c2062c5ad8b191be2171c924525380f61162924cb5724a62d720e4d24913f616348d589fb043e49c492481c8a4e7192c39f5249839a087c4fd9271039605fc6f680ab014249cc5ad859316322d745308df10312171c5a48b570e2615542168623249149de313842ca4e749dc93989fb0b1a46aa93bd27313f649c410f81c980f607245308ac502c707cc103821101c2043c0b15275886a1392939c9fb03162982938c21f1ea949be2ab912506a549b63da881e821b0434006834aa4d7187421652698d161b623e9c7a90fa520064158800a4cf01643158258a4cb122c26f51cb8b2607344fd817f031237c45a485c70e262d5c2aa840b23962d54892845f0c960a928e5c8f311ee148c3308b59054a122c8e552638dda1c2c8c18b5ca397164c39f857b0e5a1cbc24187a70816108458c85c909521d548ac91caa4c31cfc205864b08ad497e345925d895216843b6525ba302495e02b842ca48f0dfc0774df18b2605fc0c48df1231d490e2cb8661090615ec39f51f9896617128fbc5a304110dfe3d787c8839b47e452689fb06fe263c0408a610a8647dc1808de5039a02da8fcc37f04493f4e0bf919288d30de4921437f88d20dfc5aa8a4d0ca213fc4fd858f010e11742af83791fa537c63898b4888d30dfc5aa851714c20dfc52689fb16aa021c23485430b2647746f8873923f202d4024804d0aa947e639b85330b2601a40368581225717443d34df1949a0dfc5aa865114c247745ae85431be2171c5ab86a30d1642ea6f8ca4d06fe2d543288df0a23301240268550a21301b42c04df193f6163c526808714c247742a18593214a117c1e4840b0e264602234cb550a2e0aa2212c42523010dfe53091dd16ba150c2998593149a27ec10f837f09fe14945ab86a30d1632e43d3872d1be201ec23484791e8616047bc828f03623f4a6f8ca4d1be2442432586df051a3d62884cdf10b2629347bc924704fe110422182691e550dfe10f8a61221227ea0e6c59323ca153c0bf871306fe0732884c54323ba2d745269109225614448fc8b57029a4462895cb5d22562d5c35192498d163dca895c07b0b26171c8f2912b02fe3dc40e6828f1e7d44262c991090a2214245ab8b59083610fc23f51098b2629346f6910924ae1ce47aa854f051a2d5c34586dea48305fc2aa523580aa15528a5c6850ed9450e393878aa27b1bb489bc6850ed144ae2c9873908ea460288cc5c70836153c26a84d30c42124434f510989024934205841b2491440e2cd9240a1f30ffc88148438b2a48d2420c22b229520661928818907f08c488c423d8c2e08f241bc229227920a6307912a904b09fc87c4823845644da410c22b2285) (ReplayFast.packedGroup 6 0xc7c9df813917f6303c33582af0fe2203410e93c1838e0e0a9dfc3e7018e4ef6898866b1b192cee11082cf05a6090c127815d0202087c2ba85790ace07ac0d1931908fe36345ff8d851b0211442508b3aa7770b3c68c53b980ce04ba9dbc0c7226344c418253b5983a0b3c65153b3878244aa9d8c03d04714eae89482ae9ae34eac6b88d35050a33429d7c1bd07be0db29d6c32d1f994eae9d58d41051233229d5c281051e3382076c03f082a445407653a980ee01c427b53a7807a431a9d2c471224944c689882ae8f8720443e153a381820aba9d0c11904294e7e10c83faa73b1b9c18c5375808e05349ba4bc98a22142428b8bc8a73719c434e539980d207649c452b58b26172495a539788661aa427e539588ea1874026842ea72705d406a802ea723157c109538f8a121abc3c5855d09bd4e3632e873ea1071cfc0f58f7f809a187423a842c9ef7421480d86d321053d1633b8625058e1a82774cf7f1e8a1b4c7bd4e03858a01440854e019c063eec7c6827b1c01380e701826f050e382a701ce2504e23f9a6fbc5c90b964512013c019004e04126facdf7050a09e41488df49bef37dc14582731c0537de7748df6a717005c0834f29889610526f7cdef1e5209c478d5389809202d29c3c353270b05dc18e53838026007c0d4538180964dfe3128254a6fb03a40a542538c52094a9bdc13504214146056852a9dd309fc7c14ee3804a06b2762cee31dd23ecc1988ec49dd30cbc1968ee89dc7414477183331f454de602781aca6ef014c9bac0cd020d4dce0688106a6e3004420b536f856609629b6c231045e0a829b5c05500b21542156d11b05594da61e590d0a6cf168426f5363a3024d8c8c74f699eca1b347b45365a31e46040bb936380ae069a9b0c5af0b620eaa9afc2b305b14d761318648a6b714ac8f28528892f125c01751e58b2247929acc59109094d5e02780530aa14d560938160a57f0eac95f83a4a6a7098417a53518246049c017531580a24c529a7c5eb062d4d362df84d0a69715b42be8482a69306cc8da5347a4262c529a2c6f713254d0e35d8414a6830acc16e40e381ce038a99fc4eb0a514cf60238106a677140c99cc48b09c54cde15983a4a66b1abc3c8533384020c62998c6e906314cbe1d9930ea65b1a2c994532b81d2082a994c7490ed94c9e24d85c4a64b0c241ec9052a6471d743cf5321a2161f2298fc589256d4c760b981c4a63718a412c531980ae451223bc47708ce160298bc63d0c76160298ac62505a609625edcbdb16254c4e1ef8b8897b70f7c5ed5311818e0aaa987c3e1261b0acc1d5530b85660b5a984c2b307594c1e15d8600a26344c43fd53059c82373409f8e8aa6070f4c1f541d183f2082a0d7c18903a106ae0d7801703554bce04381cea5ab468c5b640e381d2038c20a80119022004295ec0510209467624f85a69b97035c0174b6382c61e945b18acd16c6372c4ec4e358e86488a6e5cb63257a4b540b1818b1c6a1bb42a0852f036e46740e78e6d149a1e8c6e58ad1158e1c9c2268562a5db0b943cf51638cee458a5b1c16316c61e8c9764b63a5aa4af40b18b6325e6280a5b1c1630f462d8a980c18b245d4bfe1ef917896c706cc0c5852f22f24674736835f149a158c71a8541039e1bb42268dcb16c54bf6187860083a30dcc0e852fb8812171297cc2bd005d4bde0428148a5eb192c36e52f39c464bc63d18a0496c72b1c5b18e2316c94ba63d192e8a5df18e430d8600a5ab058c3d292d4a41f07fc907465f8cb2197c30052ed96da382456652eb84c20a72974ca3925cf382453552e58c424b8e3388600a5ab4b5453452e18cfa18028d5c1192356138a96fc5a309594b76098821ca5b70afc1d552d9823208426e5c07b0396372c92152d7a226105296ac16314721e8c7118a6aa57b16142c68a00a577020423447e384821aee40887e28d6b1aec35a8600a52b188c216526383e6084a5aec4490b011386270821096b3189c2144b57837a08425aac49309b12b160e180b294c30464749498f8c3a0a9247bc0cd020923ce3af879e839310fc27a4163958a058c9188a6082c7058c58c81c8906302640e181e686cb168425641c990621e9c0e481630b2a23cc47b8a6106ca4a4c94a8b550a2e2d5c2a181e503d2263c05181b10afa0704562802f24962d6c0878b590d8243a25abcb5d14c24a545aa85170b1607240b18595257a2d5c3459263231e155495d85ad0816192c25784a908ae1b64074848b08661aa44c78b5909fa055c27a52bd94c207241b281630b2a464c39c8221039216548c987130e1e171c2a8842704b24aa605382a4a52b07241b281630b2a479495e926316ad4a4e04c81c325a14a3624585a6a4531cac375522580a610aa8fec57f03d1472e2e084d6a383189c2175161886a49926f8c58523812d7e217862309ad2d6e21a92a8969b4acc3c347b78eb20ee43c346698cd2169a2a1c0a703c9058e8b08ac5252a2d5428b87b716ba2d6c2c28543081a2d5c0b1898f0392166c9468a6116be05fc71a917b1be22d3432592290f4d2d7e0f9928d0392166c0f4922503624a4c5af90d124962d343af83cb02321e7c3608b5882c7058c5625103814e07b22a1c1c90a8214fc0bf86ed2205058e0e4859b14c2150c05381ed03ca06c40bf91cb02c614845ac51cb8392029c21a91ca8f6f)))) (q (q (ReplayFast.packedGroup 6 0x20349c24c6d846a15e42b380a703d60a740bb819f04c20c74406c5fd005d18ce2e78c89192a4ec43ed87fb060a04c409f86332772203260ac8ef2766002c0708c1505ad31761108ca6982b0acc60a4c5984c60a7a61dd3b30016038447782df18320d2a61bc3d50ba20f341e98aee98434c840754c198ba21dec3d34be58b6e16d42e8930907c923be5f28243049a08bc9d9800b01c216dc2da8c21075a0cec1868ca30b6e16cc2bc8567043e088460c81c703d604c40a980df005e23bc70488a498430acc5f24c198af2159c10f8221012607aa60bc0230c01305659385d116722acc9088a5097cb090c5f193b30ba20f946be4be38ba233842e88be315660f7459c4be38ba20f3c1e88abe93130f7c1ed8ae291df17442bc8567131227d447791bf03d523b603093be904b0f645cb480d826208845f24633826204d41108c42847719ac9d140cb818e0aba005d3b311da203418f8d390016032c01b82390fb244d411d882505be30ec6728633186d209640688ed1a72002c065831f006e08e43ec91350fb61fec11d82cd1049261e2da85d10b52261a412c5b50ba216a4412830507ce261e9dd87a6904b04e462982eb1b2108ee03d822705b20b5c11d8d9119ca0a844c3867119ca173c2e886c30c5e2f8c41286d71a0a131c646815d0a51261e672807b0b9e15d42b38c17130e04040a78151090a2f246584987930e305260bc131028a30562e780cd025e017433885d10d8618bc12f8d05098e4cfa11dc23b1b21032e0058d3911da203418f80cb05b20b5c3f78d90981f173c60a47ef8fde33946c447ef97fe173c11d8c0f0fde30560668c14981f173c263815b0a511fbe36b8d2318b21fbc682423b8ce2173c2e886430d85032e00588ed063e032c1668c3b19ca30dc305823b0fb244d4319c63305ca3082319c63304be01941758c168197002c0658d3897c7342460f8c5a8197173c2e88d8d1b221b4c33e86c30c723622005c8ed1a7230b400582cd01962f8c3648c19181d30e667e82e11af92f8e5f186c9181d2f8e0ad8be29833173c36486cd17c614ac23c8db298130fa46b240cb859a032c5f1c6cf0d9236ba065c31f006e08e43f087c12246034416680cb08962f8c604813102a2022c364805f18b930262e7852897c700dc2e7849d020213045f1808b0d92017402f8c0897c700dc2e7813917c608740e3808d0d920174604c12f18b92f8e65c8cab0c221052065c5cf18720404295400b863e23b469c8c2d1832203416c8be30fb21f8489a911b22461f040058d810c2e01140658c0918da11446c284c7187131b62e78415093a30e463681310272051462c80cd025e017403893bf1a0931b604586cf000e348c61ec66d055d30e62e78526981301ec2e785750ace112c23f84c70a5204c40ae81510116017c62140cb9b02011430b868501961b3c61c84c70202173c6918c090cda457c1578c5901764ee261cc5cf0d9e149c6918c090cda457c1578c59017630560a693b88197360422584151a3219b415780cb0d9e12b2005cbe300a61334311842d18721b340054be3863e08e460a823a8017188c02984cd085a30f43368431063e1f643ef911b0fae0abc05d800300162f8c0d1810702620c141f386cf043e32d47bf846f181130e618f86cd187a19b401b8c39225208e261cc31f006e08e43f087c10d9a30e461ecd2708de1b3c6914c398896014c15780bb000e022c5f8c131020d002e02984cd086210b429d800b17e211d4693400b855e02ec0058195038e041c098830507ce087c6514c158c2a182c30b8603006200dc0208d81099a10b45f1825d1b723dfc60a4be397c611d463e4c19844e1ff43fc910b223608f411c823b000600dc02086030baa182c30a861118320b341578d1f18da34bc266854d263130666408db297bb08e411d8615187a182c61b8617186600dc0208bdd187230629e1c7d9226a0b9c17082e9189633cc6a28da580ca4efa007c30b001e20aa674c5d115620f7c5964ce1964e2ac41eb8b2c9903303c6408dbf1b4a30e62a69394983f019412f42ad855a1f62476c80d183e30e467088ed19d2339416c93b3877a4eca672c6390b9e174433886c291db33949e186a90b9e0bec17b80cd00e223b409753c38ba233541db83e4a77f18dc12f4ce5877a3352670c80d19c233243698ce4a77b19b49db53b58d261802672c80d183e339416a8cd49873203460f82c919a930d6032863304bd23b60a78c88901b203416182c51859203640688ed18592cee0f98206930f173c284898691db2cec40693b50486093c126822f0b6e16cc2bc85a90ace0ef4168833506860d0410f8221187205f48c780a90126054c0af842f01be30d426b8c33005e12844764b3ba76a15e42b38b3b077a0d045944b3b901a30b2594c1eb043d20361678d39101a2ca494282cf048616dc2da85d1277a2cb41d583cb16754ef61ef8b3aa7771c343c34b3b837a085a594c2cf05a6090c2db85b50ba216a455f8b2915620eb41d5833d07961e1c9de4b2984864f12406d3bb059e4ed412185b70b6a20340ac8b3b277e4c3c59493c3278b074451b53c38b9e174408c8b41242229529dfc22127692ca62e78ab102322ca29decb4915792cee16782d3277e0882406d3bb018e0b3c16993b516760f9c4068131277920369da93bb16760f9c06382cf05a6) (ReplayFast.packedGroup 6 0x32d43d28ace996b0f2c5a449ff91ee0f2c61b800b0b9e17443d289ff15a22b2c567874314071abc3c749ff801623dc1e58c370f4a27fc8bc85cf0ba229a45358cb514c927fe2e785d113b228144ff8a03196b1d0c9c785a321a1324664a8c4319224ef465e4c9991ee0fdc61b48f78016315c5268c370c060fec65c8c99054a0a74118826111ee08645b1804f0b52159c39c865d0cc24604216840501f2475247bc00b18ae293461b83fb1972326414e804f054a18fc2e785b70b6a174408288f701a20eac17d86c30bee1ce465a4633827218ca65ccc3707f6002c62b8a4d06a632e40ac8cd98e720a9265cc35306921b9c61b83fb001616dc2da85790ace08740f58047020a009406883ab063932d69c2834a993307746824c5d8ef61a7a62bcc6117d230946b84c378c06002c0b1443180a6188c2184c1d812a4baa601c33b0751261e2bc85672205180e30189871945298e39393ae930f0f9c3018c030ace15dc39f898719ca36445318d3502ba36143678d388c0736bc3014c198d061802352c6a50615180e1f385d107ca180a601cc19130d2ca6028937e8c07353c53183e7063e30dc62e81c7183a0d041a281a31a3233645948c990c0604c46538159029e300c62b80371a5d180e30186170c2a18446d48dbf00a610c264ccce91a7531761f3821f18b9323630f805104a9317661b83e70ba2338260ec5790ace32d40f44c0982b20882594c3e718b9298e5318c091652310c60e8ca7194632341768c38991b327418f82e705e60bb46488cbd191a19b49d187f122164ec46448357066a32625ffd12927612ca669f8c0914c60f9c5948cfd18ad2ca61f38b2919fa34ea594c3e719720f9c00585790ace2ca410f81eb06823622594c3e70af2159c594800b17fe29341a0829d22560bc43c08d9f0d92366a69fcc0914c60f9c6298cb91a7e35f42db85b51b660cec6c04db39972002c6c4cbe9149a0bb414e4c099812002c6c48daf87ce17441dc87a69b1317446c48ad1079e2d4a6c4c3d707a22b0a6a7c3e71a9d36062e883e505ce0eb26b4c6e3061535961428a4c9a9f26246be4d4580be02246a0c7bf0fe134d61f382209a5f34bc11f4d1f86861cfa614c1ff22ed298e1f38d1f14c633f46144d278e720d3a617c61f185d34662e883e707c933f62e88d190f4d30a668f8d35185218941f38221001633f46a0804b1a4e09526a0c5770ace34fc1a3873e99fb35946148625045e0f9c0058c19185e34fc19d855b1a9e0a5c1ab8cfc9a7f15e42b38b289a6b347c6b2810f185a02f41f382210262002c18f85cf19aa34e401e8281149a4ec43f087cb01de127410f80a702ca0a943308526985f0a6c6174c5b8aee159c39f4c2f80960952614c3e7130d309614c8c5a94c7298c6178c2907d23092531c3e714c6302469a83b9131134d61f3912a94c70f9c6be8a632255349e053821e94c734ec09a822100160c7c3c0821f038e298c5ff8c031a4e4ec401b8d2f80be34bc3f04a639b36087c2d985a902be029c6ca84d723ba12945314d2f8f820222693c5790ace0ee410f81eb0682262466c4d2387a628e268fcc9507ce174464e8ca307d2329c8958d1987720f92684c5b70b6a4c3260bc2b7056a32ac60b82689a0b056410e4cf9856a00ba664c64304d12ffe69d8d69051a300a5fdc48b0e864e3a5fad39b05f52fa65fd8be919920a1c5fa4be9851a0a045f44bfb9a6a33441418bfa80174ecc5ff800a99e711e40594bff84d634e46b2828f051a09d46c48bff18b633f2674cd6905023362670c3e5194d331661082409973054c1104cb5844205640f54c3998723252655c5f504ce00ba640c63f04d131f6035806705f131b608c8c429313174461b88259312209457d4c6198c234d4664826f19e531866308cc5050233e2630c27504da334262dc63f189701ac1344c3b8cd60aba61ccc8d04ea32725f6cbed19e62fd41388cc897db2fb4136827717d12fb65f68283198923be06b88ee901f04cc319c05f0111002e61d93b300160384319880f05ae090c2da85b7261e30e46be4c3ba76618cc1fb8ca2901f203c15a86332766002c18f8c4b1876332469d93c3276130ee1f3831f18b60fdc61d4c5b8b9e33649d887db0ff6459c1828c57026204fc0978067180530ee1fd8c8905ce0b8417493b11886323461d8cbc9897203c9d98633058e35f417483f7192a32e43648cbc97bf16a42b3833b067a463a407c80f0ba2312c5ef83d9189718cc9d985b50b6e4c3c4078ce89873174467483d917bf0f6c55f480f87960ad49d9863304860fec477880f19a923be2e782e3053a054c9dc480f863e002c9d887db0ff61f7c40793b30c660fec12180e105be0ad42da85b7261e0f9c47782e517be0a9461c91671a6a35146a093c1043a057c3658d3e9873312c62d86cd18c12f7e18f93b10fb61fec3f087c10f9600f414c8c6d1872312c5ef813f060930e661c821c98db0a642bc856703d606640cf880d0e720d2a61cc0bd01c2173c0988165060a03bc5fa849d00be022c60ac44b0a4d23be14f8ce505f918ce9d9800b01c223bc31982d7182a0acc61b4c1591de4ecc00580e1063e0b5c60a82e905ce364466a8c5318724ec461dd11d1b4930569d98d7c9813302469c4633982a30ec47793b30016038418f82d705660ad4319822118da087a406c23504c2)) (q (ReplayFast.packedGroup 6 0x4652a11c49f1129155e8c785570b224492a10c5170a222eaaa0fc6232289507601b8611047d506e0bb941980aa06b2a0bc3bb266d505676681609323015c4c852778aa249dc8c754138b96040434d93dc9c030664700541185660bd2a07c1bd07a6085a9abc59903424d5aa06c3bb26151fb63f6918ea81707cc1055409832249b2a03c6cf1ea9501612682d6a80709dc4765401815605a29ffc2ff0db94ff653d818d15514fee11a82330749474638c91d0a7f3168c86953f78dda4fd69189192a7e70bec9f8c07104d14fbe311862123014fb602781a8a7d7090c9f4c2b3076e0b629f3cecd05ad4ef63768554a2830f648bb4b9da6a20582039c07322812e66033802e93731664292848493672e649de8b9c935f26e44d7840d136538061008e00a7cb00bc766812302c12d7e5af84d2a7c7028c0cf81e4a44b130491253e181263b340b353df8bda00ba9e3c3b7278d4f76247852109ad182e3058240a7b70bfc52b53d987c64f429ebc30b0bae09029eac9c3048627029e9c43508ad4f461db9336a6af108c88c935726d6016a8b0c0e102cd14062809160a79f0f0c7af53cd89220afc34153cb89d216029e4c2b305b54f1e15993608e2f188c21447058e2e1c1430052038a1e480a905c2d905ae1a1490553c1a24a4f0421646818d02126a9e2c2a707214f0e12782d8a1fb101c87e53c18c460b629dec40d17494ee608782f4a767122c44a48058fce201418547158e2a1a5c3c353af8a46437a03cc44700f14eb602891c0a7433ed482383271dd54e1e3228268a5a7179c9694cbd8bfa17e42048cbca59f0164967498f885610a4892804d131d4e1602a8256a4ff148c93f537f82fe4d9e1218352a6974e1c1a5532382ee0c6a990c22f04660b5a98cc2630c014c3e12182d6a61b090c16f526b88de49aa984c62504ad4b9e33b869ca5a717c434e528f88860274241508d85a61a8a844d01f21121b34846526f80a6451292cc5eb0bee1a72924c443090947f615c83aaa3bb1a1416e51c18c52095a88ec44709f9440e15982f6a1eb04b401750cd881a14fa860c4f909fa10fc29650bd8c4242ee9cd93230d3942e68c7859124dd42461178348a0eb092c1a9505787aa0f34577505185fe2932780d0c11e0214f485c4b6b95a22dac08c8996a063350c6d886cd1b753f2e16085e904b13dee20385350b013b3607b80fd005d380e2ca819b24b13806186817c9beb15942b981e682fb07040be4dbf8aca15cc0f44db98ad647f26d9ccab04d136be0e180789b53409c818853d1db1367e77b90910a7a426a44cc61d2289225629785a68123225444c802e811f023c00080909b370d4c1a486e70639364609590e89b13236446e802e9b0b04a4291928e9b0343d47bd41af836e06ba655c231195510f619893ac82e314c40b84401880210f2697c5d11a5d26463138990847b03447014227844e08f2414c03f105135f62c285409ae30c3c8ca4d4f860e0e4c15382dd066a0b6a69fc6af26ce1e3a69dc193245d34e61eb90d0892f13ec27c8447092d1b7e28b86de905b14cc41644f18a0e10d426f40d98b8a03642784d358a2612ba697c535080e166c68cc72d0b01341684983e920dd33f627e852699d304a427e4ce187c20fea66ac0a70cc5315e2928c56997b1d942e24cb983b21602658d0bb20761b2485e4c999d8a3bd41908ecc992b37d47004c91880a101c2cc848298db4d2c87545618ac2084a62dc503091612b262bc405080e02a42cc847e98a7164c2a84c43a0ae41d41908fca927b24fc49e840d129130b61db82430695303e28a924897bb0edc15982d9067a0e925b0c0e9159126462a6842e871b0edc159824f05ad0e2e1c685a507151fbe32b92d28b6f162486643a9986e0fec4c882190fde041400585b70b6a15e42b38b6117ba0ea419e833b03d630bc62d4bdd8ba22d4c8d28a5e96c3483c0ff85cf0ba22dac4cb83d9274127fe8d18b5293231fbc0828603001616dc2da85d116c62f7c1d4899116a627e497f8a5e9323483c2e88a0514d6257e1ec91788fdf30dc1fd800b0fde25c40828c370c0608645b18bdf0b6a16dc1d48ac30ba223de9098ad08fdf04c461b87ef11df08741fd47ef8016174456881050b6e16d42bb85790ace484c56183a9067a0cec0f58c2f0e7d041600585d112be2b449098c3711ee0fec005895f0fde041462b8a4d0b6e16d456183ab11de314c61681351a71257e3f7895f03e626444cac11916ad26464af800b0b9e17448d28b6a930f02b433082a492bf002c2e892e691ef1fbc098800b18ae293461b85790ace0fdc65c81ed015a257c65e8cb08fdf34e4082860318ae0c7c18287fd221633549d88bdc820b002c62b8a4d0af2159c47b83cb13fe041464c898703da303c3f783cb0b9e264456585a914c926462e88c6d15a232d4567495f8b9e257c285851916c1257e2e789950a0e26423f7c95f12e216a60f990d0820b16d40058c3713fe46c447b8c57149a16cc2bc85a90ace0fdc4c381e903da32f402780ad0212041426891c10f0d04164ff800b18ae293461b88f707ee32f465889ff0016315c52689870ace15e40f4804f020a03440f68c0f00f6180c18f8c89192a310c3f7813d192132f62e785790ace261c82881ec997332e41e5800b1c12173c2e88a05132e2dac0d98119042d32e600585d115a2) (q (ReplayFast.packedGroup 6 0x130493555658c3a4b0237ec7670df9031e11580c700be1ea2ab1c385063955862ca9180a193010c8644d6982de35a2aafc53d103220a2aaec04d2529556e39583188d471e043514a2b894e14f45155559889602c21cec39d066a1ba418d555786864c6aaaac0a7074d554e88785548ac30f5c2b055518c2e105c35dc6bb044d3c867908f0f04e23792a16c17f2859553e053816099e334cc698835719e1553636486d31b694a6e94d84f0aa97062c2a040c5817a0314a9f41b580be06d40e7554984864c2aaa3c71328c555161de83faaa8707cc9955541803a041aa9fc18b040d54ae330952aaa7b1cb489d553b8b92171269cc1f31a7153f638694fcaa73028c0f555378e261c6aa9ac3a5075608049ce5533a62e198aa98c31d069d54be05381eaa2a301a40369150aa5b070471d40ff8b8216c4292841f01fe134a5a6c5cb0d362d32a95c59709094e162609376a1f718a49c24837867645fa12fc6370cda097a2edd135223643ec2ed88369c7354ac7c5827f1c7154ae11b828b1c7154a630c869caa4f51c458d86e90b89549605690eaaa4707040cc8e3aaa43443c8c0551f854a0a8c12482612531547609981ceaa3714a42a7852a819f033c08355198642419aa8bc23504660ebaa8acad7081a2b72a89c5370635544625486c508ad543e3648770aa1b1e7417c4e519ca204cc6f2550ba22a03caa84c1c32211541e33593ab103933163088cc4aa0b08c411982f8955b070455655038c764c5c23995018b2610ba3f1c0450fc6105291dd23b1dd553fea7f8325065e3e92a7fcfb50652411a91dd23b20ed53f62e5869b0f6d53ee30084870e060c3c91449a7a4ca15743c5497d92d2269c3d1897ca9f3179c31f94f78e3a1cfaa7ac2a705b953ce3a781ff07ba0e3a0f7c74903dd26ee1fa901892fb26ec704897ca9e30f548b554ef86ee0fc24b4c97d21ae25a2a76cc0702fe0c1c376834ea9d7090c3f7829ea9d34a0c30054e785ba0d0416d54e58386026c87554e38f6a1fd2a1ac58d035d49de2c584352869446688c9276a2db03ec081802e9cb7396c7af46a5a2da20da2eac5d50bbe1a941204c198a6a14dc2dc85bb1831538675b8f6b06623d42a6fd0570f3d537630e842e819719ac0654821a23620823d9c53d0f664322652cca7194a1602a6dcf5f070e3cc29ebc7f12216201c9eb526f8c3a49baa6cc66b0561535e31f94d58f5609a403a8580a9a70f849e854d1858e30ba792cf151e7209b479254cf826e3942a66c16f0329532e30a8333008208faa64c015056a095212fc25f000e0aba9abc377236545f61bb917ca51702a42cc85c708364794292935708fe066c87e80f925152b160f48ac503c932361678c8c867f0cfc58d54c7892a13f2a62d41f0905530e0ba8204a9530f84a5454a38d5e528a5abc1f316ad53061178231053952fe8a782570c3e120a10ac1f3042952f610c80a903c952c624585030d1612b2a57d4af29611f0e3048453011e1f0c20a54bba6120b7412853df845e4f7c12b54b9809652de30f8256a96b14e429981aca9671b9c18b5385868e4e1282cc29f18070d04601471b8b2a1c6a7e6d0591f9a0c8483b54a198a61c727e5c33505860e64a50831b004a3f2a7ddcf991f7609e47c354b19e1e3c4c1478f1a9d8f3b1c1958fc0a95f52bc14282811ead52be7a082891e6d52b63228b5c86d71c9c1b554ab87764d02a54c3b307f5529e0ba81a6a94b14cc29b871ca9471394271855d2535510e2859442a943005c00a839905860b042fb831aa1f3183c25390f89d2b1abc74a549f825a519a4fdc1db03ae27ea82bc65b0caa465a212c70f0b26109260bc3d320ad14fe2c2853e845b08c460b400f845a003a87cc03f21f120360bb880ca93b1244341549b867a5266373871ca5870c04328814908ba043c219855d258613f2a4bc3d70d5e1582a4ac72d0f1d524e39694918d821e3aa20c1190a16085c1e5879f0d525102a47c36f07d5085e2858216a91b1954220847ca9171afc27e4b5b8a162d6aa44c36f2605521e354878f87c623ca2b0c78f0f2216942b054858d52513aa41c6290e39520632886dea8ff0b7498482d6a8fb11146c8547b84c60a8aa3cc6210e3951de3b087630fde121c397873ea8eb102420284d8a8e71d0c3b64e479c8e04fc74f54718a7214dc18c546f8d82513aa36c64d24d9478e29291e2a8d70ddc9815469857a037aa33c48f223950ce28b9432a8cb1fbc15254638b26464aa30c08708d1517e21f851f0909517615382faa49f1bbc379881e842f046410b82150abe493a99dc10f2675516e942899ea8b3124c06f52fb8a6a4beaa2bc1dd0545515628b851d1345514e26c84d5091e14aa848c2352121514604d90eca89f04a4290848f09f1513634d8786a58b135426b854d2589512e29c8537063936be1308daea89302b487651cd8b9e4732a23c50b023213862d285a109c1109e2138550a88b111432451ad823246b225dc4c7097613d287ac12b21e9510e08c9441a35650fe2af84e4a87b0c040428e18a877021422e5439891e147c0e44b1f8c02121c58f543782fe2ceaa1ac50708b138e671c8fd104e23fc2a19c50917592ab62b981c3155950c609482faa59715ac9655299906a4a64017542f8d5e2a3aa16c0e1041d50ae00c802b034d50a61e09366a84f0bc41515425a6ca) (ReplayFast.packedGroup 6 0x4bc448814b0a160d642fc85ed0d3a213c3d3872d10aa3aa45b7885791961a2c46e48558232232c46e88c50f1e0c0c3548c0e90a714a40118029025e22440a585f90bea1e943d186c310a6046446588e117f62372429c5ed0bf21a742858ea91d561b2474f484f8bda17e434e8915122e22f408c868b1d510ff62cb84828297224442a85030bf217b4294814b10ae1a743458bfb10b21e8c1108f72829722443d0885902961e94429414b8d5e158442540b191220ff4058884b0296215c4278853292e1e8442c484f87fa052c3d2885682970ff40a5885310960f4c2d4884682970ff442587a31c462162058c89107fa02c442e8c65029604644278b571141213e704814b87fa213c42e8c651122142c47086af0442052c6eb88c68297564445283010dba1b6c3258685192201ec0a580e128ea22b42d785b1265d31963d1822090bb2244427885d023232644638c650a1632b42c584351bae238469783e303623db42b1835f1ea9375e393929a9933224442e81190046142c2fc85f52b22229413483011932238436186af1e5a1b7413e8f5a99331e8c4628375236d31961fe852a96df1d7ca20485d90ba008c1fe8029025e22442858e930bea14acac882691d12085c1ad8e8c90bb008c1fe8029025e22442858e9310ba1e8c462852b2b2246dc1ba88a490bb008c1fe8029025e238444885f90bea1b0c74a40b18162224442e8861111707cc4ca40b1909e0ff4448801b005a00a4011812f0c9e08740d480b10b2e222c43a88d503163b046328fc09117101400d802d0052008c08c91ab0366085c96c8e911d0e1aa41e581f3012214f43578e9711421cd447940b1803600b40d4821d004602c45b781b325b22d6c0f9888a96df231c43a88d50106375a427c89106b20ff4427850b16de172c64c891d235a22f264cc7890ba21cb43a9944119312dbe442944716de16bc47a891d0e5a510445e4b6f96de511ea2388bc96df245c5b781f311795526376817f24e1375e0c58dd6a3ef47dc278529b8d5e4a6a1fec3fd06b22214aa4891321ae22f2aa4c35907fa22141ac95490f462472acac3cb24c555268d288bc9d83238444885f90bea1b0c760515b8ca2481a762c727118a21161ea933487fb0ff44228ec51c122282762c84503e60ff42fc85f50d86468c69fc1f3037a492c08790d107960bec15988fa908b0ff444888e10e4e21144628c570d5e4a9262bc7a511b921161ea884518ae231c21a85071a7d0ff620284090a6a17443d1875f0f420ff443a88dd118a211462b88c70b163b1446a85c70b06456c2e24ec5a3ea22d4aa483751d8955261f882ff1d8b22b44528941820221ee1db9548908b21d4430864f036e0ddc8da88d48c9f101400d802d0b26171c8c089410b07171c62943fd8f460ff444490d303e23b1443d43fd8f46224439685d10b520ff47bd85830b26165c86b892110d224cc0de84350a5e46d41af856287fb1e8c44885090e5a1e3c3548131080a10246978c570362435c4228921086a162c278859d0ac6058c39181011d8a16c48c484d90c9e1a141fe4ec585660f8c3af85d1081217f429a802d0b8a4f1c76255938b1a45f2a88c1010d3652aa97dcf49064e3c4a8d5c1b30a1646aa762c319075d2dbe202840904162dbc3b64c9999322382530c5c9080a006c0168ec50aa114162828a60a19b0f2caa24ec59d8a4602763c5090b1610d4245840d2a221402762c719034d32663a992fa90031614866464d99323b1419283291d8d0ff64488507086a10141fe86a909e2462436d848d0ca219344004fcda9fe3f32ac8c0ad0cc23242ac7c32d1e915636202801b005a00a401188d5256a36221acd21306b2449c3d1928511c1449e94288c49f831cb47bd4a038e9207448bd876d007603041e8c0ef224e30ea1acc8912b1a0d648c588dd07a21e8447043d187a2280a1acd18b06b2484c47043599a5e06c43968749080a37541e6876d180e0fb41f586ed06de0dd445a88a51f8244ec46a88c70d9214bc2c2843509e2158c2d18359071d56369ab918b10c1280e3a78a029d831abc760557d86120f3482449418e26069a495c18b22f923362c9957c912323344a0892b21ae2242ac5c7131f8155d61de930c9f831654aba4c999d8a326419183271f8152e614d94b89283224446687a3234a2502ac4c58723e9561e2dd85b50b01487e2c5921eab0b17248c047d182ba0422000c7cb0fa203bc000811e8df31b8c404883d1ad21be41c287670789560e0c49270a93718a4a4d558181c20b726e2c1351b8955fe1a191c0a38f068c8e3520586e6062475a455ba40a156a415c2290c6e20aa9a7d34f04ad3e266fe82771f11528e2e591cca1fb1424a51441f890a120420f90fc84df09bc80e4acfa3aa551a534ca69159d55f63898554a55f0f9c3d34b6f8d0a4aba534ca69234a435c5b7957b8f46058aabcc36f236d55de074820ea6fb144c9be557583461552ab9c17f0a862932ab8c1a32a8d55be1be818d23e146a62c791a8a6374dac98d54ad846208bc14f4fe9a25e52b27efcfe91f0e0ca47ef433f8dce0cfa7f2d56f20363f941368fb8aadf55bc7ce82751f1555be13782811fb537ee7088e0504da37eaab6c0cd21893dee011802d038a3deaab5cfe7050a3f5aab4c52509ad4bee014802d040a4bea71fc3cd1c7d25a61818968aacf))))) (q (q (q (ReplayFast.packedGroup 6 0x34a43648d2b05e218cc62440bf97de00dc744828104721f843e08d1b19de27ac2b9856502fe072c0f58ec11a3a114469080bf027231241788d2b0fa21b2469447d185aa131c3e840bf88a234840ae8951077a086a003cd1105023a2468d8cef0a66308c01e82390fc21f6c3e587c10ff635946b48bef027e3a4422580bf1a3a1874a6e842900ae127463580ef0396001c04440bf807a3a2411c87e10f821f2c3ef883d0fae27ac30b80bf03960224003800901de10340ca40bf88a231ac74a8345066e34b468986e30df6103407780bf04113a4609f808f06ee0c126b4c63f184608dc2998299272a293468e82db0c32198c2258479008a128c6904d65984600f47448d11050208e43f087c10f9634946b483f91aca3a1c6358e911a3a3ba477e8045089e34840af82209dfb12742518d2102be14b2774cd1d1a4a00f411c87e12246112c3668045165234ac24e84a71a5a34a4762c7850c424e6a748cd1b19de01ac11885bd0b7214d429c804d005e3a4406f4e9f809a14cc217862313ed35966928d11184600f411b853317de0a9409f8d650112023c16d80070896114c0778d1d093a1c5a6b4cd251a2227ac2b885651ad22fbc0e58c6b068a1cfa6b4c1c71846346c67782310b7a16e429a85330a7201ac7628d691a3a013401780df02a64aac4be8471028634826b4cc230502346c67785331ad2113c690815f12fa04d474f4ec59d0e31ac01e8e89050208e43f087cb1a3633bc0c588391d3f3124748c6cd05e234aa4f5c9eb17de346c6778c251a2234947548e2913ef1b4c69449eb9d2231ac7448d1b19de08c429b85350a6615cc2b2807b050e072c0f589eb141a3a7c69694cb0a7a1f8468e87c11d5218fc30e8d111d8218047628c23027e023c4fb844b0d26263a762c23705b627da760c53300a65374ab3844b1d5734840a2808e9d5315c42b2873e9d3f3a242b28e910ae601ec0f58c6b03960a1c4f580411a3633bc11b8e291a5250743f087c11d3e312402f80890272344274fc07b046216ec2dc82f10d0614dc29a94649d233a2429981ab038e15cc2b28539035a01240f68bef050e015c68e86171d2e308c01e823f0fc21f043e5880f189214cc688813f0112023c003845101de34842068e909d2f013ca5a4e298f0a38a268dcd1b06ae344c29b8539063a0e5468b4e878a6614e40248e869d2b348429980eb01ea02f46f88c491d23055c4be4e8d8b7214cc2d58b5f0855346e1ad8d1a9d130c7c19094711a252e6602385350a7203345cc4e8783ba06a273bc5330a724fb273acc7703963002739cc7503962ff2727cc6f03962fca726d12521f64602725c32f2a3138a631094a49c4b12946d14e19887a0e5432644ef8b9e15bc27785c49c2339d47088e76887b48ec21e8ec9065e3bf2708c4a11ce5382e22592949c0b19b44769133055d37ee3d387390f0d377e0bb81a8998b3c5c78783e91e25248601e8cc48f8700e43e14045808a2482407c033101d36be04c8dae9ad30114aa84d3f8432553a65ec5892a95106630b8418995b0b1c8b14c99865635a2648c15127092ca630990c88d030b4c59440dd81ba1a02212c5c70849038e1ff80e298cb17249624c578a6a32f2607c34100aa069a20cc0450831144e28486dc828f144c0a34b6f86060fba494ca0f031629ea490c6172686089a48bc053086213349ac9294914b3c8448a88a51e19245613b82751bf5109e2e3842691d723ac48a8f9d04f23f4248ac27304da40ea475cff11fb60a147c548a585023c8a3d9c6130f6509f613e88a521b60a3c1468e0a914b09f47028fd705223f9a13ec27d114a09dc13c8e24914b09f4708827f203909f613a827d04f63862144c73904df0a241378fbb04ea09f47cf4289914a55ac14082891fb922967c38f83051e3e32137c26d04e609ba44ed05f1e060c8c84348959c52377c1918e1e91233dcc2538f6e911f09241a748699c9a393c1928e4a90bb3ba442bc8570d921b347bc48579e861b147a04855864e563a2e9d0c70ba6307a429c7cf0f89213e2258448905f029c968437fa65a280a03fc0ef00fe0dfa329c0bd023a491a2fcc1ad005e070c421450581ce0644103435984860a720a5d1a10f1502c68c083470aa100a601480b102960d642828e09127d14163d1892921ae223a1acc0b10052052c1ac85050bf21e8c48990d303e622122fcc0b10052141439688910a06052c0988405080e1e8c3d0878f0d5217e4345882f0b36140432989210db202a4951482f8d16140c0988405080e140436d86d90c964b242af85590ca621a44908597090601ec05581d3051e23aa329c68b0a061b6424584a90c1252c401f92c9086e156499c811b0db6140417f8653105e1eb440a80eb082e07cc44a91f523d61dc43a287b28bf31e8c49b90d7113917d6704893a8a1702a48764505829638244508359123a17e42fa86c31a7d052e44888cb02961e8c4708bfb18ad052e1ac88bd1122052c762949511c1052e2fc85f51122232c35486c30ba21cb43d088570a0610142038501118e1b642cb864b1ef602a42414029816222440a5850b080a101c2948853109e1d9c014811911962314ac687a106063b1c47088c70d5e165c97a847c8053213c4298529004600a409788910296142c2fc85f50f421b0c75586af11c224fc1108504909f214c29480230052) (ReplayFast.packedGroup 6 0x442c3fb866d054e0c7c11f8c75000a31ec14786312762319c1a18c850c0e1b8c00740058f7e201c183831f0a661ce4642834f00fa1b8c63c830b22424e541ba8377000a0024225808d17c108fe0608c3d0fe2201c885830704560c7c01d816f19320c2c1ab83750bae178c11f87af00ba1b343eb8d2719bd1f5e37e8d87068636da37ec6fd052e090c1248cfb2aae343a37eca4d1902093467d957f1a1d105e03e8417052e34dc19a8cf0882f01f437e861f082e1f5c12a80550aca15cc0f585331a6631bc727910c8faf0b4469b44178dfa01f407085ab081616e426c85330ae6159420b81eb18de34cc6a18e4f1455105e37e807d082e0384a7344178c3e15cc2b2825500aa07ac12c8c6f07a303842d5840b0b721364299853d14022d9c0e584a71ae5096607085ab081616e426c8533181a105c5f0407d8dfa102c070861f0b7214cc2d5807d09b21f5c1e88c0d094e096412a8b6700aa14f45f04259981a129c070800701820b74a73833517c209645fb43d181c2001c29985730aca04fc41582dd29ce0cd40f589f1051a0f4463f853d039627ca1e8c03f01820f424f8c0c11ae631cc6a484a704b314f412c482b81c216ac20585b909b214cc12a8a4d00aa0a3463984171ae51f5e03e80070dfa00fc060861f04861f5c09f882b1ae60f4625383d09057187c37e807d04861f5c29985730aca20ac0bf853d039607ac500482b800e187c14b82430fae09ac309803f07fe08bc29b8535105618e4300866513e231a48ac8cfa93e304fc0608061274644c43f887bf06ee02223ebc0e10b56102c2dc84d90a6630342538b670a7a2f848ac8bfc80fb001c37e861307fe030411785330ae6159405f807d04d60a5c12187d7105605fc29e81eb14020ddc5b1482b852e09ac00380c110560d046418be11c0a31a2415c29704d6001c0608d8f0cda30f43fb89f117c22fac19d882b0dc62fda4f8c0c11c0a33ea3ebcbf91aea381467b407d845e02fc00386fd00fa20a46b186fd045e02fc003807d105227c45fe813f007e03046c78c3d1c0a1fc467d87bf0c7e20fc3eb844b011527c61468bfc90530d041688c7317c20a34526407d807e0ffc06085330ae615940bf853d03d620a419a82d11402293403e838116c501f61158bf91a9235d403e816f29c630f2414c17f0aca15cc0f585331ac62ff4739828d13e51bf6309800701820c7c117829b13e220a405f8bef0a7a308c24e84a31b1e360c61e84790fae1fc4969883b0df9308e060915d1026446c61e8d8e97df20a44f8861307fe2fbc251829b000e03041158c230cda30f43f88c751b060cec23c8d4d0fae1b8c317882698d70bb406f4c23845e02fc6c74bef905227c414d803f000e030411780bf0c260ffc30f822b18ea363c19d866d1a9a0abc37187f12226209c20a862f167b112c331482993e2001c4148d6318ea0cec6a68c2506ae33ea414cd8b0a7a030441488131417446c61d49f1853630bc20580e10b7214cc2d58341066a0b441de84d9184a27c46a48d5918e233d469884a70a7a09d459e49f1984a27c429e8c7306ae31a24f8c0e10b56102c2dc84d90536001c060853313e22cf45db825905fe31ba4f8c4a3094e36b46b9847913e227de1ab8d0a93e30a6c40cc61f16390966309915d1026206488d8c3b1ae5001e2998007198e345c12c89f1185e52e49ca82cf05a20d0c1a083351a3a308c6948d2d1a2a31ac68986132abd27c60038cc71a2e1f0c75447d18ae21cfa3e1c5370a6618a41a1877d0e39096668a8bef1a2e001c66385730aca323463581eb0396096469289f10f86308c02882cf1a421f44aab8a0b066234b23e1c9f104b234940038cc71a2e34443e1926705a227da3e1cd1117de04fc4f882591a4a001c6638d17191a31ac0e585650ae607ac146856f1a3a120c3e18453094e282c69483311c5234b24f8c259000e331c68b856513d715c468f425997de001c6638d17191a31ac0e585650ae607ac688828d045e16e429b85350a6616ac30f825913d60a5c31f89f30c0227c41a18d2d0a7a34749679121221e11bc34984d693e3308c68b8007198e16e42d591a7229e0b4468e84d91a52129c4f84c8d8a6614e402a8341035927ae68d8cee84b3001c663861f1a2e01441678c8d04b20a5c19a89eb19dd34ae0c58a189a4314cc2b785650906121426092ce991f14cc29c94189893112c89049eb86ae344a4a8c6290e7d20f6026941e8fbf056c16d47d78c32198a05fc639017d1f4629987d6882f14f42538b66800f34540038d16817f14dc29a861925c5001e6478d11000e02fc0ac8d1b19de011c03582810a661f4420b8d2505324e5452680b31a3a0b5423c80451a5212846904417882e1b5c69047d19a3633bc035804702b2112c05982991a4a3a7c68e844f1a42105e3e889f6817f001c688853317de02fc69284170faf112c22984551a3a48946904417806e3a2414082390fc21f0468d8cef0d9a18cc69582f1189102fe5f7803705023a2468d8cef046214d429c82390fc2448c3e080bf0c66312403880cd005e013c635841703963aaa20bc5350a7208c403880cd005e013c635863f0fa234a43088c9105e2347460c84170c3614f4696463380be04e404540bf97de00dc744828104721f843e08d1b19de14cc22580bf18d639dc02781c729ba34742288d210fa2)) (q (ReplayFast.packedGroup 6 0x14cc9ca84711aae1b5c6aa400f828604fc6aa847117ed002600280c1063e14cc2b9800f00ba01f419a83431ab631c467a8d491aba19b461e803b0c6e09d43f88e050d4a1fa43ea8bf7189a0d6c9df8d510012325c1f981530436071c0ca853d1aa644849ca94490c5e293203ec0051a9a0174007833d01820a9c2998cfb1b1e364c6b18275011a38146c38bfd00fa4e546bf416f9aee14f46b5405d801e001418f822b02de334c007831f000a08ac0b7805d04da33ea02ec31f018214dc29c93b100ba1f62115c0c11ab633d46658c3d04da2ffa0b7c31f0a6e14e40b78ccf19860d6c1c48cd682df00f40b787d90bae177c11c416f818214dc29c805da236558c155400f800a030418f800f18ea31c46418c73066a30f41158c66801f001402e80c1063e003c0b785e3067237046bb85e119d5178e0608d8f1ac6334c2f0cc3d045744a42eb416f867a0cd46c9400f800a017411882a70a6e14d4299816f001e0cd46c3863f052e187c03e8c190c0235fc9678693221d003e002816f0dda00ec02e80c1063e0d4c1158c3d0fe2442c2f0800f199d17862ea831f0a6e14e42eb8c8719ae0fa42ec83b7063917661fc81628bab14dc29c8389872a0c72115c231018214dc29a8d7519ce36d42eb863f0fb2446c15786650cd6180430c8dba82df1bb42b8856524e502363668d8e80bb0304153831f1ab6353461e87f1221635242eb8ccb00ba1b346ab405d86863574118863f052e187c03e8c191aa60b44887400f8c2a0902002c005001e08dc18380c1063e31cc1a785d70fb2446c61e8c8306ae31a41188643047e30ec63f4005801e00f4060822b063e05bc0468005187a1fc43fa910b04720904135828504da17643da805d19ee32046b74005811a003c00285d51aea0e1c1c48d6705e6313a1c4c3890bbf09b467b4389863e4ec43ed87fb0711175604685de871346cc8b3408d801e00f411b8005070e0c1c060831f0bae0d241a787d90fc2446c3e58c3d011a30ec157866507120bbc65d8dbb07e618843c2869d093a23c40774389846236746cc8643047f14dc29a92e4811b030461e8c3b06ae343467f8d0b0c421e14046813505e6311a046c0c101de12749cd400f811a003c11f8357198508fe0078c6700760234183834f000a0e1c66b80c1063e14cc1778ce7187a1fc43fa87bf0faa1f2c11f8be7027e0a340e5808f01de5334225849d081a2d6466d423f8076030461e87f50f96321c11886ed070e335c6698389054e03842de85b90a6a14cc29c806b05da037c622802f026a20e402680ef19b6127425384a319c633743c2815f0ede25f44d785b7014a255a007c005070e178c11f85e1011a178c11f8005070e0c7c1a186310dc60304153822b01c2003c02e806b05de31dc6008e75007605bc146880f0f76446c2ea87a88dc704d41c38385018214cc6418d9d1b8200ec37186f9055e1fc43fa883b0f9603bc24e92cf1b4e184c29e86fa8df319ac6dd82d107ea45c2318c5e3047e00141c3863105e20bb46ce4631870e317c1778c54847f02342f18357045e15c42b28d0d047e1bb431882b11a1518c615385330daa1b4c6818d0700fa340423791208bc70234002838701820c7c61e87f10fe61f542f1835718d208fc67d8cff0076322c1f986310d92342a318c2d102c60ddc3c086f9299a1bcc534462f849e1aa411782a70ade15c4324860705a230622f1c0c1187a1fd43548005070e178c127824d0c6218fc3174631845e0304153822b01c216f42dc85370a6a14cc29c860118321a4c168941f18ea35ec6bf803b02de0ffc3da805d18d600ba2f1c631018230f43fa87f10cda0a9c526910f051e0a342f18c2f17fa30141a184171825178e060822b18f6361c6d0803b02de0d0c2f18db68c630a5c317cea90686181e3668d86811b0304115808d199e177c3368c3d0fe21fd46398d63007605bc1a18d770c0e0a5c3668d6e8c0f178c6b5910f05a21b246b945e38dc60ffc30987b5104e18bc41f45e19af60bbc6c745df800a0e1c6b382ef1ae917562f082ae86171b3466f408d999e00141c38385045e03042b885651ac633dc6b38343011a30ec61e8d731aea0ac605f873e811b358c3f887e919360fcc1f2879d1aea500c5fc86cd0d9235bc6b982d1185d001606080050562333c6398d63068602346bb42b1800a030418f803d056205bc63942b18baa4f5c158400f846216f42dc85350a72190c178826901be4b1a002c0c1054e08ac070831f0b7a16e429a8539000a181c3ec85d70c6200ec0b7800f19320c2c2f185df06ae0d5415887f10f5e017411f82310c860bc413480df05de00bc1248cd68c6300141ab835518d20bbc63b4607a2360aaa002c00501820c7c6418d8f02de181c67385d70fb2446c40182b10bbe0c2a303c0c106863704046cc99001f20243f982aa800b030415380e1063e16e429985ab187a1fc488d910b0ff20014007808d18ea175c6338343190a01f41ab8c7918d24b3c890939508de0a5c41484d68baf00f41408238811b201c88580c104560c7c01d816f19320c2c1ab83550bae178c12087af00ba02341358c81047f33ec6878343198502368b386fd188a330c1768cd6801f030461e86cd0fe2201c885831f001e31ec6c38db7007605bc1a1830b19be175c14090c6801f32643668c7a800b030461e87f1100e) (q (ReplayFast.packedGroup 6 0x18841a9425982de1ce41a9425588e24a22120c16f008a339c185816f0482011412c424182de00140038cd30c3219dc16584da84372d041ef8ab882df086c0b780450c0e363a11fcc7f1b7a14f46d1421b8aca27ac0b7c0c7008a001400380e10b7214dc2b985ab0aca086c15884d9047e0b0c7e58343185e07ac1208a4d052e05bc3648c8282df05bc6a98d6b06ae34020b7c533094e2d9c4fe853d02de072c60942418aca15cc0f580e1056214cc63f8c0d1b4635646de8d730a7a072c4f9829713ed08fe10d823b808a362c3648d8e843700140038f45093a32b4120863f29a2031c02285330f021dec67d8bfd18ea363c6c9813f0066500c03087e70fd620543e0915d0475031e002800704d6031c13a8277047e0954163821a84ab031c1368275199d08fe063826d008a0964063827904ee09d4002800717f2358c1618c2f1add086e9c08bf8818f031c10d8d0b008a1b24686421b8436031c1358005000e19dc163862504aa00541608cad077233ea10dc0c719860a0467b40c7808a001400380c7047e18fc10d83390506309460886c918190ce631f821b04b3339c3648ce2843708cc29b8535043508fe0638045047e0a041428d6e847f0c2c67340c784d608fc6258005000e08fc120826b0672031c5fe8c130586443c12c8c04818f0ce40028007047e0904063826b0ae615941468d630586443c6bb81eb07a235aa19cc34317fa0a346b142b18b7214cc2d592cf224211bc26b4241846614dc29a86770c4a180211fc63f047e0a341488d6e847f18fc11f8c0b051e2fe211fc5e704d6001400382330a6a14e4025806b19f20952063c31f000a001c11f804504d6031c5f0828d18e5031e11980e10b7616e429a85390ae216ac025806b005e0b8415e82b529921e7c63b910f0c4a031c26c8b4f15920f745b4423f846614dc29a85330456319c142828318f62f84171863f272a30fc63c80bd026a185c12087e10f9603bc063821b8cee47ca022c005000e0bac022405d84f230d2022c05d045601140028007063e086c158823e8453019411491350f52177460f42b1999e313c6b1826d017a04d403282cb047235cc3ec87db12421f3c3fd811f21ae459a11fc045000a08fc003421b808a0014003821b047f0b9467b421b80ba0114002800704b6358c10d8d27001d08ee0458c491afd01760028007008a14dc02e8d671ac63f2c1728d4906c233da02ec00505d2001a022c045000a001c02e82c305ca0ba411d8cff07d2058c1fc8c8a84770014003867d008a01741618537068615c411985350aca09d4526824b0c0218e439f405d800a001c1728005000e0ba411d4045800a001c11980e10a720174022835305be08fc3218d9b06920014003839f047733ec1ad8d7a808b017429b8539076e54c4002800700ba0b2c33e8233063e0ce4022823b04de0ac467186d319bd0ac600382330cfa011417585d70fb244d4158838919ea30d46ab438986ae0d541748cfe856331341ab8c46847700141728006818f31fc2538c7880bb0014003867d0466031c10d805d069d086e1cc944a832b1e1494340c7800a001c33e823306a60176172800f008b14dc29a92ee801f0a7c1378a4c80130edc0b14005800a002400780450aca0ce42b882350561011618f8005008a003c19a82a701c20b6c2ea805d07d2176406385d7190d031e06087d9223630ec65b405d8182335c6cc80c70bad003e070804500120a9c18f800f06a60b5c66985d70fb2446c11d8d8b0ce2188462e400f800a0cf400782a70ae215946c9819500ba35fa0cac533259e448425f846f00fb362c3698d86808b00140228d63066a333a022cd63008a00f400280c1063e0ce46bb861504821f643f0911b0f96326c1fc8163060603bc61d849d0d4635ca022c237000a08d400482a701c215c42b282d705b60ce4158400f800a002418f800f066a0ce40ca822b04360e240228d6d0daa35ca022c0c10bae0a043ec87e122361f2c3e08c3b018214cc63f8dad028603bc022850f272a01f4606421b843636c436a8daa84370a9c07082db046a030429b85351b020a3c10d8a4d0c5a0a7c32186010cca0e249d5860a8713338c36a8cdc845700f401d8c66843708d415380e10b7a16e429a8539051e293414f82a500d6013401782f101bd0656002800f067208d400485710aca0ac2007c00f011b360c36a8d8a808b128c712400f9b0600140048235017e1b5c6c34005801200146388d4d00760304153800f199606543f087cb008a20e407980eb189a12740988143267e3552022c03b054e03040078ccb032a1f843e585330ade1594022808d1aaa050c077849d094a3564a0f87170032013405f8484832b0c7c2eb8d48811b011464b82a70182003c18f808d032a19c4311939b07821a820cacccb2a0e3562063ca0b0fb10236665803b01820a9c070849d097e0b6c6ac881d0fc20fe43e58163060603ba022c2a70182003c665803b063e354c30b82410fb21f843e591230f8202346ae8d490502031c02280ef089604c40a181351aaa3134275852a818f12742538ec51ab102361ff8c97007614cc29e915d01d2128c4be8d5502be055c5fb8c4d0506031c0c0880e801f15c42b283431a9235740078d5300bb105c39f400f807614cc9679121093a112c00780ef0f921efc02e8bf7051a01f60e5808e80bb) (ReplayFast.packedGroup 6 0x31161b791988d771aec58347f381521fca35dd0d7153d02c635d912501611aee9b58e4d2382155a20cc6bb08311f1e11982350f8d30fe16b8a4c8baf0144a5b418d8bae06344e44c3582d2011c0b34c2f86de0dcc4f74c23894a384260fccc905e9042e10c8542803b004c00e810a9833509c0b24c138eb20eb2608c5ad0b62037a606c2970c7e4fc2605c407081213d40144c05861a4592600c019005606a48484bffa02e3b64191900a97f30cc478f4bf78a6654ea5a3cb4b14ba2d1c9088ac097df006401581ac83c30784a5a8cb897d7007c00981ac97cf1aa4a184be1809e01443264b739656530a5b3c50f081a12ba5accb591da23ffc1958ff896b32d6476983231ff52d6619883251d9d2d3e82d9079064a42da5a0c17b04092cae00a8ee296470c946654a2b83ba01240d34a0ba0f63bb41998fb693fb406481a8325201927de8278329211d27ce0a281391c8d1cce35e87330f1d09ce6f082731bc527c60f481c11b3527ae012938a8dc727ac371919f227e255a371c6e313d73d447a58321064a0c8c7b58f1521f63ada4d7c3a526620eaa4abcf511e2a0cb475b49218eb2241e2e5944c920b3c647aa83211e991b8e48294e12222005c371490580aa4c8c2f58256912341ac7e18891065e0cb484d913f1ded22468358fc30642414a1e8c80907a22c8a41fc219013e079241dc1c328a120ae18786ea9053171c2c99180903b149434d84d4902f1a6c2e59452902b056471d480990122ac451b81f90e92205c55983cd07224cb440a83ec902f1e8c55f83db16912026403880903e64a148d187a3165920264038a4f03fe1e8c8d18a5a900f06f44038808902b0c0c5014807a50a201a404ca4f1baa2942403d0d7164d0f4652c8b2b157a0f443a78b450f46435c59b4803885a15523f9c5992499145628a868b25bd1fa628892688fcf02ac92146698e8e19a43b647d78a9e55248f247d58a7a1da23c2c3c126fd1dbe3af83ae8e2f1454074868b25be4caa346c60f0d4a205c34646ff86de55f237ec1ab1bbe0d2a37dcf691e711be634a84d88de71bcc37c901506423e8237cc32f064a3e5a379d0231f320ca480446e3867a4702352c60f007e1052351c6a3027a05146e646a39bca04ec74546a19e7e37b409f8e588d3f1bfc375466d8b96135a332c61d08e654042c0464986221baa31bc5c7239918c62c985808c5f165c23f461591223962305c62505a24562303d3630355178e21e93231f99177ea6d8f4a8bb308c411982f689b71a1416d439f80264a9a160c7a304570b041cf84db04561d6c3a9875f078617642ef83170f2e4c940fc87412446166c1cb8af6867343ec19c45e18d121bcc3b745df8456136c9428ad48bbb16148fa45d989b617643af875b062e1d4c1e182c104561e5c99291d313bd1766160839f09b607e41158a0923ae2df42c983968baf064c0c48a2289b708ac3af84db0f462dc226dc2c1073e08ac26d87a30ebe1754508859b03e634ec1cb8b928bab07cc8d744db84561d7c3d18ae285831e8c11584db14a229bc3af8a7d0ea60f0c160830906e2411a26dc22b09b627242cd872d11121d7c53e8887073e1d6c3ae87ef0e7e1bb460344db84561e8c26d87530ebe0f0c1cf8a7d0b1a2224443872d038e1d6c3ae85af180e4adc3768a910b261cfc8c093650fde453ca7f4535aa06198a26dc22b0f4629ba0c6c18d1521105e0ff914087e70c24542439f8ea60e7c11587a315250e7e3a9839f04561e8c57c439f8f460e7c11587530ebe1d045ca83d187b238da1cfc75304561e8c5bf422b8f2e1d4c115875f073e0f9c1e18adf0ea61d7c5b983cf0eb61d743ca909907da241448382ff0d9a2c8c3f79094873f1d7c11583890f2e1d7c115875307ce0f0c3a0879521320e7c11083f321ae2b4c0fc83d121260e440ab945c87e71d7c1158a6d07bb462c51d43d18d8e1db21cfc7530ebe0f9c9e74389879a0f4c569422b8ea61d7c1f383c307120f2c3a9875f07ce0f0c3ad83171c7e08ac1e8836f07a61d7c3a983e7078622f445c8f510e5a1d7c3ad83170ea60f0c3ae85c30b7e16ec2d785d1043e411c1b08fe3073e075c3c986450f56465c387938c873f314c8c793a10c4e4c648a7422b87a608ac3af839e87a31d7c11583d30b260e7e3a0922315d50e5e3a085af0412486c3b543898f2e0dbc83542c18eb61d7c18b422b84561e5c86b82c08673453c31494a086170154a5b42c18ea61d7c57683e707861d6c18b8e3e84b30f34576424185ae29a211dc24705ae0b6434c810684571d4c52487530ebe2a1c18483cd0e8207fc1c741958a72544a0b7c30312e1031e1818f38808b055c1104005808a065411d80c7000a001c1cb816f0a6e14e4120822b2061090611d80c7008a0014003839702de14dc29c954d04571ce4a9840c7832a011412c82c1008a065418f80c702de08ac12082390fb61fec18583e90a6e14e4182813f06aa0d6c18e8bf71ab233d4612954c861735cc3648d748583011411d816f000a001c1cc83b70762058c2b885bb0f3e0d3c39c82c107a60f5456842c19b3a1b346cb42599b321b246ce41958476031c00280070ae2159433b8781059629340ca938d0d3d08ee12c80c702de001400385390476098c6cd82b31499096612c80450ade15c4324823b82de08ec00280070cee08cc29a85370c02)))) (q (q (ReplayFast.packedGroup 6 0x1d6446983b512fa2b3499781f12655234e01a83b5174e1aea1dac8d307de0ed45b6c0350d762db44be80e928161c5c5894ba7aa8625f25b6c0350d762db4589868b0f4651cc58a4b6d91a60fbc5a883ef07661e8c0f992d4876b0ed45a8c3e1273d2d0e9b982d894ef070c0f64a17833e20fa1f7ca7707de285a53bd213142f29dc3d08ba70f42285a53bc03514ed2c1e054927e94ef2c1c53b8ba4960f31545a84a6780265502519cf3f1ee61b4c7b84a17a50a2c52469c8d31419051e074814693cb4304294494985660c3462f48d38f4a234c51989e491a716343d188d3160e45e40f991af2625234e01a86bb14ce285c18f83e112924bfc5668bfb0e4e0acc58692a517ce234a4a4ca6707621f1c1f080350d76285c3d18b1512922db40d9924b0a221a2ca6982b3021e0c3417d83fb0d52087436d87e918be2d0c148846898bf090c60e93e694cf1e945338ba5006a1aec34587a328e62e9a62ec64b0fd1315699686ba98a706248d44c4f8b7e17049974a338f4646945194035893a00d2623c6cb20552f3615391dc806b00d44678bcd1522462c5234bcd8f46484c55445138602144a467c035179a233c62783cd23162c4c623874903f20e44098837e989f4a1457b48cf8f42233a60cc5af0b7e134a5edd21117892f5e0548cd497a7353c1a74bcd94ce00d2551c13f1e6d29de9428b1294cf1e8c46748d3843a2b74aa28acc919f4a149a340358d7600d45428a4714ee2a441e988cf12fa085c5518e0929262aa2467ca7715220f4c0de8e0915520f8c39688f328de1aa4551850914ce503c86982b3021e07c42d1876f05ea137c183825b0aba0db201ac0350fa72f343e943efa34a2baa0fdc0f90926080c0919468806b1aec01a83ef03f6233c57b88d111aa234c4be8bd3162638748db8b1506ea2aec4a18acc97a70ee45e98acc91a7234c5898e1d162a1ccc46a88d10b361cb43c786b7220e2b346b8873f076e0acc08091390c3e0b5a469d5111599233e57b8add06de46dc8f483eb15760f5458a897d0d7651bc5868acd2a222c4c08080a7119e234c2cd872d0f1e1aa40fe8aff0a4a198460c41fd8a12162c27881fd0b4606c48fd4b8981460a724a8c36f07e124861dd892092672c5470e8b12925f187c4a841fb806a0fbc86b86bb037a24cc49781f30b362e24399872d0f1e1aa435b86c1177a510c4be924b023a046c5eb91070e7e53ec30c8163076e07ea5ebc931125a2df4104820b031e060c9234bd38e1a24825c4d1a317890fbe01a83ef0d75280627e8028928f082c3b6894581c247724a1c73327d64f6434c869325f9073624786c1039a1e3a476c651243d0fbe3d183ef12922c544a281bd03e6250c1d890d104220f2c087939f12fa4b645b68bd705664f4417d830f11d9250e3d18b1503e606f44a18947171228044be924b02220454104820b0306063c09a8b6d0f6a0ecc15987f526223fd2500c21929522db21f7c7a507de0ec47008e091626234446a87270e860f8447a92a5161a1aa456682b31082224a4e8c89311db1afc35c88978c021a649e14893a93e495417d4841820650121f7c7a51c122c4c4698add0e4e1d0c95287e50eda1ab43648acd0dea1bc442083b305663fd21b5c693056e0b7201ac6bb06d60fbc40289d1006a2a143e9cb9321ae2baa272c72d0f3d07f621a84e509e2168c2d0859d01921234105876d0ac6000434487290e46207a01ac0350d7507ee0809340832f03e49044035836e163418f821f11da224c44b8a91148e0ddc1e991f103a645dc01a81fb03fa503c0cb805f0fa523b65e98bdb11da313c5008af706ee46dc4be8941159928060db90d724962f1408787330ebe24cc497872d0f3e1adc8838d711402058a627cc4f15ee487455d4c4f836e163486b924b166a043c1bc92bb03a625f403d8087175e14940b448ed87960f8c4764bdb9c12387457b4bd39626435c5e149d193a22f365758e0916a31e8c5d34a9f82020e349da934093a327445064a779c121e8c5544a3189820b7a4e8c805142e28c44e881b72496043c51883b107c21e8c53b8b4307f608745b682b302024c3a53bc1b70b1a0de495d81d312fa01ec0438bcd0a4a05940808b6c94630f843938e090e861e2c35488f5161a2b34a27821d2a89285e58991790f462f6a4e8c7a3162923b68bc8b14900b201447689d0900b2794704880494034fac871869922710fbe1f78a0114ee0dcc5068a912606291a506c7a3155238245234a0187de50d45008b7d21ae2b72500d435140250d47048adc94031e8c5c443ef86d627441f788ed944621ae86b89e487df283451883ef100b1e8c51943ef942e0fbc1d98a0087df285c3a1872710d61f943b686f50de2280415992a50d5a1b244208ff486d71aec3d28a9f189e0dac54894f118a90dae62785cb06d62e4c5a8869b07822f4c70b874127750dae18f836b07721e84386892116d90dae0db858d0e4e382457b837722fa0f5470b879103a60dac0c0836707de1d2c13b880511d9313e50b94fd14012a7e3d28a9f189e29dc5488c5318ab1e845544c5386e64662627c7a5153e50d45be943529e21e845c44a9f944628346228a9e97a71e845d34bb78c720bf2583c1af15b92a7e3d08a328d772a7c35d8bd3234a2c1a35dc7a30d762eda626c36f236531263308243015a0a92623d16912f9) (ReplayFast.packedGroup 6 0x1e1686b8ae106de0fac1e591ff03e2438456846bb818a31dc1f383b90e1a1aec1108f51190638241ba8e1712de47ac3c289708d7731dc35d80c512921c3464b898f2a223824094872707aa385c8f383ed0f2216848f586c90d9e1aa40bf93af28522ad471e8ab6931f03144a48c970b36263c1eb922f07da498c0bf9051036254ba4c7c1290e1a1d644c7469f8eb21cac187869e931f166c39383d51c2e0fb43c891eb20a21aa445688a902fe029c4c7914310561cfca6387ee992f38041dc8029192e0acc5f38e0915731c9c1ea91e7266a2ae264bce090e4e0f5499a8aca92931c3470083b912920acc503942917ce05fc91788e097cf029ca608c5e940f435c8f38abe9293435c568492995ca103457346bb929231dc06286bb125127b61e0824d06a524a68f38929188a484c70b8a0713f227b48f5870d0f0924a650d89f522f631340bf892917ce28124a4cc77018a2522646d51515b125266468949185b0f541f64949929253c48d2894e92930bfca788c4507aa25248d289da92930ee438685a910be21844eb89d9129230b2646d0d70d7627a220ecbd309aa135c20e929c893312643414c87a3da0d22642c3d522d1320e86b898098f7064c4944c79a1ae2bba63bc0c5255d31c68f58e1698cf50448284c558ca2117a5e9c6992769263e2b5857f2a5d250e9f991029257067ca9c48afa1aa4faa25aceb71ec214f47b5435d896a13142e24259803e07045ae422b85b24eb416e41fd87a647620b7c6c1005244e2071c68517a503160fe80c507ce08840b782590f420f9c115872d01c61e7c1e5916881c71474181859b0e5a1aa436086db0dba192c30285850a5e435c8db916906be0d741b7873f0ac62b7c4578adb0dda1dac21a8439132614fc2d2818501c6082a1c0d0d7291e25ca12cc5850f42435c4bf91f512e505be0b783810b36435c28e83030e5a45a48f383cb079a22e455888bd07e21e7c12c8ac287031e8486b897f125625d20b7c59b0e5a1e3c360802902de0c0c28e83f107160e020b7c72d0f1e0f8c0b790d70d8200a4424897b0a120fc20b7ce5b076e435c0b7438f860e0e3a459c17f25a109663ae875b04b11d466c18d870da2362a2aed017204a0d6c7ec43f18e5a1aa435e86b70dba441c93942598fde53ac39f8263220d07f60fe80c521ae0fc41f682590aba0dbc1c4455d8e5a0fb41e583e704b208ac3cf86c10f4200a4354858507e20fb41e583e70a7614bc8f3835d06be0dbc62a856315b6142421a86dd15ae192c4c7438f83f20dfc3a4839284b30fb43d0838f04b20e3c1f683cb23ce0f3440480a7117a22e4098859b0e5a2b0c12183592552098c32586610cba2b948cb89430f3d125697a873e871f166c8f3838109290e2e1e983ec83fb031445987a10262319c0fe85a907d60dbc569892b15bd07f606287a11166319c2d487a118ce0bfc0fe836d90122af20fec5850f42166c05381fd15da29a446d88d703f207448bd824306b205fc954825b2a5e192c39c8661036207041a78b01060e0c7428b838f07160db4370875101820abc2ae87290fe2115c207882683fb029c098859b125622dc45d8ac304864aa4325866115ca145c0fe8ae928de2b9c635cb6d1be107f628b85851d8e10d40fe84570d92543c3b6853d23d5250e45d88b71285319e633838903260f4c1e6934515d931a621a923298cf0f2c17f81310b361cb41e983cd11722bb445e88b711762b0c5588243014e0a7495482630c96198432e919715ca1e7c4a1c6a90d821fa40fe8ae891670bfc4a18c6b0b5222ca4c7cc67227522ce396878f0d8200a435483e30ebe1e8417f83e70a7631544c7836f15be31a42cd873f18ba22ca635c3e30ebe166c24a9517070207c4868494385fe250c1f483d3131f0bfc3d08c550e5a1e3c360802907c61d7c1f3853b131e31a639c8c66931f0bfc3d08c550e5a1e3c36086a907c6166c29d88b322764e3424e898f0a4e42ec288907d210a10343458b0098ab315455e4c67814e4db415192a904c20b94a4d83af074a20d412283c891670bfc4598adf161e2af4284913b160210d426f85a323fd22ce17f88b318ab177455748b38262166c89d80a70bba22bc4598adb03fa2b5a4a1c59b092a435c1c044958e5a1e3c36080290d6e1ccc8838d710e7e44e43f7892f0c324fa45264381846a4f6445440c5818a1aec1c0858518aa0c0c8c6849487031cb43c787a10d82161401490d710be279c1c091f513c227648f389db1286275a62ad0d7129d2f9e3869428953f1cb4388870322721e7c17e8263232d280e1838a03072503662e680d8818b1e8406286bb0262435c4f389e10b0a47d44ed8a9f174f2774495c1f90e920f344954a9f90c2217c39687330f1e1adc88389d91ae228361db8a9e92570dfc1c846bb831616248be40c58f4203122afc5110db5104e3769182818b04c439680c50d750e062888380818b283428190d70702521c65e840d0316140c2c29339259206d42af80c48703279c3458b6d1255031665e818b236a104c0e7838101161eec3e780c5023d2db634588d391a6460a506c78f0d82435c4f18b0f03161a2c495d1eb0ed9234e29e925c8d771aec91090d7265a279a35dc585092b435c49589dc83df07bca76917a81ff03fc41a4035806a28321f7c4950d050ed63769272806b0fbc01a86bb16da)) (q (ReplayFast.packedGroup 6 0x1e2616083e7044225cc1b783eb1092212c39683cb0f3e1b048aa951b12f614247aa471b8e022bfa301c37707a62dba28ad0d70a2a330cabc89da8a2b253c4a48972876b4cac46740218f120f9c0158221018a00842cd842121ae0ed2210c59b0e26068cab8958b03ca36e466943b592fa2c541da85148043435c01580c50e36108458b802113ad10862108021255d1086301842122de277238dc97d10d61c5c46746838d0652742d6925b231d1996159894287e327a44a48ae084b30ddc4c1402b87e21c6c01590d707ce1e9c12c8adf189a2bb44a391e915790f460d0842687130e9499983aa84b30e241f38665078609648f483d084b30b043968593014e530412c86ed0e021c3ca59816f0f3e1ce495486fb0546098c17082ed24e205fc8a18bff12a2223c27e94c708121802447c0291146223c3004951aa56120c0ae926705ba2326342877091472f2429390a90d9a4292447c5c7293a2f4c98d42598b26325c12c946f189a2b9a12cc5330b261cb405394c122764e3439f8657114617440148259062a46547e687ef052e2324a31888f0aa923260d090cb26a20adc17c48a38ba21b040b78259062a4652332c9470ba2164c29987330e5a53543c786c100521aa41f183890cca455439c822f04de228a332c593192e1cfc32588c912a2518c5828665156d23262f78c79119125460d0819b00524d446338950928f1cb43c786c100521ccc1f185d10b2614cc05394c122aa44ec9c68259128e518c2aa85272582223c1788164928f029ca6080290a6606849a889471fd20a749b782f4928f0f9c0eb81c302c2396c76683c887131cb41f389e10f1e0f0c56983890e92251c56049e1916222d42c986a90d82455456d8c9715b24a2c8c98ad702fe47da015c3e70f4e0fc438d90d70056279c4a48ade805727842c98ba700561bb4ac18c0715a52e9e4ee8c4d13b500ae64b802a93c30f9c10f85930e5a17447bd878f13c2455442f88b1285648124f0c72d0f1e1b0439985930ba23dec66f885f13c614243f68c8d174e278266fc73307c6164c39685d11ef60b0464b87ed2a2e2e9ca1a8ad8974f17442c985c7284a332a5c4c7010e1e2bfa38dc3f107ce2e2438d87a6974b0f4c109471ba1ae1c6a447d13b224a0a7238dd5710e261c6c2d7872d0b261cfc0d1958b174a07045d383e7111e479c1b64cdb8d521fa25d3c61d0e5a336a5c4c3e70f4e0fc486b81310042180e30189d793ce4d5c5764603974e10863898593192e1c4c2c9802bab264d5c0bf919315cd008639687130b261e3c35486c10042279c58788d92b262c4c0bf84250aaa2c24280842116010086396878f0d821aa41f187330b26180c7bd87131ae21d7c39f864b004200ac4f189d70ccb14249ff402b8b261fb464b921d2a2e332c55b40218b261cb4389873f0f1e1b0435b87331ef635c4299938d2a7a1fbc66d8021003200ac8c081c508921992447c72d22764ab4ab29125111e2e241a9831d078a496416d82e125d9336e2d885af07c6545c589cd7115ff05bc3c743f1818a0fc4499c8cf1266435c5894933a1ae24ca1dac72d119e21ac3c786a90a221a2c8c183b50db124ce467886b15ba24cc396878f0d521b045868501230647a457f86ed22762aea1f8c0c507e12c4e66d8b1287e30fc443588cf21ae336e9968aea90d7435c58943f187ce1e9c396878f10d6166c66d88cf0a22435c360802911a20fc266dc3e70f4e1cb43c786c100521adc435859b119e127466d8cdf1ae21cfc05394c10fdd21ae1f387a70e5a21ac3c78ce30d8200a2671c3e7119e087c671851106ee3d52671c3e70f4e1cb43c786c1093a149ca77849d19b654f466fc2ff21ae2aea66dc72d0f1e1adc39983e3217a1ce48838bdd295a414266bd5772656335c0bf85a508164ef43b54cd781d2433a66ad19502dd2e962c9871303462e94ac54cd39efe1cfa5d2d5712105145646780e903a2082c28a8ba4999714cc21285c7090e53a2663c72f2336121c9414cc386ee46da211c4230aa932ee13394d48fdb16c40f887ec8f131e249574cb98a664fbc8a34cad89ee00a264cd2672469325e2888c8d8d161db492e91eb081649022afc68b0abd321e118823305e932160bf86ed28c5320e292948c98f3153c3314c77876e2662638c02926a12ad6643834a9333049c9a88ecd049a4c2a4c7c17f0009260e1ba89d6928f07e49e2894688771ebc41381bf0876158a4a4c37d23c11a5615983b7049a0b62347c69f0e1a172c3db869521b21a3c8cd86570e7d1e1632090f2870307ec01740c7a1ae2b82062c381018a031c3c28c8522d246dc1b783cd16e91e16063838118ee03146428784818f0e0406280c7182e45a2063cc7707020f9c09882210772031a1c0c0c50702260c4a4898f03f247fc909899c931f266462289a0929303144a48c7903f247fc8698ae0930731dc3868381018a263c86b8ab513052ae60cf89ec930731c40bf83d507da0bfc55c94292426260a55cd21313192ad6386853b07ce0f9460b8a07078231c40bf8d9f28520d4c96794131571281e9098ac2931f435c3868aef22f605fc503942915a125bea7a83908d77070c04981ec8703031463b86bb12de320c1ea838092df03143c289499a7214ec39383d5188a385c8f383ed266a1e4455785a115b61aa436486cf24f6513c64684a915b1) (q (ReplayFast.packedGroup 6 0x20a203fc3bd00fe356c03f81f904861d248bd81d1180e1db40bf80e10dda038a03fc3b7077a2e544888a11121a1cb42c681b71b6e01fc48789130e5a1c4c2c989470e7e192c32b91971b6a1e7a6dbc3cb22f22b8a6dac7130e5a243c354816f0fd21bac5c783372a8d01fe5c985b723ae062c65e86ed0b4a07d40fb81cf041e00e489d876d171a129c8d4807e990f270c1db89c6955b321c12782c31559108e0d28591084536c6521946f148936b69428b90948329049428a7e9b571d240fc85a69b4f03a43458b66938b0ddc1b789c49b4705fc58c93fc9b431d0c3a78a869b3f077488c41ff83fe29f26cec0210609305e5528021177d2be657c80211491209660b882496cb46945b24d999bba29ea6cbc6bf26b9364e0cc817c9b0316240c581ce9af735345404b6f990e2dbc0174925a6a22662446c92500422232523caf70042291a6bac021147935c64cf802112c535be4bb802112b5268e57880211481259e4d1802112cd0dce1b98a6e9adb092c4354d6983e62b8a6b3cf3b1cae04fc6f54aa39bce2a8c7294d65952a484c53e4d5ba50a2be26abd4850f15354e39983e30bb21e3c332873117a6250c6a94d559cca3fcc411c8230005354e5e98601048e4f226a8c02105fe0c0c4ae4d4f881649726a6c68b28e5350e1f1876e9a7304ac06f4d27827a050c6e141418282390a227c44f1a4d009e86a80269a67131c2964d2da122441a694c1790629349e8528e2d08a64272692c7550dd64352656c407081232b267ac017062933ce23a804d0cc63a349cc88a2800b001469b41098ae607aa013c02721b20422138c27119e63f62149ccf52056405c1498e12850b0a147cd8e13051640aa67fc0851c2533a66748cff1c2534865f592929a3f087c7b34d1d82b24cf268dc0d1058a4af267fccff2051345e225852c9a2b01a48844d1380964702138ccf304e23e6a64bc04b19c611e429580b3192e519a688c5af22a5343e2d792b29a1b16c48e54d0b897243fa683c61f2259340e7398d6294033ca429544558bfa10240b78a0088a30cbc855444f889e427c22a8e2a889f113c2288e2e9a0334047d283231d913406190832d1dc918c6299863084e309c47094cff82763a6a0f1c1e303b61602674cce91c5a04f46e843a387461ba418e40f590122962078c05100b21362001c0f1000603d2037c12f00de4522002c005185533e605980b70b365422037c06f025d33de6c98d7f0a7a31d212fd11b04bd33d667a8e2f051a41c267ac291051e3882142c2851bfa0a447e34285850a0a0c7174cf39f120a0c1368e069403101c5004cf1889610b2677c44b08a255948504ce9828a04e47514ce782ba3d9a64bc067192d2c7623c8b1c99c711e46464cdf88de4492669c04702b633ca4d6c51d1359330e01f950b0829326601f84a70d4a445407a4c9782aa02ca646c639053648aa4d6c511135903b622784a30c1203b24d6c5171359208e41187c498f302f409980ea98cf1624ab74823a236208a626d42f15292bae57583cd07aa2a22575ca7d07b62a52494c92915d530b6550840d15352c565858b15081a2c0a60fcaf30d162be2566d213147919fe5438aab241e29222c7d21315d9094e33f87648107020c2c78acc84a3094c64c82509817276c71a89e6979b05dc9bc40f981f2210c0e081c3032d2e9e3d28a6896df0ad460f82fa961b20d4017848723f90d9e195833106cd2b760548160810302044c28087134502060418081165d2546243895095b305fc0c5946300692b5e0708bcc959b4a448d44abb89da1602320c64122052ade9068afa93af090c1e089d6955f1024014816f19d12ab60b782fa9523054c17e4a61a52a0b7a4f0c1dd0549275e37e942893334f840b449838d521e224a8d307075525261e783ec8f67010c3d944979816125a4a3c7112719250e3b193cc8df3172c37c481d82022072352c4a70d4920ae3b0882a926700d454843d18b2a0f4246ac0532acd2346a60951e915f17cca7c48a38bce540a447d3fb253121aea60946490bf15e4556482d8e5a537a401d3051ca204e46e247b7a3ca0d142a74789a7a20edc159830d13320bea213c1a5084d1c6671c82a88d1f465c3cf4515880e102450044958e3250a21f8d4631005096641a8cca818b41ec7db83292091008601080c504b212543d08b1907e2435c3d08b1902fe1454347917b188a2b4a347cae1189a2bba28ac515163231144588759256a015c202870b0b92164c61682ff155e2b0449083bb255a1e1c39f93ef0f1114563d08ae115a2523c1dd870b1242237c3ac8b1903364ad402b84050796505c15992991a120c649e081c308861cac41643f182fe435c1f88c452b26276a24ac2590f42435c58a83d5291e2b7212cc7a1092a1a3c86b91b10a2a09641f54515a3622c640bf83d50a291e26348919a8d1f435c58c817f22f64ad40d291b10b2629842e4870d2b26217c4ee868f0d3e1edc956873f0e5e43544ec4515ab2627a224ac7a1092a435c58a91db157512563d090d711aa234458a872707aa484c575869f0f224cd43548b0d159a22bc39782630cae51121dac3b512f9031e9fb876a80571bb47e94021818a00ac01085151266435c24a878922d246dc1ea836f018d1e264c08e1d12fd1256160859b0f1255e439688b5116245a428e830307961e7c35491550929) (ReplayFast.packedGroup 6 0x2f7c00481048e0f002446845f98bf2069a371c571198d194e08c86528bb31764449468d80121c1a341c5e90d05199e0048ab483c301240f04001817a0002289c72f115d136e253868c89330c7c371443b84b6245220cc82b0fde1cfa1e6c009049a0d4c02782d6878b1d8c96d43c181c252c21dec00907f50ee637687130b6e00d2004c009077a00841e083b914be00243d083bd07820f1400483bd00420f049078a38878b008453543bf8a5e062c65e8563089a073a1dec009077e0f040b143b79492062c4f343b19a562a1a1c5ca4b00422bea1a7c02115110d0e20291d485df2f1c0108aaa82fb301c37689d9265a45ec56c8ac8817705f4535400980120bbc05d83bd07622d4c1de83b114be0ef41d88341a34a2b0a19ac1f323ae48bc0bf9547119d0bbe05d921300120ef453581f9246e2b420f7c6ed15b105f650281f9265a301c5b486ed15b2082205dc7a7001305f400483e701760f142cd872d0f1e1b0401486b70d521ccc010887914ca0cdc8838509128e1cfc82892f481770024010817d076e02ec524918b150d02ee1db8021017628f41c583b707ce008451e83d322d235c40de82ff1012090c4c38a7f0426168c2d2876d0d161b2454084f128de2a0a05dd18b0e920edc3968021079a4cb48b48a4312b604046d883eb2652301c1f683750d0a1b2437688092276090c52080bb05b505f600483e702fa0f141c281ef0042321a0f7d46b004228e20bec00902fa0edc0f782ee82fb0024010817d149251ac4e9417d876e05f4177c021147a51ac4e3417da65a00849ab817d28de27320f7d357004245bc4a6417d8e9200841e69357139e4cb44e68101180e1db41f691d90dda1a1436489c127aa54f416d89cb01770a9c27885a3072100263d1800880ff0abc3f888270e5210ea004c00900fe2304942890e80ff106403f81ef02fa0f1405d822110121cb42cd82ef0e7e0d0ca5742ef8e72192c404872d05de1aa43ca86c1066a36b4a20945a866b25dc2898af485df0884a91872d0b3617441a782ef0682093416182d103ca36fc56295090caa415c017849906690d3e11095230e5a166c2e883cb105a1e7c2dd875b063a0d3c1a0824d15890d3e40482210b360d3c0cf8cf903da070c64088a483df449c489417d8e5a01fc2cd817d0e7e0d0c20c859b0e5a1cfc388870302de166c396873f0dda136c0f7859b0e7e1bb43b585a521a1136e1e590ef0f3d07be0f78ae282fb05f431c83c500fe02ec35b9107066a106439686b70f2a1b042e884db05dd0cd61278335232a180226dc8090c72441c354864b0262166c26d865b0c0214dc37594d5066a199c1ec8b910a123f943f48525171d199e57a85091fca1fa42928af289b71aa4325912d28661874ac584db14fa24444868ae317262e4491787e903e606f41058191030a194c92544db980e4a1451f8af115ea2bdc8bd858b18d105f603f80bb078a05f41e5859b0ba21ce43cb841905de0d041278335049a0b0c168919509b6198c31f82f926a214e40e0931689b71954285883b0c02070424c802e85df0bbc93c81ee88332e549428af885df29f42d48ae283df07bc51f417d8e5a166c2e8879f0e7216ec2e1875b08320bbc19a824d155a05f49a84419833e06649a88b6f19760bf2177c34f063a007c0e0952319022a4496840bb81760bbc004890e868b029ca6042ef85de1cb403f859b128e0f1419bc72d15fe1c0c58942ef81761cb403f859b128e0edc121891314fa2b8c0de81f305de08846b8842127c62e4c925820b21a2043c9bd83cb130e2a7c1048f47085e14f479e42ef83e606f4489872d014e0a744c382a5171a192c32b8517232e498c1e5879f04161aa417280e109b61b6205dc38508321cb403f859b04d6174418f83c50486261c177822128aa548c9f18d2f0f3a0cdc39f83451c76449c05d4337a8aa449c32b859b04d602ec1d38099053200bc15a82f9025614ac2248caf0b0102ee0e3857d038600bc05d82b51b2214ac7ba8f551e6630f4333838285df0e1420c83c5048601fc2cd80a7183a4aa414e94c105de0b8417685150e722334495882f02fe0cdc0cc91951d9a00bc3f794e70cea1a1406f81f104124ca454948cd814e530412181c11d9a233220cc07f070a0f141218d2f0e5a166c4a384190e7e0a7c381826302de449c3474419955e01fc1c283c50486261ca2a82211a5e1cb42cd89470cae449c8cb84190f3e1ce471d816f066e1baa20cc1c30ae6195c121898727c6548c210872d0b36251c13591970f3e1ce40b786eb066e079414c84189a5f24d4460888707b207ba20cc42f0e5a17440179197056a1e7c39c82f50d82035429580d91e323dbc75d8f77093a14f420c4aaf8e5a01fc2cd8947070a029c1e28243054a0a74a608657155e34bc4179197068a0cdc66a879e955f15f46ad85fd155d356e0e181c10e5a465c766879f05ca233616d86852652356a03fc7a300fd1ede20588cc80ff01fc4ef92851b8501fe03f8a9315f245e41ec8dc080ff01fc6da8a3f082e1eda6dac07f0f6e1d248bd8db50eda05fcaa38417183d1ede0048a7d164e36ec1bc91df1b6e1c4c2c9817f0f6e15545c7840b0a22497a6e1c009142137060048b949b772c9c8f78b929b6f2c9ca308b8c9b6b4cb491088ce80ff1e8c0b183bd076e01fc53e89c9082e28fa071c59324c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d40d7d4a91581018e2c284031816018c0d78ade80c71d0c031440398f62b849a28b16880317b422a43bf825a111a1dbc00918090e3e1f08009069a22bc1a9830f061a09244479351012a098438382fd05ea18e497040bb871e00043d18035076e02ec70487a5137902ee01a858500020e3c1db87a3077e06f4925810f03e643441e588590762002405d89b5132e534c159830f05ea0bec32184010d72441c300838d049e0384a1b8352880326dc36194b10ce2560205dc0350b0a00041c783b70f460efc0de924b021e07cc86883cb10b202ec70083b10012265ca6982b3061e0bd417d88410c862f4c9f582d916de0cec03a806b25a10efe8d283b68177382405d43b7876e0ee63d2897e876f1e8c4c0884910961d0c1db8e010e4e0f8447a92a512f61aa44b882b305f604b4095802f0d2a44f41e643b78f4626043a18063129d0e3e1c78001001200d41db8b510f461e940de92630b0a382451a83b9197a46d42058ad706be1f9c1df8bce876f00040048b51071e000401a8585076200241f081f30f4614bc8d281bd2496043c1db8401158a534c159878928220c3c1868c5f0d521eac3218cc9141a004c0358403031654fc65e8e6d23d6467459f4403945a27d43f4868b0abe192c1488651051e28a4a628e26880300d43d183b700120f843b38585076207cc010856b0b2e1cec4158b6329a60acc3c49411061a0f3432181a9141a0d4c215824f0c024e6c35c93411792149c0708f012a7e1a2c51643b7881200a44368cad1b0a148449e8cbc871f00040048b51071d0ec611a822f0ccd0e3e3d180350b0a0e3c3d28b17076e279c39383b9036e39b455e8cbd077e102c3f38b00871f233400087a3006a0f841c7818b077232f48f5840b1cda018c55f87e715a2250458a40638b0a32f40c581b7039e00e4736852f0e4e0efc3c585630c6a018c04587bb0d5e10021c7c9e910c21d0c393898313b103260648b1686ab48844f4434195a6177457640018f4600020dac32f1d59065e0d983be81774c044ac4001806a000405d8197234a34ec5ba41978176000401a8ad315de38d43d28aec8193483456f40bb80024a1401a9213163a2b82000c001019202ec4ba8e091341011e004819f049a4b441a98047220e0adc16b40bb8f4a00240cb8aef03e602ec868419784323824576817d996a0fea064c7a50002484c06489bd1302301c91886ed071e0d32064c59b0012086435d9523250a07e446f8b1711c24cb458581970e922b441fd876d07961a144b740bb87964e7a000c7a5006a16140648001017605f45768a19076206cc93e8cbd1676073c08780e100f605942908523136505f601a8001017603242c2852f02fa2bbc50d81f3036649f40c58cbd2a7e073c08791eb01c201ec2d38165093e14845cf417d806a032400080bb068213742c2852f0e8605f40c583b9197a0d540f9927d1676169c0da80bd007e127c429435582fa32f4205818b06aa127449487e71cda2ac21aac17d197a102c3a18ae70a4204048a584d482fb388c4ee40bb81760d54908922113cd02ee0be8aad017505f69088aad02f9000601a8403091a00042db861395da17867048ba88b6f14bc5fd8aef143607cc0c591eb251912365178a1517462ba45d0818b197a07cc3a19423040d100e01a852f03f2278c000928d0e9e1d241aacb17260228d2064c21d0192254c4ba9179219a2632064d221129e48444ac4001806a03240008a1326022b9a000ca03155a00045ea40c9806a16dc1aa80c90c250d565778a1b1232246c0f9917924fa06cc0c58cbd2a7e46d401f865306aa05c2064c7430d5e43f49c792a50192168c201848d0e4a1c842f091d710ca277408e881f0f96331c59d8d7d007e03ba309caed066a28621a0c34116a516de5018aad00022c5c19a8a34800307e4908874f13ce235c46d938f0b6e32f4a9f86af21fa1234309878b00021c94390881e955b0024556917a940729a40fc874922f6301c0bf86ed14060d32517c58513c62854574818b197a49f459d80bd036a00fc429c0ef10a604824f1d22113c6483c5174ab5833e2ad26adc71106a534be042915a8d67064c6f841bf8d6606fa223c4471b5d31560428c549a570f2c3c64cc7830a502265dc1a30f2d32be0d187132b1655c48928352990f14cc38592b508e61cfa641c235045e0d2a63cc737244d2d0e5a182de8167166c9688353069a012c059801f063a14dc395950898d3145c32886dc9803012c9ef4bdf8d8a40fa5e3d06f051e40a2358c2b9135d18de9218b82887314cc31b41bf8d6249b40df84390ac52c760c9917a9307260c3c54b1380124c32578d217163129868928a6095af0de45a24ac580422d8a55ac24906a52ab65568c06955f090c3f294730dda1a141a9942d2ae92ab655686ed02fe0c1c1a6468f84c60b943474aad83f207443a4876d15ae0e4a54fc5951b3d2a4614c8b1c94ff161c9014a6580124d2a523c0091b35274e00490b8821b0024086455b8012156a4e2c0211389272e0198c78925700249b3491580124c3a468c597190523360048c009083002442048af801241d2452c035148d224e00491d086a300241a8434d80120d321a9c00906a50d2e004834a869300241a443c780120f1a1e4c00907910f0e00483c2905b0024714482780123a5a3cbc00921210ea600483a8820b) (ReplayFast.packedGroup 6 0x44c587872711ba0f847008009022e2af412483bf111e36243a082bd0256052a08bc047006a000403180b302262c3c393830107522c0421f81170b4a1e2c35494391612051c534810f189e13f21d4c3010a3a0f84634840314d21aa408790e2822f000402388dd001202cc3e38a690566534c18783a926562c22089c5850a3a236c46b86af21fa23d46eb8117022616942d0874d0e962c0426f8437088e0c045348c491579111e36d86dd0c0a179466388130a821a9410340478f46011a10dc51d0602138a023c0b300c6011c24683e1006a16140008131076207cc10d8365037a492c96c810f088e10fc8728b69127e313c15994d309fa0bd418786bf0d7218041c6824f14ce261c1344447821e0f84700802916d62f4415994d310820bd418782fb0976190c5e943658a3a0d921d4d4390d7e1ae426e421b8166018c023848d07c200d42c2800102620ec40f981bd21a2492c96c810f04360ea42968cad088e313c15990c109ee0bd42cd86bf0d7215ec3d591070831111e5b28da716d10ea60598047000200d42c283b1026212340f990d1037a492c96c821b021e0f841d482b329a60bd418782fb0c861ae426e8023195a111c13444dd8012225a1d4c0b3000200d42c28063076207cc86881bd24964b6410d810f16ca23ec1f0859b07521aa435f86b909ba441c52683bd08321cdc8cd88af049627821d4c48f293e13f422283e11c020bec17e82bd04d20924017421b821e0f8401a8001026200a45e58b6b1b4e0acca698bd105f60bd418786a90c8613745e993eb04350d96074868b06ca0ea2271c0850ca231a49cb845c89bb0c04634448d9c12011a223d3eb1a6621ea1d4c0e90d1634d43ea91ce808f018c00480b3000200d42c283b107c2011c470851d15a252a462782b329a60c3c24683a9088e1aa435f86b90c02093c4c382d9157e1a1418086da888f10fc56882b30a3a50e417d8d9116161374074868b06c90ea61878ad105660ea428e88e10b0a0ec470081311622111c35485531616210425d84f517a6168432193b909c5154e07494b089eb11542cd84bb0d0a1a4c5e986990ed2466c31c85528977002416c82dd067603ec41d802e888f166c1598e010012111a246cad1278e0acc28e88e11c0200242c28b031b4e2c2c42089d10566210458188e11c0204c4588852b1a5e2d7c55f80fb27d6090c0178693013221aa023c0b300c6011c3a183e1006a161400083b102621c9c47a878b0d52123421f94391b2212ec62784fd09bb0acc700910300e2115401795911b6512ee28e8ac916c21a2c69a84ad0ed2168c29e91ce891b0f841d4859b1c0200240148acb29520acc223d10305f601c40978015019a223c43d85bb190227ec9c3412da3361062023c001006a16141d8812d0a321d0c0988da70e4e23d43c586a9091a0f847008131088e2b2429688cb189e440c27c84f5275204ac2be8445008e00ba223c3e11c02123ca4f844709ba0acc88182fb108204ac2ec8db3080e4fac25d887a89bb527c1f08e01115a293412492f90bb109261248ab501463362246c3e1159614ac5828c4f05664f1c42082fb05ee2d7c03880fb025d04b63a183e11c02231c39388f50f162b1c57e86a905660bec095812d005e11560cf824d06d9111e04292c288070c0497b4355a4222f3a059c0b306aa100c8d287a316e9100e91c8355816600d41a087a30473484c57040b3816608e41aa8e090f462ea211cd23906a902ce3d1806306aa48e401a800103e614144ff91a5037a434492592d90796043c08a8111174648c448e89191236002c2c283b1004202cc37687350e72264c0c287af0f521fc43ec880b055608e420181c30382291c1268b6e8473071c1358243053e08e41c182631f260adc88344038b36002440483011a6e48542ae40b3923a002c1a9892b049a202418080b303860ee60e08b6e816704c496880b300f643949be8b9e86db00241a9913d05b10d561aa858f0f462c5a1aac7a306aa2bbc5568ad086ab000401a806306aa281c20180350b0a00045568727254a1aac45d86ad116e264c92791230a821d0c47a8ae90012083ca398aaf07721b24352836d03ba33fa201caad0e4e4a943a188f515d205fc1dcc6a900121f9438b94730dda2b9c36483531b5250e489043558f460d54aa283cb155a2d24577435591ee2b0a031c06306aa0004098821d295200d42c28001035e46949784355806a16140008063035e38243d19285143506be0f9818b036649f4a8e953e80c7018c0008131043a0d540d74379843a52a21aac7a3000204c410e94a914d20004098821d041b2b445a480bb87960ef2031c03500c6276c9108ad280c700d405d87a300c502ee01a8001017604c410e858f196a551205dcac324422762031c35515dd000601a80631a76018c3d18001017638244ce4197a8e625141054063806a02ec00089730f46260471a83b88003018c01a8d3b00021e8c03180bb032e086470494a91695065e3d1803500c602ec2c291a518f6283c4c9854122f206cc9a483790dda102c0e7835f164a01ec0cb863680c71e9400087a3017600d42c28063041a2b848fa8b16841b08642018adf03261c9c10685a30b4a4e3c5878b07160237c46ab8b08841b111c5878129160e2c046f88b090a4245841064447a1fa043c6eb820d1602038456e44038432)) (q (ReplayFast.packedGroup 6 0x96601286b084832aac7048a488473296c7048a3684373f0c1939052840f4d948b29362819f165468482b326c20e94067833f0dce4e7419c822b0aa2080416b84cd1971033e9b085952ac2463c8a78057257e0b5c06782d8832f0ecc1f087c729523424159821d26c20e942c993650e021c3c39a819706320e247bd8179090e561c0f7c2630c81065e159936104560ce49858101029e2fd2096c1a30b2a1c4c6578197289215fc89d400f8176003c03183e10259065e1a98207069904b670081a300121c4ca9b958b195e108c2d784051076223a082c3e1278e54da067c4cd019d003e007821d01760f841de40b18b1a06cc0e7401d805204a4200400f817600243e383e100c6164c3d18713032e003c00e80b1057e04148e2834b2302092c202812c820b0f8400487c701620afc3898593061e0c3408283a3074207bc2028f7b0aaa1cdc82c41ef80121f1c1f0838f0fde416200ec7130b2600241f083fb0f8e098400e82e5057a0afc171851508324754457919a803b098413187130b2600249b083a52302463c187830d020a0cec202805726a2475412c8835111e4ab42df82a502b2037a007c7130b26002400791c52a420d2a007c01d01621c4c2c9830f061a04141d0820706a6069400785c70c9e10943718ccb26a22edc39f400f801e07bc32587371ef64d4466d82fc81631c4c2c9800926c20bd48c0918f024e048c1a1401d8e26164c00e82e5057a0afc17185150162551c2138425033a32ac97e855a81631c4c2c98009043647141a5855b256202c210dc2e305ca145415e87130b260024299830d020a081c1a981a523aa32ac03594d5149a1cdc14942078676554a00ec7130b2600242999361074a46048c7830d020a101402b910f02fe4d4417d86a90c863324a6a871f003a153c5268b65254a5184502401d803a30fc9528e6d140907be8d28b68832f1c4c2c980090f8e0f84a6993c72302463c202833b0f124c2c9af86710202188c34e40bb8f46020e05d86130176018c2c9808300c6065c5738d4d15dd065e8d28b9f02e31444345922f01931dc4376817f1a9e155205dd2850176484c58b40bba50a07e404180bb2656484c58540bb810602ec11c920d265a2c2a05dc0630e261d240fc917b02fe0d34183837f0725020e3d180c90176020c2f041138366314a041c083019202ec08980630fae164c0f991a5123624645cd851d072e162c0de924b16b604540888ba3245e082c21c817f031e060c09987ed0b061bb4205876b0ee2117c3a287470d1251b2041c0c90176020c8d28b7482973c441918f1281934a1405dc0bb15da020c569811300c62b0c064814b0f462bba0a5c3d10a3a164c45e88b90e861f94376854f1052518c3f68ae5081605fc0cd858b18aa08241078ab10b4603849c78ae9091e0efc01782b51a7103264ee81892b061bb42a78829081605c205dc083032e1e8c064408380c655c40f78113026208740418a1915da02ec8bc408383de044c03187a30e26551c2a7882902fe102c0a58355242214640418a348297279c0a58b0083df018cab887a30226127403187132a8e153c414817f0816065c0b88335234a286a0b8c9dd15ca052e28e808282271e8c089402b980e00ac8bd411380c6164c089817102960f440f78207123a268408082190d7606f49259263245e043c1e5817f1a7e0ee471d420780c6044c0b8814b250a07be2e38aef162e260446f810104324a2c581858b0a2e4ca434293dd180e2c4437684351052038c20592532595052e0b8811300c6052c0f981ef1342286c080858d036646bc9258b75021e1c4c2a7882915b22e6c0e7807b010e059459684bf162507be0cb895f1469065e031917b190a301a0a5caef162e052c4f44171a34a484c4ba8aed0e8623d43938d5715d1052e8bd81ef180d045e20d854f11a21494380841c8227044c5a9806302262b4453481171bba2d1a08bd2172a8d044e7048ac3022648345a3411380c655c4aa3817f0226484424e833513f1044e8bd8ac281670b7c16e824f0d4d018e3d28000808f00d42ee8046800300d40238d3b006a011c0c985850002150420585dd14d2264c3768b1d063e0d043d183b3162e0f8462782b31a120e949b080630b361c9c05981f10b4a549c4d7878b087a007c0e086a903d6440c14a851304d102ce15993610a3a236446e91cf040e2c2407084d906d60904342869923361cfc32586d90d52440c60682fa80c704c447740478f46011c0318adf1c122e2a031c7a3022600d400081f306ca14742c2850501660f84023838500c6071c01081170b9e46944848b4b12162e141d98c4f056652a40de83a524960c1ca38810f022a044487282fb05ea2e0c12d821b028e1ea43da880b0fea0e0c15583691ffa3fcc38f84e90272078c7064147830a05c208bc1f30002011c7048995170d044e02381130f462b82089c047000202cc3a188f515b62b041d983e105664d846848c4f116222d403181310b361c9c95286a922060bec289812b27e2065c0f883c5135e2c7c00b823a808f1e8c08981f300c602cc0238e01000246944a581bd24964b640878bd9022e2d141df82490b9e00243e383e1111e20d401785af0b7e1d8c15e80df05f6038435f8b3b220e2c7c0bf88ae822f000402380b307522f3c872932b17a9044e0238b17008e00d400080630166) (q (ReplayFast.packedGroup 6 0xecc004830906e2301c82486ed22fe0e3c505400b87b60f645254001801600042c980bb0046033c1a1871319060f841599337278e0f3418689d323020fe419d93c105f64d7c958939a8017008c00587a30cfe011c0a6920f1af50536550932d1511011e10b8a3c80171e8c12080cf00161e8c0118219008e1f1c1f0814d0e8638243938875130505360a69337061a0acc450829515421e2462f85110d5208e423487e905221b6a0a6c9bf1c122752023c0cf00161e8c10c8197029a00d2011c0470686008c05d40478686033c080932100161e8c1938241019e086408081b70486245460e82b5008e193c56741b78476163411c81b7008e551c389854f02fe4bcc520404786ca28f4909804686cb388c54483d906c90c9e1a18023819e0404990894107c207ec9a0930b266e0934187830d064e0fe4a088cc90c86008c50643438f46033c0058343017608641b4434386f2033c005821906850de6067800b0432065c3d180cf0016086401a8241029b0e84704814c86d319fc0bec36902fa0de41ef8a3c86f30da4544414d94764c7c4df40f58e2620a2005c00b07f60f2c3d183e1017605f2005c14d0f46338400581a30336068405d80f5113e484c44040f5819e166c35d87a307f203d476682899142484c44240f5819e0fec69f837902c1002e67087a30106033c1c18a172a46002c670859b0d7605341fd83cb0f460efc11a8231045e08cc2ff828917ce03d21dfc035019e0fdc1fc83bf020203dc76685cd2986315a1fcc12918e10efe0678d3f02c20ee403d83be87ef2c1c054802927c90efe1df83f8870700d4670814d02fe0fec1e587a307ee2aac9a28a7a829b1e8c6708083029a33841fd87a3079605f210bd32d148505f610b867e829b33840be84210299085e5a4836482fb0e0c67083fb07961e8c05d821702fa0d921c1cce1006a033c1fd83cb0f4652f42a181e5077201ec1c183f981760fdc2c28a9b185a194428b845e8707079403d80cf0f4633841fd83830a860ee450b94bd2a461e5c01a83cb077f033c05d8585077e0fde6d0878c877f228454d89250ca2145c2909207154d0e0e67080350f46053405d821704764c7c1c143a193aa4c7c53d414d819e0fec2cd8543107e07940f486bb077202a40e0837901ee056c0a68c011b6632b44cc826f0bde44b4a824379a64251fc15a82e705d214548df4365951227546148a4a8687065c000401d8bfe007212cc65728f5033e3d280ce829316ec2da93170ea904162ca914f26d64704ab040cf820a02ec1bc80cf020a05241218987195e0002082c1050f4609020a4c7a3020a0d0c12c81050f460d940a4834307c223ba1b2c10507660d0e05d867e8293052408287a30686085e10b83a086870fdca544149819e04143d183fb068608bc1d08149042f000410b4343819e0fec08287a306860d945f781dd054a052439c826686cb041406783fb07421e8c1a1843d0e7252b40a480bb042d0d0e0008a7886831b4481542679f9a45fc21e425b813a49220f1c09914ed04160f180bb03c6018c12d810506f1096e0f1806304b31e8c1d980cf29520f843e38149032d09260bf9293106908ee1b289c683df0d4c0bb834a83c71e8c0f18217159a292a0f1d4a9043a0ecc1f087c7019e096c3d18149020a092401a81e31142382443a41e38486261c9f58685266e0c3c700887b0566078c3a1836d03ba21ac9758763111d078e0708a4b153606f45ad8b67154e2a841df916c82934cdc159947104b2078c4d783190b8617cc2fe81ef111e052416c82d7020649620f7c5f70be60efc13086c32205078e0168d09266e0acc00b8201038205dc189823b078a4b444a8919b03de078a12dc95b0f4638244b64149a7f6091c1228b0c819f096c06783b90766052212dc0cf12ba28dc07a8e09037a0ecc52d82b30e660f843af83ab0cca07c436092d914a9033e1a183f9019e05261a1821d0176018c1f08400819f0d0c10e87a30292292c52487270e86484c51e83e1056623d49528a450d52440c33282fb019e099c0958e0108aa36ca0a4c7a30292085e7049285151105263d1841d07c20acc1d2830702922aac1ef8a630602147410b825b20662a9417a84eb05ed05263d1841d07c21e8c71182b30b360d040de851d0292033c20186a905e2510c63486db154e2a6c872829488070acc33282fb0e5e18fc087873f04221bb45ee85a5226d033e15983a51a12166c06782bf0a264fc20a4c51d05ea0bdc08786a908060524a2186db0dba2a6c03d8aa7052a192ca2f441d92b625ac711896c880304140674383870629b21a1c34329520ee21bfc37125f50d0e1a194a901750d561b88f3686870d0ca5487a30cfd0d0ea5487a308020fd4004835506fe0f6c907834314760dc44dd43559512258c51e83df06a910063d194a908020fea20ccc792a650a26144834a88030f2c1de8b49250a292a1deca891c4628f21dcc0bb01e90ea63af883507550e8e2b4857d03d90e860318a48808f2c5c0238a4a871f33d49a7436986d2483c1bf438394f6483c51d437f9b32292a1b4d21314950d9690989d486ab0c0479d43438602256a1a0c30112d90ce62e085b109a60b4c2684335825200a463b43278566199488192d3108232aa15fd47105f60bd43218cc929aa007caad42ab897e28c212cc20304b10a56550868b1555) (ReplayFast.packedGroup 6 0xf8c1e143838b260de409683c30012084c3d3872d0e7e188438d4379825a1e9c00d83790c72002410986190ce21804398939b093a04b41e1848719ca02fc1e482d105960b5439c91950736455c41494910706130c2599526870705dc00481ad00922cac0d58beb0e7a18e40bf83830cc6112414e858105e2075c61a880312fa35bc4b383b329120e821d9c0212b1226a21c1c3c3072a002489d82bf07860e14097813107060e5c6aa83a127b64d141f583d315f10e86499934515250e5e1b7837114a10e0e46793451a762be21bcc73906f204b41e187a70ec21cc48ca83950f3d0de600d812d07920f0c004821306f22f4c39987a686ff00844678d3b15650de630c812d06ca0da63d3872d21750d9609683c306ab0f8c19343458686333c6bb83291a910d0e1a18b2319d50d0e190832f1ab90c9e09687a685bb166c39f42d985b239e41948e6e85b30c841978e70857b0af47ff83211ff50af619783291ff10a4614882bd209e0cac84742bd85220cc41919066852b0b8c0b042919e163b9c1928ef284a3152c2e6424b80021e941e342499f563f541928fb8843b1424288851d1361084e0968213043a24d447f8233046208d446081bd0492221c925810f1bba243c1f183a528220f22124c12d0426230449c91a5110d0876109812d043a1e8449c421d9c12230210cc0211101084e10c80211102008443880211c120f4c0de889f042607c411982351a85086610c812d045e08d410683cf043a09244a4824b10c645a417f884d068a238a125c385180e0f0ca7f42498432008444d421d879e30a210cc7a10042227c7048870841b008443841f7825a24e4010889e83a74c8400741bf85b2003a0b1c921001d039e2d7934c805b006c1198dca805344fc99186e90f0d00762c681b306ee074a00dc12d003a058c3d0802101ce228401080290036102401685ff080e0fe427e86a90ac221d20b1c163003b1e9c00e80e6834b1e9c39a949081cf039c096c001001d039e073812d004255e4423412d81ce04b449b88890bfa17fc2f688c51bba07cc48991a301c624ea073c12d0bfe17b40d28903126e2314711893b250a039a0d2c02110fa00842ff85ed10ea38248c588a1066e2212096c12d0042058e46287a10be904b6423888910ea04961e9916881f30b7400740e7866e244a071c72d15fd02ee19b80638e2224bc1a940478496356a007c2950042058c05d87a315a21c9c03181250f4a29a43a1800f158222a445388ab025a164c023840501f225c466b8ac9084a0f4420d8ac70b1614643b5876d0dda1bc437a868528c64a940bf819b0d52082410789430b3e07d40fb80e7233606fc0718acb0866123c87a84fc81f30a54010816300c61e94534800f01762b043d18ad1115204b42c98047080a086435d8251149a35342a180a71592015c0cd80f9173902ee14a802102c604b40d282190175069614a81f30042058c03191a30f46003c1a1812d0b2602ec35d837904a255ca05dc2950042058c3d181f300c604943d28a69234623e40de812d0b26011c2058405132e02ec28e839707a2106c9258b6516d6162c62a922f08720924526412d801e0a5401081630f460da2007c2950042058c3d28a690f4600240078ad10e4e47241e583fb052a00840b1812500c604b43d28a690f46003c568872713b247241e592a50d5e2b2c35487131906011c202821d0252513c17e82fb275e449415e8ac706a64754a3082611499049614a802102c6020e3d187a50105011e0238295004255ea023c2950042058c03181a5256a29a414a802102c6011c007820c808f4ad453480470e860a540108163034a164c193834306ca22a445682910d760dfc104820f0b4603841c181a1033617e41288a4d1a7e04949c78aca84a309ac1b8835504a23c4c13694af19023c8a1c1c5431d6a0dc4526437f8b260dfa023c295034a164c5688b4b03e6011c193837906ff05fc71d85430aaa07045268251273a0dfa1bcc295245e2b420d2c2950042058c1938219034a0da61a1829115a207cc0234291a34a50d44ec41a5852a4ad4010816301060c9c10c8a690b260024389800f0aaa46044ec8ad1115a05fc0d2819d0b5e16c47368727239229341e58c03183a0a42193d2b514d2164c14a832701760d945648cd712e10c9e95a8a690b0620a4376832686cb469414a4343958246945a5432782fe49c414ac29525d2348c0b14295852a1e8c14a8ba7169229aa14ac29522d6058a186c72d066e1e3c35b85eb1ad90a560b1830d14d60a54a478a5c852b270c43c8a390b361cb48ec918b149a0a5452f430d9c1228e2184d2a1083d0a564a38336836b06d40db429187c2223a144c021153909f62e487148483239c0108876847708cc98342399566008451b4217842e40ec82086c72085085e10b86d10d96411210bcbdf207906de65886cf0daa430a0dac6cd0dae42fa0cbce5f1f9212947e2417d836a3ad20a6c07b0161045e1948f1282170b9413e40cf87f20bea05dcb6919ae265a023cb4b235e2812000c7a50001008e10182b91825002e08085c7022d00063d18001076602ec33f80010f460ecc05d800902fa002c53d8e231475002e00083f5019e00041d987a3017608642cd86bb0016042c053955502fe53040e09345006a068414493e4801700043d183b301760ef400583b90002)))) (q (q (ReplayFast.packedGroup 6 0x1a5a0a0ce47028a0502387cc21218d1aaea2a83e70d551c1e51b83e714a1088e125822302f91c160ca8344822f3d7408b8f4881e700fc8ae853d10221f3446780f28deb173c9e546f19eee3d541978f188987130c8fc46e380120e6c0bd83148dbb1b747658fd506623ee236ec6db1e060cbc77846db865a0ccc84346cb95fe0f0a35cc8eb02aa325235ac78100b7016c12546b19e7e396409a8e928d5b2a3c1f38a448d57147428b89788513144428482890d491a9e1258d3b119d085ea198021042d1a96288850917691a6e010894c8d2b066c01743e787a6523c12543d780422752125c00907ae04b434a83e70d3607cc09683d70012092c3528b7c84970f9c004869b037a1cb40f983d7025a23f4480824b0f422dfc925922f041652440c8818516f614245b686528d4b08240bf812d00121e841eb8b7f0b26092c35280c916f11a963968213084a1c6ca3140c98a221a2c064469597020f9c8d2869a87cf00241eb812d14dd092e1eb824b00121a6c1f3855f17024844537455f8f420fb612583c287cf00241eb824b16e10f5e004802107ce1a6c1eb8a6d0786483c3d08a7a87af0024010855f14f61a6c1eb83ed077629e43a1876d0d9215822afc38500121a6c010872d0d4a1e8453c82b307c61e3ca4886a914ea1424a2189610d4e29c434a8a730d16157c932876d07d216949c846958042127408085250d2a0fa480388231d051a5636d8e6b1fee1a5400146a7a7f213c2352d3030d3700240968ad5004228ea34cca6d00422dc234bc9f31c8e04cc7354373938a0dcc4e4469590421f1210bc5170a122a620dbc5650a6e14120dac217036a1b4c0db4693887218c2348c2b501bd1a3e13d8fd88d1b24bc388834a8cff1cac39783db07421e1a007d25105b90006000800e8047008c007427d84fa003a11dc23b001d002e005800e86730ce40074667a66e003a26ec4dd001d19965a1800e85570aac007436d86da003a32fca61001d0f361e6800e896712cc007448d891a003a243c487001d193ea06800e8c8f275c00746439256003a320c665001d18dea08800e8c6b21ec0074613a792003a24ac495001d115622a800e8c0b2454007445188a2003a300c9ed001d17fe55c800e866b0cd4007422b8456003a223c447001d0dae1b5800e8bfb210400745f9903a003a2fac817001d17b6a14800e8bcb1f7c007435986b2003a2f0d20b001d17665a6800e883f107c00745b7a9ce003a2dad4ab001d16be881800e8b474d04007459fa6be003a2c7d30b001d15b6a0b800e8ad74fac0074405880a003a1c6c38d001d15a65f2800e845b08b400745639a12003a2aed0e1001d156e871800e87430e8400745538d26003a2a8c691001d0b4e169800e848b0914007424d849a003a167c2cf001d0eee1dd800e858b0b1400742c98592003a166c2cd001d040e081800e858f0b1c00742c38586003a15bc2b7001d0aee15d800e856b0ad400740fb81f6003a121c243001d0b6e16d800e8a9f1a64007454b8d2e003a123c247001d093e127800e85af0b5c00740f781ee003a07ec0fd001d0ae615c800e8a87241c00745158d36003a080c101001d02ce059800e8a274e7418c85eb0be61cac33182dc8a0b100c27ac4390e7d0af615e8f911f2a0c947c9425fa26a097a000c001004223c418244e9873e4e220a4c67d0705006e00d8148861b006c186423b803608ea005c01b001502ce00d80b289c7006c87a44dd803645b225dc01b0d1d12ce00d8d52891b006c5b7448780363492013c01b004d11a600d8d2c88ab006ca0a445180362f4a223c01b141910e600d919a886f006c2fc442780361c12211c01b10bd107e00d94ea883b006c4474409803653ea203c01b28ed101600d8ecc8807006c3f7440180364e4a1fdc01b10690fde00d865e87eb006c35a43e18036210a1edc01b0ea90f4600d9106879f006c40d43c9803647521e3c01b0d190efe00d91ba877b006c8cb43b98036121a1d4c01b21e10e8600d90d48707006c300402f803600ba1c0c01b07510de60e0858086d307043d84365834e06ac02b958485bf15f42b6864685ab0b7c00742b38566003a168c4511f8903fe1b88c2e81c72bcc0108a4280b703fc02d812d0f4e04b41e187010c42002410980e285971cb447940ff80b60de409683c905a20f0c70c94630b261554311836880b7006c1de83270ba20ee400482c106f204b41e482d105aa0f0c10980ff072a0e6c1c1872d0e7e1e7c30c8639017e19c49cd860122ae0c4c02d822102fb05f4165832d17f10b2e7ae83331e25016e00d86390c322f5c0f5805b03860e0207fc01b077a0c9c2e883b906f204b41e482d105960f0c00482130c9a20b4a3c85f324b21cac0a5822106ca1dbc0f8820304021ce48df82a503d653540d881c304de03fc1d08a51174a28da0a5c3bf10aa052a1dec379025a0f241688009043e0ef41df818d10aa271478943bf9d663ad41908eac877b0f2416883c300120e541c183b287730de409683c905a20f0c2cd873b1c320ece10f817d031a3314199832d1eb905f60be8ec2874300841bf8b350d662cba1c1c62129310de600483830356166c09692b9003600241c18beb06f205fc09683c905a20b2c1e18213064e0b0439f86ed0c4251e4a4c9259093a0e843cf876f106a01241528cc904de0dfc4c98a568743) (ReplayFast.packedGroup 6 0x10de02884370bfb002469b4437847e01440048cf7086e17f40ae8ca08bfb08bc29c856f0aca17f423f44378a6625f40288533025a090c21b423d882a08f22fec097080910de1808303166908fe028800580120012028c22f00a210dc025856f0aca52e423e85fd05861de400387c3025a323c11086b5047d1de62de85b90a72025c0aa80df005d17f621b94b90096014411785390aca17f431494a51a264a3c3bd802f056a03e22fec43729723aa221bc12d0ef21ad41258c8f086e37d42b2856f09060144225866101fe37d455185fc8ef315942b784830e72323c21b8df50a6633dc6818804886f323c21b45fd8a6631cc6138d731ad606340108c98886f04b42b990ed043d08fe60d8cb71952129c21b40519d2e04b4028856f0aca08fc2418661297d08fe98a856f0aca52e423e815b047e02b41128cb719261b4c659423f8ade1594a5c847d02b60b3c69b9315059e4eb46c385fd275a4c5429994710da635446ac8c7f047e0cac5be45fd8da636f220ac415191e16e42d5878109b214542998537082a51e43c582c7000e127421bc533183632a465f8c63018203ca20ac78b0b7216ac3c084d9045e14dc22882c7025a1de4292844b0ade15cc2b285fd086e38ec32a8415090510de29985390ae215cc2b281a9068e07b421b82dc8f171de429287888f031de4292822f0a7213743c094e50f1304b41104781859e04b43bc8525044a328220ac2251952127411785330a72012c21b81a91966318c3048043082a204c88d878105a6346c5cc8cb7000e032c62047818b7216ac26c86b519411de62dc85ab09a20b4c269476f9f463334000476b9a5216023b4c177005d087627f821d21be26b23b0c73729ad1d561ee8a6e8e9b00d45be4745821e49f2392c50324891c5617281be87bb00841ee8a6d0e2a0b040108a3b04960acc1f1871b07550f7601083dc8e3707c48694715804229ec7048a3a8dcf1c9c42244078bca101a133c1ef04cd06de2f281b689eb179427a43f18b260fc22f1c31f0bc51ac6a5d82d68d47049c9a941f5815226e20a3c1f5028d0ec61d882128ad304b42b44071846201c2083c233020d008e1dd80228c1b32ec10945e59906084a243c797042508d611a86e7070511a62a58486886f0a6c64b4343801227c2184c00908d10af65d680211531006600a8019002e0c220a1c103029104f6033802c82771ac409d8e4102863a2a09dc13d299d04de3518f3f1d2604e46f6400d8276003415e81371b9d052612282d4828304ec15481370292373a09dc13b02810b6628a84d480e30334038802e85930fec1d642bd829227cc006415184b20f3a084c565021105264f98d26820f18e40a440398e1a0d4a000c1071f663f3432686b51f5e18341a182d905921bcc15e86d50d921b4c1248fb11f5a23547d484371bf200e400087fd0ff2444c88d80cb1d32054499f84eb093a2802000c6d31f5a23547d48df900720a343648fb1025a3c440ae8225038e00041788e99019604e46a24001825a0a746a8800114a110de09685e5086d0d0e7e686b501c20d0c16d44378e2a3c421adc61d19e50d0e7e686f3020e1ad47d786c91f620ba41728fa706b63e12083cfcd065e0c8435a8e4b0c22041c16c803d06863fec37982810d924e9c83487e10fb60bac3e587fb1d4220e41d7c02122cd0d0e7e686b5054e0b6a083cfcd0d6a392c190832f020e3f34326812d07861bcc5f082c9063e084c36a86c90f4e417c834875f0f3a1c6c1d780f702ba05d421b4107865e0c847e686b51c961bcc3928be106861b5482f87770f06034c083815d1e9d1c961978321025a040438dc2211e9d1b2e365832f0642357a365cced064a333216cc2d90e3517d66bc832919a10cfe36082ca834b002439285f5034a4e7419f952c8beb1bb40048213025a1b2c3a6870b07861cc42fa46cb825a1bb4004821304961df41e187a70d962724707873112651b2e1e186ed0012084c12586cb13be34ec3988a228d97092cac18189245e2be22fac02107ce0e2c3f28a48834b1ce439286b5025a069416182450bea166c0f1885d025a1b2c3a2474f87761e9a365c00904261e841e1879d07f61dba2fac6290dda002410985f50e8a1cb43a78b190e021b2a3a7c24b0e9a06343a5cebd1d7e1b4c75847458efa1e9a2fac009042617d40d541a58e4a0024109812d034a1d2c2fac70b0e8a0f0a0d2c24b0e4a052c39c8009042604b42cd81e30bea4aa435589050a5a14ac0d285cf091e209c26e84c502ea171416087790f4d17d6a9280ad03821ec463641a58e4a092c0a586b5025a26442fa84d507860694295474d849600841f389bf1c1e22923a5c24b001206ac0a547478e8e1d2c80f901106463b723a5c74b0e9a0c8c76f86c51db51d3680e86c520411d2e80986c5201d1d1e3a386c90da63c1c831832321151d1e844874706463c143668f088e8f418436690648e4b1df4096800904260f0c39287458f4e1cc63968b888e4b04b41e182b30442087c05380090426348439292d1067e0c9c6a1873907f601541524725825a0f0c1598221043e1ad40048213038210149ce8613048a0fec6a187a68e4320bc110471f8b2a558492b918e816b112c05a471b9cba0c94730471583ba0892388c3bd0f3d1bfe38386978b520084559414593421bfc4d54137827a04dc6e3413b8276)) (q (ReplayFast.packedGroup 6 0x48a4201866107760a5c35a82c32972092c1f28825169e27f436486d500a20d8485a405185861ad402a83bb07ca2094136824b169e27f436a8009296a0b3c33d805122422dcc26c86790b9e149c6ca4051877620941f286b503361c7c33680510442055c17a405187760024109824b03da078c6b38579005e2fdc06a845500a20512136c009296a529c0d5821f0d06329c33c4061859e1ad4161824b06ae0fb43b3877d04da0a445ac80c1064a008458c832b18761fc43fa911b0f7e1f2c03083228657092c167826d0d6a0a441618b59018219ac1bf83b3065610de330912086ff00fc1bf43b384961ad414882c316b219ac167826d018200248a794b700620cac1bfc60f094e20ca195d0811dde0cac82543618012084c3308403293a0fbc293432586ae0fb43be8325025a1e8458c8361147e483c54a4361849607e41b091ff15ed0d861258d3b17b50d5e1c28739064b0b3c35a82c3001252e4125826d05222d64060866b29b21fc43fa87f72236444c3df87cb0f7201841918ddb1dea3b5c019813f229a03bc777849d094a337c778432384961ad414882c316b219ac167826d01820024a5c849706460c946ec828d006604fc1ab4323912a00cc09f80ef093a1294253889d19be3bfa030c24b05862d64167826d01821ad41488009297243e401d8361092e0cc41918e1f20ba0a3409f81cb229e022414b80611fc10d8612582cf04da00ec35a829105862d6433580c1001252e41b088952046420409f80ef093a129466f889c86c300ec06080092972092c19590092096386c8a7813f04d60d5e0758021226109b621b886884471b2c2744117822e128478f83210d9600020bec24b043e05f20f0c12d0496186c30f80090bd6088c58d83450de6187430c85e70e7a1cdc32e865b06ae07841d989f704da1b5427494d51fbe0d8482685710aca29445978b35081a0dfa2b8d2b510520f0c3d394910a4d13a62fa8d4a84db0d14379826d1fbe309421dcbe929ad078612586f306ae0d140048cd11f7a53547ef857108764e6468a84e903c2112436486d51f7e1bd47f2457184961dbc1b0c3610acb0084383436194a20d8434b4357868a1284365800129aa0c841ab8f8e87674204194904a818b0f9441280c4844717ac30f861b0aca0024125864d062e51c418c82230c320e6416d81790c3a1cf488f83b3102a07aa1d9c24b025a0eca111c61f0496186c3268179002e04b41dd87a70ba21cf439b865d0cb633e40f582228acb092c0048e19062e1932079c4a701e5052607e8148867f2a4c57c833f1116305a19fca9315f207cc8d290d1250a0bbc1e5833f1729128619783250edd125e24b83310646405224bcee1064a3b5221bc4371ce20c8c73c443786620cac7374415872a0b2a06bc0d7019a0b6a06dc0db21ed00a686e8028866b08bc11981be861f0f8c00493fb0ebe0edc39985d1025a0acc33383ab061e16f4a4a816f049e1e2419a858f05ea1014130872d043e166ca6a43f792ca25dc0f983f7246e267a1fbc97712ca1d9c917831b068e1cb44b2897703e6266c428817f082a25f48eb807d0b3602ea1a3c347135225944bb85dd1bba25f44cf83f7082b26a40bf831b0b2621443989193019226921fbc977245e25921a3c7a1063725dc70489aa8563138c88e802e84ff138c24b425b8ee61d9211fc27f1e1908f6968857f05b9054668093a08197384c3479016811b19f433881be8107226c010893480fb1a6c096895480a3014409691a51add0146028812d12c90146622824a8087258c0418d70806b14f4003c0351725001629c8533000a00240218059035a4b3c16785b90b561ad426b84710ae64b44003800500860b3c35a82b10b7214cc96785ab2ad204b41128cb30da632da003c5390a660014004804300b2001c0d6853707760c6c1258c6f1a620cac3be8d46800f010c299800500120b3c35a82b10c5614dc2b8856529ed00160038739000e010c29992cf045e16e429c856500a2001428a866d09ba096c38693ac800b010c2998051000a10c43a84005800e010c31585370a661c741a3800480a3001c29980430c5614dc028807d0e390146028807d868e010c29992cf09820012028c53300864b3c23884c1045e453c1b58150800f159402887d1058e001c2998043259e08bc29b84510aa610c49ca80bf07ee18fc065914e80a3010c2b8856500a214cc02192cf0982023469b405185621cfa021c051001234dc02880091ac6010c147828d04ea361c67d8c2517f9010e021807d00a2090c0968415047a1a2c598423d80861054028824300fa00843458a52808701440048043048608f46b1812d047e2cdc0108a58847f0a345fe8e87194108f62dd8051008600241a385ab0f0e08bc29b83a10caa3aa203ec051001208f4003807d05a6362a11ec05100120b1c6c5407d80a200246b1822f00a2010c1a3823d00120a9c2db844b0ae2159403e873f045e02fc6068c251afe30ac5fe8d8f18a200fc060828d187a3504319423d8ae2159439f82a70b6e02fc0658479001234dc6c786cf1b05032e0048d37185633ec5fe8d8f018209dc7024043808601f62fe805080870144004844b045e10dc11e8007047e2e64169807d08f231d46bf8c511b16360c021860f0196128496b87f080fb0b4c03e423d80a208f40024437886e15942b787390905) (q (ReplayFast.packedGroup 6 0x661988f36802338442518c2320fd002e06b87a70002006406b872d01de008400482c10016014411083ed0496147400881f31a76510491783b502fe52441258b3326b60dc47aa40118a3a1cb42cd85d10442084c57c82390e2e177407188cf0b8e14cc08294930e661cc4a6a951b2599002e06b80110032008412581251a762f0c1f6800100121e9c39680ef018e145c06c800a818f00840798b368023006409281f301ae0fb4010800104961e9c2cd872d01de05bc0be8509245e082c0c78183002203240c68b3111d22394063865309c10046125922f0306063c2848d3b004224b449886a70d1603940de80dd24ba1dc4925844b16520474008418d81ae1e9c00483ed000203ca0bec24b1a7600840048bbd166603cc005c0090426085c005828882df52441f641258032008412580d715f2177445283ed000200243d3872d01de0494a488af4824b08e428480f38e5a1744299859b04260f8c399873129aa18dc35c81270246453c03e911e8033035c000801907ce2be470e8a4b0e5a03bc8f3870681bb14245d784350eda1684916878e81b31fcc5d8401981b2035c54986b507da0004004872d0b360374077870729221ab428480f3151602a400c8a8d0d160494a4392c8824b10cc6a78482803302a408081f523c614943d5801904ae1c62079c5090e5a17442c58651086a115c1f1878f0566102c35492750a02043c54682bf020246242d88d4281df069416e40dd81b2259406b83ed0e5a00241608a3f2882524454740d98f4e035e06b87a100420eec3d2824b15d6523a06bc7a101ae0eec3d2824b104a16a455b8ae281af1e941dd87a11ac903160968a7d024a28f205cc0b903f235a205cc1ff147d01f60d0869480df029c99e405b886e453a028c26d049500c60ba9378800300040378031077602e2018c00100de05e402886610e7a1ce4018812d03c20f0c02d840707320e6c2bc85730012084c16d807d018a101404a807505390316125822101ad01f6125810106ba088435586f080df000402887370e7a1ce4018812d00fa44ac3d383c3082a198403780c5078616ac03780dd07860e6402d800905b62f3488085c701b10376a488fe881b3092c14e81dd014e035e355852d0de103161ca839b0732198400494712a4e160427684f31fd20bd203ec00100a21ce4018812d00120eec8bf806f82fa1c8471d400180a21cdc39e8739006204b40f080c500de1e84037824b0776088c1f2800080df092c11183450c9a198432b800904260f0c3d3805b080e01bc8ca840300fa087c0ee829d1fd20fd41f740c58e72092c018864d025a01f40eb821e80fb045c12540518e7200c4096824b001201441f687a101ae01f42bc817307ca0c54000c0c5104a128400083211f9d01f6018873900a203cc06b817f07da1ddc3c1812d0e6e1cf40f0824b001201f411180d901de10642c0866321d610fc2318467190e08845b985f90b8a037435a824b0de60b6c070816f041e1c1a0b7c24b05fe1a942678283049101f6018873900a203cc06b83ed0eee1e0c09686b50e7a078400481772646181c2f9807d02de06345eb8be8831b092c1108cc119120cbc64e416f97c61bfa03ed3230be6198c2fb87370e7a1064643847308ee2cac5b98bcd00f903ce12580090e0903be12580090be64c5c991834481b30d940d580170a724ad4643853481af04b4018873900a2035c004824b0c9a06541f68b190e7a07840be8e3b03d608849ca81590832057c28582d90b9e2f2436e40d78496193405cc0091a510146096874f0e6e01443c7406f84760e648ca40518f3a07843d0805b0e6e1cf439c803100a1018628880e280a344b400485d10426184c159816f2922335415f85370626035c05c840500dd00c6096800929720b0c0288061229e52dc00b8055073a00c439c873d223e04240f581e50af21b8c1c7822107760e5428987a705be105406c82be806304b410f8739001201848a794b700aa447c112813100620b3c16194b9025a1ad412580ef1d6a3cbc7298f591ea63d7406080f281df03bc7618df31e8e063414681cb00422702077c3311c923abc75f8eb9018219ac25380ef0f921f3488987b9229908960048061296e01548a78051059e1ad416194b9025a0784125822505221ce43d0911f07861054896844b01fe2a8c7978e531eb23d4c7ae897d0cd61bdc26d429180120184028812d0f4e0eec1c7407d89aa18bc2ba843f264d0186330800900a251c43718061052e0b0ca5c812d0e7a1cdc32b87a70f061ddc1dd8837062e34a418a92d10bee007c03e8291089216044c483e5043e3292148c5cf0b0213bc17c407d8d86173c55d85c480c3091414b8051059e0b0c00494b9025a078410980610c721e643ce87390e7a1e8433083c307360a44a38832306260c9437a84eb09ce037c01781c3181e0fc4125821f02c2200c4be807d1ade319c1a343258012084c29583f905e90c8ea3885d104260fd418c801f02f22d72148c5d1064605e4004821305220fe412586ab04423cfc7b686a11eaa0fa41a342918522092a191c24b001251c42c084f305230594006826d9ade0f9c1a3406180a210542af4051825a00240308055296e01441e181e10e721cf439b87a70012084c20386eb15fd0516019808880a301840f0812d0efa1e0c3bb873d0f4200241098055296e) (ReplayFast.packedGroup 6 0x294493e810f03e619344c281c7043e06cc2c685970cba1494598865f01c2058403d84711b02073c59a80c9256a2cda32fc12d03e62ceca9f94b102fe2cd458c8b368cbb04b40e3821f037d19360d992d88c671034224462f825a3022316c2b5042d186e172805c81771cb405d461386a620a42cf460b838644ba303c1c1033207aa124c12d2842144428b8248894f41f484284a71c2103ce201843905b9000600080f281df000407740418002010207fc00101fd039600080e48bfb000437d433580020cd2065c001019500a60008028811b000404641438002050a2fcc00119d1099e00082668593000416445f5800219fa2ecc0010bb1150e0008542870300041c042d180020b420e9c00103a509f6000827c832f00040cb45e38002178a059c001016517be00086668bc300045e345df80023c92103c001040d176e00086648557000415545d3800254d22ddc0010cbd0f1600083c485270004149428580020a1225ac001096916de0009218871300041c4422b800208aa2d8c00118250dae000836a8b4700045ff45a1800222422cfc0010df9126600084988b1f0004358457180023f322b4c0011bf5159600085de8ac700042f0441d8002107221ec0010879157e00090dc8a6b0004632452d8002168a289c0010b3d142e000858e89e7000472d44ef80024fea0a8c00102a113b60008c4289d7000468244e9800215a2273c0010ac513860009360875300041d444db800239f2267c0011fd912960008fc68943000485544978002425223dc001213511de000906c88e70004813445580023d82227c001213d1126000909c886f00043c344158002428a1f8c0011b1d0fbe00090a887db000481743e7800238ca1e1c001215d0eee0008e80876b00047e143b380023c521d6c0011bf90eae0008fb4874b000475b439d800241521cdc0011a6d0e660009092872b0004775438f8002414a1bfc0011ebd0dc60008ef886cb000464f43618002358a1abc00119450d1e00083aa868b00047174341800240aa199c00120e10cbe0009076865b00047cd432b800240a2192c0011fd50c8e0008e7a8643000472a42e980023f8a16fc0011e710b5e0008de885ab000483742cf8002399a161c0011c250ab60008ea4852300041d6427980020e92138c001200109b60008f3084970004801423b80023fd2114c0011d1d0896000901684430004710421b800241aa10bc00105ad07fe00090a48397070401741bf80023d8a0d3c00105ae131c0df417d888a365a0b6c00104363bda0a4cb270042293a083c0011ea103e60008ca0811f00048c8408b800214540df4089a72a551c7bf4065800209c200cc12d00023d9c00c8220808b04b4022405d800206fa019c44b132100660008033216240b400c82d50d9e339c8534019800208ec816803300323fbc17c805d04ea41ca02ec00104763a9c8168033216236943f587c10d9e429c1628225000238c411d8ea71cfe0584407812d038e087a00cc001006600640008d8b1b1a0a5c30f863f0cc6165c3b04033800200cc7f7805d00ca0a5c68380010b2e362c6c6876080cb0004856902d00663fbc10b82e504da03e202ec00100661c547f74033800200cc7b3403782f205cc1a64033800200dc0ae8e7f02be38c4019902d04ee08ec75380bd01f20b5402e80650262022c31980890896071c6838243029241cc0e58efb011e0c143fc822902da069a047c00103fd022e3de87c10f5a1ffc6ce89ca806f000402e8639066a08ec6c58d8d006e059416a80f92972323430f867d063e112c054809708d611ec23a810708720f443708581263a05f201bc001214e017411d8ea7205a04c40ac8e3104ee040412580371f920b1480285db0f761fe4047830506ee41ca01bc27700ca00dc04587bb0f7a44d43ed85d284970004677405d80023d9c00090ad00ba38c4816815f049507fe1f482e9212d0176000902d04763a9c02e87eb0f8209e47b382911cfe203c0e381fe85230004136c15d04971b5c853423b800208ec0008217029e03e4853902d05d61b3c858424980422a5a11dc1571ecd08960af8f66844700040ad93a505a9085e0008f6683ff00040968d1e83eb000422741e18002360a0ebc0011ec906960e18d1503d5068641490c50aa9065600082d4831b000407c417d80023bec85987b3214105be5c98a23082e2bda092d157283d00f601e870e81ff087c4ab40f38be617ac1ed854281df40a4623902e81cb17bc2fd869d0669037632e862c81b30c7418c82b9049a00ba06bcd15005d031e5df8bb90a022ec2028cab31c122ce2020c0410daa0d02020d0a50da640a200cd02d215a1b34858400b8676506a004c07d0b2a078a000c12d0016087c004800104961ad4063874b008200647a3404180820cc402840419efa1b4c7c040098082002c0048177181d002600480c7834a031a004c0c70082091c30580d70012084c000885d19aa1e9a020c0410d6a002c06b83ed01b21e9a020c0d707da0acc06e86b5018e092c0208ebf066606947c0404181ae0fb41c280e5000218443698ebd1e6a19ac02040e584963ac41968f368083031c1358041055a431a06ec6b500023c3c78d86d31e39036606c804f0c25036600482b30c26529c8808d42818f1ad406c800b043e000406340d9801603fc12540c79e6e01467ab86d31eb1))))) (q (q (q (ReplayFast.packedGroup 6 0x12d209bc05d011a1e24021867505f2279410e81371e7e3dd461287a78d9a3dc23d2c55326e91e5615b805c8efb0a9414280508da318f431c84fa8adf00844df43c18e7207ba06bc1950202056c02e80d11a3a06fc02e819501a2040468e80fd066a1dbc1e08f43196e1b5c06b8f7887831dbc36886d519263d0406bc7390e6e1cf40f780d6853f0a7c1e040058ade001467e43fd87fa02da358c6b10d2e30a433e43ed87da006225dc2e10975120e1c183bd0e0248a21f8d173064d078624180b6817f0e6c0f080bf0d9e0fc2387c3db0b9610da364c13f06411b1e3ca83268baf1d4c21b44158da600621f6c41507da1b4c1e144a385ae075c2298454887f0b0c21f834087671d641c441339c2a39a40998e9c875b065431083f68277059c09d804287570b9c10b432da6aa010a0b0c16106590a5614a82e3065b200c021428d8e5a0c9a143c2870daa1b1c1f64287865a0caa11bc28d076605640288237050e00640ae83ab01961b5425143ab851a0ecc0ac805105261cf439b88190bae1dbc00294d6865b1b241f7428d876601440ac8280850f1a04140c3ab05020b0c143832c85030a3414083ac875708841d5828304490ece02882df0e1e1a043be83b28e1f0b7c00c870f05ae056c36a81be8efb0a04083470f85be014431ac28d020d185e370868b0db9128e16a827b1bfd10fe2298472882b1b24362834087cf0f9c20a845307850eee20a84a307750fde0ca92e7042d027604e80b6863710fc05b404380860c6c010896d1c121df21bfc0e10c69010e02187a107ee1c3a021c7890efa0dfc8c5804286ff0f8c1e9837e875f13fc28781c8844f0bac10b403d826a089c30b87db007a1fec1d747a38de6008452247998b261c4c39690bb0c321cfa253c9cd00421b820b7caa700421bf2008c011094d04b6096816e867f04b419f4061825a018205cc12d0171031e09680c681ff04b407f431b825a0c6a1fbc12d07ed020e09680828eab04b43aa42ef825a0bba3cbc12d1ac9038e09680e2851304b41444699825a1a621b9c12d06e50e2e096838a8f1b04b4626478b825a36b23c3c12d182d1e0e0968af88f0304b4412477d825a35ba3bcc12d11191dde0968c1e8ad304b42b4476f825a30da3b2c12d22551d8609689008ea304b447e474f825a230a3a5c12d117d1d1609688868e4304b4460421f825a087a38fc12d10cd1c760968bba8e3704b45da4719825a2de238bc12d124d1c5609689228e1f04b44d44707825a2a3a382c12d17791bfe0968b7a8dfb04b45e046fb825a288237bc12d17211bce0968af48de304b45e246e3825a288a370c12d143d1b760968a248d9704b451346bb825a29f235cc12d12211ad6096890c8d6304b45b846ad825a2e3a355c12d14211a9e096890e8d4b04b454646a3825a2a4a350c12d15291a6e0968b7e8d2f04b45044695825a28fa347c12d15ed1a0e0968ae28cff04b457d467d825a2b5233dc12d13bd0f9609683e48cf304b45c0466b825a2e5a333c12d17290a2e64a82a100a108fe6f7828b047d19960cd85c700fa137488b4663866a13340e9465f8b2e5402326c533000a448225ac12d05be12d44b48b7c8a170ad40c6438d8f1e142c35b838c890302a405b427b84f60a347ed41f583ea120405b4527825a2a0c0108b90888f02b405b421183e650fc1084417831647ac9d941c9839202da1e0c26f00a10e06159875f07c617bc351834702f60e042028245042d0ede1268194872f063410b838d8c4a1a7211cc2430c0a09641a982b7061103263458018816f04b411c80c900422a6c1c6875f07c60acc05b89a2871b03240108a40857b0c0c16f4239825a0af2064c12d123e0324096823917660af670489a284731e840968a1d057a04b454589a3047246945d94239825a2a2c4d18bb103e646bc5bb91790796247c39982cb066e1aa436082392356259c09685eb123e111c1c683c117550af609689a3143a105c5c640c9825a2a2c4d191a5176604b4396859b1516268c9428b8d29221e8411c8bb11116259c0a48b770bba48bc5d7817f01921cc4a318baa8483090c1524239825a0af2040c6510a3650ea028c12d00a200840408a5b1c1208e20e7c12d072d02060968051047202043af83e3056602de38d8346810304b4403823880a301443d0812d00a21cb45598081130a02dc3af949128822cca05bc12d10122cda040c12d166e0904528808113de014405b8b350b0a47d459088090293166c3af83e301760c3c1db819f0d76107205bc12d166e02044f780510e5a166c2e88533016e2cc49968b270e660f8ca48878f05662ccc35494d526760bd205bc12d166e09045288ab3010227bc028859b03e60824015817f164e1cc4a314081825a020459881cf00a21e843968b3729224cb40a44051825a0142040c12d01021e840284081839e04b45288ab324fa043c872848f038e087c2938521010202dc16b4527825a4a5c3d341cf825a2ccc0e784ff156629440f9864d130a1d1409681c7043e294455981f3230e059a0e7c12d1666198c5978a51156607cc3268985038e087c0d985271662073c32f8b3b2a7e05fc0c48b352a8e2c8232fc12d00f62acc528927d021e071c10f9184839f04b42c692771b02073c2058b3502fe160a293c12d24fa043c0f98b330c9a261424e865f0a4e4582331c12d1566) (ReplayFast.packedGroup 6 0x16e400240bb890e02ea06cc23301b111fe2ba8784847f01ec11f40f38bca03ca23ec7630fb911ee28a870e84b71b9412d41af8b1206ba23cc5150a6911d628a866c88e31afca3e444b889614aa214c44b085110be225842e8857112c21540b7890a02da237c47d016d11b623f80b688d7147c05b446788de02da232c471016d106e20d80b688c7149405b44618a4602da222c465016d110e23180b68883118405b40ab815602da216c659016d109632a80b6880b11ac05b43f98cb602da1f0c467016d0f7e23a80b687bb11e405b43d788da02da04bc097016d026e04d80b6814b029405b43b58b2202da1cfc443016d0e3e22080b6871b165c05b438184260e0a1a8c56f0cf50d3e356802115010cfe3558021138d0cee6ba868286531bec01089ce85df1c740108aa085930f5c36542a9869e19aa148c74b004221ba141c6b5004221fa124c71f0042216a106c20d0e41086610c86a684471d3c010887284231ae4010888281670cd40594207846212ea0c7c445291503fe159829080fb03fc03e92b516321c2c0bf8163015e063a0fdce090e39063e1118b3a80fb03fc03e83268307468c33c407d8b261d7c1f187a10e5a13bc272808329221cc4354824900fa05c49fa81f300420a2438a87170e360844917820b031e060c329407da922020c1f1875f0ba2008437f94410a120844021810f00fa1c64a58828301c20e3203ec4ef0a66171c0fd9193040e01f43058636850752c4070852c84930f8c27787a1066e10943cc824f0a2503fe07f8249064d09f66c882b084934ad458c870b081605fc0b180e300c202bc94f822381c2193a07fc0210e42164c3af83e30e621fb407f41bb8c0e00ba0d0c661016d029e0538042828f38243d1413f8b9614542eb41398376051a099c133034204e409f8e448343372409a8dd282cb0f6c1d084368083010400c40afa59e1c2c057805902ca4ab48a74165a59e01643158df70aae02bc892822f0676059421b85f50caa11a20b2d125015e18ac11781a0815f4b3c892859100b218ac6fb822f015d0036006810582ca010a057c70b0bea1cfa056c18d005a0582054c04d015e02a431592cf224a37dc8d880ad0209023e047837081530134054825d0c4e2c648a240d7856652ca054c0af009a035c8d8842b107a02a206bc0af1efe035c2a8854b107a165415440d7815e013406b80a98152176a06bc0d70446084c0578f7f251217248dc8a9f03b201f400483e100d601444d692cc81af01342388255085a17242f5827d0abe178c3a9875507ba1a6433c92110cf902be7bf804d05060b24057842b01ae088e15a805c81af176c06b8d1d0329035e0558248815f0a0c7bf8223015e035c0ac8249a95e014206bc28305920652057c22301ae02bc1cf8b1884470b24141804d0bb60b247bf804d015616ec1118159049228ca06bc2c90506013406b85da8593557441e8f7f0b22152c16442839efe18ac96791250b220a0c164c55105531c2c27a4283a24a01343158df7259e3dfc3858591086e1d5c27a42518eea344211bc05907f6049210ed50d07c90736171828a834319541ed419d87be19e20a5c65100a1052611782330115033e2848706818f1bcc1ef86fc8107020c1778e090f05020e06780210f064a1433381f321a20f2c0de924b021e031c34d85d50dba1744041859b067e010c2f782b307020afa08bc07b02c1031e0678021018e0cfc02140c7819e00843c180c70106045c36e91790e5a165c1e583d90cce0b2c39983370d6e0f4432d873e822f033c010878301064a140a48666818f02dc063849d019e00842c5878303e6020c0de928521a2492c33383cb021e0cfc0e682cb00861e1c35484f10b3a46f41af83370292109436e91b5119d031e06780210f0607cc94290d10cce0f2c16586a90d82031a067c0cf0f0e045c17786e70d45045e3518783250a434c54381f10ebe0f8c07fc2b3068d033e19387830e5a52449428a8680eb11ec1da8329071d007e15b801e804f166405b401f842e023401380750342033c17d83e3003e056c0ae83cb0efa1ce40f280ff06a6087200fc08d019e0be401385f10bf617dc02e821708a219d4940801f02b23094144814a803f033c0138169011a017433a928103420bec17c85f10bf617dc10b80f701fa11442e880750f360a2410f82a90b36007c01782610c16014469e828319b9007e00f81c1105e09a2067c1a1042e009c02e87a50ce6023427282ed042e0a7411b40758bf617dc02e85f107420c9c02e8673011a139401385f10bf617dc02e821700ea05d429c86730ba244141d086750b8a007c027817705920f2c06787a5029e045a067c3cb00ba085c03a81750ce614e433a85d10b8a009c2f885fb0bee44141d0801f009e05dc164808d05f2033c0ae815b022f05dc0b983a70b9a09440ce8117043b0f7435840cf8be2007c13481750ce614e433a85d10b8a05cc012808d0bf613e406785d10e5a173410f859328023fa2067c07d0b9901d62fd85f7011a085c027802707f20be40d080cf07c6101463e807700ea098402885d10e5a18c49bc82850e7229920d0c05d0bee17ec2f883a1064d052e79f87a71ee904de39c877c804f01742a9805d042e17ec2fb85f1004e19cc04689eb064e13941f18789063a04dc06687a52ada4ddc176828b02961cf439c81a106a2)) (q (ReplayFast.packedGroup 6 0x764089805d031a187c0c0815b19a606cc1808069192610620c0c1e9022606047958f4304ea3d620f4c18105be1b5479382751ea9044e13581130d0207a20ecc1811871044e16f814d05ae036410b94b90ede074c30c818104d60c040ec828119c618e433881b302762cf421c8067080a12042c0828304aa044a141c17903890a060c0830105020a0c13a8f2d0d9e3c9a141d4071eb50a0616b80d90302055417c41d983b2322a12acce305e604ea08acc7d0169036608a80d903d306042ef40d181a22fc206cc181036603646458c9303b309d464d41b38e7a053206cc14d04d6012ca5c861f0ede06cc0f481af167a17cc31d93171a2a076406c825483d305341359151016906ce0a694b90ede0b14025861f07ba04ec09e81e902e606ca0f4c14d2972012c16283dd027604f40f4817904ab1ce41a641e9829a52e43b7861f036705341358418835f06640e081e8830f345405a4181829a309408ac11505bd05a60a6826b0c7e312c140414d85be041c14781d6822b18d416b41138aca09e400340c5832a186459e408786361184236403b88de02a405b4007818a044c043803b0d76001c19d927d021e1444284834f0a4e123c2774113807619740034111843e06fa043c0070076071c10f808701d314640df40878d76001c01d833b24fa043c05c81c7043e461c0b3403b8d7603a4088803b022613fc003858d02fe06240c586990552045402880870ca21edc22f4115800e062c15481890d3205fc0b4815b092a14a2089c0070076062c08982a880770cec00381c7029a00ea089c00702fe0624aa38698822303a400386bb067606cc8d481af022605fc15486992a8e12ea074c4ff0d76001c19d927d021e0a0c19f835f035e0c7408c81150222149c18d846b09fa0d3c244825501d206040c383fe86bf0cfc00386bb067602e42318461069e149c3d0838d0106105c0b882a8867f001c35d833b0f0245e2197c10105b1034e0698bf0840f1a142554197877e081a0c7c38f0b01001e19f8007032e0cea003c33b018a1aec0de818f000d0c7635486c12886149a12ac6bb0172473a10cc41b2569001e00382c10e5a510429386c12b2a13920c7c0c50d761a0c0de800702d608642cd95231c1216a4925866b0796043c08c872d0a4e1b0427285bf0eb61d740c7831d0d1a0e0a108d2cf1ab645120b4c00704220aa438982550a4e031435d821f025205840b4803b01c2040427f817f069e2c6488f808308160b4634584ae85531f4c542425585a20d3c19782a90f42020c12a840b0d161c9212ac7130b2615540bf800704a90cbe00387130b260cbc205855502fe095601d8254865f0b441a785030e4a1a1435789a70e821d0c449808285a3001c19f858d01ea102c20d8507086a115c22c864b010e09040284211800e0cfc06286bb031600ee19f803b0676087c070852524f902ce198847680772cec19d40358202010a008c4510165001e19d8007021e2d5c12a4007818a1aec19d80070f0216a2003c59b018a1aec05c833b037a00443d08083006a0b440bf832f2496498c105835f01c200ec08284ff04220d3c0b8868b11a6001a108c2110506127423184850a4e46f42988652865f1aec2c2858b000e05c41a7841b0b050b4691786ba806b031435d833b24620d84008859b0f42020c39685d1018a07ac8a181a5038200d416880fd00b204143be8195003e0aaca9442d1818a1aec19d8011043200bc07b82b5020a063425f941f02e20d3a01ac39508ee0b4439c832f0aaa00d2168c47704420ccc22981e084ab031435d41979c120aa2008c0a704aa1a64008815f0931023e0808474802300440538051090201ec047815306e9023e12a8699014e1262008c34f04aa1a640538051090214340cb837b05a213dc04f80a703ba163c04782c7229e004227bc34f08ab14340df42d189020d3c2868159037d065e35d80b9230e0d3c12a869909021aec35980070b2a0cec28680a7013e065c22a8685261213dc376855505a2066c5158f5489ef4ad43b8808288ab1654053861503ba06546898554832f1434678914f0c4e188c0cb86db245d095605380510902027c03d80c504aa054c0af815906ea0d3c22a958b19e2179c2f58623016511562868007085618ca1bac58b06ea149c247923d09ed0dd628385e1243d095606280a700a2120403d8421000e0dd412a848511da1bda12ac34f04aa103422a43758902145c0df4359873e1602062c33b28d60f4c98190d12912382419f83750b4a1a64154859b00a21e8439680c5014e251c04183590eda090c103868500b912b605383a68957040426a40c5804203121ffc4ad0956183c1ff937089f70c6c27d45298486011c1fb4525821e0582291c21f0085148624281290209147e0d0838d063602da289c0b7113211b2277c31b09ed04c60989558897704c468b444b8262112a25ac1310a5104be098812e82d704c43c4404382d6010a0b3c167008505a60b4804288c7118c021446188c2010a055c0ab0085025e04b80428903120402141018202010a242c5210085055e0ab804282bb0574021414f829e010a0aac1550085057e0af804282b7056c02140a18142010a094c1290085025604a8042824f049c02140f781ee010a07ec0fd008505660ac80428127024c021409f813e010a091c1230085054e0a98042800b) (q (ReplayFast.packedGroup 6 0x20ac1fc8aff064d004601080110056161c027808323ea045c38c867d03e61d443b08517025600e429780a3026e102c208840f0296148437f81390306074459d81bd21a20b0400381850a7a492c8de83cb056612cc08e811b0e461ca42e986a924da398c33784f0827300ac2c3804f010647d400880210256145c05181170e3200e409b840b0296148437f84110cfa07cc297819d037204e486883632379052e04180a7013e01442c780d90566057c0038207265104de010802b009e020c2c391f50256145c00880a3022e19f401c8d7d0322061409b819d00f6029c0a5845e833b1c643a887610a421bfc21a8653247d04de015853f0dda35f40bf8021009e020c2c391f50256145c00880a3022e1c6401c853b03a2001c1598217026e091404f80510a4219449e986fe826f085c0c686250426166c2c7842f2526101c6198e8518620fec26141178a2e00ac0278c6b0105028e07081010e3210341684011825600ac2c3804f0762037c00880e103a20672008c12b0056161c01c83b101be004405180a7022e1812008c12b0a2e00ac2c380390762166c02886510022181c09b8117031a085c34286250db21aa40cf92d1038600bc09181fb05f1067e095802b0b0e0ec406f804f02fe45ec0cec007028f0c3c19341178072166c303802b0b0e0ec415a82b3005e001c0e188b322f5004609585170056161c01c83b101be1dbc2cd807b03b6024c04f815308ba117c0cf8433081a1604396872f0e56004408b40df81be00e2095c02b0b0e00e40b580d900a20ec42cd81e30a3206fc22584bb0256548c121814709ba18b2095c12b02d614640df844b0416067400381d1026a0b7a0cec0210056161c027808323ea19f40f9819d21a1082e0b58228825705ac28c81bf0896013c041802b0b0e00e406c80510762166c0f191f50042043c095814716ae19f20a3c0390b36548c0a34209856a0adc01783d107060c441a6419f8a7216e42de8691005d04de0cf824d026e0d4a0fdc293038f18fc59e40a38072067c051816b01fa08e20c9c1e3005d05c63608326828f013c01c802f033e09346dc834329220c9a06fc0b1011a037c053811281bf048c07b81608163070c04983a6811b548c017819f013e0792040d523005e18b4671824f292a0ad4548821d0919013e3d0804f0e1a020408b81630259020602780390e1a17fc01585850762144404681b10386070405880070eb20204aca841c811b00ac2c2804f00720ec4386859b0ede04b434f808d0d0a15442a583a109ea109432593171be22d9c4c786de811b013c01585850762144404081f30e1a16dc9b4855c81031a7c15980391c021c342ff80210cfe1c9c046856b0b6e021c028855d07961e4435486af0de6138c15884fd01be10cc18d808101ed023601c859b005615442a583a1011a13d431e86390912122c13e8146825b001c058d213250a0e2a00dc70d0002150c5328757049e006c27a408d8d0a15442a583a1095213d42068424810f16b42df8436809f00ac010804f032605c2027c1c7016200e42cd802b1afa05ac205917b000e04b408b86b30902013c0fd83cb010e0824087808d084a0e3c0f0408d810e0acc04682f904d201dc009846d02ba163a046c6c30bd202342a8825701fa16d2104c021042a19fc87e86f283f70acc273856d07660afc2f985f702521b0c32041c7804205c2058c021016205c633e8e090cf102c6015802113261bb48bd800702c6045c05881f10b4a07cc2ae8d2b0cfd045e01081fb01c502c601580390162044a03ec77b031900e601c80210cf601f470482c880fb1e8401080390cf601f4942800680fb008401c807d0d961cb40158585010647d434b821f0e3e0cdca4883290a1206fc159824f042e069c07086e10c2e316a03ec0390042382433d402b8072008408b86e30cf601f40418593005605c4370407d822e008401c867b0dc601f400392110f421b2a0c5c1c306b1045e2cd81168313048c017412d8a2a04042da41178042045c003807d0d1e04b470486f0825b01f4467849d00420f8c3d0872d0596020ca4886b70e0a52c407082b3072d045e0108117250a1a3a08bc11715e2020a08bc02b0e921db43b38021250a1dda015c07d0056001a058c1930d66473c240804f8b3616140c986b3132615040d086ed08160b742bd81e08073071c10f8113004200e400380b923a6082410580e1009e02c412192850cf902c60ca868526524804041404f838e008401c80b923ae04b201cc1c7043e01f401c818b074a083c1bf81aa8073013c041807d00421a3c0f9922f031200e2027c1c7043e0acc136807d05be0d941358021009e233c34781f324fa19a499593b6809f1634010818b260247d4107837f0cf900e60e3821f004200e433e874d031654fc07080b08073071c10f870d048600e43238049009e0f3414a829c816349f4058810f022d0886149822504420d8439e873704ee535c17442a9a5ba0362147c2b50c090a0e14481be806b118c01a419d8796156c360819c818f031c37f816b0de614740df84b5050612740c988cf00fa1e2a141d22f0de5031e379816b24621bcc2cd8e3b03621e2c93180bb018d0a06029841c84eb12fc678425585be1b2416b41e98c722cf20ecc0ab008506ce02e84cd042d06061ad80888227014406cc2df0c6a03640a6826b05ae) (ReplayFast.packedGroup 6 0x1f40188b1900021c24007808f011602ac10f8034811f023c28a832f028610ba047c51b25ba06fa007c07d006200043848b1900461e842e58515042634842cd800f0b7216cc2df85c1091e124424985690872037c2e58515048a00bc0e080e6801f2c642e5851508ea134408184dd085e070422392d0800300443aa80230a2a084c00081630a86021c3ab808f0806022c00780d681174b7428e81be8063004403e87550046172c28a82130116040401880010a8600a43ab80d703564b74074821881af03cc12385708063022c08194b500fa008c3d085cb0a2a1c2c3b9873b0e6a1ce40d580310232473406b84d10b66039e2c0847f0369035e25c80330b8a111c2ba80b68117008c28a821308f20b6423a8b2b03562fac02b85b90b661244043859b005e0f3c39a80330382063a03ec0110eaa008c3d085cb0a2a084c028807d01ae11e416c82511ac22cac5f5914f00ae15a4017808b02ee046c00c40d7802201f43aa80230b96145406b85430052039c8a7857081af004403e8103296a01443aa87a10b96145438587730e724eb45e680310032022c8e6811a80fb004402887550046145403e810b05b211d48a780d7010d042e011851501be4eb48a780e70a85037e008875500461454045843d0e7206d404ec2e5053d01f603e81010602168a03ec02305b2453c0a84023802214540878023013a1d5403e805101be43ec689873902161d1a06fc01101be01f40288755013a008c08787a10602145439c8019023611ac32883408237046c27682e504dd046e008878d0d8a0dec19940df8a2a04040ca407d80220274385807d0eaa043c2e587730e7205440d580df0202040c01894b5054a4734225844681bf14540ca407d80221d5404e8023021e172c28a8213058a18a408e824500fa118c06f870b085e13645aa85b309221cec39c83cf05460b9413286450e8e05cc01740df80fa029c0af80ad8022046a03ec023058a172c28a80ad09b2123c03e844b088e04b203ec51500460b142e580ad09b2124404e821301be04e4013807d079d04e628a8023058a172c05684d9091e112a056c24500460b1404e86290a2a04e40568b19085d02b61eb846501be05ac41881e7038202b209cc09d0a9a00cc3d881ab08ca05cc0b583a6826f009c2ca842e81e3213c2c0409d8046027407882c5229e1762078c011021e15c43aa409d8022084c0008023021e1d5404e857108c6150c3ab82c5048e1764079846501bf4b7412a409d8a2a150c3ab82130002027408085d9032a050c315865f0a0902760088755021e15c42e58247042600040b285430eae04da011c5cb0426022c01180df0002150c3ab80f1048e02741098165026f112c2fa840302f903c62e585150116037c04380f10046095ca5b914f0df20404028865106020d0206fc5150456004439d808b0c52037c0118245085e027408785cb0a2a084c3b987390e6a112c24784d90eaa04b4690842309ba14e48e686f500621d1a096c01125ba046e1b9810681bf164c28a870b2b0a13040c6409d8a2a04040c640238432008a03ec38f085a0782011c38d0116043c2e58515042601f43ac8163004616c42e0820101e200bc8e0839f013a063426081e101be15a203ec7a100f904660b981ac80fb0464045846b023643ec09685cb0a2a084c2b48137079e527403e84c126f206ac6478175088e11fc0f041378232022c235811b21f604b42e585150ad20e3c0c684c103c2111c0d5412d8eae1d4c12d411b811614541098001027e150c043875702361d5c10982470a09046e2e58515011603c412b94b70bce1b0c1f6411988c6043c00887550f42168c181879681af035c045410f8232043c28a811a825705ac0b0411d8b9614542dc864d09b104660878773023a118c095811906ba14e49ce411d821e0474095c17b27390476087811d0eb252ca08ed471021e1454a51844b0202046e06b818c823305ac1ab410f842600040b1831681bf0f8c2f740c7824e0fea052d14303c100ae052802a818715f40ed80b6817710e40c540a38486007c32187030612100c62c409b850e006203fc0fd076d018e967842b01fa0652027c3e3000d00e618780068057026c01740218566001a008c02b025a00ac051803901be121c008802700423804027867f03e606f4868924b079601fc24080a5013605ac08c83fb005e36e406383c500c611c4204407f804200ac027867f037a492c08780df03e643441e580390146004496882b303860bec17a8cc903420902027c0df007238040518487009e020c3a1872700fe4b440f282b3038605ac5a483cb254a0db4354824d03120bea03fc03900221204223816b022500ae06f80390022009c05180bb000e4a1402780830e9207e4015852f04460a442c2917b2652301c0c881850d121a1c37686ef1b560d340e88307018601fc1c940df802200e401080df0cfa07cc0de85a90306492c1e583d90ba21cb4160810f022f001c01385ef0566174c15f80e183420b7206fc04f0106177401540a382fe00440278083005614bc01085dd22f635f4003840b23d6028c33e81f30b522cec0c182b30b4e0f2c070872d05825244244849f09c21bfc38c944108c6134a051c02b02fe013c8bd8007007200444c986ed1afa102c05185e5028e037a051c16b0146111c08940a38bca009c1d192cb03c2)))) (q (q (ReplayFast.packedGroup 6 0x18e031805081a701742188216812f006c03b8035002a110410b8053012e2fc487484b4812f006c04b40c387b6034a04bcc91042d01f6311939a80ef12fc26082da80c7006c00a846508ce0a1202cc3570b0100d6031801508ca119c01a801b00b201446f7823f04e5018e02c8051006a006c0b44059802a119400d8467054900d600d815d032a005423180590ef6188c2a8846707ae13d200ac01b002a018c155815d032a025c02b803480c7006c15584ba80b710f41a9812c802b006c00a805b00a6085a02dc09700b900d60ca8623006a2c642144015802a005c04b801b05560654063926b00b5005600a804d00a6006c1558161097604a460a401584660054061801b012e00bc155807d032a018c678926b1922056c2c986270516463c03b82e50b5a13f460a4015802a025c00d80db01ee065206dc097018d030e02b80970186031e00d82ab00f9030e00d80c311aa056c3be40c380ae025c04cc01b0329025e311827480fb065402e805301a1016e0ad828b05ca217202cc15d032a188c1fb403599e2014c1fb403387f60ea2011c07d01de1b5c36783c28037006c011811d043e041a015c1290019008e00d8035229e0164315864d045e025c01184bf098212f402d802b02d6118c053842f00660634380929325a215e40e0802f01b60ae416082528057016c00d802b074e0da40f2405b8036025c01184b1097a130425f80350c9a02ec02d818d28c6066c19387650582036c2e282b30409008e063862b00b204dc00d914f0046111c0d080e10af602da011c01b229e025c09f80c70c56016409b80350c9a08bc21785c72386199404c81e3019e04ac2fb80230202030c05d412b8c561934117843900e604aa09fc0c7012e006c3158059026e00d48a7864d045e0b4c2a984c9096e04fc21791c3087202eca5c8765064e003403982c10802171209fc43901c1031e3158059026e006c01a914f0c9a08bc06382d3027e10bc02d8d212906111c05b86e5001a15d48a18401024904fe04b80c70aa618ac00d914f0e020e0412c80a702d600aa095c00d01d317e408040cf8b6605ac08084d6818f006c04b914f00b218ac11780c7085e00cc2e387012526008c08084dd02d654b2063c01b229e025c3158059026e00d4326841b088e0684a4180b70dca15d41d19143035a05d46859457036a0bc400640c38e6e01cc2fc40238046135c2488380812f006c8a7862b00b233c422392cf006a020c09b864d045e025c0d080bb0dda09742a492d1252615e40e080c3005e0c9c0b5815d0582036c464818c817745d419340978036453c315805919e2111c0d092cb05ba09740f24035800202ba015c01b0c5601648a7840b00f6111c678803509fe12fc015841505bd02261b78106806b029c07484468037006c9678713006a54dc21081a30c56016467883b5045e05ac24092d10c0e08f40e18425005e082407b8123182101b60288069843e036200dc01b006b087c1218112805b1cfc22185808037006c01684810486014418084650a3a0caa015c45b0ab2117a00dc06d005a18ac02c8137048608bc00d90fb0dca181c0f281eb038613740b584631a22030c2128450803701b42e185bf005a01a4015822f003615fc0e181c109ba18ac117803504a2119c16e4035864e0b7421283bc803718ac02c81370c9a006c01a844307e1006e3158059026e08bc00d406d8c56016409b8243045e01b408084c10c0e052c26e406d805a01a43158059026e090c3b7864d00da070c0c581eb21f6150c146406d8ede08bc303802f0926171406a812b08c60412016c62b00b200b2034c4c90996142c034862b00b2171c21784810b9604dc3b7864d045e181c017828d031501a60b5862b00b204dc0d780c6805b55c4217402b80d208bc02c8e010c9a1dbc067813f005e090c3158137005a00ac0a382bb011201b405d4089845e0164017862b026e1dbc3268096805701441808e01018e08bc02c802f0982052c0ee802b0112050a0a5c62b00b204dc3b7864d00da062c1cf8737016d051e121805100d208bc02c8e010c9a1dbc067813f005e18ac09b802d031a154c25f8147001a10e4039414786021dbc01581810287146c0a0c651207504fe10180fb0572455c0c640c78c56016409b822f005e070c0f6802b238e10ba04bc4391a2901b60288301010a0b0a034c243005a4b74028830105bd00b60168101019e090c3b780590c561934117806908c612f4258806d085e17141fd8097043e0cb204bc0590c5604dc0e190e680d304040348104805b01641178097018e033c700805902021dbc3269157031a049c01640978486014404b815701b1025e03481010a4501b60af811280d3090c028806902be0362034c0970ede0164315822f02820fec034806d027d0506080876f0c9a033c8ab852c827f04041178d0d0aa61a4a04bc101019e1dbc02c862b0c9a08bc2178097046e14b2067c7590ebe0c9a008c011019d04e600883f2825b00443aa411d80220dca08dc011039d04660088da2821f004466140ed802203b2048c0110121042e008874481d7004407540038022000a079c0110e0d039e0088aa881bf004435240d7802224ca047c0110d41022e008869480fb03bc0ff86cd07dd01062f28739192900d6193838d0f2500c60a081048047026c31c8040801f05ac0df40018046) (ReplayFast.packedGroup 6 0x4041b581d503a6005415982eb0e721cf40b0882919aa34a400581eb043d01160068041802a040401ac5d90e1a000200bc10106d6074c0068015090a118c00b8d0f032a063430f82a7056600d42e883bf0f3e0f2c17082e70e721cf44148041008a04b4a5c8161043e012c12c8403036e3484375884f0ed5012e028811b04410116080819503a60034121807f00a201a417f80cb02be024c0404041800e1d2405c8390806f02c404640358ece0c9a00bc767064e1864080836b03a6003423185d1292a1ce400b8657080606dc1de9195098605ec5a0828f0629005e30c81c7167a17cc00b85e314ca04b200bc051058e0be4022812702460554034808d06160792008c069043e0764028400d801a1274080804106d614542a78023002e001c01a801b058e07d402583270f3a1b0435e8011089207fc1388399064618241c380c10006043c1ce87c90ca208d48898051105212848ae80a71bbe0dc2008c011006e0d0424b83e9066500de36b8473059e08ec06080ec806b008c04e8216802f0404159821702020104163801b0672306428a8355068d004e013848108d900360098101001a005c02082170cae074c2a986190a2a00d410f8166806b089c1738077064d005e05380750539004e080800d042e0ad40e980410c32154c21c8051002e01b42cd80130902024c59e802f0c7a18fc630853906f1005e028800d020201a404f801380ea0192006c1010082186400d82c7001a00d4009801700aa012c12685230b36320401b81e900b100de291859b05ee00dc59e8059a28611b201bc12d023601442f9831909d2088201ac10100820b1c00d8339006e003430c8035071a166c0f481150a4500de0919458806b04040e986190aa610e4163858f0ede006c02c803518320ce4017803700a20cf46c9806880b316ac2dc84d2806f04042c7876f006a00da006c10103a6010430c855308721454122829b0342195c201800d0a42148c29b81270246166c017884f03821d942c0403783a6163c017864908a200dc98b404d8b3e016a020c1010132135201ec1d50c722cf439c80950ed2335201acd1500e60412019c0bd007900c615c8006804b005400d8025006200cc026807d192900ce00a8031036a01040198765004a00c400d826f002a00c40da80410066018c012801b003e01642f9803503661a7201ac26b0cbe00d40359387045a07040344059804a09ac62580418062009400d8284806b006c29c8533045a034a019c515015100c600d8025002a018c01980350062019400a8063004a00cc01a80310036007c331843903660ad432f826b07be4e542998041070631840c38d150396228a020c5f3167900c600d801f0cc606cc15a865f04d6005431f82e3070600c403583df272a00bc05a819b0e02464a01ac033002a018c32f80250036007c7bf91450a6600d4118843904d6006c21d4035806600540318cf1228a14cc7bf865f004a006c5f687370e7201047f2802d00b605cc13f82888067006c02b873900b5009600d802500660bdc17e85af00a200d414e804d027a1ce40f78267025900d600a80228067009400a8063003600cc06982e700a200d40269395085e45140da84470156133496e813a806b006c06982e7002a0a2c01a80e924dd00d600a801b032a00d410b4033804a005400d8051006601640d982e7006303a40184059803600cc00a8059006a026a02cc21705f2014c0668bf1029e04a41414035859a0b9c0184033802a018c00d8033006a02a41fb4035803600cc10b82b3056a074c0ca801500c6007c011805d006a530c1f285330ba20efc68a915707920b0201ac05d0b8e0134299918f07ca17441df8d15005e01641a4803480b305e498b823480670054031801b003e00cc0d984cd09720acc17381b509f2016402ec5450a8e016a02cc41b0cc6013429983e5020217441df8d1509ba04c40e0931701e100ce026801500c633c49ba80ab01a20be2012c01500c6006c00f823100fa01c417080d3042e06cc2998cf1076a00cc63e844500a2111c05592dd17e2009421c81c500b100ce00d801500fa01c402882ed002a006c03e82e1003e098c13080150036085c01985f901ed00ce0318231070606cc67884fb01a6085c02e802f0936025c48b857501860c4c01940c387ca030c0bd848281870ef45fb869c812f06cc956407d80a6013403ac21705c600c2038c07d04620054031801b003e01441318261070614dc03a80c3018e01c415a82b3059a00bc04b817302ea036c68584cb0ace15dc2ba80cf1949036e8a285a1079204b2038c0d303660bec066807117e2053c0948e0305120442063c015053206d426682cd26ea0bea061c01b003e08c413183830a6e09840ca8217056a0acc04b94c3101a030c2d0812c81871dbc1e38124812f016c11a816d069204b203ac01b0dd21b9403a834b025901f603e826300a101f61e58231002a018c00d801f070601dc02882610f020acc13c83b906260a0410b4077877e1c42031c6230c3a06d201ac1510259005600a846708ca006c03b81cd003601dc15b8035002a119c2328063054201f404b8623018d025e119819680fb01dc00a846508ce006c03182a105c20acc01a80c70f020b340994077806a00542338465003601dc04b84b50b9e1afc031936d00ba085c069862300fa014c2998df70185)) (q (ReplayFast.packedGroup 6 0x400e8767000a008c001832709d61b0403c401d803a00143b3832b01de05c403c401d8022001434580190ece186403980670cea0cac1d78078800b000404c8011000200143b384f3064e4cb402740058022009c34580190ece0074032867700ce01c40ae8157042e0c9c002872d0e7a00c62e882f9052e5352013c02700221d9c10f84130175009e00887670d16006400e80670bf90076008868b003218843b3861907e2164c1c680bb0c4a005402d821f009a0124251400981320006000857b01160024047801d01e64a1402c401d886615ec04580110012023c94280a125910006004808f003a00d40008027006201b402780390042012a018c011004e027a000c01100620024047872d003a14440df8059000100c60088009011e1cb400e8511004e020c3458031043e06fc019846101e61c9420580410d521fa4325814d07fa02ac0284033801200dc0474031802200740138083071a0024047872d0a2200c40df8033006f0164046403380221a2c004808f090211840798725081601040f086a918b900c6008801d004e020c345838d0012023c39680350ba205ac0188157009e00e408b4031802212042888013016e102c32584a90e4a1b6424480f30d52026a013c0090f42023a00bc027088e005a00ed2850115005e05b801503c1004604a8033002e462c00840178066004400e83d30062382400b40318072013c096836f043500760088767064e00cc018918b006e04b403a801d07a6476403d805500a100de1be8106806300cc3b3809900ea018c044812d0ede108401b80470022462c01880a90ae6017c07b807c815312b40894089811200ca050c6a90081027e0648082813b04a427e409b88c2072203fc77b00fd02660b582bc812f1ce404340958106004470487a1002d00060008c1481270004108408d800212d201dc00100750216000851281030004057407f80020eb203ec001072d0016000800480f30004144406180020182037c00100dd01de00080e480eb00043bc4073800254a2038c00125a501b6000925880d70004846406780024e6a032c0010d39018e00084a6808f00042e640338002037a00bc00105dd004600080e2801f1204008400d8002382a004ce090115000e3ce83268003000c28e800f0002005c02840018002005401980f50426011c00680fb000605ac0044001801a005401980f50a66011c000810300064b74a53800d06ae0192019c047001a040c00180670606018c0d5938303520c7c1218033000600340b58103002a04c41e084a280c7000c006816b008e05fc00084c5020603ec2cd81e300d614e40e0819902ea0e9c223844b00c64732035c02f0122262c2f24067800600340b5804702fe0004041810301f6005408580d713264d14376812d0486184c0f7859b032501961ae806385820c9a023c00302d6000c0318047041a042c3018248808f018c001800d0002131c032844b064e02b432180470e061ce41fa885c80cb000c00684c708d6068416f830310ae03cca21808a80c7003408180fb1c7607040e18487005d00ce00684c7002a000c24e92dd1e1e3d0c79e86110fc5000600684c70002090c3ca8149006617cc131841e800f03fc003405f88fa001a02ec38502710166a48800680ab0c34003404b8712001a022c5b1000d01063c78006807b1d6400340358ebe001a019c001048600342638015084e037423d40178066005c01a80010ede000c00682a9098e0cd40818301007a02142258bf30b361cdc30384dd09c6070c3058078807b00cc00b8035001a131c19a80010e1a10941fc847a806b000400182a9002a00d4328802703c215ec38682dc806b000c00682a9098e0cd408180fb002a50f401381e1073e06ea00bc03300060034154826b098e0cd408180fb002e00d42cd83270e6a17443be90fb275a04240d281ba806b005c00180bb0551005e001800d0552166c18084c7066a040c26282c3010a0fe41f08425064e0ef4211839b002d00ce006862f01b1005e2e88d18801b00342a78195002e003412380510c3e0532006c015006a005c0018033002a003401e8041002e000c12a844b07b901061b581d3002e000c360825501b2014414d83ab0cae01da01ec0170006095406c8051007a019c1ab80f9064e010409786c10bf9010615a80d50c0a063416084c2807b005c001803384520b7c09a8320802f05ac001400d806a0c9a001c00d008200cc00180170bfa04040e983270ba2020c0018017001a118c07c81d705be1b1c3698019097e130c251809501420fec99480068067014400180170299000e019800d08c6000c3288051048e05740e9801702be00541218001007a154c21c86850106087c16e86ed0ee100f620a843e800700cc006801502ba055c0af801708c613fc24e843f068a136c156844f089a000c05e805f0f921f143e587bf22361f3c3ff803d0496457c09082af0cde137a01ec7cf00be02f416383ed05ca133c13b8145060a51ac08f4033801a00540ab815f02ba005c231828b034e0b9401e843f050a136c15684a50066113a01ec43f0d9a0f9a00bc04502020dac0e9800d090a118c04180170c72012c0ca81a7018a186415a82e50e720a7402d80a10079012e0228083002e1aa4080864b001a13fc025818d0d0a1b62025c00d008a020c00b84630c3e07a41218ce3090a) (q (ReplayFast.packedGroup 5 0xd41c540018002001c1a84001800e000c3d0800300020e2c6eb87a3000a005495a88a5003e1bb400e817f001204a40088051006a029c32192d10e4e04b40d883668003002400587a3007600041c540118006001400a801b002619446349481002240e435486850866025c27e400b88c20012003c03f004e00ec0078007005a05bc0198023005210cc02881a1002d001e001800f0012166c03c86a9004a4ad4704816f01ce0064018803921a24a14240805103e200f401081a1000e00bc00580a4804f000c01f8329004e1e84164403f8006001400a803b256a00fc70480e6807f000c00280150012118400e801f003605fc376803f00a217b4059812c807f000c004800508c2007c37680130ca2520463480110d0a1aa42198087013900ee3d080038006020a000c6e70001004653f8010807307f4000403786ee000201ac3d5000100ce280801080633b1c008402f8ac60042016c561000100ae8be8000805347640004027a92e0002011d2c90021007e4008010803b37c4008401b881a004200cc48b0021004e17f8000801f0f4c000400d87d60002002c0010132004c0078005043e003445280030022000440086ed1be205fc206850f0106006409686010c86024c02882ff206d006600888011be2143c19882d4801b000c04185c9236204b495a870b1632006c2b88057001a00a2009c01108aa003e001800500c204a418d808302221204009810500a60062002c00300220004002805105fe002400780fd01ee020c2e780690b360064287801d1a7a1ce439b85e520360dec06c812d02b2181c086802f0c1609ea00cc59b0b9e0c6c24080130076021430e84250a661724385860d07b617d4211802c800b001400480ab0a3d0016008850f037e000c0088009001e03dc287811100de530407e8083029e006400f82c50486006c09681f50f424ad439c8d210b6e00bc002817702fe01146f8805d29e6039a00fc77d053a1ce40018083010e186c27c40198006004403794c10106173c169854b0aa200343bd877f0efa0a74ab0805b0da205fc0ef81b70872100c6f884690c1602441888bcc801f00240078129032a059c082821f03ba01fc02d400f8006003c0408082801f0044004801908aa003c02140198012087c00c831b0025006610f80090032007402880a703e9007600880010a1e0bfc0a04019843e002430f801902a6029c3688b3c803300240154005848a00bc0e092d08007000400880050ece1a2c00c8071003a0c0c17f80770006186403980bf00ce19dc00f802500d60c9c39b873d0062303401186cf0775008e1f7827108920c8c19280c1007e097c3e280ea8007) (ReplayFast.packedGroup 1 0x2000c01b80350019000e00080030b1a0014028803b03ee00ac0bf80a30231001601d8029001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35724 : (runProg 6 (evenMask 217) (s35724,get4 s35724 0) p35724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h46 h48 h56 h64 h78 h79 h87 h88 h91 h92 h112 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s35724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R Z7599 u30 30),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R Z4960 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5998,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),Z6788,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z158,(R Z4146 u78 78),(R Z7752 u92 92),Z158⟩,⟨Z1000,(R Z5140 u78 78),Z1000,Z1000⟩,⟨Z1886,Z6220,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z7006 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z289,Z4431,Z289,Z289⟩,⟨(R u56 Z1220 56),(R Z5283 u79 79),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2050,Z6374,Z2050,Z2050⟩,⟨(R u124 Z2975 124),Z7279,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z460,(R Z4783 u79 79),Z460,Z460⟩,⟨Z1430,Z5616,Z1430,Z1430⟩,⟨(R u107 Z2241 107),(R Z6576 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3199 128),(R Z7393 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R (R Z7649 u88 88) u92 92),(R u65 Z26 65)⟩,⟨(R (R (R Z827 u78 78) u79 79) u112 112),Z5014,(R (R (R Z827 u78 78) u79 79) u112 112),(R (R (R Z827 u78 78) u79 79) u112 112)⟩,⟨Z1771,Z6048,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z179,(R Z4188 u78 78),(R Z7778 u30 30),Z179⟩,⟨(R Z1038 u88 88),(R Z5171 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1955,(R (R Z6258 u16 16) u30 30),Z1955,Z1955⟩,⟨(R Z2783 u120 120),Z7126,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4556,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1309,Z5342,Z1309,Z1309⟩,⟨Z2079,Z6426,Z2079,Z2079⟩,⟨(R u43 Z3011 43),(R (R Z7308 u16 16) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z500,Z4858,Z500,Z500⟩,⟨Z1509,Z5736,Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z6634,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7432 u88 88),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7678 u88 88),(R u1 Z43 1)⟩,⟨(R Z908 u22 22),(R (R Z5064 u78 78) u79 79),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1818 107),(R Z6106 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z6885 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4214 u79 79),Z7838,(R u1 Z200 1)⟩,⟨Z1093,(R (R Z5209 u22 22) u79 79),Z1093,Z1093⟩,⟨Z1982,(R Z6288 u16 16),Z1982,Z1982⟩,⟨(R u87 Z2833 87),(R Z7185 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z366,Z4672,Z366,Z366⟩,⟨Z1350,Z5402,Z1350,Z1350⟩,⟨(R (R Z2177 u46 46) u170 170),(R Z6476 u88 88),(R (R Z2177 u46 46) u170 170),(R (R Z2177 u46 46) u170 170)⟩,⟨Z3105,(R (R Z7338 u16 16) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z542 107),(R Z4905 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1563,Z5773,Z1563,Z1563⟩,⟨(R u109 Z2326 109),Z6702,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7451 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4056 u79 79),Z7723,(R u1 Z91 1)⟩,⟨(R u87 Z968 87),(R (R Z5092 u22 22) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1864,Z6160,Z1864,Z1864⟩,⟨(R u124 Z2674 124),Z6944,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z247,(R Z4252 u79 79),Z247,Z247⟩,⟨(R u87 Z1185 87),(R Z5246 u79 79),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R Z2018 u47 47) u167 167),Z6332,(R (R Z2018 u47 47) u167 167),(R (R Z2018 u47 47) u167 167)⟩,⟨Z2893,(R Z7236 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z400 u88 88),(R Z4755 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1371 27),(R Z5474 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2224 43),(R (R Z6533 u30 30) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),(R (R Z7363 u16 16) u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z606,(R Z4929 u79 79),Z606,Z606⟩,⟨(R u87 Z1600 87),Z5962,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2500 49),(R Z6764 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3495,Z7520,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R (R Z7633 u88 88) u92 92),(R u1 Z9 1)⟩,⟨(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),Z4981,(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6008,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z6800,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z162,(R Z4152 u78 78),(R Z7759 u92 92),Z162⟩,⟨Z1004,(R Z5147 u78 78),Z1004,Z1004⟩,⟨Z1890,(R Z6236 u16 16),Z1890,Z1890⟩,⟨(R u56 Z2745 56),(R Z7054 u16 16),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4465,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u27 Z1255 27),(R Z5290 u79 79),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u56 (R u48 Z2057 48) 56),Z6384,(R u56 (R u48 Z2057 48) 56),(R u56 (R u48 Z2057 48) 56)⟩,⟨(R u124 Z2983 124),Z7287,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z471,Z4798,Z471,Z471⟩,⟨Z1484,Z5642,Z1484,Z1484⟩,⟨(R u43 Z2246 43),(R Z6584 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R Z7402 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R (R Z7654 u30 30) u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5028,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R Z6064 u92 92),Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R Z6846 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,(R (R Z4194 u22 22) u79 79),(R Z7784 u30 30),Z185⟩,⟨Z1062,(R Z5182 u78 78),Z1062,Z1062⟩,⟨(R (R Z1964 u46 46) u166 166),(R Z6266 u16 16),(R (R Z1964 u46 46) u166 166),(R (R Z1964 u46 46) u166 166)⟩,⟨Z2787,Z7159,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z336 87),Z4560,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1316,Z5366,Z1316,Z1316⟩,⟨(R (R Z2099 u112 112) u120 120),Z6434,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7315 u16 16),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨(R Z507 u78 78),Z4866,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1515,Z5752,Z1515,Z1515⟩,⟨(R u109 Z2313 109),Z6648,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z7437,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u79 79),(R Z7689 u92 92),(R u65 Z63 65)⟩,⟨Z923,(R (R Z5071 u78 78) u79 79),Z923,Z923⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨Z2626,(R Z6901 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z207 1),(R Z4222 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1129,(R (R Z5214 u22 22) u79 79),Z1129,Z1129⟩,⟨Z1986,(R Z6304 u88 88),Z1986,Z1986⟩,⟨(R u56 Z2844 56),(R Z7193 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4692,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,⟨(R Z1354 u92 92),(R Z5433 u22 22),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2198,(R Z6494 u92 92),Z2198,Z2198⟩,⟨(R u45 Z3115 45),(R (R Z7343 u16 16) u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z573,(R Z4911 u78 78),Z573,Z573⟩,⟨(R Z1571 u78 78),Z5789,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2361 109),Z6723,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3375,(R Z7457 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,Z7730,(R u65 Z116 65)⟩,⟨(R Z986 u91 91),(R (R Z5100 u22 22) u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1870,Z6178,Z1870,Z1870⟩,⟨(R u49 Z2687 49),(R Z6974 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z262,Z4275,Z262,Z262⟩,⟨(R u87 Z1189 87),(R Z5261 u79 79),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2028,Z6340,Z2028,Z2028⟩,⟨(R u113 Z2937 113),Z7246,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4762 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u27 Z1384 27) u155 155),(R Z5487 u22 22),(R (R u27 Z1384 27) u155 155),(R (R u27 Z1384 27) u155 155)⟩,⟨(R u107 Z2228 107),(R Z6540 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3179 u46 46) u64 64) u190 190),(R (R Z7367 u16 16) u30 30),(R (R (R Z3179 u46 46) u64 64) u190 190),(R (R (R Z3179 u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4936 u79 79),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1630,Z5972,Z1630,Z1630⟩,⟨(R u113 Z2507 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z7529 u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7639 u88 88),(R u1 Z18 1)⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),Z5002,(R (R (R Z746 u16 16) u47 47) u143 143),(R (R (R Z746 u16 16) u47 47) u143 143)⟩,⟨Z1746,Z6018,Z1746,Z1746⟩,⟨(R u49 Z2529 49),(R (R Z6819 u88 88) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z167,(R Z4164 u78 78),(R Z7769 u30 30),Z167⟩,⟨Z1008,(R Z5151 u78 78),Z1008,Z1008⟩,⟨(R u109 Z1924 109),(R Z6244 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2769,(R Z7061 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z302,Z4515,Z302,Z302⟩,⟨Z1290,(R Z5297 u79 79),Z1290,Z1290⟩,⟨(R u56 (R u48 Z2063 48) 56),(R Z6402 u88 88),(R u56 (R u48 Z2063 48) 56),(R u56 (R u48 Z2063 48) 56)⟩,⟨(R u124 Z2987 124),(R Z7296 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z477,(R Z4804 u22 22),Z477,Z477⟩,⟨(R (R Z1490 u30 30) u157 157),Z5710,(R (R Z1490 u30 30) u157 157),(R (R Z1490 u30 30) u157 157)⟩,⟨(R u107 Z2270 107),(R Z6592 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R (R Z3236 u47 47) u64 64) u191 191),Z7412,(R (R (R Z3236 u47 47) u64 64) u191 191),(R (R (R Z3236 u47 47) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R (R Z7658 u30 30) u88 88),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z5045,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,Z6074,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z6852 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,(R Z4202 u79 79),(R Z7791 u30 30),Z189⟩,⟨(R Z1067 u22 22),(R Z5197 u79 79),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1970,(R Z6272 u16 16),Z1970,Z1970⟩,⟨Z2801,(R (R Z7176 u16 16) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z353,Z4567,Z353,Z353⟩,⟨Z1323,Z5374,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6450 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3037 107),(R (R Z7323 u16 16) u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z512,Z4876,Z512,Z512⟩,⟨Z1546,Z5759,Z1546,Z1546⟩,⟨(R u109 Z2317 109),Z6674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3322,Z7441,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R Z7695 u92 92),(R u65 Z67 65)⟩,⟨Z930,(R Z5078 u78 78),Z930,Z930⟩,⟨Z1850,(R Z6134 u30 30),Z1850,Z1850⟩,⟨(R u56 Z2647 56),(R (R Z6920 u16 16) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4230 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1139,(R (R Z5221 u22 22) u79 79),Z1139,Z1139⟩,⟨Z1990,(R Z6312 u92 92),Z1990,Z1990⟩,⟨(R u56 Z2852 56),(R Z7217 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z383,(R Z4736 u22 22),Z383,Z383⟩,⟨Z1358,(R Z5458 u22 22),Z1358,Z1358⟩,⟨Z2203,Z6502,Z2203,Z2203⟩,⟨(R u45 Z3125 45),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z588 u16 16) u140 140),(R Z4915 u78 78),(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,⟨Z1576,Z5822,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6739 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3388,Z7474,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4122 u78 78) u79 79),(R (R Z7736 u30 30) u92 92),(R u65 Z126 65)⟩,⟨Z992,(R Z5118 u78 78),Z992,Z992⟩,⟨Z1876,Z6190,Z1876,Z1876⟩,⟨(R u113 Z2708 113),Z6990,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4329 u22 22),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u87 Z1193 87),(R Z5268 u79 79),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2038,(R Z6354 u88 88),Z2038,Z2038⟩,⟨Z2953,(R Z7251 u92 92),Z2953,Z2953⟩⟩,⟨⟨(R Z429 u137 137),(R (R Z4769 u22 22) u79 79),(R Z429 u137 137),(R Z429 u137 137)⟩,⟨(R u27 Z1415 27),Z5598,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2233 107),(R Z6552 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190),(R Z7383 u16 16),(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨Z618,Z4944,Z618,Z618⟩,⟨(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),Z5980,(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u113 Z2511 113),(R Z6775 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3521,Z7552,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R (R Z7644 u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z820,Z5010,Z820,Z820⟩,⟨Z1756,Z6036,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z6824 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z175,(R Z4168 u78 78),(R Z7773 u30 30),Z175⟩,⟨Z1025,(R Z5158 u78 78),Z1025,Z1025⟩,⟨(R u109 Z1936 109),(R Z6252 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2779,Z7071,Z2779,Z2779⟩⟩,⟨⟨Z309,Z4549,Z309,Z309⟩,⟨(R Z1304 u91 91),(R Z5317 u22 22),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u48 Z2067 48),(R Z6416 u30 30),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2991,(R Z7301 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z488,Z4827,Z488,Z488⟩,⟨Z1497,Z5723,Z1497,Z1497⟩,⟨(R u107 Z2277 107),Z6614,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3242 128),(R (R Z7424 u88 88) u92 92),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R Z7668 u88 88),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),(R (R (R Z5058 u22 22) u78 78) u79 79),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u43 Z1802 43),Z6088,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z193,(R Z4210 u79 79),Z7819,Z193⟩,⟨Z1076,(R Z5201 u79 79),Z1076,Z1076⟩,⟨Z1976,(R Z6280 u16 16),Z1976,Z1976⟩,⟨(R u87 Z2829 87),(R Z7181 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z359,Z4586,Z359,Z359⟩,⟨Z1340,Z5381,Z1340,Z1340⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6460 u30 30) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4892,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1552,Z5766,Z1552,Z1552⟩,⟨(R u109 Z2322 109),Z6684,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,(R Z7447 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R Z7703 u30 30),(R u65 Z71 65)⟩,⟨Z934,(R Z5086 u78 78),Z934,Z934⟩,⟨(R Z1859 u164 164),Z6148,(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨Z2664,(R Z6926 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),(R Z4246 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),(R Z5239 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1994,Z6320,Z1994,Z1994⟩,⟨(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R Z7229 u30 30) u88 88),(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R (R u56 Z2861 56) u64 64) u184 184)⟩⟩,⟨⟨Z390,Z4750,Z390,Z390⟩,⟨(R u27 Z1364 27),(R Z5466 u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u43 Z2212 43),Z6518,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3141 109),(R (R Z7358 u16 16) u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z593,(R (R Z4922 u22 22) u79 79),Z593,Z593⟩,⟨(R u27 Z1584 27),Z5852,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u49 Z2493 49),Z6753,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3488,(R (R Z7503 u30 30) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4130 u22 22) u78 78),(R Z7744 u92 92),Z139⟩,⟨Z996,(R Z5125 u78 78),Z996,Z996⟩,⟨Z1882,Z6206,Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R Z6999 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z277,(R Z4366 u22 22),Z277,Z277⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5275 u79 79),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2046,(R Z6364 u92 92),Z2046,Z2046⟩,⟨(R Z2968 u60 60),(R Z7259 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4775 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1421 27),Z5609,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2237 107),(R Z6564 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3191,(R Z7388 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R u45 Z628 45),(R Z4955 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u128 Z1667 128),(R Z5990 u92 92),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2516 113),Z6782,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3545,(R Z7578 u92 92),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R Z7600 u30 30),(R u1 Z4 1)⟩,⟨(R u109 Z664 109),(R Z4964 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6000,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,(R Z6794 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z159,(R Z4147 u78 78),(R Z7754 u92 92),Z159⟩,⟨Z1001,(R Z5141 u78 78),Z1001,Z1001⟩,⟨Z1887,Z6222,Z1887,Z1887⟩,⟨Z2731,Z7010,Z2731,Z2731⟩⟩,⟨⟨Z292,Z4432,Z292,Z292⟩,⟨(R u56 Z1221 56),(R Z5284 u79 79),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u48 Z2051 48),Z6378,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R u124 Z2976 124),Z7281,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z465,Z4788,Z465,Z465⟩,⟨(R Z1439 u60 60),Z5624,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2242,(R Z6578 u30 30),Z2242,Z2242⟩,⟨(R u128 Z3200 128),(R Z7399 u88 88),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R (R Z7650 u88 88) u92 92),(R u65 Z27 65)⟩,⟨(R (R Z828 u79 79) u112 112),Z5015,(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨Z1772,Z6050,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z6842 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z181,(R Z4190 u79 79),(R Z7779 u30 30),Z181⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5172 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1956,(R (R Z6260 u16 16) u30 30),Z1956,Z1956⟩,⟨(R Z2784 u120 120),(R Z7139 u30 30),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4557,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1310,Z5350,Z1310,Z1310⟩,⟨Z2082,Z6428,Z2082,Z2082⟩,⟨(R u43 (R u27 Z3015 27) 43),(R (R Z7310 u16 16) u92 92),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨Z501,Z4859,Z501,Z501⟩,⟨Z1510,Z5737,Z1510,Z1510⟩,⟨(R u45 Z2310 45),Z6638,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7434 u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7679 u88 88),(R u1 Z44 1)⟩,⟨Z920,(R (R Z5065 u78 78) u79 79),Z920,Z920⟩,⟨(R u107 Z1819 107),(R Z6108 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6889 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4215 u79 79),Z7843,(R u1 Z201 1)⟩,⟨Z1126,(R (R Z5211 u22 22) u79 79),Z1126,Z1126⟩,⟨Z1983,Z6294,Z1983,Z1983⟩,⟨(R Z2834 u120 120),(R Z7186 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z369,Z4689,Z369,Z369⟩,⟨Z1351,Z5407,Z1351,Z1351⟩,⟨(R (R Z2178 u46 46) u170 170),(R Z6478 u88 88),(R (R Z2178 u46 46) u170 170),(R (R Z2178 u46 46) u170 170)⟩,⟨(R u45 Z3108 45),(R (R Z7339 u16 16) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4906 u22 22) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1568 u78 78),Z5777,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2327 109),Z6713,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3359,(R Z7453 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,Z7724,(R u1 Z92 1)⟩,⟨(R u87 Z969 87),(R (R Z5094 u22 22) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1866,(R Z6170 u16 16),Z1866,Z1866⟩,⟨(R Z2677 u120 120),Z6969,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z249,Z4262,Z249,Z249⟩,⟨(R u87 Z1186 87),(R Z5258 u79 79),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z2020 u47 47) u167 167),Z6334,(R (R Z2020 u47 47) u167 167),(R (R Z2020 u47 47) u167 167)⟩,⟨(R u49 Z2902 49),(R Z7238 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z401,(R Z4757 u78 78),Z401,Z401⟩,⟨(R u27 Z1373 27),(R Z5479 u22 22),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u171 171),(R (R Z6534 u30 30) u92 92),(R (R (R u43 Z2225 43) u47 47) u171 171),(R (R (R u43 Z2225 43) u47 47) u171 171)⟩,⟨(R u109 Z3151 109),(R (R Z7364 u16 16) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z609,(R Z4930 u79 79),Z609,Z609⟩,⟨(R u87 Z1613 87),Z5964,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2502 49),(R Z6765 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3496,(R (R Z7522 u30 30) u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R (R Z7634 u30 30) u88 88),(R u1 Z12 1)⟩,⟨(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),Z4982,(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1731,Z6010,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z164,(R Z4156 u78 78),(R Z7760 u92 92),Z164⟩,⟨Z1005,(R Z5148 u78 78),Z1005,Z1005⟩,⟨(R u45 Z1892 45),(R Z6238 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2748 56),(R (R Z7056 u16 16) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4467,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1279,(R Z5291 u79 79),Z1279,Z1279⟩,⟨(R u48 Z2058 48),Z6386,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R u124 Z2984 124),Z7288,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z472,(R Z4800 u22 22),Z472,Z472⟩,⟨(R (R Z1487 u30 30) u157 157),Z5652,(R (R Z1487 u30 30) u157 157),(R (R Z1487 u30 30) u157 157)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z6586 u30 30),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R (R (R Z3232 u47 47) u64 64) u191 191),Z7405,(R (R (R Z3232 u47 47) u64 64) u191 191),(R (R (R Z3232 u47 47) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R (R Z7655 u30 30) u88 88),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5030,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,(R Z6066 u30 30),Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R Z6849 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,(R (R Z4195 u22 22) u79 79),(R Z7785 u30 30),Z186⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5192 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R (R Z1965 u46 46) u166 166),(R Z6268 u16 16),(R (R Z1965 u46 46) u166 166),(R (R Z1965 u46 46) u166 166)⟩,⟨(R u56 Z2789 56),Z7160,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u87 Z342 87),Z4564,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1317,Z5371,Z1317,Z1317⟩,⟨(R (R Z2100 u112 112) u120 120),Z6438,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7316 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4867,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1516,Z5753,Z1516,Z1516⟩,⟨(R u109 Z2314 109),Z6654,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z7438,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3984 u79 79),(R Z7690 u92 92),(R u65 Z64 65)⟩,⟨Z924,(R (R Z5072 u78 78) u79 79),Z924,Z924⟩,⟨Z1837,(R Z6124 u88 88),Z1837,Z1837⟩,⟨Z2628,Z6906,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z213 1),(R Z4224 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1130,(R (R Z5215 u22 22) u79 79),Z1130,Z1130⟩,⟨Z1987,Z6306,Z1987,Z1987⟩,⟨(R u56 Z2846 56),Z7196,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4732,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,⟨(R Z1355 u92 92),(R Z5442 u22 22),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2200,(R Z6496 u92 92),Z2200,Z2200⟩,⟨(R u45 Z3117 45),(R (R Z7344 u16 16) u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z579,(R Z4912 u78 78),Z579,Z579⟩,⟨Z1572,Z5801,Z1572,Z1572⟩,⟨(R u109 Z2363 109),Z6725,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3378,(R Z7458 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R (R Z7733 u30 30) u92 92),(R u65 Z117 65)⟩,⟨Z989,(R (R Z5101 u22 22) u78 78),Z989,Z989⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨(R u49 Z2688 49),(R Z6976 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4276,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1190 87),(R Z5262 u79 79),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,Z6342,Z2032,Z2032⟩,⟨Z2942,(R (R Z7248 u30 30) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z405 u88 88),(R Z4766 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R u27 Z1385 27) u155 155),(R Z5493 u22 22),(R (R u27 Z1385 27) u155 155),(R (R u27 Z1385 27) u155 155)⟩,⟨(R u107 Z2229 107),(R Z6542 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),(R (R Z7368 u16 16) u30 30),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R Z615 u92 92),Z4939,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160),Z5974,(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u113 Z2508 113),(R Z6771 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z7533 u30 30),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7640 u88 88),(R u65 Z19 65)⟩,⟨(R (R (R Z747 u16 16) u47 47) u143 143),Z5004,(R (R (R Z747 u16 16) u47 47) u143 143),(R (R (R Z747 u16 16) u47 47) u143 143)⟩,⟨Z1749,Z6022,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R (R Z6820 u30 30) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z172,(R Z4165 u78 78),(R Z7770 u30 30),Z172⟩,⟨Z1009,(R Z5155 u78 78),Z1009,Z1009⟩,⟨(R u109 Z1925 109),(R (R Z6246 u16 16) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2770,(R Z7062 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z304,Z4516,Z304,Z304⟩,⟨Z1299,(R Z5301 u79 79),Z1299,Z1299⟩,⟨(R u48 Z2064 48),Z6406,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u124 Z2988 124),(R (R Z7297 u16 16) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z478,(R Z4805 u22 22),Z478,Z478⟩,⟨(R (R Z1491 u30 30) u157 157),Z5711,(R (R Z1491 u30 30) u157 157),(R (R Z1491 u30 30) u157 157)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6594 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 Z3238 128),(R Z7413 u92 92),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R Z7661 u88 88),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5046,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z6076,Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z6853 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,(R Z4203 u79 79),(R Z7792 u30 30),Z190⟩,⟨(R u87 Z1070 87),(R Z5198 u79 79),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1972,(R Z6274 u16 16),Z1972,Z1972⟩,⟨Z2804,(R Z7177 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z354,Z4568,Z354,Z354⟩,⟨Z1327,Z5375,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6454 u88 88) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7326 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4881,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1547,Z5760,Z1547,Z1547⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3324,Z7442,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R Z7697 u30 30),(R u65 Z68 65)⟩,⟨Z931,(R Z5080 u78 78),Z931,Z931⟩,⟨Z1853,(R Z6136 u30 30),Z1853,Z1853⟩,⟨(R Z2652 u60 60),(R (R Z6922 u16 16) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4231 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5236 u79 79),Z1140,Z1140⟩,⟨Z1991,(R Z6314 u30 30),Z1991,Z1991⟩,⟨(R u56 Z2853 56),Z7225,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z384,Z4740,Z384,Z384⟩,⟨(R Z1359 u92 92),(R Z5463 u22 22),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2204,Z6506,Z2204,Z2204⟩,⟨(R u109 Z3134 109),(R (R Z7355 u16 16) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z590 u16 16) u140 140),(R Z4919 u78 78),(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨(R u27 Z1578 27),Z5827,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2490 49),Z6740,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3412,Z7475,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4123 u78 78) u79 79),(R (R Z7737 u30 30) u92 92),(R u65 Z127 65)⟩,⟨Z993,(R Z5119 u78 78),Z993,Z993⟩,⟨Z1877,(R Z6194 u92 92),Z1877,Z1877⟩,⟨(R u113 Z2712 113),(R Z6994 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4330 u22 22),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1194 87),(R Z5269 u79 79),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2041,(R Z6356 u88 88),Z2041,Z2041⟩,⟨Z2963,(R Z7253 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z434 65),(R Z4771 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1416 27),Z5606,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2234 107),(R Z6554 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3185 128),(R Z7384 u16 16),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4946,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1654,(R Z5982 u88 88),Z1654,Z1654⟩,⟨(R u113 Z2512 113),(R Z6777 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3522,(R (R Z7568 u88 88) u92 92),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R (R Z7646 u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R (R Z824 u78 78) u79 79),Z5011,(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1768,(R Z6038 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R Z6829 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z176,(R Z4182 u78 78),(R Z7774 u30 30),Z176⟩,⟨Z1031,(R Z5164 u78 78),Z1031,Z1031⟩,⟨Z1939,(R (R Z6254 u16 16) u92 92),Z1939,Z1939⟩,⟨Z2780,(R (R Z7109 u30 30) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z315,Z4551,Z315,Z315⟩,⟨Z1305,(R Z5321 u22 22),Z1305,Z1305⟩,⟨(R u56 Z2068 56),Z6418,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2992,(R Z7302 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z489,Z4828,Z489,Z489⟩,⟨Z1498,Z5724,Z1498,Z1498⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6616,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 Z3244 128),(R (R Z7425 u30 30) u88 88),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3845,(R Z7673 u88 88),(R u1 Z40 1)⟩,⟨(R Z905 u22 22),(R (R Z5060 u78 78) u79 79),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u43 Z1804 43),Z6092,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2603 113),Z6870,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,(R Z4211 u79 79),Z7833,Z194⟩,⟨Z1077,(R Z5202 u79 79),Z1077,Z1077⟩,⟨Z1979,(R Z6282 u16 16),Z1979,Z1979⟩,⟨Z2830,(R Z7182 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z360,Z4588,Z360,Z360⟩,⟨Z1341,Z5382,Z1341,Z1341⟩,⟨Z2155,(R Z6464 u88 88),Z2155,Z2155⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7335 u16 16) u88 88),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4893,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1554,Z5767,Z1554,Z1554⟩,⟨(R u109 Z2323 109),Z6690,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z7448 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,(R Z4050 u78 78),Z7708,Z87⟩,⟨Z936,(R Z5087 u78 78),Z936,Z936⟩,⟨(R Z1860 u164 164),Z6152,(R Z1860 u164 164),(R Z1860 u164 164)⟩,⟨(R u124 Z2668 124),(R Z6928 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4247 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1144 u88 88),(R Z5240 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1995,Z6322,Z1995,Z1995⟩,⟨(R (R (R u56 Z2864 56) u64 64) u184 184),(R Z7233 u88 88),(R (R (R u56 Z2864 56) u64 64) u184 184),(R (R (R u56 Z2864 56) u64 64) u184 184)⟩⟩,⟨⟨Z392,(R (R Z4751 u78 78) u79 79),Z392,Z392⟩,⟨(R u27 Z1365 27),(R Z5467 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2214 43),Z6522,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3143 109),(R (R Z7359 u16 16) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z596,(R Z4924 u79 79),Z596,Z596⟩,⟨(R u27 Z1585 27),Z5862,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u49 Z2495 49),(R Z6754 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,(R Z7506 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4132 u22 22) u78 78),(R Z7746 u92 92),Z141⟩,⟨Z997,(R Z5126 u78 78),Z997,Z997⟩,⟨Z1883,Z6214,Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R Z7003 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,(R Z4368 u22 22),Z283,Z283⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5276 u79 79),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2047,(R Z6366 u30 30),Z2047,Z2047⟩,⟨(R Z2970 u60 60),(R Z7261 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4777 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1424,Z5610,Z1424,Z1424⟩,⟨(R u107 Z2238 107),(R Z6570 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3195 128),(R Z7389 u16 16),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4956 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5992 u92 92),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2517 113),(R Z6783 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3546,Z7586,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R Z7601 u30 30),(R u1 Z5 1)⟩,⟨(R (R Z665 u78 78) u79 79),(R Z4965 u22 22),(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6002,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6796 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z160,(R Z4148 u78 78),(R Z7755 u92 92),Z160⟩,⟨Z1002,(R Z5142 u78 78),Z1002,Z1002⟩,⟨Z1888,Z6226,Z1888,Z1888⟩,⟨Z2734,Z7016,Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),Z4462,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5285 u79 79),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2053,Z6380,Z2053,Z2053⟩,⟨Z2979,Z7283,Z2979,Z2979⟩⟩,⟨⟨Z466,Z4789,Z466,Z466⟩,⟨Z1466,Z5631,Z1466,Z1466⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6580 u30 30),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3202,Z7400,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R (R Z7652 u30 30) u88 88),(R u65 Z28 65)⟩,⟨(R (R Z829 u78 78) u112 112),Z5019,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1774,(R Z6056 u88 88),Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R Z6843 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,(R Z4192 u79 79),(R Z7782 u30 30),Z182⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5176 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1959,(R Z6262 u16 16),Z1959,Z1959⟩,⟨Z2785,(R Z7140 u30 30),Z2785,Z2785⟩⟩,⟨⟨Z330,Z4558,Z330,Z330⟩,⟨Z1311,Z5351,Z1311,Z1311⟩,⟨Z2088,Z6430,Z2088,Z2088⟩,⟨(R u43 Z3016 43),(R (R Z7311 u16 16) u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z505,Z4860,Z505,Z505⟩,⟨Z1513,Z5741,Z1513,Z1513⟩,⟨(R u45 Z2311 45),Z6640,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7435 u30 30),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R Z7682 u88 88),(R u1 Z45 1)⟩,⟨Z921,(R (R Z5066 u78 78) u79 79),Z921,Z921⟩,⟨(R u107 Z1827 107),Z6110,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),Z6893,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z205 1),(R Z4216 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1127,(R (R Z5212 u22 22) u79 79),Z1127,Z1127⟩,⟨Z1984,Z6296,Z1984,Z1984⟩,⟨(R u56 Z2841 56),Z7191,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z372,Z4690,Z372,Z372⟩,⟨Z1352,Z5417,Z1352,Z1352⟩,⟨Z2195,(R Z6484 u88 88),Z2195,Z2195⟩,⟨(R u45 Z3111 45),(R (R Z7340 u16 16) u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z4908 u78 78),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R Z1569 u78 78),Z5778,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2328 109),(R Z6715 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R Z7455 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4077,Z7727,(R u1 Z100 1)⟩,⟨Z972,(R (R Z5095 u22 22) u78 78),Z972,Z972⟩,⟨Z1867,(R Z6172 u16 16),Z1867,Z1867⟩,⟨Z2681,(R (R Z6972 u88 88) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z256,Z4273,Z256,Z256⟩,⟨(R u87 Z1187 87),(R Z5259 u79 79),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z2021 u47 47) u167 167),Z6336,(R (R Z2021 u47 47) u167 167),(R (R Z2021 u47 47) u167 167)⟩,⟨(R u113 Z2924 113),(R Z7239 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4758 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1378 27),(R Z5480 u22 22),(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u107 Z2226 107),(R (R Z6536 u30 30) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3153,(R (R Z7365 u16 16) u30 30),Z3153,Z3153⟩⟩,⟨⟨(R Z612 u92 92),(R Z4931 u79 79),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1621 u79 79) u91 91),(R Z5968 u16 16),(R (R Z1621 u79 79) u91 91),(R (R Z1621 u79 79) u91 91)⟩,⟨(R u49 Z2505 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7525 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,(R Z7635 u88 88),(R u1 Z14 1)⟩,⟨(R (R (R Z696 u30 30) u46 46) u142 142),Z4985,(R (R (R Z696 u30 30) u46 46) u142 142),(R (R (R Z696 u30 30) u46 46) u142 142)⟩,⟨Z1742,Z6014,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R Z6808 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z165,(R Z4158 u78 78),(R Z7763 u92 92),Z165⟩,⟨Z1006,(R Z5149 u78 78),Z1006,Z1006⟩,⟨(R u45 Z1904 45),(R Z6240 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2759 u22 22),(R (R Z7058 u16 16) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z299 u78 78),Z4513,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1286,(R Z5292 u79 79),Z1286,Z1286⟩,⟨(R u48 Z2060 48),Z6390,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u124 Z2985 124),(R Z7293 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z475,(R Z4802 u22 22),Z475,Z475⟩,⟨(R (R Z1488 u30 30) u157 157),Z5708,(R (R Z1488 u30 30) u157 157),(R (R Z1488 u30 30) u157 157)⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z6588 u30 30),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨(R (R (R Z3234 u47 47) u64 64) u191 191),Z7406,(R (R (R Z3234 u47 47) u64 64) u191 191),(R (R (R Z3234 u47 47) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R (R Z7656 u30 30) u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5035,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R Z6068 u30 30),Z1780,Z1780⟩,⟨Z2574,(R Z6850 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z187,(R (R Z4196 u22 22) u79 79),(R Z7787 u30 30),Z187⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5193 u22 22) u79 79),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R (R Z1967 u46 46) u166 166),(R Z6269 u16 16),(R (R Z1967 u46 46) u166 166),(R (R Z1967 u46 46) u166 166)⟩,⟨(R u56 Z2792 56),(R Z7173 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u87 Z345 87),Z4565,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1321,Z5372,Z1321,Z1321⟩,⟨(R (R Z2101 u112 112) u120 120),Z6442,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7317 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4868,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1517,Z5754,Z1517,Z1517⟩,⟨(R u109 Z2315 109),Z6658,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,Z7439,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R Z7691 u92 92),(R u65 Z65 65)⟩,⟨Z926,(R (R Z5073 u22 22) u78 78),Z926,Z926⟩,⟨Z1841,Z6126,Z1841,Z1841⟩,⟨(R u56 Z2634 56),(R Z6907 u92 92),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4228 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,(R (R Z5216 u22 22) u79 79),Z1131,Z1131⟩,⟨Z1988,Z6308,Z1988,Z1988⟩,⟨(R u56 Z2847 56),Z7200,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z380,(R Z4733 u78 78),Z380,Z380⟩,⟨(R Z1356 u92 92),(R Z5454 u22 22),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2201,(R Z6498 u30 30),Z2201,Z2201⟩,⟨(R u45 Z3119 45),(R Z7347 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z586 u16 16) u140 140),(R Z4913 u78 78),(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,⟨(R u27 Z1573 27),Z5806,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6732 u16 16),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3380,(R Z7459 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4120,(R (R Z7734 u30 30) u92 92),(R u65 Z118 65)⟩,⟨Z990,(R Z5116 u78 78),Z990,Z990⟩,⟨Z1874,Z6184,Z1874,Z1874⟩,⟨(R u49 Z2694 49),(R Z6978 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z269,Z4284,Z269,Z269⟩,⟨(R u87 Z1191 87),(R Z5266 u79 79),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2034,Z6344,Z2034,Z2034⟩,⟨Z2946,(R Z7249 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z406,(R Z4767 u78 78),Z406,Z406⟩,⟨(R (R u27 Z1386 27) u155 155),(R Z5498 u22 22),(R (R u27 Z1386 27) u155 155),(R (R u27 Z1386 27) u155 155)⟩,⟨(R u107 Z2230 107),(R Z6546 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),(R Z7371 u16 16),(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R Z616 u92 92),Z4941,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160),Z5976,(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u113 Z2509 113),(R Z6773 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3517,(R Z7534 u30 30),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7641 u88 88),(R u65 Z20 65)⟩,⟨(R (R (R Z748 u16 16) u47 47) u143 143),Z5005,(R (R (R Z748 u16 16) u47 47) u143 143),(R (R (R Z748 u16 16) u47 47) u143 143)⟩,⟨Z1754,Z6024,Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z6821 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z173,(R Z4166 u78 78),(R Z7771 u30 30),Z173⟩,⟨Z1018,(R Z5156 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1930 109),(R (R Z6248 u16 16) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2777,(R Z7065 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z305,Z4524,Z305,Z305⟩,⟨(R Z1301 u91 91),(R Z5302 u79 79),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u56 Z2065 56),(R Z6410 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2989,(R (R Z7298 u16 16) u30 30),Z2989,Z2989⟩⟩,⟨⟨Z483,(R Z4806 u22 22),Z483,Z483⟩,⟨Z1493,Z5715,Z1493,Z1493⟩,⟨(R u107 Z2272 107),Z6608,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3239 128),Z7421,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R Z7665 u88 88),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5056,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),Z6080,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),Z6857,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z191,(R Z4204 u79 79),Z7805,Z191⟩,⟨(R u87 Z1071 87),(R Z5199 u79 79),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1973,(R Z6276 u16 16),Z1973,Z1973⟩,⟨Z2827,(R (R Z7178 u16 16) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z356,Z4582,Z356,Z356⟩,⟨Z1338,Z5376,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6456 u88 88) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7327 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u43 Z521 43),Z4882,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1549,Z5761,Z1549,Z1549⟩,⟨(R u109 Z2320 109),Z6678,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R (R Z7444 u30 30) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R Z7699 u30 30),(R u65 Z69 65)⟩,⟨Z932,(R Z5081 u78 78),Z932,Z932⟩,⟨Z1856,Z6138,Z1856,Z1856⟩,⟨(R u124 Z2662 124),(R (R Z6923 u16 16) u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4232 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1141,(R Z5237 u79 79),Z1141,Z1141⟩,⟨Z1992,(R Z6316 u30 30),Z1992,Z1992⟩,⟨(R u56 Z2856 56),(R Z7227 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z386,Z4741,Z386,Z386⟩,⟨(R u27 Z1361 27),(R Z5464 u22 22),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2205,Z6510,Z2205,Z2205⟩,⟨(R u109 Z3137 109),(R (R Z7356 u16 16) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z591 u16 16) u140 140),(R Z4920 u78 78),(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,⟨(R u27 Z1579 27),Z5837,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2491 49),Z6742,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3415,Z7477,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4124 u78 78) u79 79),(R (R Z7738 u30 30) u92 92),(R u65 Z128 65)⟩,⟨Z994,(R Z5120 u78 78),Z994,Z994⟩,⟨Z1879,(R Z6198 u30 30),Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z6995 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4331 u22 22),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5270 u79 79),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2043,Z6358,Z2043,Z2043⟩,⟨Z2964,(R Z7255 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z437 65),(R Z4773 u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1418 27),Z5607,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2235 107),(R Z6558 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3186 128),(R Z7385 u16 16),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4951,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u128 Z1655 128),(R Z5984 u88 88),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2513 113),Z6779,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3524,(R (R Z7569 u30 30) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7647 u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R (R (R Z825 u78 78) u79 79) u112 112),Z5012,(R (R (R Z825 u78 78) u79 79) u112 112),(R (R (R Z825 u78 78) u79 79) u112 112)⟩,⟨Z1769,(R Z6040 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z177,(R Z4184 u78 78),(R Z7776 u30 30),Z177⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5165 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1943,(R (R Z6256 u16 16) u92 92),Z1943,Z1943⟩,⟨(R Z2781 u120 120),(R Z7110 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z318,Z4552,Z318,Z318⟩,⟨(R Z1306 u91 91),(R Z5325 u22 22),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u56 (R u48 Z2069 48) 56),Z6422,(R u56 (R u48 Z2069 48) 56),(R u56 (R u48 Z2069 48) 56)⟩,⟨Z2997,(R Z7303 u16 16),Z2997,Z2997⟩⟩,⟨⟨Z495,Z4837,Z495,Z495⟩,⟨Z1499,Z5730,Z1499,Z1499⟩,⟨(R u45 Z2306 45),Z6618,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3246 128),(R Z7428 u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R Z7674 u88 88),(R u1 Z41 1)⟩,⟨(R Z906 u22 22),(R (R Z5062 u78 78) u79 79),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1807,Z6096,Z1807,Z1807⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4212 u79 79),Z7834,(R u1 Z195 1)⟩,⟨(R u87 Z1082 87),(R Z5206 u79 79),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1980,(R Z6284 u16 16),Z1980,Z1980⟩,⟨(R u87 Z2831 87),(R Z7183 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z363,Z4620,Z363,Z363⟩,⟨Z1342,Z5391,Z1342,Z1342⟩,⟨Z2175,(R Z6470 u88 88),Z2175,Z2175⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7336 u16 16) u88 88),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4903,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1556,Z5768,Z1556,Z1556⟩,⟨(R u109 Z2324 109),Z6694,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R Z7449 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,(R Z4052 u78 78),Z7716,Z88⟩,⟨(R u27 Z956 27),(R (R Z5089 u22 22) u78 78),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1862 u164 164),Z6156,(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨(R u124 Z2669 124),Z6935,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4248 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1145 u88 88),(R Z5241 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z6326,Z1996,Z1996⟩,⟨(R (R (R u56 Z2865 56) u64 64) u184 184),(R Z7234 u88 88),(R (R (R u56 Z2865 56) u64 64) u184 184),(R (R (R u56 Z2865 56) u64 64) u184 184)⟩⟩,⟨⟨Z394,(R Z4752 u78 78),Z394,Z394⟩,⟨(R u27 Z1366 27),(R Z5471 u22 22),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2222 43),Z6526,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3145 109),(R (R Z7360 u16 16) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z602,(R Z4926 u79 79),Z602,Z602⟩,⟨Z1588,Z5956,Z1588,Z1588⟩,⟨(R u49 Z2497 49),Z6758,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3491,(R Z7507 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z149,(R Z4140 u78 78),(R Z7748 u92 92),Z149⟩,⟨Z998,(R Z5138 u78 78),Z998,Z998⟩,⟨Z1884,Z6216,Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R Z7004 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z4429,Z285,Z285⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5278 u79 79),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2048,(R Z6368 u30 30),Z2048,Z2048⟩,⟨(R Z2972 u60 60),(R Z7263 u30 30),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z455,(R Z4778 u79 79),Z455,Z455⟩,⟨Z1425,Z5611,Z1425,Z1425⟩,⟨(R u107 Z2239 107),(R Z6572 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3197 128),(R Z7390 u16 16),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4958 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1678,(R Z5994 u30 30),Z1678,Z1678⟩,⟨(R u113 Z2518 113),(R Z6784 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3547,(R Z7591 u92 92),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,Z7606,(R u1 Z8 1)⟩,⟨(R (R (R Z693 u16 16) u46 46) u142 142),Z4980,(R (R (R Z693 u16 16) u46 46) u142 142),(R (R (R Z693 u16 16) u46 46) u142 142)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6006,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6797 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z161,(R Z4150 u78 78),(R Z7757 u92 92),Z161⟩,⟨Z1003,(R Z5146 u78 78),Z1003,Z1003⟩,⟨Z1889,(R Z6234 u16 16),Z1889,Z1889⟩,⟨(R u56 Z2736 56),(R Z7037 u16 16),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4464,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,(R Z5286 u79 79),Z1254,Z1254⟩,⟨(R u48 Z2054 48),Z6382,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2982,Z7284,Z2982,Z2982⟩⟩,⟨⟨Z470,Z4792,Z470,Z470⟩,⟨Z1477,Z5637,Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R Z6582 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3209,(R Z7401 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,(R (R Z7653 u30 30) u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5020,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R Z6062 u92 92),Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R Z6844 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,(R (R Z4193 u22 22) u79 79),(R Z7783 u30 30),Z184⟩,⟨Z1042,(R Z5177 u78 78),Z1042,Z1042⟩,⟨Z1962,(R Z6264 u16 16),Z1962,Z1962⟩,⟨(R Z2786 u120 120),(R Z7141 u30 30),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u87 Z332 87),Z4559,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1315,Z5363,Z1315,Z1315⟩,⟨(R (R Z2096 u112 112) u120 120),Z6432,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7314 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R Z506 u78 78),Z4862,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1514,Z5742,Z1514,Z1514⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u173 173),Z6642,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u173 173),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u173 173)⟩,⟨(R u128 (R (R Z3314 u112 112) u120 120) 128),Z7436,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u78 78),(R (R Z7688 u30 30) u92 92),(R u65 Z62 65)⟩,⟨Z922,(R (R Z5067 u78 78) u79 79),Z922,Z922⟩,⟨(R u107 Z1828 107),Z6114,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z6895,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4220 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,(R (R Z5213 u22 22) u79 79),Z1128,Z1128⟩,⟨Z1985,Z6298,Z1985,Z1985⟩,⟨(R u56 Z2843 56),(R Z7192 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4691,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,⟨Z1353,(R Z5432 u22 22),Z1353,Z1353⟩,⟨Z2196,(R Z6486 u88 88),Z2196,Z2196⟩,⟨(R u45 Z3113 45),(R (R Z7341 u16 16) u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z565,(R Z4910 u78 78),Z565,Z565⟩,⟨(R Z1570 u78 78),Z5788,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2360 109),(R Z6719 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3373,(R Z7456 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4082,Z7728,(R u65 Z115 65)⟩,⟨(R u87 Z981 87),(R (R Z5096 u22 22) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1869,Z6174,Z1869,Z1869⟩,⟨(R u49 Z2682 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z258,Z4274,Z258,Z258⟩,⟨(R u87 Z1188 87),(R Z5260 u79 79),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2025,Z6338,Z2025,Z2025⟩,⟨(R u113 Z2928 113),Z7244,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4759 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u27 Z1383 27) u155 155),(R Z5482 u22 22),(R (R u27 Z1383 27) u155 155),(R (R u27 Z1383 27) u155 155)⟩,⟨(R u107 Z2227 107),(R Z6538 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3158,(R (R Z7366 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨Z613,(R Z4935 u79 79),Z613,Z613⟩,⟨Z1625,Z5970,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R Z7526 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R Z7638 u88 88),(R u1 Z16 1)⟩,⟨(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142),Z4990,(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z697 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1745,Z6016,Z1745,Z1745⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z166,(R Z4160 u78 78),(R Z7764 u92 92),Z166⟩,⟨Z1007,(R Z5150 u78 78),Z1007,Z1007⟩,⟨(R u109 Z1918 109),(R Z6242 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2768,(R (R Z7059 u16 16) u30 30),Z2768,Z2768⟩⟩,⟨⟨Z300,Z4514,Z300,Z300⟩,⟨Z1287,(R Z5296 u79 79),Z1287,Z1287⟩,⟨(R u56 Z2061 56),Z6394,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u124 Z2986 124),(R (R Z7295 u16 16) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z476,(R Z4803 u22 22),Z476,Z476⟩,⟨(R (R Z1489 u30 30) u157 157),Z5709,(R (R Z1489 u30 30) u157 157),(R (R Z1489 u30 30) u157 157)⟩,⟨(R u43 Z2251 43),(R Z6590 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R (R Z3235 u47 47) u64 64) u191 191),Z7409,(R (R (R Z3235 u47 47) u64 64) u191 191),(R (R (R Z3235 u47 47) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R (R Z7657 u30 30) u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5041,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,Z6072,Z1781,Z1781⟩,⟨Z2575,(R Z6851 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z188,(R Z4201 u79 79),(R Z7788 u30 30),Z188⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5195 u79 79),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R Z1969 u46 46) u166 166),(R Z6270 u16 16),(R (R Z1969 u46 46) u166 166),(R (R Z1969 u46 46) u166 166)⟩,⟨(R u56 Z2795 56),(R Z7175 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z348 u79 79),Z4566,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1322,Z5373,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6444,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7322 u16 16) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z511 u78 78),Z4874,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1518,Z5755,Z1518,Z1518⟩,⟨(R u109 Z2316 109),Z6660,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3321,Z7440,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R Z7693 u92 92),(R u65 Z66 65)⟩,⟨Z927,(R Z5077 u78 78),Z927,Z927⟩,⟨Z1849,(R Z6130 u92 92),Z1849,Z1849⟩,⟨(R u56 Z2640 56),Z6915,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4229 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1138,(R (R Z5220 u22 22) u79 79),Z1138,Z1138⟩,⟨Z1989,(R Z6310 u92 92),Z1989,Z1989⟩,⟨(R u56 Z2850 56),Z7216,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z381,(R Z4734 u79 79),Z381,Z381⟩,⟨(R Z1357 u92 92),(R Z5456 u22 22),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2202,(R Z6500 u30 30),Z2202,Z2202⟩,⟨(R u45 Z3121 45),(R Z7351 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z587 u16 16) u140 140),(R Z4914 u78 78),(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨Z1575,Z5816,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6736 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3382,Z7466,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4121 u78 78) u79 79),(R (R Z7735 u30 30) u92 92),(R u65 Z125 65)⟩,⟨Z991,(R Z5117 u78 78),Z991,Z991⟩,⟨Z1875,(R Z6186 u88 88),Z1875,Z1875⟩,⟨(R u49 Z2700 49),(R Z6982 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z270 u22 22),Z4312,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1192 87),(R Z5267 u79 79),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2035,Z6350,Z2035,Z2035⟩,⟨Z2952,(R Z7250 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z414 1),(R Z4768 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1414 27),(R Z5508 u22 22),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2232 107),(R Z6550 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u190 190),(R Z7377 u16 16),(R (R (R Z3183 u30 30) u46 46) u190 190),(R (R (R Z3183 u30 30) u46 46) u190 190)⟩⟩,⟨⟨(R Z617 u92 92),Z4942,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1650 u16 16) u64 64) u160 160),Z5978,(R (R (R Z1650 u16 16) u64 64) u160 160),(R (R (R Z1650 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2510 113),(R Z6774 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3519,(R Z7535 u30 30),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R (R Z7643 u30 30) u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R (R (R Z749 u16 16) u47 47) u143 143),Z5006,(R (R (R Z749 u16 16) u47 47) u143 143),(R (R (R Z749 u16 16) u47 47) u143 143)⟩,⟨Z1755,Z6032,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z6823 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z174,(R Z4167 u78 78),(R Z7772 u30 30),Z174⟩,⟨Z1019,(R Z5157 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R Z6250 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2778,(R Z7066 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z307,Z4548,Z307,Z307⟩,⟨(R Z1302 u91 91),(R Z5312 u79 79),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u56 (R u48 Z2066 48) 56),(R Z6414 u30 30),(R u56 (R u48 Z2066 48) 56),(R u56 (R u48 Z2066 48) 56)⟩,⟨Z2990,(R Z7299 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z484,(R Z4812 u22 22),Z484,Z484⟩,⟨Z1494,Z5716,Z1494,Z1494⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6610,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 Z3241 128),(R Z7423 u88 88),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7667 u88 88),(R u1 Z38 1)⟩,⟨Z883,(R (R Z5057 u78 78) u79 79),Z883,Z883⟩,⟨(R u43 Z1801 43),Z6084,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,(R Z4209 u79 79),Z7813,Z192⟩,⟨(R u87 Z1072 87),(R Z5200 u79 79),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1975,(R Z6278 u16 16),Z1975,Z1975⟩,⟨(R u87 Z2828 87),(R (R Z7179 u16 16) u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z357,Z4584,Z357,Z357⟩,⟨Z1339,Z5380,Z1339,Z1339⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6458 u30 30) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4888,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1550,Z5762,Z1550,Z1550⟩,⟨(R u109 Z2321 109),Z6682,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,(R Z7445 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R Z7702 u30 30),(R u65 Z70 65)⟩,⟨Z933,(R Z5082 u78 78),Z933,Z933⟩,⟨(R Z1858 u164 164),Z6140,(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨(R u124 Z2663 124),(R Z6924 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4245 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),(R Z5238 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1993,Z6318,Z1993,Z1993⟩,⟨(R u56 Z2859 56),(R (R Z7228 u88 88) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z388,Z4749,Z388,Z388⟩,⟨(R u27 Z1362 27),(R Z5465 u22 22),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2206,Z6514,Z2206,Z2206⟩,⟨(R u109 Z3139 109),(R (R Z7357 u16 16) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z592,(R Z4921 u79 79),Z592,Z592⟩,⟨Z1582,Z5842,Z1582,Z1582⟩,⟨(R u49 Z2492 49),(R Z6748 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R (R Z7502 u88 88) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4126 u78 78),(R (R Z7739 u30 30) u92 92),(R u65 Z130 65)⟩,⟨Z995,(R Z5121 u78 78),Z995,Z995⟩,⟨Z1880,Z6202,Z1880,Z1880⟩,⟨(R u113 Z2714 113),(R Z6997 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,(R Z4332 u22 22),Z276,Z276⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5271 u79 79),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2044,(R Z6362 u92 92),Z2044,Z2044⟩,⟨Z2965,(R Z7257 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R Z4774 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1419 27),Z5608,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2236 107),(R Z6562 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3188 128),(R Z7386 u16 16),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4953 u22 22),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u128 Z1661 128),Z5986,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2515 113),(R Z6781 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3525,(R Z7572 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7648 u88 88) u92 92),(R u65 Z25 65)⟩,⟨(R (R (R Z826 u78 78) u79 79) u112 112),Z5013,(R (R (R Z826 u78 78) u79 79) u112 112),(R (R (R Z826 u78 78) u79 79) u112 112)⟩,⟨Z1770,Z6044,Z1770,Z1770⟩,⟨(R u113 Z2552 113),Z6837,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,(R Z4186 u78 78),(R Z7777 u30 30),Z178⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5166 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1950,(R (R Z6257 u16 16) u30 30),Z1950,Z1950⟩,⟨(R Z2782 u120 120),(R Z7112 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z321 u23 23),Z4554,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1307,(R Z5326 u22 22),Z1307,Z1307⟩,⟨Z2076,Z6424,Z2076,Z2076⟩,⟨Z2999,(R Z7305 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z499,Z4849,Z499,Z499⟩,⟨Z1503,Z5731,Z1503,Z1503⟩,⟨(R u45 Z2308 45),Z6620,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3263,(R Z7429 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7675 u88 88),(R u1 Z42 1)⟩,⟨Z907,(R (R Z5063 u78 78) u79 79),Z907,Z907⟩,⟨(R u107 Z1815 107),Z6102,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4213 u79 79),Z7837,(R u1 Z199 1)⟩,⟨(R u87 Z1083 87),(R Z5207 u79 79),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1981,(R Z6286 u16 16),Z1981,Z1981⟩,⟨(R u87 Z2832 87),(R Z7184 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z365,Z4648,Z365,Z365⟩,⟨Z1343,Z5396,Z1343,Z1343⟩,⟨(R (R Z2176 u46 46) u170 170),(R Z6472 u88 88),(R (R Z2176 u46 46) u170 170),(R (R Z2176 u46 46) u170 170)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7337 u16 16) u88 88),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4904 u78 78) u79 79),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1558,Z5772,Z1558,Z1558⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R Z7450 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4054 u79 79),Z7721,(R u1 Z89 1)⟩,⟨(R Z959 u23 23),(R (R Z5091 u22 22) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1863 u164 164),Z6158,(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨Z2670,(R Z6937 u30 30),Z2670,Z2670⟩⟩,⟨⟨Z244,(R Z4250 u79 79),Z244,Z244⟩,⟨(R Z1147 u88 88),(R Z5245 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2017 u47 47) u167 167),Z6330,(R (R Z2017 u47 47) u167 167),(R (R Z2017 u47 47) u167 167)⟩,⟨(R (R (R u56 Z2866 56) u64 64) u184 184),(R Z7235 u88 88),(R (R (R u56 Z2866 56) u64 64) u184 184),(R (R (R u56 Z2866 56) u64 64) u184 184)⟩⟩,⟨⟨Z397,(R (R Z4753 u22 22) u78 78),Z397,Z397⟩,⟨(R u27 Z1367 27),(R Z5472 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2223 43),Z6528,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3147 109),(R (R Z7362 u16 16) u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z604,(R Z4927 u79 79),Z604,Z604⟩,⟨(R u27 Z1591 27),Z5960,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2499 49),Z6762,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3493,(R Z7512 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z150,(R Z4145 u78 78),(R Z7750 u92 92),Z150⟩,⟨Z999,(R Z5139 u78 78),Z999,Z999⟩,⟨Z1885,Z6218,Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R Z7005 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z286,Z4430,Z286,Z286⟩,⟨(R u56 Z1219 56),(R Z5279 u79 79),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2049,Z6370,Z2049,Z2049⟩,⟨(R u124 Z2973 124),Z7276,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z459,(R Z4782 u79 79),Z459,Z459⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨(R u107 Z2240 107),(R Z6574 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3198 128),(R Z7392 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4959 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5996 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),Z6787,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3550,(R Z7595 u92 92),Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35724 ok35724)
