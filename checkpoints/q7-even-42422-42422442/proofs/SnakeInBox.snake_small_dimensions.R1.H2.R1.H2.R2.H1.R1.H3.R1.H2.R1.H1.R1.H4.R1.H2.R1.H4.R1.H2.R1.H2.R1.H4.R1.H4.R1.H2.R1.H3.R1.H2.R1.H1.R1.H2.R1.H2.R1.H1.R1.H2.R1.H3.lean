import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s14904 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105558754000960) (lf 155653) (lf 155653)) (lf 131403384971407) (lf 1990771) (lf 9371873810140984098832)) (node (node (lf 11610988677) (lf 846770197829599244) (lf 11610988677) (lf 11610988677)) (lf 66524816023607) (lf 3277077) (lf 8053538840)) (node (node (lf 1302559) (lf 1098981674580869162) (lf 1302559) (lf 1302559)) (lf 57729796874309) (lf 3424597) (lf 4832313372)) (node (lf 92919941079177) (lf 8929278100447367282850) (lf 927848738507571264) (lf 810742494819418156))) (node (node (node (lf 1597579) (lf 1144027563506466894) (lf 1597579) (lf 1597579)) (lf 32439284441139) (lf 134706416615604) (lf 756691601501437976)) (node (node (lf 44531361898509) (lf 801718804366639118) (lf 44531361898509) (lf 44531361898509)) (lf 11585104751532957909018) (lf 3522847) (lf 774706000279355420)) (node (node (lf 417827) (lf 1044942878306795588) (lf 417827) (lf 417827)) (lf 100949364644900102929465414) (lf 3228009) (lf 6420223629252828135454)) (node (lf 90068884532266470469812234) (lf 16443547813) (lf 819734300642705424) (lf 6715425586424339398702))) (node (node (node (lf 13221798021) (lf 8560036922513145774088) (lf 13221798021) (lf 13221798021)) (lf 64325255864357) (lf 139654823035114) (lf 92363808899096)) (node (node (lf 12013707411) (lf 103364025516052) (lf 12013707411) (lf 12013707411)) (lf 34638576148511) (lf 3162419) (lf 92367030124572)) (node (lf 125906229502117) (lf 12618104422855913029654) (lf 3219847) (lf 819741997492781086)) (node (lf 59926403915789) (lf 7181262891) (lf 927820693310242832) (lf 7084369478396991160372))) (node (node (node (lf 1138699) (lf 103363220471816) (lf 1138699) (lf 1138699)) (lf 1098981675319459988) (lf 3252619) (lf 864786790262095896)) (node (node (lf 1677910023) (lf 9002812838871671652388) (lf 1677910023) (lf 1677910023)) (lf 1144019320927797406) (lf 3522881) (lf 927837185984806940)) (node (lf 6715398561535624495238) (lf 778271) (lf 105564055535644) (lf 1144001175227400222)) (node (lf 26941189349391) (lf 13503584176538450182190) (lf 774698308798349328) (lf 864791192066850870)))) (node (node (node (node (lf 548875) (lf 9371873836529263165504) (lf 548875) (lf 548875)) (lf 131404458745999) (lf 16846315699) (lf 86863432089624)) (node (node (lf 43432789811215) (lf 103363488907276) (lf 43432789811215) (lf 43432789811215)) (lf 35737953542185) (lf 3522841) (lf 105558753935384)) (node (node (lf 10551960982613777367054) (lf 107764756545584) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12101532530700077023240) (lf 3424599) (lf 927847081589604380)) (node (lf 92919873962120) (lf 7852630117) (lf 107215269593152) (lf 864785690750566444))) (node (node (node (lf 1409392645) (lf 630578717843881992) (lf 1409392645) (lf 1409392645)) (lf 819754100241744018) (lf 8523800631) (lf 819741997224149016)) (node (node (lf 26939175837705) (lf 1098956382189060110) (lf 26939175837705) (lf 26939175837705)) (lf 12886450348) (lf 3326245) (lf 86865311154204)) (node (node (lf 1466531) (lf 9003056047545201262654) (lf 1466531) (lf 1466531)) (lf 15973605578) (lf 3309933) (lf 9371702681051725103134)) (node (lf 1053936882281627786) (lf 7449927719) (lf 79170474541072) (lf 810743598491795502))) (node (node (node (lf 9597689991) (lf 103363220209672) (lf 9597689991) (lf 9597689991)) (lf 11363716797751741415444) (lf 140204578824383) (lf 783720896249823256)) (node (node (lf 29139004497941) (lf 103364025581588) (lf 29139004497941) (lf 29139004497941)) (lf 69823216672799) (lf 3506485) (lf 94561892663324)) (node (lf 8412490009117514285188) (lf 1007691) (lf 3539325) (lf 927828389891883038)) (node (lf 103915460010125) (lf 16040943819) (lf 6198817656675055681552) (lf 98961684119604))) (node (node (node (lf 9597722763) (lf 882780299124572168) (lf 9597722763) (lf 9597722763)) (lf 31339772796951) (lf 3326211) (lf 98959939239960)) (node (node (lf 1261038683667218452) (lf 1062952877159186468) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 4362543153) (lf 3227973) (lf 98959939239964)) (node (lf 1384489) (lf 942183) (lf 13087211548) (lf 7084360464600666636328)) (node (lf 34637904994319) (lf 16040911055) (lf 810727103401459728) (lf 1144014369366933558)))) (node (node (node (node (lf 1204357) (lf 113255335444552) (lf 1204357) (lf 1204357)) (lf 26941189333009) (lf 8121131109) (lf 98959536390168)) (node (node (lf 113811198828687) (lf 846766899428884494) (lf 113811198828687) (lf 113811198828687)) (lf 66524279119913) (lf 3473693) (lf 139646433034264)) (node (node (lf 104464276209806) (lf 134153036005424) (lf 104464276209806) (lf 104464276209806)) (lf 1663115) (lf 3391835) (lf 5637734428)) (node (lf 1400875) (lf 7852564517) (lf 10939727956) (lf 864785694508711980))) (node (node (node (lf 9463472261) (lf 846754804398145544) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 8121032761) (lf 86867055984664)) (node (node (lf 10035389073414974177288) (lf 855761999895183374) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 35738356244527) (lf 3309863) (lf 86867055984668)) (node (lf 88255274414891845003001860) (lf 696403) (lf 3482023) (lf 774706005379743774)) (node (lf 26941055131661) (lf 1908841) (lf 756683904920027152) (lf 864786791604420654))) (node (node (node (lf 1122313) (lf 846774595607740424) (lf 1122313) (lf 1122313)) (lf 134702322573461) (lf 17114710206) (lf 94562832187416)) (node (node (lf 46732801187861) (lf 1098981673104474132) (lf 46732801187861) (lf 46732801187861)) (lf 140200686117047) (lf 3506487) (lf 94563637493788)) (node (lf 30239724216359) (lf 2056395) (lf 107214597963800) (lf 864777997927317534)) (node (lf 846771849111306380) (lf 1639370194860933164) (lf 711647914015047696) (lf 98961684234292))) (node (node (node (lf 13624500363) (lf 1098953083654373384) (lf 13624500363) (lf 13624500363)) (lf 105015642841255) (lf 3244301) (lf 98964099989528)) (node (node (lf 3959660571) (lf 1044926379994775590) (lf 3959660571) (lf 3959660571)) (lf 565315) (lf 3457353) (lf 98961684070428)) (node (lf 31338833174537) (lf 1892581) (lf 107212987891742) (lf 92367030485032)) (node (lf 61026049810471) (lf 16040714415) (lf 79170474819600) (lf 105561169854522)))) (node (node (node (node (lf 1204359) (lf 139646433132616) (lf 1204359) (lf 1204359)) (lf 91880723694654925561987088) (lf 7852564565) (lf 4832067608)) (node (node (lf 7600842271574581174406) (lf 765690007347609614) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 66524816023577) (lf 3408159) (lf 8053751832)) (node (node (lf 12886196368) (lf 12617121848) (lf 12886196368) (lf 12886196368)) (lf 15839346884) (lf 3514795) (lf 113257751363612)) (node (lf 58827831861259) (lf 16443613413) (lf 756683904919994384) (lf 927836089292013612))) (node (node (node (lf 10000375941) (lf 738665111048454152) (lf 10000375941) (lf 10000375941)) (lf 29140480991253) (lf 1007675) (lf 810740295393411096)) (node (node (lf 9731956877) (lf 6567779561946705330196) (lf 9731956877) (lf 9731956877)) (lf 35738356211743) (lf 3522863) (lf 810740295393411100)) (node (lf 125905692598437) (lf 12544200348022960848916) (lf 3252619) (lf 6715425577628246376478)) (node (lf 59926403964941) (lf 128108541542568) (lf 819734300642738192) (lf 927837186387722286))) (node (node (node (lf 40134926082057) (lf 1044909887320424456) (lf 40134926082057) (lf 40134926082057)) (lf 1098981675319574692) (lf 991297) (lf 1144008871808172056)) (node (node (lf 98966046916740) (lf 103365099257892) (lf 98966046916740) (lf 98966046916740)) (lf 140200551833759) (lf 3391803) (lf 819750793317302300)) (node (lf 88859811084653856798556166) (lf 6241820701) (lf 10939727896) (lf 927828390294700062)) (node (lf 1062952877763625100) (lf 1941677) (lf 6641602564839673528336) (lf 9371873829932193398836))) (node (node (node (lf 9887652990688889487364) (lf 6272631652368769122316) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 35737953558581) (lf 3440913) (lf 100063611633688)) (node (node (lf 10478164980977407000588) (lf 1062942977795948586) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 11953940559313576148996) (lf 3457359) (lf 864791188308672540)) (node (lf 31339370061833) (lf 1925351) (lf 878307492667850806) (lf 7084333445201925619756)) (node (lf 96218744414351) (lf 15973843176) (lf 864770301345923088) (lf 113255335444538))))) (node (node (node (node (node (lf 286725) (lf 105561169920064) (lf 286725) (lf 286725)) (lf 105015105872015) (lf 7852679219) (lf 79172890951696)) (node (node (lf 774698310208405636) (lf 8707628891700623392780) (lf 774698310208405636) (lf 774698310208405636)) (lf 31339772715033) (lf 3375385) (lf 139646432919576)) (node (node (lf 10551960965571011592206) (lf 12616925232) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 44535120437257) (lf 3490133) (lf 8053538844)) (node (lf 128104447402149) (lf 1876069) (lf 105558753935395) (lf 7084360466799689891884))) (node (node (node (lf 1335443) (lf 139646433427540) (lf 1335443) (lf 1335443)) (lf 63225878470707) (lf 16443654324) (lf 774706000279355416)) (node (node (lf 26939175854089) (lf 103363622928398) (lf 26939175854089) (lf 26939175854089)) (lf 11585104751532957843482) (lf 3178789) (lf 783713199668314140)) (node (node (lf 1351843) (lf 127555966140496) (lf 1351843) (lf 1351843)) (lf 100948774286038799349235726) (lf 3178861) (lf 6715371534432717832222)) (node (lf 783720904639398026) (lf 15369543845) (lf 79168729710608) (lf 810743594331045934))) (node (node (node (lf 1105927) (lf 846770197561163784) (lf 1105927) (lf 1105927)) (lf 64325255864341) (lf 1711434936395595868) (lf 927833887449874456)) (node (node (lf 1220629) (lf 801722101290909716) (lf 1220629) (lf 1220629)) (lf 34638576082975) (lf 3195187) (lf 1144006672784883740)) (node (lf 125905692565637) (lf 761883) (lf 3375485) (lf 819742001653530654)) (node (lf 103915460059301) (lf 16040960235) (lf 79170474573840) (lf 819754093865517108))) (node (node (node (lf 2885787659) (lf 1044938476770623496) (lf 2885787659) (lf 2885787659)) (lf 1499191) (lf 3285391) (lf 927837185984806936)) (node (node (lf 3691192343) (lf 103365099323428) (lf 3691192343) (lf 3691192343)) (lf 1581121) (lf 3547567) (lf 95665565057052)) (node (lf 8486322024707362447522) (lf 843877) (lf 107215269134364) (lf 774711498777133096)) (node (lf 61026184060971) (lf 17114718443) (lf 783705505637187600) (lf 927841586850152502)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105561170018368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1071961176664260774) (lf 137455330025650) (lf 92361661317144)) (node (node (lf 43433863553039) (lf 1062952875548573708) (lf 43433863553039) (lf 43433863553039)) (lf 35737953542169) (lf 3375389) (lf 105561169854488)) (node (node (lf 86441664369572064459407374) (lf 12617121840) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1663051) (lf 3473751) (lf 105558753935388)) (node (lf 127554691580068) (lf 7315693637) (lf 1144021520621748288) (lf 94563637608492))) (node (node (node (lf 4630618117) (lf 846753704886501384) (lf 4630618117) (lf 4630618117)) (lf 1089971177462849698) (lf 8121147449) (lf 86865311154200)) (node (node (lf 44531361882121) (lf 103363623125006) (lf 44531361882121) (lf 44531361882121)) (lf 12685050028) (lf 3162407) (lf 864777994168942620)) (node (lf 1351717) (lf 13893189774) (lf 3342701) (lf 6715389548831227346974)) (node (lf 1053937981793255562) (lf 16040927463) (lf 79172890460176) (lf 819750797746552878))) (node (node (node (lf 11208302727) (lf 855758700152225800) (lf 11208302727) (lf 11208302727)) (lf 103915996995749) (lf 17114808558) (lf 819749693805658136)) (node (node (lf 46731190542357) (lf 1098959680723943444) (lf 46731190542357) (lf 46731190542357)) (lf 69823216607263) (lf 3522869) (lf 864785690750451740)) (node (lf 8412526037914533249156) (lf 614427) (lf 3383707) (lf 86869472133150)) (node (lf 130304812884133) (lf 16040943787) (lf 6641539514444890226704) (lf 98964100038708))) (node (node (node (lf 10403029131) (lf 1044909887320621064) (lf 10403029131) (lf 10403029131)) (lf 34638441930791) (lf 3350935) (lf 864790088797028376)) (node (node (lf 1261038683667218440) (lf 1098981674178215972) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1441187619047669808) (lf 3260741) (lf 864790088797028380)) (node (lf 31339370061863) (lf 843843) (lf 810737553727979550) (lf 810740299956912168)) (node (lf 61027123601455) (lf 16040911023) (lf 810727105817378832) (lf 105557948629050)))) (node (node (node (node (lf 1335429) (lf 113257751363656) (lf 1335429) (lf 1335429)) (lf 35737416622097) (lf 8121131093) (lf 100059182235672)) (node (node (lf 6420178585566483398790) (lf 738668409583337486) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 66524279119897) (lf 3490077) (lf 113255335444504)) (node (node (lf 1302673) (lf 103366038847538) (lf 1302673) (lf 1302673)) (lf 13624713357) (lf 3440987) (lf 8053653532)) (node (lf 32438747504683) (lf 16443580645) (lf 13087211604) (lf 94563637723180))) (node (node (node (lf 10000343173) (lf 639585919246123016) (lf 10000343173) (lf 10000343173)) (lf 31339638579237) (lf 13872496543863466164280) (lf 86869471903768)) (node (node (lf 10035389090457605750792) (lf 9002866869972572291086) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 35738356244511) (lf 3162411) (lf 86869471903772)) (node (lf 88255274414894044026257412) (lf 51132995510293) (lf 3178869) (lf 6641611579735509680158)) (node (lf 59926672416811) (lf 13282196222757368004648) (lf 774698303697944592) (lf 864786794020339758))) (node (node (node (lf 22541666230281) (lf 801715505831755784) (lf 22541666230281) (lf 22541666230281)) (lf 103915996881045) (lf 140204511707326) (lf 927836086473162776)) (node (node (lf 83418980840614172431630340) (lf 9003056024455457079316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 140200686117039) (lf 3178809) (lf 94566053412892)) (node (lf 56628540137479) (lf 2056347) (lf 105564055535640) (lf 9371810767442782191646)) (node (lf 1062952877763674276) (lf 1941739) (lf 9371657637358869921808) (lf 98964100153396))) (node (node (node (lf 1155085) (lf 639588116121894924) (lf 1155085) (lf 1155085)) (lf 12752183474) (lf 3293453) (lf 1144013269854748696)) (node (node (lf 3959676955) (lf 1044926379994841126) (lf 3959676955) (lf 3959676955)) (lf 1614019) (lf 3359055) (lf 98964099989532)) (node (lf 57728185999399) (lf 1925349) (lf 878307492130979886) (lf 1144006672785539112)) (node (lf 61026049810447) (lf 9372022478413690945710) (lf 79172890738704) (lf 1144019866924613690)))) (node (node (node (node (lf 1597575) (lf 139646433427528) (lf 1597575) (lf 1597575)) (lf 11215908654132681343016) (lf 7852433461) (lf 113254932381720)) (node (node (lf 1187857) (lf 78069084061710) (lf 1187857) (lf 1187857)) (lf 66524279021593) (lf 3440927) (lf 139646433132568)) (node (node (lf 303139) (lf 134153036005432) (lf 303139) (lf 303139)) (lf 13557596300) (lf 3162467) (lf 1144027563506122780)) (node (lf 90067113590792198824411146) (lf 15906676933) (lf 774698303697911824) (lf 94566053740588))) (node (node (node (lf 11074117765) (lf 747672308155727880) (lf 11074117765) (lf 11074117765)) (lf 64324987412517) (lf 8523833403) (lf 819747494782369816)) (node (node (lf 79724123619464) (lf 738671706507608084) (lf 79724123619464) (lf 79724123619464)) (lf 35738356146207) (lf 3178801) (lf 819747494782369820)) (node (lf 99517145063557) (lf 12544308438262509879316) (lf 3424633) (lf 810734798238023710)) (node (lf 26941055082509) (lf 1925227) (lf 79168729743376) (lf 927837188803641390))) (node (node (node (lf 79174032212100) (lf 1098953083654176776) (lf 79174032212100) (lf 79174032212100)) (lf 1098981675319574676) (lf 3187075) (lf 810743593928343576)) (node (node (lf 12080816260) (lf 90165322580004) (lf 12080816260) (lf 12080816260)) (lf 140200551768223) (lf 3506491) (lf 95661404307484)) (node (lf 100617059377319) (lf 761885) (lf 13087211544) (lf 927828392710619166)) (node (lf 1433647) (lf 15906676909) (lf 6715389541134645952528) (lf 98964100251700))) (node (node (node (lf 9887652997285959254020) (lf 846766899294666764) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 31339772813337) (lf 3457297) (lf 1144014369366392856)) (node (node (lf 1279072873654468628) (lf 855787294702420010) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 11953940565910645915652) (lf 3539279) (lf 100063611633692)) (node (lf 57728186064937) (lf 1990887) (lf 107215269134394) (lf 783720898799976492)) (node (lf 131403384971431) (lf 1949932) (lf 9371810759746200797200) (lf 113257751363642))))) (node (node (node (node (node (lf 90119) (lf 927847081992372288) (lf 90119) (lf 90119)) (lf 131404458746023) (lf 16846332147) (lf 1143993478645710864)) (node (node (lf 1171471) (lf 103363488645132) (lf 1171471) (lf 1171471)) (lf 66524279136297) (lf 3408153) (lf 105557948629016)) (node (node (lf 10551960982613777399830) (lf 127550328602672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 57729796874249) (lf 3539285) (lf 139646432919580)) (node (lf 128104447402121) (lf 7315726437) (lf 105558753960000) (lf 819749695819005996))) (node (node (node (lf 1089541) (lf 855762000096509966) (lf 1089541) (lf 1089541)) (lf 92487031319406406334308386) (lf 16443539636) (lf 783713199668314136)) (node (node (lf 44531361898505) (lf 855761998687174670) (lf 44531361898505) (lf 44531361898505)) (lf 106115557138605) (lf 3195173) (lf 810734797835190300)) (node (node (lf 1368227) (lf 129754989428816) (lf 1368227) (lf 1368227)) (lf 100949364644900102929465358) (lf 3195245) (lf 7600815249972386922526)) (node (lf 1053937981860438178) (lf 7449944167) (lf 864770297587499024) (lf 7084360467899201519662))) (node (node (node (lf 2617319431) (lf 765686708812726280) (lf 2617319431) (lf 2617319431)) (lf 64324987297813) (lf 2089087) (lf 92367030124568)) (node (node (lf 15944596496403) (lf 846774596413046804) (lf 15944596496403) (lf 15944596496403)) (lf 69823216705567) (lf 3227955) (lf 783720896249823260)) (node (lf 6641602578041397330052) (lf 680011) (lf 3391869) (lf 864777994169171998)) (node (lf 95119232770189) (lf 15906726059) (lf 79172890492944) (lf 819754096281436212))) (node (node (node (lf 2885804043) (lf 1098981672299167752) (lf 2885804043) (lf 2885804043)) (lf 34638441930803) (lf 3293443) (lf 95665565057048)) (node (node (lf 3691241495) (lf 1098968476816965668) (lf 3691241495) (lf 3691241495)) (lf 35738356228145) (lf 3178821) (lf 1144009971319816220)) (node (lf 8486285992611741450374) (lf 876645) (lf 113262784528412) (lf 774711500521963560)) (node (lf 26941189316623) (lf 16040943791) (lf 783705508053106704) (lf 9371873831031705026614)))) (node (node (node (node (lf 1106053) (lf 1144019866924777536) (lf 1106053) (lf 1106053)) (lf 26941189365777) (lf 2007157) (lf 94560953008152)) (node (node (lf 43433863667727) (lf 1062926485121794060) (lf 43433863667727) (lf 43433863667727)) (lf 66524816023605) (lf 3391773) (lf 1144019866924613656)) (node (node (lf 10671579279) (lf 129754989428784) (lf 10671579279) (lf 10671579279)) (lf 1695947) (lf 3539287) (lf 105561169854492)) (node (lf 127554691580040) (lf 7315693605) (lf 113262784577614) (lf 94566053527596))) (node (node (node (lf 2483200005) (lf 630578719991365640) (lf 2483200005) (lf 2483200005)) (lf 1089970077883973778) (lf 8121131065) (lf 864777994168942616)) (node (node (lf 44533509398541) (lf 1062952875682791438) (lf 44533509398541) (lf 44533509398541)) (lf 1564735) (lf 3211559) (lf 86866250678300)) (node (lf 88253503491431971867082756) (lf 130855776895118) (lf 3162479) (lf 774706001218994206)) (node (lf 1417261) (lf 15638257831) (lf 1143993478645219344) (lf 864786790262194222))) (node (node (node (lf 11208351879) (lf 74772159791112) (lf 11208351879) (lf 11208351879)) (lf 103915996995733) (lf 17114808510) (lf 94561892663320)) (node (node (lf 46732801155093) (lf 855787293226024980) (lf 46732801155093) (lf 46732801155093)) (lf 106115691372719) (lf 3359031) (lf 94562832187420)) (node (lf 8412526040113556504708) (lf 1007643) (lf 878307490117713936) (lf 1144001175226892318)) (node (lf 130303739076749) (lf 15772246187) (lf 711647909854298128) (lf 864790090139303988))) (node (node (node (lf 11476770955) (lf 1062924286098538504) (lf 11476770955) (lf 11476770955)) (lf 93696104730989123407855638) (lf 3547567) (lf 98960878764056)) (node (node (lf 1261038683667202056) (lf 91263223595046) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 12953575613) (lf 3408201) (lf 98960878764060)) (node (lf 26940786663433) (lf 942187) (lf 878307491057238046) (lf 864783492264230952)) (node (lf 61026184060943) (lf 17114718415) (lf 819734302656217104) (lf 927847081589604410)))) (node (node (node (node (lf 1597573) (lf 1144027563506122824) (lf 1597573) (lf 1597573)) (lf 35737416605737) (lf 8121131061) (lf 3892543512)) (node (node (lf 7600842263877932630150) (lf 846767998940528654) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737953443865) (lf 3522845) (lf 113257751363608)) (node (node (lf 1581215) (lf 1098976173398360114) (lf 1581215) (lf 1581215)) (lf 15906463885) (lf 3539291) (lf 139646433034268)) (node (lf 58827831877675) (lf 15638241477) (lf 79166716444688) (lf 94566053642284))) (node (node (node (lf 11074084997) (lf 846758102933078024) (lf 11074084997) (lf 11074084997)) (lf 31339638579221) (lf 2056315) (lf 1144001175226662936)) (node (node (lf 10035389090457605734408) (lf 1062927584633421838) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 69823350956091) (lf 3195179) (lf 1144001175226662940)) (node (lf 99517413531813) (lf 64327135043605) (lf 3195253) (lf 783713202218582046)) (node (lf 24741897609229) (lf 15638257833) (lf 783705503086903312) (lf 95663149350958))) (node (node (node (lf 40133852274697) (lf 103363220275208) (lf 40133852274697) (lf 40133852274697)) (lf 134702859460773) (lf 1040505) (lf 94563637493784)) (node (node (lf 10000416900) (lf 846770199440212004) (lf 10000416900) (lf 10000416900)) (lf 105015642808479) (lf 3211577) (lf 1144008871808172060)) (node (lf 88858040197222780681601030) (lf 16778870938) (lf 107215269134360) (lf 86867056328734)) (node (lf 1062944631225090188) (lf 1941733) (lf 7084306408210998558736) (lf 1144013269854912564))) (node (node (node (lf 15944059559941) (lf 846754804666581004) (lf 15944059559941) (lf 15944059559941)) (lf 12752183462) (lf 3375377) (lf 864791188308672536)) (node (node (lf 86871821664394) (lf 103365233737766) (lf 86871821664394) (lf 86871821664394)) (lf 1663171) (lf 3408207) (lf 1144013269854748700)) (node (lf 57727112241161) (lf 1990885) (lf 98966985932852) (lf 6641611587432091074604)) (node (lf 91277957943850287122137102) (lf 16040960233) (lf 864770298124697616) (lf 5637734458)))) (node (node (node (node (lf 1204363) (lf 113257751412814) (lf 1204363) (lf 1204363)) (lf 11215908654132681310224) (lf 112434528969722038816768052) (lf 8053293080)) (node (node (lf 9346855575561) (lf 103363622862862) (lf 9346855575561) (lf 9346855575561)) (lf 94300641436780481776877608) (lf 3473695) (lf 139646433427480)) (node (node (lf 319523) (lf 104466221760574) (lf 319523) (lf 319523)) (lf 15839346828) (lf 3342691) (lf 8053751836)) (node (lf 90068884532267570048622626) (lf 15906676901) (lf 783705503086870544) (lf 1144008871808499756))) (node (node (node (lf 13221601413) (lf 747672308692598792) (lf 13221601413) (lf 13221601413)) (lf 64324987412501) (lf 17114816755) (lf 92362869375000)) (node (node (lf 1204243) (lf 846766899831537684) (lf 1204243) (lf 1204243)) (lf 69823350956079) (lf 3211569) (lf 92362869375004)) (node (lf 125906229469349) (lf 778263) (lf 3449251) (lf 810734799982854174)) (node (lf 59926672416805) (lf 7315742763) (lf 864770297587531792) (lf 95665565368366))) (node (node (node (lf 92368641532038) (lf 855787292420718600) (lf 92368641532038) (lf 92368641532038)) (lf 1098977826827436180) (lf 3219847) (lf 819750793317302296)) (node (node (lf 1677910035) (lf 801730897383931940) (lf 1677910035) (lf 1677910035)) (lf 1144019871287656622) (lf 3375425) (lf 864786790262095900)) (node (lf 127005338443943) (lf 778319) (lf 98966985670684) (lf 86869472346142)) (node (lf 26941189349415) (lf 1957999) (lf 7084324422609508073488) (lf 100063611666486))) (node (node (node (lf 11610988683) (lf 738667310071709708) (lf 11610988683) (lf 11610988683)) (lf 66524279136309) (lf 3522833) (lf 105557411708952)) (node (node (lf 1279072873654468620) (lf 103365502173226) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 125357547602052) (lf 3375445) (lf 1144014369366392860)) (node (lf 57727649128457) (lf 1990891) (lf 13087211578) (lf 783720901215895596)) (node (lf 105015105904783) (lf 1949928) (lf 927820693713305616) (lf 8053751866))))) (node (node (node (node (node (lf 155655) (lf 927847084408291392) (lf 155655) (lf 155655)) (lf 131403384938639) (lf 16443662515) (lf 1143993478646005776)) (node (node (lf 25840603766799) (lf 76971183046668) (lf 25840603766799) (lf 25840603766799)) (lf 66524279136281) (lf 3424537) (lf 927847081589604376)) (node (node (lf 10551960982613777399822) (lf 104466221613104) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12101424440460528091144) (lf 3359063) (lf 105557948629020)) (node (lf 128104447385737) (lf 7852597349) (lf 107215269298240) (lf 819749698234925100))) (node (node (node (lf 4630585349) (lf 5239505895649074839560) (lf 4630585349) (lf 4630585349)) (lf 92487031301390908245950482) (lf 8121147447) (lf 810734797835190296)) (node (node (lf 44533509398543) (lf 78070694739982) (lf 44533509398543) (lf 44533509398543)) (lf 12886450356) (lf 3227941) (lf 819741997224149020)) (node (node (lf 1400995) (lf 134153036005456) (lf 1400995) (lf 1400995)) (lf 100949364644900102929432590) (lf 3244397) (lf 756691606870229022)) (node (lf 8633859947400709554314) (lf 7047274535) (lf 927820693310210064) (lf 810743596075876398))) (node (node (node (lf 2617368583) (lf 74770549178376) (lf 2617368583) (lf 2617368583)) (lf 11363716797751741530132) (lf 8523800687) (lf 1144006672784883736)) (node (node (lf 15944596496389) (lf 9002812830075578630164) (lf 15944596496389) (lf 15944596496389)) (lf 34638307647519) (lf 3309875) (lf 819749693805658140)) (node (lf 8412526040113757855906) (lf 679963) (lf 3416479) (lf 86866250907678)) (node (lf 130303739125901) (lf 16846282987) (lf 1143993478645252112) (lf 864790088797077556))) (node (node (node (lf 5033517067) (lf 855758701360300040) (lf 5033517067) (lf 5033517067)) (lf 31339772796967) (lf 3318163) (lf 819754091852234776)) (node (node (lf 1261021641035644936) (lf 103365099520036) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362592313) (lf 3195205) (lf 819754091852234780)) (node (lf 8486322024707295297670) (lf 876647) (lf 10939727900) (lf 774711502937882664)) (node (lf 61026184060967) (lf 17114718439) (lf 810727101656629264) (lf 100063611879478)))) (node (node (node (node (lf 1138821) (lf 1144019866925072448) (lf 1138821) (lf 1138821)) (lf 35737416622121) (lf 7852679253) (lf 95660598853656)) (node (node (lf 113810124955787) (lf 846758103335731214) (lf 113810124955787) (lf 113810124955787)) (lf 31339638497305) (lf 3440925) (lf 8053653528)) (node (node (lf 12819095695) (lf 130854501072944) (lf 12819095695) (lf 12819095695)) (lf 1925323) (lf 3359067) (lf 1144019866924613660)) (node (lf 127554691563656) (lf 7852564549) (lf 113262784872526) (lf 864785692092792876))) (node (node (node (lf 4630683653) (lf 639585917098639368) (lf 4630683653) (lf 4630683653)) (lf 1089971177395601554) (lf 66528306077753) (lf 927828389891653656)) (node (node (lf 44533509398537) (lf 1098981672701820942) (lf 44533509398537) (lf 44533509398537)) (lf 35738356244535) (lf 3227943) (lf 927828389891653660)) (node (lf 88255274414894044227608610) (lf 44535523123217) (lf 3211631) (lf 774706002963824670)) (node (lf 26941055131685) (lf 16040911015) (lf 711647907975233552) (lf 95665565155374))) (node (node (node (lf 91268995678343) (lf 1044909887320358920) (lf 91268995678343) (lf 91268995678343)) (lf 134702859460787) (lf 140204511707326) (lf 864785690750451736)) (node (node (lf 46731190509573) (lf 103364025778196) (lf 46731190509573) (lf 46731190509573)) (lf 106115691372703) (lf 3424567) (lf 927836086473162780)) (node (lf 1368103) (lf 104576584825608356753915930) (lf 98966985670680) (lf 864777995511398430)) (node (lf 130304812884109) (lf 1941613) (lf 711647911599128592) (lf 864790092555223092))) (node (node (node (lf 11476787339) (lf 1071931485487497224) (lf 11476787339) (lf 11476787339)) (lf 93696104730989123407757334) (lf 3178765) (lf 927840484519739416)) (node (node (lf 2080612379) (lf 103365233475622) (lf 2080612379) (lf 2080612379)) (lf 12953567420) (lf 3424585) (lf 927840484519739420)) (node (lf 57727649128487) (lf 106994141370981130044981282) (lf 927848736225869854) (lf 864783495485456424)) (node (lf 25841409253391) (lf 17114718383) (lf 864770297587777552) (lf 105558753935418)))) (node (node (node (node (lf 1138823) (lf 8053751880) (lf 1138823) (lf 1138823)) (lf 26941055115281) (lf 66528305913909) (lf 105557411463192)) (node (node (lf 7600842271574581174410) (lf 846770197963816974) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 66524816023593) (lf 3359007) (lf 1144027563506122776)) (node (node (lf 1581201) (lf 1098981675117740082) (lf 1581201) (lf 1581201)) (lf 15906414733) (lf 3318163) (lf 113255335444508)) (node (lf 58827831894059) (lf 15638241445) (lf 711647907975200784) (lf 927836086876094508))) (node (node (node (lf 13221568645) (lf 666607517010395144) (lf 13221568645) (lf 13221568645)) (lf 64325255864371) (lf 1040507) (lf 774711497837576216)) (node (node (lf 79724190736521) (lf 1098956382189256718) (lf 79724190736521) (lf 79724190736521)) (lf 35738356211759) (lf 3244331) (lf 774711497837576220)) (node (lf 95119098552453) (lf 12544308438262509879364) (lf 3277173) (lf 783713204634501150)) (node (lf 59926403964965) (lf 15638241449) (lf 810727101253779472) (lf 95665565270062))) (node (node (node (lf 40134926016521) (lf 74772159856648) (lf 40134926016521) (lf 40134926016521)) (lf 846776247694688404) (lf 1040449) (lf 94566053412888)) (node (node (lf 12080816274) (lf 8707628904894762926116) (lf 12080816274) (lf 12080816274)) (lf 140200551833775) (lf 3359035) (lf 810743593928343580)) (node (lf 88859811120685952419553314) (lf 761941) (lf 113262784528408) (lf 86869472247838)) (node (lf 1062952877763674252) (lf 15906676909) (lf 6420241635954756255760) (lf 927840487338524724))) (node (node (node (lf 24740957921293) (lf 639588118269378572) (lf 24740957921293) (lf 24740957921293)) (lf 104465887019174) (lf 3408145) (lf 100061195714584)) (node (node (lf 1279038238836817932) (lf 103365501911082) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1613893) (lf 3440975) (lf 100059450884124)) (node (lf 31339370061861) (lf 1876131) (lf 98966986227764) (lf 783720897055146028)) (node (lf 105015105904807) (lf 15973843176) (lf 864770298930003984) (lf 8053653562)))) (node (node (node (node (lf 1335435) (lf 1144027563506171982) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 16443654372) (lf 139646432673816)) (node (node (lf 26939175854093) (lf 78070694674446) (lf 26939175854093) (lf 26939175854093)) (lf 34638576115755) (lf 3490079) (lf 756691601501437980)) (node (node (lf 352291) (lf 1098982775300456510) (lf 352291) (lf 352291)) (lf 15839297676) (lf 3211625) (lf 139646433427484)) (node (lf 90068884478223274941366282) (lf 16443547845) (lf 810727101253746704) (lf 1144008871808794668))) (node (node (node (lf 11074183301) (lf 747672310303211528) (lf 11074183301) (lf 11074183301)) (lf 31339638464533) (lf 17114816747) (lf 864783491727163416)) (node (node (lf 3422724115) (lf 9002749779680795328532) (lf 3422724115) (lf 3422724115)) (lf 34638576148527) (lf 3244337) (lf 92363808899100)) (node (lf 99517413499013) (lf 581655) (lf 3187075) (lf 810734802398773278)) (node (lf 59926672416781) (lf 7449960491) (lf 79169669267472) (lf 1144009971320422446))) (node (node (node (lf 92368641532036) (lf 882808890184990728) (lf 92368641532036) (lf 92368641532036)) (lf 9002857884217955877012) (lf 3227907) (lf 95661404307480)) (node (node (lf 2080579607) (lf 846774597486788644) (lf 2080579607) (lf 2080579607)) (lf 1144019871287656606) (lf 3440961) (lf 95662343831580)) (node (lf 127005875364007) (lf 1040479) (lf 107214463729692) (lf 1144001175227105310)) (node (lf 34637904994347) (lf 69826438094895) (lf 774698306382430224) (lf 864791189650931766))) (node (node (node (lf 11611021453) (lf 8707601870102859120652) (lf 11611021453) (lf 11611021453)) (lf 35737953558553) (lf 3195157) (lf 5637619736)) (node (node (lf 1279072873654419468) (lf 1062952877561839658) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 5302198343) (lf 3391829) (lf 105557411708956)) (node (lf 57728185999369) (lf 1990819) (lf 107215269199936) (lf 6715425585324827770924)) (node (lf 131404458746027) (lf 1933544) (lf 927820696129224720) (lf 139646433427514))))))
set_option maxRecDepth 524288 in
private def p14904 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc5c43681b3108a0954438824b10a6100c42b807b02d200ac426812300da020c04d81a303b60bec10e84bb08b61304113826504ce219c0fb883e81a706b42318837109a048c0e1886d037e06cc4168845007601b40a680830136092c42980bf04aa21c4201812110ae01b403d81690056213409180d303520f2c43781a303b60bec10e84bb097e116c23084c10a42089c1338413129e20fa069c86d071201b403d81690056213409181a303b6034c10e82fb85c60aa2069c0bf0806048425d84bd08b61174260847f0a6a034a0e1c123035a0e0c416803b029a215c125885304aa21c4231883705f602fc201812100f600ac23681c308b621ac2608183044e099c41f42fb866a0e3a0e1c3870056070c17d446d89ca0bee17d838f862e21a217dc2f1071e0cd417d4383835a118c41b884d024606c442283c5070621c412a89950351118e091803f04a605321c1c1ad109a06c44228123078a0e0c0a6824b10a6215c20181a900de20cc04f80bf02420f1403d81690056213409181a50552076c17182ed043a219c25d82650743116c2608226870721340d88845035a048c00781a880f72134091807b035a0e0c0a4803b105a06c44c08844870701ec0d6896110d20bc4015884d07060e741d0886d10e206fc41688610a56094c125883710a6215c19a802f08c50e2e236848880f721841c58871109a048c2948253106e215c03d803b039205244b0839710d221ac19a817b0ec901ee29488570496214c1298837071621c4015882d005201ec4b0886905e20e3c19a846385f6070e05f840302421394275845b08c61304240853701a7034c113407b8a52092c429838b10e204840e181cb108a01ec43683bd00c60e240cf84b308b6148c4a940d3883a0a1c069495387a221b2294c0410a520e7418f852b824600ec0e481448287018c0a14529871621c40208869071e0bc409181470296070c0e481cb004a00fc422807b105a21b441b811f00c60ef419a819f05f612cc29f84e48717048c1d0838b10c209540e181468a4f01340b244e98a8212f2239c1db109a048c0f381e508df21bc419846780de24da1c5c3a102460e2c0a3825510c10e2e43088450a5221b41de807b023e09540e48041105a21a4031838b0287254c0cf407b908a21340ee81e100f60134419407b908a213409181db03ba078c0b283af10dd00ae2958473035a00ac438852900f500ae118852b024600ac0a5803f106e00ec4168025002211cc0d6804110d20bc44ad838f047a214c43082290386072c4c4884508ce018c0cf896708dd00ae23983a308e606b4295839d1336211443683a110e2119c0a1838306e208c4020886905e2256c091802b00c60f44291852708b6118425984e9033e0bec0ed81dd066a059441b895980320362239c52b046221340918147028a0e7401d886d12fe11ca295c231024614ac42b899310a625644388243132125460918950933f14a4436452b92b606b44c1884510c207244168063039621b442b852b12fb060c1ff452b908a0ef40ee819f0966116c25d897c88d711ac295499d8a7e12aa4adc11f108a260c09088530462048c4ad8991906e00fc06089909337260c239497f837e20b2294c1cb10c10e8e41681c910c1010609180410746052a239c07b10e208c40918145007e25fc41b446790da08c409183bd108a260c4b0814500760c7a03dc86d0462048c1d081470296009401d8041007e20b4434883700f60ef44cd407b90da0e2c17883d10a4e14a4230846709d211cc17d80d100f6018c4cdc983108912be23084ae9333048c0a683a3073a0c7a28ec36f08d614724cbc03b029926560d6884d0246003c036814d105a0e740df886c932708c40918235046e20dc438803f074205324c8c14d06ea08b24c7c4b3131b116c4c5c4bb0435066e0d6819b10992626422884d03ba077c138886692f325e4433498784362616255853f0975260e0e1886092b7048c118895a930300ec416800f109a048c0df896910d925fe12188568337066c0ce882d077a0734436497d82d221340ee897b85d2086a0cdc0630362066a4acc12312b125e6172821a92ef0a7c4bac853049621824b9c1a7079621ba4b8c53f09a525be091824b12a125b619a886912d70bcc02083a305f925a61e281a892cf14fc2594965895a15042614007800e089a4b1c407045925860918041074605224afc43110ad25761338856894f149c29c84a692b7215c11a824310a621c44acc3a1080e08b4008814c88df11bc272807b01a20bea4abc39d07f125560f281e7106621bc03783cb034d254e1e884b30a7e148a4a8c229045600441ba814c929f060c12a886b10e20e1c1d283b2929b047c02381ef02b1252e2a5849681330d0424d853d0a11025e04b8017013125262f5867100aa1f4a4a3c045074e0562278c4070726107a1e1c3af07860fca1cfc53109e1077641f884d03ba211200dc01b001a0e7c17e4945861a0caa4a1c1db010e25021e3c3c9078e0d524a0c625011618ba49fc54709fd24f607c893b8a0214f42474939861a0c6241dc83b108e05cc4274937879606aa49ac0eb1267125c2a58482926303c4150492f840e059a3f0c36101de1f82496c22104d9091e11082468fc30ae4495427984f224b43f0827b0f9d09e6345867904f219c2496c28b04fe1f12495c0e50209) (q (ReplayFast.packedGroup 6 0xe840cd41ed800200ac17687828387001c430815310a601ec0c180010056048c0048775040608141c4803b12ae0532004c07b000e060c435813d108a047c000825304aa20dc4388403070e066c22d84b30a36067c004836e833701ec0038857030621ac217838700560666299896d0839054e138896e8053001c09e8845109a048c01440618002001c03d818310d6215c218878c8053078c0f0886f10660ebc026892e800f04f40ee883f108a047c03d816910ae06341cb80070052214c1338157095a117425a84c310c2018409e8845023e0004015812308c620dc05f822706da100c0cf887100c609544cb882c80c304f442281c3071d00a603d816910ae20fc014886704d62134172813d108a047c0ee800702ae12ac22d8001131500a603d818d072e04f40ee80010056048c014806110c2092c3ba814d041200ec1c4406190de213409e81dd10ae01ec030800102d2211441f8007077e263405ec11f095612cc0ac8005800a067a030c2e9109900a6003813d03ba20fc422811f000201ec0b4802910de0efc030815702b2253413180051066067c25984b508b6117425d852f03da0b8c08782df088a0f82030c13d108a21bc1df811f000212b422e84b503f500a609e81dd108a047c014819b00c20664167406180f604f40ee8845023e00a40c68001033e0ef41fa886c8053215c09e81dd0439001e42b813d03ba20fc422811f06ce0dac003806104c6099c0a98853059e12dc230845f10c20724114882d017a0304031800b005220da167c13d108a047c00081fb8386067a0f6c07b027a077400081fa80c3001c09e884500c2070e03183a280c301ec0038135107e0ea4437836710ae04f40ee8845023e00040b4884d033e12cc25a845b08ba12ec25681550086011c419897900c204f40ee800100f605a4015884d04121e8417482190f4a026c1678092800f20fc1d4886f06ce01ec42b813d03ba211408f800102d200ac4268007007604ec41683890eea018c104819f10ce12cc172898c800f0da403d818d072e04f40ee883f108a047c0b4802b024605340e188610496118c4298837000e02fc00281ec8387215c091807b031a0e5c0a682fb107d01860078123038601ec0c68397029a01844ba43f990de082441940618386018409e81dd107e211408f800100560fe4256845d096a130c0cf836d077a2184436839d08c620dc42b80bf04ce089a1fcc061000e04f40ee83f8800f04f40ee883f108a047c000807b02d200ac1b38369033e12d425b845d08c2215c25684c5000d070e030813d03ba20fc422811f00f605a401581c310a60e3c25a84b708ba118425684c508ce0da442b800784ce001c0aa4467827a077403081c310a60e3c25a845d095a0fe641f8845023e01ec0b4895d02ad0e3e09e8845023e00040cf8383877a267a18bc4b7095e25320e1c86100f6070c030801d027a077441f8845023e00040b4884d039621b41de819f096612d422d845d097612b4114826302ae055442b83a9008e21bc419820912f108a603d8135024608a20e1c85700f6070c030813d03ba20fc422811f000205a4015831710a6099c43081cb10da0ef40cf84b5096e117423084ad098a055c0aa8369000d0c5e0e1831710c201ec09a8061003a04f40ee883f108a047c00081690246072c43683bd033e12d422e84ad02ae098c114431780c204f40ee8845023e00041b3819f043b12cc22d84bb109a0ba4000807b03f705a410d884c838704f40ee81c283db089c4b281548387215c09e8845000200ac3ba877712ee219c42682e90ef20bb4430413d80f605a4015884d0246215c4c181c3027a07b4172886110ce118c12a824b106e21c442980bf080604840fd883f08e6099c11384c308ba12b40ab81550752011c437883303fe119a0fdc857109a07b41728867130601ec091818303ee0c5c0d241ed93060004426812303f6219c10e883f03ee0e0c036806f105a02ec419809f0bae07b443783cb03490e0e0fd8867043a20fc0fb807b0306260c0918382843b070c42b821d05f7099c4ba421d83f6219c4c18001109a0874036806f105a02ec419809f03ca175c2ee82cd0bb5087608e81fb10ce215c000807b02d2213410e81db03fa20cc4c3802e843b260c09181a283f7087422d84ab1306215c000807b02d2213417d806d00de20b405d8833013e07a42eb8003107e060c0fd42fb843a116c25582fb1306048c0d442fb90ae01ec0b4884d078a0f2c43783f903d6060c41f811d04d60ea40ab421d9306000403d8169109a048c25d821d0436076c0f58972843b000403d8169109a01b4037882d106607a404f82188387260c09181c3043a0e5c0a6803b071207f417d8866871320b4000802b109a20cc05d809f0bb10bee03d821d030620fc0e181db10ae00040b4884d05ca0bea10ec1c300f606340fdc1fb07f9070e4c1807b0246070c41f8183043a0e0e0d38317878a0f2c1fc421d9306087217dc21b130a000a017c1db0006011c433802f02b10876007806d1331070e000802b109a048c4aa877480032134000839d10da06cc4228373035a048c0df882d00da06a2000c00110c1034e416884510da01b44b4402f875207fc437400383b60474135815702aa0ea4023886f040220ca000c1ad109a048c231883701a600040018025005200bc0a6882d10d2) (ReplayFast.packedGroup 6 0x9362a584f2845300c40414131824e04c2112c33101a2105c1ac833a843b0fbc227417f91e205fc41d421b89c612e210cc15104dd081606580fa83f71adc3b180f103f5080e1ad80c90386058407441f98662032c0fc41fd861a0d520fdc7670eca07cc31b41f988260cea0f9c35b082605320f8c54709b107be2a584cc83db152c283834083d7138c27041e98a6213e20f3c05501d5078e06580e883c3109c13e892c83bb0a1c0e5c3590196072620980608387032407d41a180aa039a0cfc4e30941067629e84ce833714f42434199887e10f41c04197887a102a0c1c0f101f505de07d8161805612120abc0ef01be00240824155926603a205ec0df0179054e16d805f87de114202ec05d001a017a0a6c0cb005f0cc4017414387c604f61f3838080c30cc40304131878a069a096c09d01f1047e079843906c2039411082c1054213642a384990209034e2a38544817b0d8415980f3020901ee27f854709d9019629e850080c30cec074804d89fe151c242402f8676140429e848f01f500b628c849e8057151c2464029892e152c26e402581de1f84004c0fb000f125c2a5848a800b01b40414003800220e408d8857109a05dc08f80250012128c29f84ab000e20fc014800310ce001442281fd005e20ca002c00310ce00a4003883f023e009400484a30a7e215c0008839109a05dc05e80d307f1000e01481db000e20fc08f80250012128c29f84b30956215c0008839109a05dc08d826b0006055c0aa884506ce0012014c007004a047c0048857000220e44268177005207742528541097a25ea014c0291066001c41f811f004a0024251853f0a5a12ac42b8001107221340bb8129023604c40378867035624dc1dd886f03ce0ea40c1815707c20b8c131807a8053001c41f811f004a0024251853f0956215c0008839109a05dc094811b03ca034c023884502b20ea4437893700da20b41748196800f047c0128009094a150428f84a30a7e12cc4268129000220e408d802b10ce09c4003804d00c200a401681ab10662114032813d033e04b4437404d8056219c08f80250012128c29f84b3000220e408d81f7040a080c0a18844805b0134016818f02c10096012884c8057215c42682e5023e000441c81770252046c0a981db005621140fc8833032e20b40cc886d071a06f410d814d025d065e08f8857000220e44268177032d06661e2806d038e06a2015c15303b6215c42682e5023e000441c8177035e00aa0a9c857109a0b9408f8001107205dc0988845035e077c015413190ae2134172811f000220e40bb8131030620cc0a9806d105a065e0dd809f0012053410c4153823e215c0008839109a05dc09481528307047c42b8001107221340bb812900de054e0d181ad005700ac004414d89d21292098c84d025207ac0f4846e805b0eb40a6400990c2215c0008839109a05dc0168008825b0d941b383bd10da215c0008839109a05dc1fa886b08620eca014c12900510026000883902360024096402d800220e408d824f049a21c441b8391005a04c20a6c04d02cd047e42b8001107208fc120883710e204a408f40bd877e02f20a1c86f106604f61df81f300ca067a069c04703de046c09e815906c60d9c09780d301b104f608d84ab095a14fc2a084a3096a04bc1b280d8823f0304128896281b301940f7819e817b07c41d480bc81a7259c25140bf862a0d5203dc44505b90186094837906fa059c00c822e80571294274821a800f04a40ed80070053005c00e816706f608ba003c1db025200a40b38019009a08bc419837d03c2001a014c1db06f20ebc0d5886f03c62112012c129000220e40d681bb035e06f40694009800220e4012802d106e030406c400783562112000c861005201ec0048007030621ac09e8845023e00040e581c910da20b41de8385028500a6004807b000e060c4358857027a21140008169005600a41318061017e065c43081cb10da0e140a6829d09aa117429283d0829b01ec003818312be21aa05fc13d108a00241c18061027a00a44c4885304c601ec00481350272001c0c1886b10ae211408f800102d200ac05f81cd105a018c0d084b3096e116c23084d3098a0a74112842f0802108443840bf80f625f40034061909a0ba442b4009800e04f442280010056048c00483bd077e21b4437839d00c2053401d8389040e1dd40cb878080c3002409e8845017e065c03040bf800e04f44228009077e21bc03d818310d6215c0008861049609544298871033610bc132819c8013218403d8007030621ac00483a510de215c09e8845023e00040b4802b109a02fc0a98775040a081c433883305ca01944c7819e82a702fc42b813d108a21340ef81ed10cd02fe004836906c601ec003818310d6215c09e8845023e00ac125825304aa214c41b8871017e10bc0a9802904c6089c260845b0331054e03d800710ae060c435825510e210bc125885300120e94437800102a6067643382050ef9054e03d8857027a211408f800102d200ac42682e512ee09940ce829d12e212ca004c13d108a2134430815310ce077c0e1824b0012214a0e1c07b000e215c426815310ce04f442281df000200ac3ba815b0efe09944a8885282a721840038857109a054c42981c30052098c0cd81ed85d207b20cdc13d108a047c015825304aa20dc43880bf0806))) (q (ReplayFast.packedGroup 6 0x22e21a1c241047e231a0a3c9151186091446e40ff873a051a07bc0f7068603fa0f4c49d03d2126c1b0808905fe100c1a2c345064513561a88318895708843a54247844a034412341e183c212ac25a4463819a118a215c0e30855134e22a861e899f038c06f86a686830d7417f83408993015424344c388aa1f520f0c0e503c110660668418895700b4268418d831a042a0f0c2c103c1118e1ab806084a70bfc231424784a6091a237c46f098612ac47b44c3835e06ec44044ab836a2212237c8d908de2352240c1af037a23fa0dbc1b7121911be0d8887a82ab037c0aa838e88c7015425543c387860ff2074c0e301d110ae06f874288330d5c26a41c7838e04c2129c2530991077634184550d01053e078835b01f901d62338075022a045c0a787850caa1cbc06f879b03ba1cbc1b085df05a21e2c22883ef07da1dec04b87970f26021c161882505fe0cbc1dd88a503f710ac201414f8caa045439781170bbe1e6c0a7878a83bb11543ce414f896a126c0cd846f090d01d60a78467022e045403a862301de166c0ee864b03f6196422a865683f70b44326845107ba0fbc1f686490ca6194404382c305fe0cbc26141dd8cae077422a865883bb109c07283610662134c24d84030ca20bfc32981c987da109203ac467022a045c03a814e825f037c256849b085a066c0f140f982ee039a03ac46703ba072403a84550e6101d623e81fb0826037c077826301960d6420c831508c6126424d802b127e066c07c836d03c6039c03a812e88c712b43c641fb882617820e4c0cb06b207ec0e4873083f7032c1ac80df03f604b4267806083f7032c1ac841308c61e1a0eec0cb06b207740fd829d019607e428284810e590a7607781f283f71e7c39882d10f1a11441f7815705861df20eec1fb01960d640ee81c983921caa0eec1dd053a176a0eec0df03b907ee06583590f0e07ec39844638592055a06dc46309b5035e06d801101ad1356071841b09c912061c181828393038c14381c8875b0eb40b3447d81de0532237c0550f2511b649984b488c3003c02d412d81be03bc065835908da0cec27e850512960e0c0968102853b037c077848103f211bc04e847c83f707ec3c6412f80a6015414e812f08c21352273c03b0105133e2ed82870bc107ee1608156829f119c08b81150c1a1b4435085b30da6053c36386c908aa1b54168845107ba0fbc1f686c50d9e1b341618087065e0bfc267818d892a0c9a0a7c4130d4216cc3648427050e037c16084b5093611740cd819d0866121c167826f076201440fd814f0319139613d806089c70b3417742cf85360b3a196c3f10659133e06f84ce89c30ab417744d985ee0c6a26bc3ed0651134e25a864c899f0e3c08480f3010e1dda266c2c3020d12ce4a584ac864b022425983248997022408144c785a2066422644ad81e612b2262c44b089a0f7415684c389860c9a138c0ef04e104160778104898713ec0cf81068983108c25fc41b01a2234225bc4b7020512f64a58106897701a4041439b85fa0e6c18e44b984ae13c413044b7867e0c8a25ac2c101e60fe2259c34b020512be025818a895b0b141c744ab81be022407384a583360eea184c2ff01120c241dd446d88da0cea184c387061112861ab80cd08360cea24fc04900b5125e4ac805a892b07a424e4493819a01821cfc0390105013602680ec86830d041cf830888cf1b2c32787910f1e032c0fc85050706119a246c03300b512261bd841e8777126c27b83ba890f038c14380ea890b0bfc191447d88fa13f2240c35b019624f40fc447f81be03bc081447d9296040a23dc40d079e110a212c30d0651108e2128375084511ce1a5832280f701ec183446f819607e4236c04d01cd11a60ad827488cf060c3c443bb86ba0eea0abc36102ad05361ac814c83870d6c0e140d9823a036217cc175128d041e1b08106844f04841134159823a0562097c2f105f1046e08d812e8267046c099432386ba0c8a19dc33106750cde198833682170d84085410386c2040a084c36102110c9e1ae832686430d74190432586ba0c92232c4e30995118e28c8492880314e420044618a82139a22fc53108f5100e29e840288bb14f429d441d8a8e1072222c54b0889116e2a584d6869f14541a7444f8a260d3a222c50f069d1076288834e8683142c1a0440b8a1a0d02201c5090681002e234800a8803117c00543f981ca04161b0810487c3049429343bf824e24da0a5c12302950bf617982fc828f048c0a34149824605220a2c1230289059e09281668347049c0d14165824a05920b1c12502c506ae09381aa834b049c0d241a9824e06a20d3c127034d08b6094822c845f04a4117422b825208aa1ddc10306960c8a1d9c30d06390e96071826e8747090c12288e2874307c424c418386b6060a18ac41b062907e61ad81f8862b0d6c18a439182ee03b21c7c36101be04121c4c3590196060a1c3c53d09dd0ce619880cb030624ec19c438580b20a541bc438389c612521bcc359019603b40b0818286df0b64226436d86620ce21b5c05701690da617f830886cb093423a402f86b200ba1aac12304b10c56068802e807f096401f825a85f7126c0ce826e85bf131c16ec00b0a2e1192167c05301d509c61b082c9125500fe01f814884d70d84163892a84cb00ac23b42538a32140a128c4e308f9) (q (ReplayFast.packedGroup 6 0x80a01fc355007d047608e83a90a390c9e0c483ad031d0246048832c8613015406f83090862079a03dc35900f60db216dc2db0a8e01d216dc3ed08ce0b6c1f7840b0b860e8c369879b064e151415d81e4864f0c9c08984a4864f0fb4233845905b60f741f684670392152c3ca82ff07de102c045832f064e13ec128851700aa195a16dc4510a7a0e8c16d87948a7b0fb423381130a7a15122e7c2d908a1170e1f6846708b2195a16dc3ed08ce07242a58119094a0b6c087832f08160aa42d9c08b115512961f6846708b217820f3c089065e0bfc06f84a503cd16a606f8055065e0c22288c3590409125e087809682c3110c1ee851081cf0584073422d845a09ca13ec033092d091e20b827d048d134613f80e3099b0e240b081e2898f0b4422883e7098d04260f48108805b134401684cc8b3703bc18a43b986f60ee225ec4bd05d5146e079851a8a7b116432b853d0f19152e22c87988a8f115c22c879e8a8b1164398454181922332101c0ef01be080a0aac0ef02a914fe1ae832f00aa096a29ec79b02ae1b4a29dc05b0a73005c041433f89ea126419f415786b2032c15981568a6f015419780b0890b0bfc197832686db032c1b6429786b20a5a1b5c32f09090b2e02a8378842f085c1b540bd8596041a003c299000e053a014c2eb005202f229ac3a10a6114ce15c82b30fb9042e21380e50582022407981e9021513b639f8481882a106c3ae443b89da202c20d87ce88171df41d1c3a307db0b8c03a43a388b2119a0dbc3a3090206dc47b43a391b223a40d988d4872b014c49a838e845f0044117434191920e8c48d42a185fe0cbc044818c84b70bfc1a0840b08620e2c0f3411f854218142f883950bee04542e782c50b520e3c24c80d303e200ac2e180f10876047c1f682a506b6053c0c1852f054601cc061825a85430e542fb811f07da0a9415085e305a70b4c17742a1872a17dc1f6811f09ca0e542fb81150b9e17c416185a9072a17dc16885ed0be210e408a85cf01e6047c1f682a5096a170c24c835b02ae00ac0f880d30186053c15182a100e6096e0c8821f03ae11ec12d4513881a110a1f6c5c3072a17dc30184550c0a04542e785f10872177c2d485070bc60b0c27f83a109e10f361ad83cc823f047c2f485f1072a17dc30185330b9e108c20a84550c0a0b44228850d07da178c2fe80970586144a08fc5ed0bd217c4299811f0b9d14ce1ca81150bed13c607884f08a6310e4278452f887224c21cac4590c050c5e1ea838081b30c5c06c42fd872a0bf2253c3d9063d04ce25381328a4711642e24245848a22f4475823d11bd091612288c504762342122c2450472245a26dc353022103a613f80e8809b033402684a0831701bc0d54167831e062c0258166872f00d40a5c3970295133607980e50582042a024c04900b6003c04a44b389b6148a097c359025e12cc14b41e586ae1332023c04703ca0562296c8bb047a239226dc52d09b606ec445452d838206f4442452391d2148c26d452b85c60a0413c43cd8192055a10cc427050a08620d3c3cd034d1336065815688e709344a584cc864b02244a5824d08e60ab422883dd06490876169821c83d30cbc0f4452988361ff2293c089010e1eea292c0891155148e0df887a8a4321dc054889e88e709344a58089067f0424083833f08e5114e06f8108878b114c335827d0ce90c3e1ec831d061e0f140eb44b787b20c721a6c18707fd0d26126894b069a0d2425b432d861a0cb2266c089064b0c9419f8326853303cc14c42fb85a2114214cc0870999065e0cb8142852f032c19d42918fde0b043ef428d851a18fc148866a851b0a4c14d876882370e3408d4277851a0a5c14c8638824b04a40928276858f0f640ec421981ca0b1c10c426b81ca0b1c135815105f5147e01c80d48a37037c49a81028a330e84151439b87360c6a28bc2130165145603b80fc8a27023445942d787de0b5a25ec4bd09b90a06140828d0532199a288c3cf07f5143e04380890cc505060a081d288a70a4c14387c085af0b5c229450d85ae017a21bc43708721fca285c05901d514260fb818a8a0f0b4c02f444f8806113a232c46504b10f1603881aa83530f140d4437d85a211321b9c37306fa107a281c0df0995140624d819b059d11b623682ce895f12bc0c744ff85860e3a27cc423119513de16882ee89e704fc0ec44af895e016a278c193054513be006800f01250ed6206825e83330ed41db819889db105420987cc880f242448883351181095e1308257080e08ba231c41b08c5139615282ee8487090c27241b7835e06da275c26104ae101c20f4233828e232c11988be896712cc27e41a5834a074a26bc2f509ad0fae078814c87970f741d883f686cf01bc1e5836687cb0fac1f28380838f01b40e342f9823a0be2124c03b049113a603681a2871f03cc1c743af81e207ca0b1c3af02c50efe03783be87c30ebc1f044e5847e23aa1b3c201034d0d8e1b1836707a10fa621c82c106b603bc1fc8499005607c406980fd054606e4221432987d20ca201bc395006e0bf226dc88511b2070448641a5834a06ac03681d889570a4413e82930c751276009801f0105119613080c1045d0e76006801901a909261ce8148844b105c112414580760512112c22501a21414232824886871cfc2558742828f051c1a188e10486) (ReplayFast.packedGroup 6 0x5961ff831902ca0c72026c04d089902d607b826501690a2e3af84550eb9083e3b8820f0f790a264b581d4806f0f64097803707fd09ee3f384b50eb90966078851484a70b64026836e817702ec0ea424787a60c5a120c08109e505061c083db028108f60638252820b037c15d8104845b0cbc184422b8026007c1528082829700ec0a541c183820b9430b4225844205f414582890c8908860be867104821f3a0d7c1af11cd080e1ba83b883730bd40dc41b5836a082a0d7c8fd035e242a0d9c1b305b507a606f829709fa0bbc4a583a283770fec1d583fe83730cac01041b587e200841f240bb81760eb41fd41b3837206cc0da81b1111506d647f81b3837e06cc440419f8f4e1b5c065865a803b0b140f24011803a0044041417181e6146425a4165807a0bf20a3c0af014614820a1c371091104f615282d2827314cc3a182af0e95030606b80c104b104ae0dd83bf02e2236a092c7bd0f6e1794371866505961eba06cc85d10860a7c42840c9874e0362026c43d087e04f200cc12d022a04b400c819f009a035c21180c9024a1ce439e86270e7e0a1c20980cb11950496092812b0f8a1f6c16081e4825703c40f987c3096a126c08b819b023e13243e8412581e219c4333811703920394213859f0cda19bc0f484ca819310f41158423024a051c09581390192050c20a81e10aa219dc0688225095610c40cc88d2819303c4064820304f61f9c163814c828719e434c822101a2106c46341398846120409c86330c62091c31441398192231c46582930685049609181470271006609682d1024a006209cc54f0aee15ac14e8574803306d40968117025a0b4421e822d025a0b4421e827505f6050c1f3850d003200440b2829905de12bc09c82aa8387064c44b41c181a20324344412d833e013407881c1025a0c5434480d7019208f2096c7cf0cd607cc3e6404d825a07040cf87c70fe21fac33e820305261d1408985ef00aa01343f7412d833e04b41ad82e90192070c1498203022a045c0e485cd0e8e1d2402a835d065e0bfc1c880ed068e0d2c24181ed049a1d04150832085d30ba407783150cfd04b633487c90f96067c2098115022e1cec09685e685d3045431541c38d0204543a580ef0386123c03284a10ff90a66286819902c9067e174861d05d20d0430a8611022a18240f0861305f60f7428681170392183c2ca86190c36250c24284fb033e0a621a0c1c10c2e0ba60e082e90dd215742af86eb0de60454352838d05a20d0414d82750d72056c36b82c308461bc42098431033224a21a0c1c105d20d04375438d85d2070437586f30dce0a1c1a0c1150d4a072408b86ed0dde079c2db42e985d2045421180d705d20d041c682430d610e3614980df022e118c08f81c90e22079c38b434185d21c7435980cd094214141c58341022e17121a0c0df03421c4a174c1c101ae08f4172c0cd0e15090e14980cd082e232a11ec423054e10ec46841c188b20704379823d03820b8c3e282790f9619c407184cd0fb508f60e082e3054e08f416c8459022617ac121805f0f51090e12187ca847b070411e828d88b21bca11ec23d0382116439f867103ca1f6a11ec1c1055a0a3402f823c851b0aec158873a847b1ccc15987a2838308f422c82e505c60a9c0e08423123d070620d81c0827b04f422841c181ae07042a08698847b116417282e306820ba411e871d0eba0f3434c423d854e10f416c822b04f2244c11e828c85d310f4174842107260e6422483f685d30b8c15382e886830b8c153841b08460ba648d82e91221036e0c180db0a5d0b9617182a708460e341f7834105c90e3615684508683105420d852905621ef2172c91b05ca2442163c41508361f9a146c0d7119109de0e981b705b5092609c83db03a5090e1588213120d04ce1c6813307a106f609a82da8373243444281b911ed06ee0de81bb037e06c446b41bd837a21fc0d78882837b06cc0de887884830a543b541d99016115440641cd8682090c45e824111a1070620d871c8183030406a41a7839a0922038c071034d06d626b802082ff01fc163417d84ee0a320bdc0f3053205e6161853482eb03bc28a415f82be09d20b9c031097505c60e081b511f105be0ec82da82db081c1f0416b82d605b40bf817b02f221020b6c16b107a23b40be88f282d705ac0b8816d02de21620b8c16b108e05d4482416b82d605cc0b8884e877f221c43e81bd11190eb610083be84f70b0413d8154820f023415d8106872b04d425c4253818a100211dc32f04a500861ca8021047611642bd41ed884e038c0f643a981de041a1d1c2ad020902f604680bc872b00842be42a187ba0bea010c0210477045c00a423581be0e52010c021046a11642b44235802a08d411d84590b2508ee078815703e6044c2b8423588b2156a0fdc19311f904be03f84a680431554010854d022608d42b6857f05fe16241ae823b0af2037c2b185870662032c097858b0a1a15cc27f82c3093607ec0aa423b8ada037c17f835d084e12d424d84030662161a010c09b002b0bcc00a82f500420e6c18c83d9010508de16c84db06dd08ce150844703d1051e1198147046e08ec296439784fe133211ac2350b0211642c7423987b20c6211ac5570aca16342c7841308fa04542b74233828e08cc11a823911c90d560c38396865b0a4c24942038526)))) (q (q (ReplayFast.packedGroup 6 0x2a60548849110a02ac48541f5831607d44244111801a14e2051c0a3022107d60ec890a83e306b404141c1838219aa0f6c1ed12420c1442f41ed86020c0c43141eb82fa03a4147868a83bf116422b871e8223044444241d9814a22720dac4550b8d02a605481b483af1b0422a86c2815302bc05488888317062c43080a71061075635181390b6906d641580ad0001028e051882b013e20c20d9c1d70365028e05180a910e906c614288a2832f048431f4195847e240a0c5c0af014622aa0c4c5b10c16015435f417582ea0ac415e870482eb1b6c15a86e482e7169434280570c7d05762ce808d0b4d055e4a0859682ab134c30e414d8272170404685b48273021c04486e0825b183c14386d881a70cc407080d3069d00c6018853a825311542e84125865e22aa004c00908fd048609085d500b217d2090c05500a61db2088c849013a2272082c00f0209041e18683f28177022c1b5407f82ba06d201bc3d9006e01fc05d410586220e6a07ec2470631036e19780da81d30b8c11240b7816e05ca070c35906d90376003870a81b70d7412d40d586b605d2012c4590049031629380b58e6e022c3ad4025804a002a03cc3df0465009622b80c508ae044c012860700f21efc10987ff05620d6434e833905ee181c40d8055016a2084186894512720c6c08783d902e6212a05ac05501960bfc197807b016a0bdc0398077063e03461ec82da80f3034422b807881a70bdc0424079804a1a7403c82d5004a1ffc40d838508d21dca068c457018b00943ff869d02ae1d8203cc0250ffe01e434e408586160c6203cc4d10fd1019e07780f10e95018e09782da804f07dc0c44025804e018c31983610d020d64012850d0cca0ac407883310872072434a8107093200ac0f8841d01fa14c41858073096e195a031c027004a15642ad825306de0dc41ba8351048e0592013c025004e018c022848b091e252c032829700ce03142764067804e0094171812d05ad009e01281c90a1a009c1ac8331008a122c247894b08b60194062836d0e961cdc03c875b05ee03c421c84f106ba1cc40748444804f0724012850d0226173c1ee836f05b20d4c088808500ce10d411880cb04c6009c1738273043e036a033c0d10f5d009e06583590662049406880f107120ce426683790562053424582f1067a0374070802701b6103c22d84450242089c151806705bd03462f987f70ff6084c2428365023903160ab81050f5d01e639b82b10e9501160658359071203ec077874a804b009406b852b018a19c4068841b09f100960628679008a18cc3f0849903e200ac15c80ef03921a541ae82e306b20cc401280fd018601cc08c8681087214bc0b8841d043e064418580790636195c154896b076a0fa2022c1530cca044c2d581c90d2a022c10986810d1e0cbc02283dd08a2043c44f40c5818a10ac09c81e501a503161ac83310392054c06a87dd0f561f8c07883890672031424582f708b60d7421c8531088a0b6c074c30b0471035606580e304fe03a4266819b0f5e137c15b82eb0426044c2f940d38e860e5c3a540c781a2067a062c2b1055e1eaa059c2d904e9008e09480130046048c06a825c80c70b8c096836e808b022c157848509ea13ec0f881eb043614bc175826703e9002e06387fd0016011434c80b30eba018c3de81050932034c0f8802b057603bc1ad83cd087214bc298814f03061f6c151821f0f3601cc0618191018a0a543b8813503aa11ec12e40c58f7a072440e808d01a60aec2c98591097a083c09a81d5023e03141e78513032d018e06380630089047e1eb83b707fd02ce022800b018e1a643fe87bd08ae208c1588113023e084c0e4881d011603c440b805505fe0cbc059847508ee116c126802b0a620c8c0a7879b061601cc25b411d80aa0cbc05940c788b201160058045000e1ec43f786890e9e13fc24c81f100560b0c0778439029e14c4151807308ce064408c8079825e0f641444045800e07640e4880500161ec440586890226047c04580450fbe0b642e7836f07ba0f8c1a981111002062c0248055065e121427d8251108a219c0ef80b2808b0724402808b10020d74264832f05fe120c126834503d9002e005807907de143402286990ffa1f9c13f82af02a61d7413d8499129610e401584dd02e2053c17581b10f3603161ec83fa80f3002c022806388ae208a022c4590017001c40581d90a1a1f7c0a9874f0522001c3f78689050e038c213874f096a126c0ce826d044609bc0cd8487008a117424c802b02aa031406383ef0b0a160c0ed8439029e05c4031823d00160b7423884b105f210cc20880790136046203cc063000e1fbc2c28079035a06540d882a9023a243a0ecc00703b108ce04584848457022417f832f0989001e08b811504d6047c003823304560a2a135c30d084a25141f884ef073612ec1ec81648467206422a8816845708ac41187fd0d32207416284ad01e6037c119422b88aa1a6c116881e800f045c08f8115045607242838097000e1d543ac8735065e16ca003c007053209ac3fe871d0a4e0a7c45542998d260cbc29240078e221fd440887b50112001c14c88aa84d708b438b87f9053e0c2413588aa853f0cbc3dc8087000e0a66056889c84d7021c3dc4265850a09aa115c11705da0054226845106a210f400c83e702ca091c009822b0735) (q (ReplayFast.packedGroup 6 0xbbc15680bb09c6041a05dc1550176171438186fb0d660a0c11a40bb838e06d405d81e103a100b6099800305a604540f9812f055a00b40e48497042e054437d86e3018a0a0c108889a82a3133c1678483129607bc1c786a702a21a8a10bc7030db61aa414d8211010e226a016c6150c3a184c307802d0c11065e0cb873683e716ec2d785b90b6a1714079842704c905b63a584550e9900b610c8087005905460a8816c83d719ec22a867883cf048c09383d903a5078e34082190cbd078625680df0a0107462e386fd0c3e039423641cf8e06071e22a8704838316bc2e285bb03c216da0dfc00701ae13020d5c72708aa1ca2094c1290ba5041e1ec816507f606ec1e481068347191422a8646834318d422a8632832f08442e8418d8b5a11542d541898632071c18d4141800605020c2c003048103de1bd814302e9006600c821c81eb01dc07b406b80d603d20bcc16903d505d6001846482e3000c12b403f800600fa0b6c2870449058614083c481c314ac070413f804a05d2099c00309ed04be00182ee8257000c12f411f80060e5208ec00309d500e6001813f04c200e40e840f188de06a425940ed8536142a06dc6b5004a1d4a069c2c102e102f607980bc819f038c213853e817b0b0c29840b581e605e427f4029856600a2059c02b01a900260778008813302640c480570c310266029818880f3009406581c080eb08b438a406580f2125405e403786c203942138099096900be005871c8007000c08b82a9025e25ac01b40218d1a1154345401788ae116434e4003805e000c08a826a800700bc0018021002e1a5434785ab00ca045431980ef065e01d400c822a80eb0a9432b80d5064a122a032c0650ce20454319859b000d01961ad868f065e0a9432b8681022a096431981e30056022419f401780ca0084017801708aa16b2032c02f002e00bc00380210006019408a84550c6a166c3394065800600bc0038021054a0454032806788aa1a5a032c35908260b8c03a8045065e019404480d509160e0c23983490a920582032c4550c69011622a8690804300bc022801780420bb400b40458006019402285ff10260154017800700ce04543ad406781de037c128404580ca00bc02281150466001a022c003005e001c03280cb022a019c11184a10a0a0e0c022406785da032c17182a500ce01d428880770916123c248894b0336117c2818757065e068410b853708561c9c23480b480cb000c03280b308aa1802059c00300ca00bc00382e3016201dc03a82a50846035c12184550fb102c606580b080cb00bc0328007022a115414e85d280cb00bc1718007019602cc03d8055065e0bdc032848f01ee01cc03b831f07b201d2032c0cb070e066c032836901da10bc14b40b3800e02cc21180d70486130a059c0cb05c60a9403a8077016303dc247806503f1000e001802f0162187c30d8595022a18240448619065e0bb428380970c1e185416188b08163115430e4003805e000c38985c50e32015419782ff0166045435980df011208ec1dd8387060e001c0668333066a1bcc15283250e061b4c23a85430872047405881bf088502ce00185c50e3200bc38982ff065e045435980df011216a41d883fd07ba089c38180f30319008e2d486b480070084017811505da02cc0018017889a11441a8843d00320f9c0b28023048d000e0da800308aa1c6a001c055065e033c143800308aa08e2001c2ed05c6139403a80d304ea09cc125800300ba005c114818508d2068c1e1812a81a7115437e40cf83ce02ee22a86b48167001c176811505c61ab42df83570826037c19686ed09ca01d4380817b08aa1b7c283871480f70bfc02a832f00f500be10f81c902da087c08c821b02a60aa403e802f0e1a1a2c3f8880701e210e41ae80d2805f0aa41ec821b06620a9c08c80db005e16941d781ce805f104c1ab81ad04620cc401080bb0aa61a14343867d0cc202cc1ae832f05fe03c421c808b0cea00bc21382bf019e047c45b88b5049e09541b988a71142224c0d58269026622641e0844e823f008424b8049009a219c08f8057032d02ee0fc81f3075e13f41a587eb0fda1eb412680ba81b7008438386170ac216f4384805501661be4071842701b505b610f81c9004a087c08c815305520f6422c87130b8a187438c86e300aa0cbc045851708ea11e41268387090a0f2c1b440b384a6173c11b80b3023e05b210fc1df0436087c387880f0d1a0ebc3f9421f83be0d7c21b8455043e1a2a0efc02503bd039e06580e701ed094628880cb01cd073e2f780250b7503ee37a861f01ae090a070c3c504f1008e1bb837f083e008a069c33106b2032c06980fb039e122c247844500ca0c2c26c80e0847b032c073818284731bd4149861e8467171430385d1003a17ca113c71f0e060b1435941e3844e18ca0bbc0df01de0d64065817703c508163ab80550ba1034e0698204844f1a741628680844b109c1d242238bd61cfc3e9823b0fad087e386880b01960d6c15487f107b203c4069818280fb0c4403e84b681a7123c1c1806501a502b605380ad104d02ae05588728437002c06e42138eb60cbc3ab420f8e26016430e419f847e246207ac01101e9031e0cf80c7019a183a0fbc1f7013f027c10741f783ee21d2107c89d0142242a0fbc885014e222200bc01708c1027e056809f1155) (ReplayFast.packedGroup 6 0x62c44e40018052000430b85950032141c008861502f6183a000c001002200a40e48003023216f410d87070e12054c02a8331065e007c0248860803f08dc06786f8802300a40e48003022a141c35685af0d5e025c0158124800300a40e4810101be0134003850706ae104c0a6800100220bdc19b84fd0a0a252c1c5810301e61af40768700802300a402e80410392141c04b80070032000c00f80fb0022147c01683d5010e009a016c01906320c44071802c804f069c0b8401f8006041418f831b06a20df422583f502c6013c0134001800e037c0e4802906ae04042838097029a0064036841300060bbc00f82ad05a2114c24c849b127e066c19b82f7006e0c7c18d835108960fd4000805101d604b405a8072800311bc00088ab03da16fa01bc03101f201ac193803701c60c4418c404d820200a408c403787aa02fc026808308920ff2014c1c90006045c08980570052086c198805900be1c2430b87070d560bfc37f80b5006e1b7428686f880bf0164014821b0006015c08981170662072402f86870d0a18b417f867d006e19d42868661011a02f416183a10751017e209847d07d61d1202cc0290436044c08b81c90e1a201c345875106b6032c0f28009055a023402f87b28053000c02b8113004a00a422c861d0ace1acc38180b50dc60fbc088844a805311640e48025000618743608719052a016408980570d660854014870280b30094360820f0e26000c02e85c5065e218202bc06312d60332020c05700821ae4379861100061164375842304361bb408b841300b2017443240418082108c0504057800601e408b80d70846002c25f805d00e2032c338859f0c7219b4209805710c901c641a807111a101e6020800300f101a602080030032033403440a18006035c0e640798846035c012800b087601e2034c00301ae108c03481cd004a0a32020c0410142034418f814b07fd0286020810b01820c7a034c0690846017421d885b013b04840b9407188262522036c07103120274036803d03e10276038831d020a03a203cc0691196073403c86ea8003027400080ad014220ba051c0a302dd027604e80aa80d301a411040ad815a051c00040ad828e02b2034c23102f201a2037c06f01a5029620484408143029c0508828813b029404e40ab8a4202bc05540f581960a5c49d80f4823f1ba401287c6813b051c290809d110d044604183fc807f06b401f4053835a014a085c1ad028903c60d680f0800b06b4002410783ce0b6a07fc18505b5005600a82da81fb041c16d401980320b6a018c1ad006101f603e82da81f706b424e40f9835a0442035c1ad00d503de0d6839e81d306b409840e3835a139a05bc1ad016d00460d6801081a706b40d44071835a01c2066c17f05b5031e0d68366818706b425d40c1835a03fa051c13705b5024e0e282da8103020416d402782d6045c01380930145005600a81408173005407e409f802a091a026c0150099021e00a84c6810700540cc402d803200b416d406982fa03a43b7401f822e006416d81270246004c00f808308dd018636b80250f4900fe0ba803f045e052200ac061002a02e40dc406185e60bd418d4053817201a41cf84e7025500e607180cb00aa03e2019c7f1004a1c0a016c4b309d206da002c4b3000a06da00cc117003100ae0ea813901161aba013c5c90b6207a42cc40198032000c01640198032000c17782ad00a60454003808705a6027c0618027081a00cc01581e9052e14141c1818302d900ae01581a080670d5c0aa84cf039e0cec03084fd12960e3c35982870d4d009e09a80c1007200cc013409f826a047408f85090491021e00c813501ee059c08f839d091a0c9a039c6f7050e1c0a029c003022a0bbc02982e1055a001c21180d700e6027c043800307b20ffc1fd8165041207fc0fb81d306260332039c00300e5014e00182d305de0ab408a80070846035c0e48497018e014c043800307b20ffc1fd8165061e0f8c18981a5019b101c1aa818a810f167c0f285ca80a7014c35286110dce1bcc36b8087050e104c45440c781ae108c00381bf0836014c46888af018e03344a140738846001c0df807302aa115420c86fa813f01cc22a86f280e703ec38f4053838216e200cc00305de0ab4029811500e604cc00c809e81770b34097407380a604cc00c81d680a7006408a805300e6000c17782ad013f06ac04f81a280e7000c17782ad00e618ec04f872280e7000c16981c9012e01cc05d85c90e4a1c84393808b050e228a05dc00305de0ab404fc1e5000d01ce0e486450c4218f42cc864302161902029c11500321aec0eb869f0c1616c400181c905a61af404b814d0d820a1c28d889b015e229a00cc003003200b62718133020d006608a8003005a0bbc156801900e6001c0f280070252014c0a8813d02d901ce00182ef022a0064156802d0342000c015c0ef03d607741fc84390932034c0158191029e01cc1ec81b28033000c17782ad022a00b400c809f000e000c0f280bb02a31d041d78742813f006400182ef0392125c08a802d0392006400182ef055a000c0a8809f0c6618a40ab81b0813f000c04f865d0422021c44e409f81de000c1fc8499093600ac0ce81e3013e053a0a8c5a10b2e16ac0ae81b0827b038c11e80068177038c14181cb032e240a00cc13d003100b60168003022a))) (q (ReplayFast.packedGroup 5 0x9da00dc0170136003c00680950026000c00f80410042057c00d402186e2003c07180f70239007e1bd837100fd006e0a1837b06e200fc09d846e8033031c00780d307f5005e004808f01220c3419481150136000400180170026006407180f7007a062405c81fd08121014095824500c2047c0c9890111f604fc21d4019861a000c1d9831b01d225ac2374017861a030c1cd40118002005c01040098012026c13540098036002404d80010232006400380bb00ee00440d080b1040a10ac07340118012026c08c80bb0032006c000801101de0354044848b1296140c08180e503d5006e004809b0002077c08c80dd066202ec00d80110112007c38f86fb0e2610a407282c90211007e22a80750c3d006e35786b30d5a182406786a68023002404d80110232006c05d84550fc5006e000871b0fca009405d880880230004008871b004a0d6c0778809000e1a5c01c88148023115438c802504e2201c24c80b30031002e00081de8013026c00080030036002c062802f06ae004400f87130eae032c004401f818a026c04b8055024a1c643ad807701be039a008c69d0d2a1a3c30e86330cca03bc032400b8136006c04b80010006004400588ab00ce0cbc022401b80320462008c4590002086c20980f50022083435186df045a1b82008c09b0056025c44d845508621c6c0118714800300a400082e302320044000802505c60724001815300361c6438986e300660cbc04582b11156043c48e401b88b20002008c001004a00a4291400b9286143c312400180520004005868b0b56006408a85070d0218cc0bd866480170004014800b0bf2006408a85070be6174405a85e48017000400580190e1a0004005801910060724403832f10160344014800300f6046417b815309aa1ecc226808b021e22aa005c00100520724001800b1006201c02a832f0e1a01dc444803110c1002e01481c90006001c08a8507012e002c3598703016a1b8a005c0c506b2032c004821311550006000801b003e01dc00880b10015007e00d80110002002c01481c90032034408c8153075e07e43d687ed0fd613f4045832f00f60bfc12682f7010a0c8a00dc0110002002c014801b08260fac2f7401b822a104c1f5847d0b99004601481c9000600442d285a70a0e006408a809700da16742d18597011a070a008c001001600a40e4800300220064068807d0d0e1a1408c832f0826054c330808b124e22ac0878095089a006c26a4011800200a40e4800300221a1c3428119065e054c330806d03f619f2008c1c9022a141c00f86250c5e022c008401f8a0e07242878011839200a408a8507012e01dc00188750062) (q (ReplayFast.packedGroup 4 0xc00281f500b6010c025800d02d2005c00981f70126034400c801b112a224400a88ac8037029c49288e711ea046c25184a9133a11ac1b180468033010c02580d10006236448688ef002b046c25184a9133a11ac1b1815903b60052006c09b0019004e00b80d1000a002408a809b000609dc00981bd001b0174006818b1091004e00b80d1000a000c03480130032062c0ec88488033000c00b80d100d20d3413b401382d209dc48588ab124a23f40c583bd0302061c47a80c91245003e0018013000a003a009c00301a203fc0098068802f0014001800f813607dc01881f4800b00140078015800203f2007c009022a026c001800501a2003c009849f021e0fec103820104ee06f413a80e110aa240c057891880270204051400f80020024020800501a20434001810707f606ec1ff80fd078e08041018014801b026c04e80250131001604d800d0186000c007800500de11ba007c09b001a030c001849f0151003600180210012043408780190036004c001809b001e005c00680950046007c04f83d30002045423781af016e03dc05f80a5080a0914029818f023e0fd406c820b129202bc0ad81611205008e004810d021e006400d8013001e000404d80030082007c1e9809f004203c405f80a5080a014a010c03b006a02a200fc1b301c6) (ReplayFast.packedGroup 3 0x58009000a000c00680010bf2171400381150ba213840f2400188aa0002006c00108aa045c005800d02261d42006c00b022e0004004821b0e1a0074019400180160014000800d0c0e045c407400d801600240028001000600342fd85c7000e045420981e90ba50036004800b0002045c006870f085a044c10d847d01b50036000800b022e1c3c0048113043605dc06d4009802200140008117031900160098017000a026c00181f7012607d4004823104fa003400780a711b20654460400f91ce067c467400d9122223c11f88a28013002408a800f0136)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14904 : (runProg 6 (evenMask 217) (s14904,get4 s14904 0) p14904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h88 h92 h93 h102 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u108 := (R (R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2485 u104 104) u110 110) u111 111) 112) u128 128)
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have good : Claims4 f s14904 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5755 u100 100) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1190,Z2893,Z4888⟩,⟨⟨(R u102 Z292 102),(R Z6962 u30 30),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1420,Z3417,(R (R (R Z5009 u76 76) u93 93) u124 124)⟩,⟨⟨Z724,(R Z7603 u30 30),Z724,Z724⟩,Z1849,Z3710,(R (R (R Z5139 u78 78) u93 93) u100 100)⟩,⟨Z1018,(R u113 Z2521 113),Z4564,(R Z5432 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5851 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1255,(R (R Z2994 u124 124) u126 126),(R Z4921 u76 76)⟩,⟨⟨Z357,(R Z7122 u104 104),Z357,Z357⟩,(R Z1489 u30 30),Z3467,(R Z5058 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7777 u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2017,Z3795,Z5194⟩,⟨Z1067,(R u113 Z2557 113),(R Z4739 u76 76),Z5509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6801,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1322,(R (R Z3153 u93 93) u126 126),(R (R Z4943 u76 76) u100 100)⟩,⟨⟨(R u65 Z440 65),(R (R Z7229 u30 30) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1584,Z3553,(R (R Z5085 u78 78) u124 124)⟩,⟨Z927,(R (R u43 Z2225 43) u44 44),Z3868,(R Z5247 u93 93)⟩,⟨Z1114,(R u49 Z2700 49),(R Z4761 u78 78),Z5588⟩⟩,⟨⟨⟨Z194,(R (R Z6850 u30 30) u104 104),Z194,Z194⟩,(R Z1359 u92 92),Z3322,(R Z4969 u76 76)⟩,⟨⟨(R u43 Z521 43),Z7442,(R u43 Z521 43),(R u43 Z521 43)⟩,(R Z1624 u93 93),Z3619,(R Z5108 u78 78)⟩,⟨Z983,(R u45 (R u43 Z2395 43) 45),(R Z4150 u78 78),(R Z5311 u124 124)⟩,⟨Z1151,(R Z2809 u56 56),(R Z4810 u124 124),(R Z5669 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5773,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1194,(R u113 Z2937 113),(R (R Z4904 u76 76) u78 78)⟩,⟨⟨Z309,(R (R Z7003 u30 30) u104 104),Z309,Z309⟩,Z1424,Z3439,(R (R Z5015 u76 76) u106 106)⟩,⟨⟨(R Z749 u16 16),(R (R Z7653 u30 30) u88 88),(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1862 u44 44),Z3719,(R Z5150 u78 78)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u49 Z2527 49),(R Z4580 u124 124),(R Z5454 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6719 u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1301 u93 93),(R u43 Z3018 43),(R Z4925 u76 76)⟩,⟨⟨Z365,(R Z7135 u92 92),Z365,Z365⟩,(R (R (R Z1569 u78 78) u93 93) u126 126),Z3496,(R (R Z5062 u78 78) u93 93)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7810,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R (R Z2043 u99 99) u104 104) u111 111),Z3816,Z5207⟩,⟨(R Z1093 u93 93),(R u49 Z2588 49),(R (R Z4745 u76 76) u106 106),(R Z5518 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6820 u30 30) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1333 u30 30),Z3252,(R Z4952 u76 76)⟩,⟨⟨Z471,(R (R Z7248 u30 30) u92 92),Z471,Z471⟩,Z1591,Z3569,(R (R Z5091 u78 78) u93 93)⟩,⟨Z932,(R u45 Z2309 45),Z3879,(R Z5261 u93 93)⟩,⟨Z1138,(R u113 Z2719 113),Z4768,(R (R Z5602 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6863 u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1363,Z3327,(R (R Z4980 u76 76) u93 93)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z7457 u30 30),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u64 Z1643 64),Z3635,(R (R Z5116 u78 78) u93 93)⟩,⟨Z989,(R u49 Z2496 49),(R (R Z4180 u78 78) u124 124),Z5342⟩,⟨Z1156,(R u120 Z2819 120),(R Z4832 u106 106),(R Z5706 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5796 u100 100) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1207,(R u62 Z2957 62),(R (R Z4908 u76 76) u78 78)⟩,⟨⟨Z346,(R Z7073 u30 30),Z346,Z346⟩,Z1428,Z3455,(R (R Z5028 u76 76) u100 100)⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R Z7658 u30 30) u88 88),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,(R u109 (R u102 Z1925 102) 109),Z3735,(R (R (R Z5159 u78 78) u100 100) u106 106)⟩,⟨Z1042,(R u49 Z2531 49),(R (R Z4682 u106 106) u124 124),(R Z5470 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6739 u30 30),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1307,(R u64 Z3070 64),(R (R Z4931 u76 76) u106 106)⟩,⟨⟨(R Z375 u16 16),(R Z7146 u104 104),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1574,Z3505,(R (R Z5067 u78 78) u106 106)⟩,⟨Z907,(R u45 (R u43 Z2103 43) 45),Z3830,(R Z5219 u124 124)⟩,⟨Z1098,Z2628,(R Z4752 u78 78),(R Z5545 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z6830 u30 30),Z141,Z141⟩,Z1343,(R (R (R Z3262 u111 111) u123 123) u128 128),(R (R Z4957 u76 76) u100 100)⟩,⟨⟨Z478,(R Z7263 u30 30),Z478,Z478⟩,Z1605,Z3578,(R (R Z5096 u78 78) u106 106)⟩,⟨Z941,(R u109 Z2325 109),(R Z4076 u76 76),(R Z5274 u124 124)⟩,⟨(R Z1142 u88 88),(R (R Z2757 u38 38) u56 56),(R Z4781 u124 124),(R (R Z5619 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6872 u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1397,Z3375,(R (R Z4988 u76 76) u124 124)⟩,⟨⟨(R u45 Z628 45),(R Z7507 u88 88),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u49 (R u1 Z1688 1) 49),Z3656,(R (R Z5121 u78 78) u106 106)⟩,⟨Z997,(R u113 Z2506 113),(R Z4244 u124 124),(R (R Z5405 u106 106) u124 124)⟩,⟨Z1161,(R u120 Z2823 120),(R (R Z4853 u93 93) u106 106),(R (R Z5714 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5806 u100 100) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1222,(R u62 Z2963 62),(R (R (R Z4912 u76 76) u78 78) u100 100)⟩,⟨⟨Z351,(R Z7101 u104 104),Z351,Z351⟩,Z1432,Z3462,(R (R (R Z5044 u76 76) u106 106) u124 124)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R (R Z7735 u30 30) u92 92) u104 104),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,(R (R (R u102 Z1990 102) u104 104) u110 110),Z3763,(R (R Z5175 u78 78) u124 124)⟩,⟨Z1062,(R u113 Z2553 113),(R Z4735 u76 76),(R Z5491 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6787 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1315,(R u62 (R u45 Z3115 45) 62),(R Z4939 u76 76)⟩,⟨⟨(R u80 Z381 80),Z7191,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1578,Z3543,(R Z5075 u78 78)⟩,⟨Z922,(R Z2177 u44 44),Z3854,Z5235⟩,⟨Z1105,(R (R Z2678 u100 100) u124 124),(R Z4756 u78 78),(R Z5566 u106 106)⟩⟩,⟨⟨⟨Z161,(R Z6843 u92 92),Z161,Z161⟩,(R Z1355 u92 92),(R u64 (R u62 Z3277 62) 64),(R Z4965 u76 76)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z7425 u30 30) u88 88),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z1617,Z3591,(R Z5103 u78 78)⟩,⟨Z959,(R u45 Z2336 45),(R (R Z4110 u76 76) u124 124),(R Z5292 u106 106)⟩,⟨(R Z1147 u88 88),(R u120 (R u102 Z2776 102) 120),Z4800,Z5637⟩⟩,⟨⟨⟨(R Z270 u38 38),Z6933,(R Z270 u38 38),(R Z270 u38 38)⟩,Z1414,Z3394,(R (R Z4999 u76 76) u124 124)⟩,⟨⟨(R Z693 u16 16),(R Z7574 u88 88),(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1754 u38 38),Z3684,(R Z5128 u78 78)⟩,⟨Z1006,(R u113 Z2511 113),Z4476,Z5421⟩,⟨Z1186,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z4865 u124 124),(R (R Z5732 u93 93) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5758 u100 100) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1191,(R u49 Z2902 49),(R (R Z4891 u106 106) u124 124)⟩,⟨⟨(R Z294 u78 78),Z6967,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1421,Z3432,(R (R Z5011 u76 76) u93 93)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z7643 u30 30) u88 88) u92 92),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1850,Z3713,(R (R (R Z5145 u78 78) u93 93) u124 124)⟩,⟨Z1019,Z2522,(R Z4565 u106 106),Z5433⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5861 u106 106) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1267,(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4922 u76 76)⟩,⟨⟨Z359,(R (R Z7128 u30 30) u92 92),Z359,Z359⟩,(R Z1490 u30 30),Z3488,(R Z5059 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7782 u30 30) u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2018,Z3810,Z5196⟩,⟨(R Z1089 u93 93),(R u113 Z2558 113),(R (R Z4740 u76 76) u93 93),(R Z5510 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z6809 u30 30),Z88,Z88⟩,Z1323,(R u62 (R Z3183 u30 30) 62),(R Z4945 u76 76)⟩,⟨⟨Z459,(R Z7238 u92 92),Z459,Z459⟩,Z1586,Z3555,(R Z5087 u78 78)⟩,⟨Z928,(R u45 Z2301 45),Z3873,(R Z5255 u124 124)⟩,⟨Z1126,(R u113 Z2708 113),(R (R Z4762 u78 78) u106 106),(R Z5592 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6851 u30 30),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1360,Z3324,(R Z4972 u76 76)⟩,⟨⟨(R u43 Z522 43),(R (R Z7444 u30 30) u92 92),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1625,Z3620,(R (R Z5112 u78 78) u124 124)⟩,⟨Z984,(R u49 Z2490 49),(R Z4152 u78 78),(R Z5316 u93 93)⟩,⟨Z1152,(R u120 Z2815 120),(R Z4820 u106 106),(R Z5690 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5776 u106 106) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1196 u88 88),(R (R Z2942 u105 105) u123 123),(R (R Z4905 u76 76) u78 78)⟩,⟨⟨Z310,(R Z7005 u30 30),Z310,Z310⟩,Z1425,Z3451,(R (R Z5018 u76 76) u124 124)⟩,⟨⟨Z750,(R (R (R Z7654 u30 30) u88 88) u104 104),Z750,Z750⟩,Z1890,Z3721,(R (R Z5151 u78 78) u106 106)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u49 Z2528 49),Z4588,(R (R Z5458 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6722 u30 30),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1302 u93 93),(R u64 Z3059 64),(R (R Z4926 u76 76) u93 93)⟩,⟨⟨Z366,(R (R Z7139 u30 30) u104 104),Z366,Z366⟩,(R (R (R Z1570 u78 78) u93 93) u126 126),Z3498,(R Z5063 u78 78)⟩,⟨Z883,(R (R (R Z2044 u99 99) u104 104) u111 111),Z3817,Z5210⟩,⟨(R Z1094 u93 93),(R u113 Z2602 113),(R (R Z4748 u76 76) u124 124),(R Z5529 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6821 u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1338,(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z4954 u76 76)⟩,⟨⟨Z472,(R Z7255 u92 92),Z472,Z472⟩,Z1592,Z3570,(R Z5092 u78 78)⟩,⟨Z933,(R u45 Z2310 45),Z3881,(R (R Z5265 u93 93) u124 124)⟩,⟨Z1139,(R u113 Z2720 113),Z4771,(R (R Z5605 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6869 u104 104),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1365,Z3328,(R Z4981 u76 76)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z7459 u30 30),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R (R Z1646 u16 16) u30 30),Z3637,(R Z5117 u78 78)⟩,⟨Z994,(R u49 Z2497 49),Z4202,(R Z5349 u124 124)⟩,⟨Z1157,(R u120 Z2820 120),(R Z4835 u124 124),(R (R Z5708 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5799 u100 100) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1209,(R u62 Z2958 62),(R (R Z4909 u76 76) u78 78)⟩,⟨⟨Z347,(R Z7076 u104 104),Z347,Z347⟩,Z1429,Z3456,(R (R Z5036 u76 76) u106 106)⟩,⟨⟨(R u112 (R u80 Z812 80) 112),(R (R Z7688 u30 30) u92 92),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,(R u102 Z1976 102),Z3737,(R (R (R Z5162 u78 78) u100 100) u124 124)⟩,⟨Z1044,(R u113 Z2550 113),(R (R Z4684 u106 106) u124 124),(R (R Z5475 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6742 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1309,(R Z3076 u44 44),(R (R Z4934 u76 76) u124 124)⟩,⟨⟨(R Z378 u16 16),Z7150,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1575,Z3517,(R (R Z5070 u78 78) u124 124)⟩,⟨Z908,Z2173,Z3842,Z5222⟩,⟨Z1099,(R Z2650 u56 56),(R Z4753 u78 78),(R Z5548 u124 124)⟩⟩,⟨⟨⟨Z158,(R Z6833 u104 104),Z158,Z158⟩,Z1350,(R (R Z3263 u111 111) u123 123),(R Z4959 u76 76)⟩,⟨⟨Z483,Z7285,Z483,Z483⟩,Z1607,Z3581,(R (R Z5099 u78 78) u124 124)⟩,⟨Z956,(R u109 Z2327 109),(R Z4082 u76 76),Z5276⟩,⟨(R Z1143 u88 88),(R u120 (R u102 Z2763 102) 120),Z4783,(R (R Z5622 u100 100) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z6889 u88 88),Z247,Z247⟩,(R (R (R Z1409 u75 75) u92 92) u123 123),Z3378,(R Z4990 u76 76)⟩,⟨⟨(R u45 Z634 45),(R Z7526 u92 92),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u113 (R u65 Z1714 65) 113),Z3680,(R (R Z5124 u78 78) u124 124)⟩,⟨Z998,(R u113 Z2507 113),Z4384,(R Z5416 u124 124)⟩,⟨Z1164,Z2839,(R (R Z4856 u93 93) u124 124),(R Z5716 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5815 u100 100) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1223 u56 56),(R u62 Z2965 62),(R (R Z4914 u76 76) u78 78)⟩,⟨⟨Z353,(R (R Z7108 u88 88) u92 92),Z353,Z353⟩,Z1433,Z3463,(R (R Z5046 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7739 u30 30) u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R u102 Z1991 102) u104 104) u110 110),Z3765,(R Z5177 u78 78)⟩,⟨Z1063,(R u113 Z2554 113),(R Z4736 u76 76),(R (R Z5496 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6794 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1316,(R u45 Z3121 45),(R Z4940 u76 76)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z7192 u92 92),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1580,Z3545,(R Z5076 u78 78)⟩,⟨Z923,(R Z2178 u44 44),Z3860,(R Z5236 u93 93)⟩,⟨Z1107,Z2681,(R (R Z4757 u78 78) u93 93),(R Z5569 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6846 u92 92),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1356 u92 92),Z3318,(R Z4966 u76 76)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z7428 u88 88) u104 104),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1618,Z3595,(R (R Z5104 u78 78) u93 93)⟩,⟨Z967,(R u62 (R u45 Z2339 45) 62),(R (R Z4112 u76 76) u124 124),(R Z5295 u124 124)⟩,⟨Z1148,(R u102 Z2779 102),Z4801,(R (R Z5640 u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6937 u30 30),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1416,Z3395,(R Z5001 u76 76)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z7597 u30 30),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R Z1756 u38 38),Z3688,(R (R Z5135 u78 78) u124 124)⟩,⟨Z1007,(R u113 Z2512 113),(R Z4516 u93 93),(R Z5425 u106 106)⟩,⟨Z1187,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z4867,(R (R Z5735 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5768 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1192,(R u113 Z2924 113),(R Z4893 u106 106)⟩,⟨⟨Z300,(R (R Z6973 u30 30) u88 88),Z300,Z300⟩,Z1422,Z3433,(R (R Z5012 u76 76) u100 100)⟩,⟨⟨(R Z747 u16 16),(R (R Z7647 u88 88) u92 92),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1856,Z3715,(R (R Z5147 u78 78) u93 93)⟩,⟨Z1025,(R u49 Z2523 49),(R Z4567 u106 106),(R Z5448 u106 106)⟩⟩,⟨⟨⟨Z35,Z6137,Z35,Z35⟩,Z1276,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4923 u76 76)⟩,⟨⟨Z360,(R Z7129 u92 92),Z360,Z360⟩,Z1556,Z3489,(R Z5060 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7783 u30 30) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2020,Z3811,Z5201⟩,⟨(R Z1090 u93 93),(R u49 Z2576 49),(R Z4741 u76 76),Z5511⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6812 u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1327,Z3211,(R (R Z4949 u76 76) u124 124)⟩,⟨⟨Z460,(R Z7239 u30 30),Z460,Z460⟩,Z1588,Z3557,(R Z5088 u78 78)⟩,⟨Z930,(R u45 Z2306 45),Z3874,(R Z5258 u93 93)⟩,⟨Z1127,(R u113 Z2714 113),(R (R Z4765 u78 78) u124 124),(R Z5595 u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6854 u30 30),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1361,Z3325,(R (R Z4976 u76 76) u124 124)⟩,⟨⟨(R u43 Z531 43),(R Z7451 u92 92),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1630,Z3632,(R Z5114 u78 78)⟩,⟨Z985,(R u49 Z2491 49),(R Z4164 u78 78),(R Z5321 u106 106)⟩,⟨Z1154,(R u120 Z2817 120),(R Z4823 u124 124),Z5692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5778 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1204,Z2946,(R (R Z4906 u76 76) u78 78)⟩,⟨⟨Z320,(R Z7023 u104 104),Z320,Z320⟩,Z1426,Z3452,(R Z5020 u76 76)⟩,⟨⟨(R u80 Z752 80),(R (R Z7656 u30 30) u88 88),(R u80 Z752 80),(R u80 Z752 80)⟩,(R u109 (R u102 Z1918 102) 109),Z3724,(R (R Z5154 u78 78) u124 124)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u49 Z2529 49),(R Z4652 u106 106),(R (R Z5461 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6725 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1305 u93 93),(R u64 Z3065 64),(R Z4927 u76 76)⟩,⟨⟨Z369,(R Z7141 u30 30),Z369,Z369⟩,Z1572,Z3500,(R (R Z5064 u78 78) u100 100)⟩,⟨Z904,(R (R Z2046 u104 104) u111 111),Z3818,(R Z5211 u93 93)⟩,⟨Z1095,(R u113 Z2605 113),(R Z4750 u76 76),(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6823 u88 88) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1339,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z4955 u76 76) u93 93)⟩,⟨⟨Z475,(R Z7257 u30 30),Z475,Z475⟩,Z1603,Z3572,(R (R Z5093 u78 78) u100 100)⟩,⟨Z934,(R u45 Z2311 45),Z4012,(R Z5267 u93 93)⟩,⟨Z1140,(R u113 Z2726 113),(R Z4773 u93 93),(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6870 u104 104),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1383,Z3339,(R (R Z4982 u76 76) u100 100)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z7502 u88 88) u92 92),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u80 Z1654 80),Z3653,(R (R Z5118 u78 78) u100 100)⟩,⟨Z995,(R u49 Z2499 49),Z4216,(R Z5373 u100 100)⟩,⟨Z1158,(R u120 Z2821 120),(R Z4843 u106 106),(R Z5710 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5801 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1212,(R u62 Z2959 62),(R (R (R Z4910 u76 76) u78 78) u93 93)⟩,⟨⟨Z349,(R Z7086 u30 30),Z349,Z349⟩,Z1430,Z3458,(R (R Z5039 u76 76) u124 124)⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R Z7695 u92 92),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,(R u102 Z1979 102),Z3741,(R (R Z5164 u78 78) u100 100)⟩,⟨Z1051,(R u113 Z2551 113),(R (R Z4733 u76 76) u78 78),(R (R Z5478 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6755 u30 30),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1310,Z3105,(R Z4936 u76 76)⟩,⟨⟨(R Z379 u16 16),(R Z7159 u104 104),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1576,Z3519,(R Z5072 u78 78)⟩,⟨Z920,Z2175,Z3843,(R Z5229 u106 106)⟩,⟨Z1101,(R u120 Z2661 120),(R Z4754 u78 78),(R (R Z5553 u100 100) u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z6839 u30 30) u92 92),Z159,Z159⟩,Z1351,(R u64 (R u62 Z3265 62) 64),(R (R Z4960 u76 76) u106 106)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z7414 u30 30),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z1615,Z3582,(R Z5101 u78 78)⟩,⟨Z957,(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R Z4084 u76 76),(R (R Z5279 u100 100) u106 106)⟩,⟨(R Z1144 u88 88),(R u120 (R u102 Z2772 102) 120),Z4789,(R Z5624 u100 100)⟩⟩,⟨⟨⟨Z258,(R Z6892 u30 30),Z258,Z258⟩,(R (R (R Z1411 u75 75) u92 92) u123 123),Z3392,(R Z4992 u76 76)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z7533 u30 30) u104 104),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u113 (R u65 Z1723 65) 113),Z3682,(R Z5126 u78 78)⟩,⟨Z999,(R u113 Z2508 113),(R Z4446 u106 106),Z5418⟩,⟨Z1173,(R u120 Z2867 120),(R Z4859 u100 100),(R (R (R Z5719 u93 93) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5840 u106 106) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1226 u56 56),Z2970,(R (R (R Z4918 u76 76) u78 78) u124 124)⟩,⟨⟨Z354,(R (R Z7109 u30 30) u88 88),Z354,Z354⟩,Z1435,Z3464,(R (R Z5055 u76 76) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7770 u30 30) u104 104),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R (R u102 Z1993 102) u104 104) u110 110),Z3774,(R (R (R Z5180 u78 78) u106 106) u124 124)⟩,⟨Z1064,(R u113 Z2555 113),(R Z4737 u76 76),(R Z5498 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6796 u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1317,(R u109 Z3143 109),(R (R Z4941 u76 76) u93 93)⟩,⟨⟨Z406,(R Z7193 u30 30),Z406,Z406⟩,Z1581,Z3546,(R (R Z5077 u78 78) u93 93)⟩,⟨Z924,(R u43 Z2221 43),Z3861,(R Z5241 u106 106)⟩,⟨Z1108,(R u49 Z2688 49),(R Z4758 u78 78),(R (R Z5574 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6848 u30 30),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R Z1357 u92 92),Z3320,(R Z4967 u76 76)⟩,⟨⟨(R u43 Z516 43),(R Z7434 u92 92),(R u43 Z516 43),(R u43 Z516 43)⟩,(R Z1620 u93 93),Z3614,(R Z5105 u78 78)⟩,⟨Z969,(R u45 (R u43 Z2393 43) 45),(R Z4138 u78 78),(R (R Z5300 u106 106) u124 124)⟩,⟨Z1149,Z2787,Z4803,(R (R Z5660 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u102 Z283 102),(R Z6940 u104 104),(R u102 Z283 102),(R u102 Z283 102)⟩,Z1417,Z3399,(R (R Z5002 u76 76) u93 93)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z7599 u30 30) u104 104),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R (R Z1781 u100 100) u106 106),Z3707,(R Z5137 u78 78)⟩,⟨Z1008,(R u113 Z2515 113),(R (R Z4544 u93 93) u124 124),(R Z5428 u124 124)⟩,⟨Z1188,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z4883 u106 106),(R (R (R Z5740 u93 93) u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5771 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1193,(R u113 Z2928 113),(R Z4902 u124 124)⟩,⟨⟨Z308,(R (R Z6976 u88 88) u104 104),Z308,Z308⟩,Z1423,Z3434,(R Z5014 u76 76)⟩,⟨⟨(R Z748 u16 16),(R (R Z7652 u30 30) u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1859 u44 44),Z3716,(R (R Z5148 u78 78) u100 100)⟩,⟨Z1031,(R u49 Z2524 49),(R Z4568 u106 106),(R Z5451 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6713,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1278,(R u43 Z3009 43),(R Z4924 u76 76)⟩,⟨⟨Z363,(R (R Z7131 u92 92) u104 104),Z363,Z363⟩,(R (R (R Z1568 u78 78) u93 93) u126 126),Z3491,(R Z5061 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7785 u30 30) u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2021,Z3813,(R Z5205 u124 124)⟩,⟨Z1091,(R u49 Z2579 49),(R Z4744 u76 76),(R Z5515 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6819 u88 88) u92 92),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1330 u30 30),(R u64 Z3216 64),(R Z4951 u76 76)⟩,⟨⟨Z470,Z7246,Z470,Z470⟩,Z1589,Z3560,(R Z5090 u78 78)⟩,⟨Z931,(R u45 Z2308 45),Z3875,(R (R Z5259 u93 93) u100 100)⟩,⟨Z1131,(R u113 Z2718 113),(R Z4767 u78 78),(R Z5598 u93 93)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6857 u104 104),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1362,Z3326,(R Z4979 u76 76)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z7455 u30 30) u104 104),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u64 Z1632 64),Z3633,(R Z5115 u78 78)⟩,⟨Z988,(R u49 Z2495 49),(R (R Z4178 u78 78) u124 124),(R Z5324 u124 124)⟩,⟨Z1155,(R u120 Z2818 120),(R Z4827 u93 93),(R (R Z5695 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5787 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1206,(R u62 Z2952 62),(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z341,(R Z7044 u30 30),Z341,Z341⟩,Z1427,Z3454,(R (R (R Z5026 u76 76) u100 100) u124 124)⟩,⟨⟨(R u80 Z758 80),(R (R Z7657 u30 30) u88 88),(R u80 Z758 80),(R u80 Z758 80)⟩,(R u109 (R u102 Z1924 102) 109),Z3733,(R Z5156 u78 78)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u49 Z2530 49),(R Z4664 u124 124),(R Z5467 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6736 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1306 u93 93),Z3067,(R Z4930 u76 76)⟩,⟨⟨Z372,(R Z7143 u30 30),Z372,Z372⟩,Z1573,Z3501,(R Z5066 u78 78)⟩,⟨Z905,Z2056,Z3820,(R Z5216 u106 106)⟩,⟨Z1096,(R u113 Z2614 113),(R Z4751 u78 78),(R (R Z5539 u93 93) u124 124)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R Z6824 u88 88),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,Z1340,(R (R Z3261 u111 111) u128 128),(R Z4956 u76 76)⟩,⟨⟨Z477,(R (R Z7259 u30 30) u104 104),Z477,Z477⟩,Z1604,Z3575,(R Z5095 u78 78)⟩,⟨Z936,(R u45 Z2312 45),(R Z4070 u76 76),(R Z5271 u106 106)⟩,⟨Z1141,Z2734,(R Z4778 u106 106),(R Z5614 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6871 u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1385,Z3372,(R Z4984 u76 76)⟩,⟨⟨(R u45 Z622 45),(R (R Z7503 u30 30) u88 88),(R u45 Z622 45),(R u45 Z622 45)⟩,(R (R (R Z1673 u88 88) u92 92) u128 128),Z3654,(R Z5120 u78 78)⟩,⟨Z996,(R u49 Z2505 49),Z4228,(R Z5379 u124 124)⟩,⟨Z1160,(R u120 Z2822 120),(R Z4849 u93 93),(R (R Z5711 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5804 u100 100) u106 106) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1213,Z2962,(R (R Z4911 u76 76) u78 78)⟩,⟨⟨Z350,(R Z7098 u30 30),Z350,Z350⟩,Z1431,Z3460,(R Z5041 u76 76)⟩,⟨⟨(R u112 (R u80 Z823 80) 112),(R Z7703 u30 30),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,(R u102 Z1988 102),Z3756,(R (R Z5172 u78 78) u106 106)⟩,⟨Z1057,(R u113 Z2552 113),(R Z4734 u76 76),(R Z5488 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6758 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1311,(R u62 (R u45 Z3108 45) 62),(R Z4937 u76 76)⟩,⟨⟨Z380,(R Z7161 u104 104),Z380,Z380⟩,Z1577,Z3521,(R Z5073 u78 78)⟩,⟨Z921,(R Z2176 u44 44),Z3847,(R Z5232 u124 124)⟩,⟨Z1102,(R u120 Z2667 120),(R Z4755 u78 78),(R (R Z5556 u100 100) u124 124)⟩⟩,⟨⟨⟨Z160,(R (R Z6842 u92 92) u104 104),Z160,Z160⟩,(R Z1354 u92 92),(R u64 (R u62 Z3268 62) 64),(R (R Z4963 u76 76) u124 124)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z7419,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z1616,Z3589,(R Z5102 u78 78)⟩,⟨Z958,(R u62 (R u45 Z2335 45) 62),(R Z4096 u76 76),(R (R Z5282 u100 100) u124 124)⟩,⟨(R Z1145 u88 88),(R u120 Z2773 120),Z4799,(R Z5635 u124 124)⟩⟩,⟨⟨⟨Z261,(R Z6895 u104 104),Z261,Z261⟩,(R (R Z1412 u75 75) u123 123),Z3393,(R (R Z4996 u76 76) u106 106)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z7569 u30 30) u88 88),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1731,Z3683,(R (R Z5127 u78 78) u93 93)⟩,⟨Z1000,(R u113 Z2510 113),(R Z4458 u124 124),(R Z5420 u93 93)⟩,⟨Z1185,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z4862 u106 106),(R (R (R Z5722 u93 93) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5842 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1254,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z356,(R (R Z7112 u88 88) u104 104),Z356,Z356⟩,Z1477,Z3465,(R Z5057 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7774 u30 30),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R (R u102 Z1995 102) u104 104) u110 110),Z3794,(R (R Z5191 u78 78) u124 124)⟩,⟨Z1065,(R u113 Z2556 113),(R Z4738 u76 76),(R Z5507 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6800 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1321,(R u109 Z3145 109),(R Z4942 u76 76)⟩,⟨⟨(R u1 Z414 1),Z7200,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1583,Z3547,(R (R Z5079 u78 78) u100 100)⟩,⟨Z926,(R u43 Z2223 43),Z3866,(R Z5244 u124 124)⟩,⟨Z1111,(R u49 Z2694 49),(R (R Z4759 u78 78) u100 100),(R Z5585 u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z6849 u30 30),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1358,Z3321,(R (R Z4968 u76 76) u93 93)⟩,⟨⟨(R u43 Z519 43),(R Z7435 u30 30),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1621 u93 93),Z3616,(R (R Z5106 u78 78) u100 100)⟩,⟨Z980,(R u45 (R u43 Z2394 43) 45),(R Z4140 u78 78),(R Z5302 u106 106)⟩,⟨Z1150,Z2807,(R Z4807 u106 106),(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z6942,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1419,Z3413,(R (R (R Z5006 u76 76) u93 93) u106 106)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z7601 u30 30),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u43 Z1789 43),Z3708,(R (R Z5138 u78 78) u93 93)⟩,⟨Z1009,(R u113 Z2519 113),(R Z4556 u100 100),Z5431⟩,⟨Z1189,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z4886 u124 124),(R (R Z5751 u93 93) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14904 ok14904)
