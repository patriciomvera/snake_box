import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s34293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 134153170223166) (lf 57349)) (node (lf 101716705222823) (lf 1008919579315667022) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135754527527676485861384) (lf 7822347315643144585246) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 1728700) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 109964250185800) (lf 1153051257985663012) (lf 110512261243017)) (node (lf 91277957943850287122169870) (lf 9664151598) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434569) (lf 954857684640153644) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788341966) (lf 81372987424776) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10268876947) (lf 107213658374184) (lf 7010591507102250238000) (lf 10268876947)) (node (lf 135802102669479) (lf 6715371531134182948888) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 1080977167783411758) (lf 2023635) (lf 2023635)) (node (lf 16577896633) (lf 7010591488410552565774) (lf 16577896633) (lf 16577896633))) (node (node (lf 10551960982613777399830) (lf 927841589735833654) (lf 140753327587436) (lf 10551960982613777399830)) (node (lf 1144019871287656606) (lf 8855392002071987912728) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1040479) (lf 7600959383852160712768) (lf 1040479) (lf 1040479)) (node (lf 3326223) (lf 130852890460196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3473761) (lf 17181802604) (lf 1335443)) (node (lf 8560118009301034123428) (lf 1144046259834699888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769480) (lf 7822194198753371848744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145161) (lf 950363985986175012) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187979) (lf 107212584632344) (lf 8781451911086266007590) (lf 1187979)) (node (lf 132503030833321) (lf 1080963975791640630) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085556937) (lf 9371846803936382615596) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312604388730732592) (lf 1153011673687425032) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546515) (lf 107213926809644) (lf 7674728336952530599984) (lf 10671546515)) (node (lf 31339772715033) (lf 9371720692151699734552) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 7527136373262611120182) (lf 15101272277) (lf 15101272277)) (node (lf 1153055660596461752) (lf 129752305074196) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1466531) (lf 113254932627491) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 6715389548831227346974) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 9371900858127027437632) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 101166478721066) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 1153014974101405732) (lf 13221798021)) (node (lf 59926672416805) (lf 774706006990356510) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 864783491727310888) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1044957720908464176) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 1008913529116033048) (lf 6567833617236861780010) (lf 87420906365067)) (node (lf 100067571941522) (lf 1144019868133081152) (lf 100067571941522) (lf 100067571941522)) (node (lf 1745107) (lf 864791188308672558) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014896) (lf 8560090965708674318344) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 101715094462613) (lf 1008913530458210348) (lf 9002839868166017318962) (lf 101715094462613)) (node (lf 11585104751532957909034) (lf 9371765728147973521432) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1007643) (lf 8265096208204882935862) (lf 1007643) (lf 1007643)) (node (lf 14093884496544902398014) (lf 1153014973027663892) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875314855) (lf 900827140743299136) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 1080950779504082974) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 9371954905720602493000) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 129754184122416) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205152082650513412) (lf 3539327) (lf 1153019372147982372) (lf 9740205152082650513412)) (node (lf 26941189349415) (lf 918826692624613416) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 864785690750468140) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574767) (lf 1071972722542493758) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015049) (lf 878307491057238046) (lf 855787294702420010) (lf 97316511015049)) (node (lf 1387172460663029780) (lf 1008922874427998292) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 729159) (lf 900825483422728238) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 12617629710) (lf 2023543) (lf 2023543))) (node (node (lf 3959644171) (lf 116559171977262) (lf 140750106329144) (lf 3959644171)) (node (lf 34638576148527) (lf 7527172385566955733016) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 1080973869248479290) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 140750106034196) (lf 17249067201) (lf 17249067201))) (node (node (lf 57728185999399) (lf 954873083104755784) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 7379562407478526738462) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 9372026969911710318676) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 127555697705016) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 134153572876356) (lf 1106053)) (node (lf 128104447402121) (lf 1008922871206674467) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 8855392005370522796062) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 15839420524) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793297612932) (lf 123156242235488) (lf 6567833615037838524454) (lf 7379454317793297612932)) (node (lf 35737416622125) (lf 113259361976366) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 7379562415175108132908) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 96766150443016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295441557) (lf 107213658472488) (lf 8781478938181588418608) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 8264898033328603856920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826967) (lf 1080987063388209198) (lf 1826967) (lf 1826967)) (node (lf 17248985321) (lf 8781505941087655018510) (lf 17248985321) (lf 17248985321))) (node (node (lf 999886538786652302) (lf 1008906383028650038) (lf 8781695118660283990078) (lf 999886538786652302)) (node (lf 1581121) (lf 9372026936926361485336) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 9371846814931498893376) (lf 2089183) (lf 2089183)) (node (lf 3522841) (lf 96768163708966) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 83572547764248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893214411) (lf 819747494782418984) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 140751649669156) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187973) (lf 107212584730648) (lf 8560118003799113007142) (lf 1187973)) (node (lf 106114751733905) (lf 112159850332218) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 9371864818334892130348) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 6789149491433807593480) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159239) (lf 107213926907948) (lf 1153035865627951152) (lf 12282159239)) (node (lf 35737953443865) (lf 900803493190025240) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 8855301946572114755638) (lf 15101272265) (lf 15101272265)) (node (lf 8523833403) (lf 6493992585651732906004) (lf 8523833403) (lf 8523833403))) (node (node (lf 125905692598437) (lf 116559171977274) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728433) (lf 7527046288075924013086) (lf 141300197728433) (lf 141300197728433)) (node (lf 106994141370981130044981282) (lf 7600977402648716738632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 127554758180906) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 7010555471708161441828) (lf 2617368583)) (node (lf 103915460059301) (lf 864777999537930270) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906513101) (lf 8265006128515753967656) (lf 15906513101) (lf 15906513101)) (node (lf 62129722466349) (lf 855781791305809970) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124972175) (lf 1144021517937393688) (lf 9002803834970951778346) (lf 113810124972175)) (node (lf 133052920774802) (lf 1008916277358231624) (lf 133052920774802) (lf 133052920774802)) (node (lf 1744981) (lf 954863182198259758) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 855787292420718600) (lf 16846332147) (lf 16846332147))) (node (node (lf 119309428007049) (lf 1144021519279570988) (lf 1044938479589195826) (lf 119309428007049)) (node (lf 12886450348) (lf 927825091356999704) (lf 12886450348) (lf 12886450348)) (node (lf 1810635) (lf 9371954895824997842998) (lf 1810635) (lf 1810635)) (node (lf 141304358985967) (lf 8707655917696434176020) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1035920284480454790) (lf 927848738507571264) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 7379517371482252951582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 8855392030659290234956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 101167015591986) (lf 3359035) (lf 3359035)))) (node (node (node (lf 84122371432583) (lf 89620399390744) (lf 8707691955289546227748) (lf 84122371432583)) (node (lf 34637904994343) (lf 94567664042028) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 954857684640055340) (lf 113813078204559) (lf 113813078204559)) (node (lf 110620845065368920025317422) (lf 140752455188542) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940553) (lf 927848736225869854) (lf 8781532978078582079530) (lf 14026940553)) (node (lf 34638307680295) (lf 1144037460319125600) (lf 34638307680295) (lf 34638307680295)) (node (lf 679959) (lf 1008911876090232878) (lf 679959) (lf 679959)) (node (lf 8523800631) (lf 846767998940528654) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 131952334995502) (lf 1153051259327840312) (lf 10671579283)) (node (lf 69823216705583) (lf 8855337958876459368472) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241820749) (lf 1080976068271767610) (lf 6241820749) (lf 6241820749)) (node (lf 17248952513) (lf 1153055654958497812) (lf 17248952513) (lf 17248952513))) (node (node (lf 57727649128485) (lf 1080973874818842696) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 8855301933377975222302) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 1004392886789505044) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 12752224318) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 134154378182736) (lf 1597573)) (node (lf 101716168319113) (lf 1080980471888609364) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 9372026940224896368670) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 2097363) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171595) (lf 139648916652158) (lf 7674638259462424887334) (lf 1171595)) (node (lf 62126769446959) (lf 139647641436206) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595533) (lf 8265006130714777223212) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 129751499767816) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 927848736896958504) (lf 882808892869345328) (lf 1237015)) (node (lf 9076653869361651826838) (lf 6715389545532692463640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002143725928598) (lf 900819985864540214) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248886969) (lf 96766955749396) (lf 17248886969) (lf 17248886969))) (node (node (lf 8191210140077751713934) (lf 1144014371850010678) (lf 8781695128555888640080) (lf 8191210140077751713934)) (node (lf 175926223028280) (lf 756691602709479454) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 8855355995265201438784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 104464745218086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 7674593222366639472676) (lf 10000343173)) (node (lf 128654404575394) (lf 900803498022076440) (lf 128654404575394) (lf 128654404575394)) (node (lf 1679437) (lf 1008898681950552104) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 950357389050527782) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758734481) (lf 900827138058944536) (lf 1062952877293404198) (lf 13758734481)) (node (lf 864788446778294416) (lf 131951059927098) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132506252353681) (lf 9371873825534146887724) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347177) (lf 1153012773199069192) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759285257) (lf 900827139401121836) (lf 9003074054247129382960) (lf 31337759285257)) (node (lf 12416639145) (lf 1008889885857529880) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 7822320307239519846454) (lf 14564270233) (lf 14564270233)) (node (lf 1711434936395595868) (lf 8707601874500905631764) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1026913085091496068) (lf 123158389325882) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1153027620231151800) (lf 8855211861385427648542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 7822347338732888768584) (lf 1876163) (lf 1876163)) (node (lf 3522863) (lf 17181261866) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 9002803831672416895012) (lf 13355786375)) (node (lf 11879686309) (lf 954849992085504030) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132676) (lf 7822338313941447966760) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 140751649783858) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600770206283894702214) (lf 878296495940796446) (lf 7010564482205951082538) (lf 7600770206283894702214)) (node (lf 3422855189) (lf 954875280852942924) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632852) (lf 105557411708974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 7231979435594699227144) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822186296669536392) (lf 13086703662) (lf 140750106279986) (lf 7969822186296669536392)) (node (lf 35738356244511) (lf 1143997876692008984) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 927847081589604410) (lf 1826971) (lf 1826971)) (node (lf 140204310388927) (lf 846774596413046804) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26940786663461) (lf 1008913531800387648) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 9371765731446508404766) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 9372026965513663807564) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 114361155321906) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110511187370119) (lf 10939924526) (lf 936852087592583204) (lf 110511187370119)) (node (lf 34637770743847) (lf 900814493138354220) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297806) (lf 819749694074175532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 1062977069569114216) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 6789203556619568693296) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 711652307900809240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974871) (lf 927851479636181038) (lf 974871) (lf 974871)) (node (lf 2023655) (lf 846770197963816974) (lf 2023655) (lf 2023655))) (node (node (lf 1548443) (lf 100066497347638) (lf 1071961177536184382) (lf 1548443)) (node (lf 69823216672799) (lf 8265060162915189489688) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 1144027563506122810) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 97867541135396) (lf 3162371) (lf 3162371))) (node (node (lf 31339370061833) (lf 954875282128011340) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 7822320294045380313118) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 14161313828) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 15839232108) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 134155988795496) (lf 1597575)) (node (lf 128105521225897) (lf 1080987068958376032) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443769540) (lf 7084324435803647606824) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145189) (lf 1004399484933111844) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476787339) (lf 878294296514854936) (lf 6789203551122010554406) (lf 11476787339)) (node (lf 62126769446953) (lf 918834389206007862) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858284177) (lf 7600959372857044434988) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129454063665) (lf 6493992579054663139336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893331) (lf 1080956280485314600) (lf 1098981674983522352) (lf 10268893331)) (node (lf 3825655849) (lf 7600833261072361553944) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 1008906378532044854) (lf 5973385241) (lf 5973385241)) (node (lf 1153056760913526968) (lf 104463537258516) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 352291) (lf 109962102112314) (lf 1153051260938453072) (lf 352291)) (node (lf 106115691421881) (lf 8264898036627138740254) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441489) (lf 8855365002464456196160) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326245) (lf 134151559610406) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1351813) (lf 3375473) (lf 6567806592340562624548) (lf 1351813)) (node (lf 1417261) (lf 1008889889079164952) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458500) (lf 7527091329569755938856) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943819) (lf 116011094638640) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648376964) (lf 927848735823216664) (lf 8781505954281794551846) (lf 918828891648376964)) (node (lf 1080969475564830864) (lf 927847086018904128) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8855446076609906966672) (lf 8855446056262632734764) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419314353) (lf 846773496096096264) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84628054252196339615170568) (lf 927848737165393964) (lf 846777896961245234) (lf 84628054252196339615170568)) (node (lf 12416524441) (lf 7084369463003828371480) (lf 12416524441) (lf 12416524441)) (node (lf 761883) (lf 8855355989767643299894) (lf 761883) (lf 761883)) (node (lf 1711434936395595868) (lf 6494019607249497178132) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88858040197222780681601030) (lf 131954482479162) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 864777994169073694) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 8265096218100487585864) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 104465416306736) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 7231925407792333471780) (lf 11208417415)) (node (lf 12684992677) (lf 774711504548495400) (lf 12684992677) (lf 12684992677)) (node (lf 100949364644900102929465414) (lf 9371954888128416448552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 1004407182856798264) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927828394254614662) (lf 878301993499017246) (lf 846777896424374314) (lf 927828394254614662)) (node (lf 7852204069) (lf 954876380364570702) (lf 7852204069) (lf 7852204069)) (node (lf 8117540287063797563540) (lf 116553870164014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 958549) (lf 90169483231246) (lf 958549) (lf 958549))) (node (node (lf 2080595987) (lf 109964249595950) (lf 1153051258925187122) (lf 2080595987)) (node (lf 69823350956087) (lf 7822284261949826400280) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 1144019866924613690) (lf 2056395) (lf 2056395)) (node (lf 9445881518900173848766) (lf 9002839851673342902292) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31339370061863) (lf 1144021520621748288) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 954849988058759198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 9371954909019137376334) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 12617973816) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370117) (lf 10939924538) (lf 140750106165284) (lf 110511187370117)) (node (lf 61026049810447) (lf 1008900884195442732) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523156041) (lf 8264961094718503436332) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 140753326932051) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 1144021518340046878) (lf 8781451916583824146480) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 8264852997332330070040) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777863) (lf 954875276826345518) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 8781442890692871716878) (lf 17114783975) (lf 17114783975))) (node (node (lf 1810621) (lf 900819991971561526) (lf 1044942878306795588) (lf 1810621)) (node (lf 140200686117023) (lf 8265069170114444247064) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810637) (lf 1080987063388209210) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 107763145932836) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824421) (lf 1080976073842098252) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 7822338308443889827870) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 14161412144) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 107764890763326) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 17181425726) (lf 90117)) (node (lf 97318121824393) (lf 1080977173353726030) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 8855364983772758523934) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 1827004) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6198790635083801870468) (lf 112163273441356) (lf 1153055656032239652) (lf 6198790635083801870468)) (node (lf 91277957943850287122137102) (lf 105562780467246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192783) (lf 1008900880973905964) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983758) (lf 90169080578056) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117108257235091) (lf 819747502097350696) (lf 7674674293757002055728) (lf 117108257235091)) (node (lf 105015642841255) (lf 756688304174596120) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 1008922871206674478) (lf 1728663) (lf 1728663)) (node (lf 17249001705) (lf 8781478919489890746382) (lf 17249001705) (lf 17249001705))) (node (node (lf 10551960982613777399822) (lf 927848737836482614) (lf 140753461805166) (lf 10551960982613777399822)) (node (lf 139650863194270) (lf 9371900836136794882072) (lf 139650863194270) (lf 139650863194270)) (node (lf 778271) (lf 7822320312737077985344) (lf 778271) (lf 778271)) (node (lf 3375385) (lf 134151425392676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3490145) (lf 17181818990) (lf 1597587)) (node (lf 8560081976655523119240) (lf 711652313672171544) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 8264916056523206393896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145129) (lf 1044957720103157796) (lf 16175145129) (lf 16175145129))) (node (node (lf 11611021451) (lf 819744752580083736) (lf 1153019372282200102) (lf 11611021451)) (node (lf 106114751766673) (lf 1144014370574942262) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579145) (lf 7600977387255553949740) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 6272640657369000624136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 8560226095687728234544) (lf 12282159251)) (node (lf 4362543145) (lf 819738698689396760) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 7600923349557583544374) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 134150351650836) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 113260637044794) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 774706001218994206) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564909264) (lf 8855446067257749012544) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162411) (lf 12617859114) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3449251) (lf 6567833613938326896676) (lf 1105927)) (node (lf 1351106279510458404) (lf 86871082647582) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906480331) (lf 1008898681950650408) (lf 15906480331) (lf 15906480331)) (node (lf 7584194667) (lf 1062946276331118640) (lf 7584194667) (lf 7584194667))) (node (node (lf 113809185431691) (lf 1080953530968047640) (lf 6789194546121779052586) (lf 113809185431691)) (node (lf 133053122240674) (lf 918844284810657864) (lf 133053122240674) (lf 133053122240674)) (node (lf 1728707) (lf 900819985864507438) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 846777894142672904) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101715094462601) (lf 1080958479508570156) (lf 1153022671622438962) (lf 101715094462601)) (node (lf 11585104751532957909018) (lf 864774695634288664) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608356753915930) (lf 8855392018564662329398) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 6567833605142233874452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875298439) (lf 918839888039215168) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 1144001175226794014) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 9372026963314640552008) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 130853695766576) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869319544422404) (lf 13086605347) (lf 846777896021721124) (lf 79791760605869319544422404)) (node (lf 34637904994347) (lf 954855489643642920) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858267791) (lf 900814488306303020) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 1071979319612260414) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059465) (lf 900809546275553310) (lf 936852087995236394) (lf 114908697059465)) (node (lf 1499191) (lf 1080980468466057300) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 918839882200645678) (lf 974937) (lf 974937)) (node (lf 8523800691) (lf 104463134605326) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302683) (lf 116561319460910) (lf 1153025970560024632) (lf 1302683)) (node (lf 34638576148511) (lf 7600959361861928157208) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 1144024264971190330) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904001) (lf 1153025968144105492) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57727112241161) (lf 954873085252239432) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 7527136360068471586846) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 9372026976508780085344) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 129754720993336) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 17181474884) (lf 1138821)) (node (lf 101716705222821) (lf 1008922875703066708) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 9371900839435329765406) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 15839518828) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793767399558) (lf 123158389719136) (lf 6789194543922755797030) (lf 7379454317793767399558)) (node (lf 62125695688749) (lf 116557896908846) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 7527136367765052981292) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 101164197019656) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235077) (lf 864783498371137576) (lf 9002839867066505691184) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 8855193843688383250456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023623) (lf 1144037459110920238) (lf 2023623) (lf 2023623)) (node (lf 17248985273) (lf 90169885884436) (lf 17248985273) (lf 17248985273))) (node (node (lf 999903581552459926) (lf 1008913531129298998) (lf 8781713133058793504830) (lf 999903581552459926)) (node (lf 35738356228145) (lf 6346436652957855711262) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 7600977398250670227520) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 97867675353126) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 6567788577942053109796) (lf 4630585349)) (node (lf 32438747504683) (lf 819738704729260056) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772278987) (lf 92362869424168) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 140752454975524) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611021445) (lf 864780748853870616) (lf 1153022670817132582) (lf 11611021445)) (node (lf 132504104607913) (lf 113259361976378) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 7822347323339725979692) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 846767998537875464) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6715326495144419672198) (lf 864785697394393132) (lf 8707908134668730171440) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 918817891967942680) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843417) (lf 9371810780636921724982) (lf 1843417) (lf 1843417)) (node (lf 17114816755) (lf 6567779561946705330196) (lf 17114816755) (lf 17114816755))) (node (node (lf 774711505958748292) (lf 123151745237027) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 141300197695665) (lf 7600833264370896437278) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 7822338331533634011208) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 129753781469226) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 7674638258362913259556) (lf 9597689991)) (node (lf 12684992683) (lf 900806796556959774) (lf 12684992683) (lf 12684992683)) (node (lf 14832738501) (lf 9371810772940340330536) (lf 14832738501) (lf 14832738501)) (node (lf 7315497005) (lf 950363986925699122) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 756694358199435294) (lf 1153018273038991402) (lf 113810124955787)) (node (lf 3825623077) (lf 1080973871396290632) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 1008906378532012078) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 882808890184990728) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 100066497314862) (lf 1062952878098710578) (lf 828746454143238280)) (node (lf 1564735) (lf 954846689523875864) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 9372026953419035902006) (lf 2056413) (lf 2056413)) (node (lf 141304358985919) (lf 9002803822876323872788) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 8486322021408760414342) (lf 954868685058244672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 7822239229252087496734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 9371900864724097204300) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 12617924658) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454791) (lf 107212585435160) (lf 9002839860469435924516) (lf 92918464454791)) (node (lf 26941189316623) (lf 819749699845537836) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 1008900880973807660) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 1062965524495695952) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027202705) (lf 954852741804097566) (lf 9003074050948594499626) (lf 14027202705)) (node (lf 93694038668630720082395158) (lf 1144046256412147824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778263) (lf 1080969471201902638) (lf 778263) (lf 778263)) (node (lf 7986798647) (lf 7010510423617259749390) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579275) (lf 131954482479150) (lf 1153055657374416952) (lf 10671579275)) (node (lf 69823216705567) (lf 9371846792941266337816) (lf 69823216705567) (lf 69823216705567)) (node (lf 761941) (lf 1144026463994478650) (lf 761941) (lf 761941)) (node (lf 17248821441) (lf 91270471270436) (lf 17248821441) (lf 17248821441))) (node (node (lf 31338833158153) (lf 1144024267454660680) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 9371810767442782191646) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 1004403881905946644) (lf 16443547813) (lf 16443547813)) (node (lf 3375433) (lf 13154877508) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 17181573200) (lf 1138823)) (node (lf 128105521160357) (lf 1144030864524427348) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 774711497971826728) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 2097375) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269899) (lf 139651064135806) (lf 8560081975002093977638) (lf 1269899)) (node (lf 35737416605737) (lf 100065222279222) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858316945) (lf 8855301941074556616748) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 134149546344456) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080579607) (lf 954855490918711336) (lf 1044938479454978096) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 774702702684110872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 918834384642457654) (lf 1777753) (lf 1777753)) (node (lf 17248755897) (lf 97866467393556) (lf 17248755897) (lf 17248755897))) (node (node (lf 1335331) (lf 1144021519950659638) (lf 9003056057440805912656) (lf 1335331)) (node (lf 175926223028272) (lf 7084306415907579953182) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 9371864829330008408128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 107763280150566) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 1053936882281627786) (lf 918817896531591192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 1144006672784932904) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1044957720237375526) (lf 15906726091) (lf 15906726091))) (node (node (lf 1417349) (lf 918823944382414872) (lf 1098981674312433702) (lf 1417349)) (node (lf 1080969475564863656) (lf 139647641436218) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8855446076609906966728) (lf 8265096202707324796972) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419347153) (lf 6494019600652427411464) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330428896601853558792) (lf 918828892922937388) (lf 1153051258790969392) (lf 10330428896601853558792)) (node (lf 12416639129) (lf 1080947480969199640) (lf 12416639129) (lf 12416639129)) (node (lf 1777817) (lf 8265042165009354391606) (lf 1777817) (lf 1777817)) (node (lf 208915397509228) (lf 9002749779680795328532) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1026915284114751620) (lf 131948912001059) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151792) (lf 9371720695450234617886) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 8265069196502723313736) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 97868346441776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 1153018272636338212) (lf 10134610055)) (node (lf 12685025453) (lf 1008893187614048286) (lf 12685025453) (lf 12685025453)) (node (lf 1695823) (lf 9371864816135868874792) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 140752455090226) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927820697673220230) (lf 89620801241118) (lf 8707664936990316838954) (lf 927820697673220230)) (node (lf 7852154917) (lf 1008918476381487180) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726246480931749908) (lf 109955995090990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 8781505937789120135176) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667656) (lf 105564055535662) (lf 7674701316454277955634) (lf 972878684850667656)) (node (lf 69823350956091) (lf 7379562404179991855128) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 954868679756480570) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106334) (lf 9002812830075578630164) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31338833174565) (lf 1080969474624847936) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 864777994169171998) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 8265096221399022469198) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 129754318340146) (lf 3522875) (lf 3522875)))) (node (node (node (lf 84122371432581) (lf 13087408174) (lf 1044938478649671716) (lf 84122371432581)) (node (lf 25841409253391) (lf 918828891647868972) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 7084369473998944649260) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 1071984268823871592) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403094675) (lf 1080953531370700830) (lf 846774598292095024) (lf 10403094675)) (node (lf 105015777091763) (lf 7084261376612771282968) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038938879508502) (lf 1008916274136809518) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023607) (lf 7010528438015769264142) (lf 2023607) (lf 2023607))) (node (node (lf 1548437) (lf 107214597996598) (lf 1098982775300456510) (lf 1548437)) (node (lf 69823216607263) (lf 8855355973274968883224) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843421) (lf 1008922871206674490) (lf 1843421) (lf 1843421)) (node (lf 3252619) (lf 101166076067876) (lf 3252619) (lf 3252619))) (node (node (lf 57728186064937) (lf 954875284275494988) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 8265042151815214858270) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 14966620196) (lf 16040927463) (lf 16040927463)) (node (lf 3391821) (lf 15973449838) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 17181769832) (lf 1204363)) (node (lf 128104984289417) (lf 1144037461594194016) (lf 128104984289417) (lf 128104984289417)) (node (lf 7969930299079227113608) (lf 7379472340983537303592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 1004403882979688484) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 846774597621006374) (lf 13624270987)) (node (lf 11216124826914795126824) (lf 927841588460765238) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132506252353743) (lf 7822320301741961707564) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 6567779555349635563528) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671562903) (lf 1144006675268616232) (lf 140750106263600) (lf 10671562903)) (node (lf 3825655833) (lf 7822194189957278826520) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 1080963973643714614) (lf 6510288969) (lf 6510288969)) (node (lf 1153056760913395896) (lf 107762072190996) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1351843) (lf 109964249595962) (lf 1153052360450097232) (lf 1351843)) (node (lf 106115691421873) (lf 8855193846986918133790) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746397716005191888) (lf 9371873836529263165504) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162407) (lf 17181229094) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3408241) (lf 6789167521225479897124) (lf 1613957)) (node (lf 26941055131685) (lf 1080947483117223960) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 7822239234749645635624) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 122608164405296) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 954852741401444376) (lf 1153025969352065062) (lf 1171471)) (node (lf 8855301943827363070096) (lf 954868683783176256) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855446076609906933904) (lf 9371954890327439704108) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 7010555456314998652936) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028832560988168) (lf 954857689941966892) (lf 7010591508201761865778) (lf 10330573028832560988168)) (node (lf 864792845495894168) (lf 7822239225953552613400) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 680011) (lf 9371864823832450269238) (lf 680011) (lf 680011)) (node (lf 208914994790492) (lf 6789167512429386874900) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 88859811084653856798556166) (lf 139648916504634) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 900806791724908574) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 8855392028460266979400) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 107763951239216) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 8560090981101837107236) (lf 13356032135)) (node (lf 15906218149) (lf 819747500822282280) (lf 15906218149) (lf 15906218149)) (node (lf 100948774286038799349235726) (lf 9372026945722454507560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994217999302828) (lf 1099000916973879352) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731956873) (lf 89620801339422) (lf 8707691958588081111082) (lf 9731956873)) (node (lf 7852204053) (lf 1008919575893114958) (lf 7852204053) (lf 7852204053)) (node (lf 9003002018649834406036) (lf 123151745237038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 91268994875406) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080595979) (lf 112163272884270) (lf 1153055656971763762) (lf 2080595979)) (node (lf 35738356146207) (lf 8265006119719660945432) (lf 35738356146207) (lf 35738356146207)) (node (lf 1663131) (lf 927851479636181050) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 1153022669609173012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786663433) (lf 918844288233209928) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 1008893184392511518) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 9372026966613175435342) (lf 15906709733) (lf 15906709733)) (node (lf 3440961) (lf 104465953177656) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001391241) (lf 13087408186) (lf 1153025969217847332) (lf 92919001391241)) (node (lf 34637770711055) (lf 1080958478233501740) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 9371765739143089799212) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 140753327874156) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1220629) (lf 774711505823563816) (lf 9002812845468741419056) (lf 1220629)) (node (lf 105015777091751) (lf 8855148807692109463576) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023641) (lf 1008918473160097838) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 1153018271159943182) (lf 17114783927) (lf 17114783927))) (node (node (lf 120958896783508) (lf 900827140072210486) (lf 1044949475376562256) (lf 120958896783508)) (node (lf 140200551833759) (lf 8855364980474223640600) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826911) (lf 1144037459110920250) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 114360215797796) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 1144026466477916236) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 8265060166213724373022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 14966718512) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 127556100358206) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 114362363281476) (lf 90119)) (node (lf 128104984289447) (lf 1144027565989544014) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 9371873817837565493278) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 14161526846) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7379382255801213173892) (lf 116559172468820) (lf 6567806593440074252326) (lf 7379382255801213173892)) (node (lf 1450033) (lf 109960827043886) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1080958476085575724) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 91268592222216) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 878301994170105896) (lf 8560118009296671146032) (lf 14295408787)) (node (lf 105015642742935) (lf 7084306412609045069848) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827015) (lf 1080980466318344238) (lf 1827015) (lf 1827015)) (node (lf 17249001657) (lf 855787292823371790) (lf 17249001657) (lf 17249001657))) (node (node (lf 10551960982613777367054) (lf 954863187500105782) (lf 140753864458356) (lf 10551960982613777367054)) (node (lf 1144019871287656606) (lf 8855446045267516456984) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843423) (lf 8265042170506912530496) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 17181212708) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 17181868148) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 756688309945958424) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 8855211866882985787432) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 1062972118612672548) (lf 15638012073) (lf 15638012073))) (node (node (lf 1417355) (lf 878301993096364056) (lf 846777896155938854) (lf 1417355)) (node (lf 132504104607917) (lf 105562780467258) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724066449) (lf 8265060173910305767468) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107185) (lf 6494001586253917896712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546503) (lf 878301994438541356) (lf 8707800048277673082928) (lf 10671546503)) (node (lf 4362543129) (lf 83566776401944) (lf 4362543129) (lf 4362543129)) (node (lf 1777877) (lf 7822284278442500816950) (lf 1777877) (lf 1777877)) (node (lf 1040507) (lf 17181081620) (lf 1040507) (lf 1040507))) (node (node (lf 3020234789) (lf 113254932701242) (lf 3020234789) (lf 3020234789)) (node (lf 106115557171377) (lf 7084324430306089467934) (lf 106115557171377) (lf 106115557171377)) (node (lf 843877) (lf 9371954901322555981888) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 104465013653546) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 6789194542823244169252) (lf 1006706695)) (node (lf 1351139265060642858) (lf 819742003264143390) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 14027432133) (lf 1144006672785031208) (lf 14027432133) (lf 14027432133)) (node (lf 7584194637) (lf 1062965522348212272) (lf 7584194637) (lf 7584194637))) (node (node (lf 87420906365063) (lf 1080971123154092056) (lf 846773498377797674) (lf 87420906365063)) (node (lf 133053122240658) (lf 927851484065415240) (lf 133053122240658) (lf 133053122240658)) (node (lf 1990867) (lf 918834384642424878) (lf 1990867) (lf 1990867)) (node (lf 9445818464106941382832) (lf 8560117987306438590472) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 101715094446217) (lf 1080971124496269356) (lf 855787295239290930) (lf 101715094446217)) (node (lf 11585104751532957843482) (lf 900803493190123544) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827037) (lf 9371900852629469298742) (lf 1827037) (lf 1827037)) (node (lf 14093884494345342271550) (lf 6789194534027151147028) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 819747502366670982) (lf 918841539252813888) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412161093) (lf 819741997492781086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 7822347340931912024140) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 134152230699056) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152083657170950) (lf 107214597963811) (lf 7674674287159932289060) (lf 9740205152083657170950)) (node (lf 26941189349391) (lf 1008898685172187176) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967695) (lf 918828887084220460) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324303) (lf 1098994320306765886) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114910844559503) (lf 900827138461597726) (lf 1062952877561839658) (lf 114910844559503)) (node (lf 34638441930803) (lf 1144030863249358932) (lf 34638441930803) (lf 34638441930803)) (node (lf 729111) (lf 927847081589604398) (lf 729111) (lf 729111)) (node (lf 7986896951) (lf 130851414065166) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269907) (lf 123156241842222) (lf 1153049060304551992) (lf 1269907)) (node (lf 69823216705591) (lf 7822320290746845429784) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 954875276826345530) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 9002893894868871446548) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31339370061861) (lf 1008916278633300040) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 7600923336363444011038) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 950356287525617672) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 134152767569976) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 129756331606096) (lf 1204357)) (node (lf 97318121808009) (lf 1008922871206674499) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 8855446048566051340318) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960348811304) (lf 15973638254) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7379454317793767399556) (lf 131952335257712) (lf 846773498109362214) (lf 7379454317793767399556)) (node (lf 35737416622121) (lf 123154966773806) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858317001) (lf 7600923344060025405484) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 12617580552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408773) (lf 878307491728326696) (lf 1153022671488221232) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 9371702677753190219800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630359) (lf 1144046255204073518) (lf 1630359) (lf 1630359)) (node (lf 16443580601) (lf 91269397528596) (lf 16443580601) (lf 16443580601))) (node (node (lf 999903581552459918) (lf 1080963977066709046) (lf 1153055657777070142) (lf 999903581552459918)) (node (lf 1441187619047669808) (lf 756691601904173086) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 7822338327135587500096) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 101166210285606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 83572547862552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197963) (lf 864783491727212584) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 950356289538883622) (lf 7449960491) (lf 7449960491))) (node (node (lf 1417361) (lf 878307490654584856) (lf 855787294433984550) (lf 1417361)) (node (lf 132503030800529) (lf 116557896908858) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085524113) (lf 8265069181109560524844) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363505) (lf 7010510420318724866056) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 878307491996762156) (lf 8781695110963702595632) (lf 1253401)) (node (lf 12953526455) (lf 927825091356901400) (lf 12953526455) (lf 12953526455)) (node (lf 15101272217) (lf 7527172402059630149686) (lf 15101272217) (lf 15101272217)) (node (lf 17114816747) (lf 6789140490831622602772) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026915284316102818) (lf 123156241842234) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 869299194305118384) (lf 7822194193255813709854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 8265060189303468556360) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 130853293113386) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 8560081973902582349860) (lf 10134560903)) (node (lf 15906218155) (lf 918821195066474526) (lf 15906218155) (lf 15906218155)) (node (lf 15906480325) (lf 7527172394363048755240) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 1004407182454145074) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955783) (lf 878294296917508126) (lf 6789203553321033809962) (lf 113810124955783)) (node (lf 3825623061) (lf 1144024266179592264) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 1080963973643681838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 936852085713534984) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 107214597963822) (lf 1071960077353467954) (lf 972861642219094152)) (node (lf 35738356244535) (lf 1008889885857628184) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 900825483422728250) (lf 1810587) (lf 1810587)) (node (lf 141304358953199) (lf 1153018271562596372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1035927981061849222) (lf 954870336271843392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 8264961087021922041886) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 8855446073854818779212) (lf 7852597349) (lf 7852597349)) (node (lf 3440955) (lf 104465550524466) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110510650499207) (lf 107212988088350) (lf 1153022670682914852) (lf 110510650499207)) (node (lf 34637904994319) (lf 94567664140332) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 1080958476085477420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 1062972121565462608) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114910844559497) (lf 954870333990141982) (lf 1153051258388316202) (lf 114910844559497)) (node (lf 93696104730989123407855654) (lf 6198817661073102192664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974919) (lf 1144019866924613678) (lf 974919) (lf 974919)) (node (lf 2023667) (lf 8781397854696597929998) (lf 2023667) (lf 2023667))) (node (node (lf 1269909) (lf 139648916504622) (lf 1044939579771912254) (lf 1269909)) (node (lf 34638307647519) (lf 7600977376260437671960) (lf 34638307647519) (lf 34638307647519)) (node (lf 761933) (lf 954876376337989690) (lf 761933) (lf 761933)) (node (lf 141303419248833) (lf 93469494558756) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57728185999397) (lf 1144024269602144328) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 7527172388865490616350) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 950363984912433172) (lf 15369543845) (lf 15369543845)) (node (lf 3424585) (lf 13960183888) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 129757942218856) (lf 1204359)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 6715389554328785485864) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 1004393987374891044) (lf 15638257865) (lf 15638257865))) (node (node (lf 1400971) (lf 734173610880778264) (lf 8781442903887011250214) (lf 1400971)) (node (lf 62125695672361) (lf 864791193677463606) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 9371810775139363586092) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 17180983304) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691192343) (lf 1008898686447255592) (lf 1062952877964492848) (lf 3691192343)) (node (lf 1515577) (lf 7084324427007554584600) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 927841584031416374) (lf 6510288981) (lf 6510288981)) (node (lf 15638143161) (lf 101165002326036) (lf 15638143161) (lf 15638143161))) (node (node (lf 303139) (lf 105564055535674) (lf 1153049061915164752) (lf 303139)) (node (lf 1441187619047669808) (lf 7379454321087469649950) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 7822347334334842257472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 127554489745446) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 1153012775078117412) (lf 13221568645)) (node (lf 1053936882281627786) (lf 927825095786348568) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59929625468997) (lf 819747495050919976) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 122608164356138) (lf 15906726059) (lf 15906726059))) (node (node (lf 1679493) (lf 918841536568459288) (lf 140750106181670) (lf 1679493)) (node (lf 1080961228892078224) (lf 900825488254632000) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8265082710607389065360) (lf 8855392013067104190508) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419347121) (lf 7010528434717234380808) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330573011789929414664) (lf 918841537910636588) (lf 1153052358302613552) (lf 10330573011789929414664)) (node (lf 12953526441) (lf 1143997876691910680) (lf 12953526441) (lf 12953526441)) (node (lf 761931) (lf 7600977392753112088630) (lf 761931) (lf 761931)) (node (lf 208915397509212) (lf 1153011674492731412) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1368103) (lf 131952334995514) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119024) (lf 819741997224280094) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 8855365006862502707272) (lf 1925351) (lf 1925351)) (node (lf 3326257) (lf 101166881374256) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 6789203550022498926628) (lf 11208351879)) (node (lf 130304812916909) (lf 1080950781652107294) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028331806735) (lf 9371900844932887904296) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 116011094704184) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 927828394321764490) (lf 107212987285534) (lf 8781451913285289263146) (lf 927828394321764490)) (node (lf 7852154901) (lf 1080976070419546188) (lf 7852154901) (lf 7852154901)) (node (lf 134704470204565) (lf 112155286781998) (lf 134704470204565) (lf 134704470204565)) (node (lf 958579) (lf 8560226073697495678984) (lf 958579) (lf 958579))) (node (node (lf 972878684850651272) (lf 107215269134382) (lf 9002866889763781591090) (lf 972878684850651272)) (node (lf 35738356211759) (lf 7527136356769936703512) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056403) (lf 1008911876090232890) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 1153019371074240532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 22542605918217) (lf 1080971125838446656) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 900806791725006878) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 9371900865823608832078) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 134152364916786) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 100066498052150) (lf 1062952877159186468) (lf 92918464454789)) (node (lf 61026049810471) (lf 927836090902626348) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 7527091331768779194412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 1071986467847127148) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 7010564485504485965872) (lf 12013707411)) (node (lf 101717107957927) (lf 7379409281792660979736) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 1080973869248479278) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 8781415869095107444750) (lf 17114783987) (lf 17114783987))) (node (node (lf 1810581) (lf 864791194952532022) (lf 140750240579646) (lf 1810581)) (node (lf 106115691372703) (lf 9371864807339775852568) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1080980466318344250) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 12617809956) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128457) (lf 1008918477656555596) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 8855337962174994251806) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 14161362986) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 16376103028) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 130857722298476) (lf 1335435)) (node (lf 128105521160329) (lf 1144037463741677664) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 7527046293573482151976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 116011094540324) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 878296495538143256) (lf 7010564480006927826982) (lf 11476885643)) (node (lf 106114751766697) (lf 954863186225037366) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573265) (lf 8265042159511796252716) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 846766899026231304) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893319) (lf 1144021519011135528) (lf 8781505959779352690736) (lf 10268893319)) (node (lf 35737953558569) (lf 8264916047727113371672) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 1144014369366425654) (lf 6510288921) (lf 6510288921)) (node (lf 1108019664322756792) (lf 114359142055956) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1368227) (lf 112161125400634) (lf 8781713156148537688168) (lf 1368227)) (node (lf 141300197744829) (lf 9371702681051725103134) (lf 141300197744829) (lf 141300197744829)) (node (lf 1013431976714764496) (lf 8265096213702441074752) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211559) (lf 96768432144426) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 846770199440212004) (lf 11074183301)) (node (lf 59926672416811) (lf 1143997877900525592) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802504266) (lf 8264961092519480180776) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250155) (lf 950367285326413872) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863667727) (lf 954870333587488792) (lf 8560226090190170095654) (lf 43433863667727)) (node (lf 1466419) (lf 1008911879311720512) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 9372026947921477763116) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419117745) (lf 8560081958509419560968) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10330573028832560971784) (lf 954870334929666092) (lf 7674674294856513683506) (lf 10330573028832560971784)) (node (lf 34638576115755) (lf 8264961083723387158552) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 7822347328837284118582) (lf 1007691) (lf 1007691)) (node (lf 2089087) (lf 8707628896098669903892) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 139651063988282) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 954849988058660894) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 9371900862525073948744) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 114361021104176) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3473791) (lf 8707664933691781955620) (lf 1122313)) (node (lf 15906349229) (lf 92368640884776) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644900102929465358) (lf 819749693805674540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 116011228954686) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 107212987383838) (lf 9002839863767970807850) (lf 11879456911)) (node (lf 7852040213) (lf 1080977169931173966) (lf 7852040213) (lf 7852040213)) (node (lf 9002984002601856041108) (lf 131948912001070) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 93468018163726) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959676955) (lf 113260637044782) (lf 855787295641944120) (lf 3959676955)) (node (lf 69823350956079) (lf 8855301930079440338968) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056347) (lf 954873077803057210) (lf 2056347) (lf 2056347)) (node (lf 17249067249) (lf 855787293226024980) (lf 17249067249) (lf 17249067249))) (node (node (lf 57727649128487) (lf 927851485340483656) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 1080950779504181278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 8855446078252865290324) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 107764488110136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110511187435657) (lf 105564056191040) (lf 8560226089090658467876) (lf 110511187435657)) (node (lf 61026049777679) (lf 1144008873016803372) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 864785690750566444) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796814) (lf 140753864646772) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46730922074131) (lf 878296496611885096) (lf 1153019372953288752) (lf 46730922074131)) (node (lf 105015777091735) (lf 6346436649659320827928) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 954876376337989678) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 7010564466812788293646) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 918834390481076278) (lf 1062963873886077008) (lf 1302559)) (node (lf 105565935550622) (lf 9371873814539030609944) (lf 105565935550622) (lf 105565935550622)) (node (lf 794719) (lf 1144046255204073530) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449))) (node (node (lf 92919941079177) (lf 1144026468625399884) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 8855355976573503766558) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 14161477688) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 129755123646526) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 1144027568137027662) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 8265096195010743402526) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040680) (lf 14966833214) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379454313395251101828) (lf 116561319952468) (lf 846770199574429734) (lf 7379454313395251101828)) (node (lf 26941189365801) (lf 112159850332206) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843418185) (lf 1144008871808286764) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 93467615510536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876933) (lf 92369915953192) (lf 8707691961886615994416) (lf 10268876933)) (node (lf 135802505322663) (lf 7527028270378879615000) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023647) (lf 1144030862041055278) (lf 2023647) (lf 2023647)) (node (lf 16577798329) (lf 140750105985038) (lf 16577798329) (lf 16577798329))) (node (node (lf 86441664369572064459407374) (lf 954870335600754742) (lf 7674728344649111994430) (lf 86441664369572064459407374)) (node (lf 139650796011678) (lf 9371954879332323426328) (lf 139650796011678) (lf 139650796011678)) (node (lf 1827023) (lf 8855337980866691924032) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 93469628776486) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 6272640672762163413028) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 774702708455473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302231115) (lf 9371720700947792756776) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 1099000915631702052) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1679499) (lf 89620398686232) (lf 7674674288259443916838) (lf 1679499)) (node (lf 132503030833297) (lf 109960827043898) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 8855355984270085161004) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 6567788562548890320904) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282224791) (lf 94568939208748) (lf 8781587024572645507120) (lf 12282224791)) (node (lf 3825541145) (lf 864774695634190360) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 8265006136212335362102) (lf 14564368537) (lf 14564368537)) (node (lf 1007675) (lf 6272631656766815633428) (lf 1007675) (lf 1007675))) (node (node (lf 88255274378863047984037892) (lf 113262784528442) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 7379472335485979164702) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 9372026958916594040896) (lf 876647) (lf 876647)) (node (lf 3244331) (lf 107763548586026) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 846773497975144484) (lf 2617319431)) (node (lf 11879686315) (lf 86871082745886) (lf 11879686315) (lf 11879686315)) (node (lf 14832771277) (lf 7822284270745919422504) (lf 14832771277) (lf 14832771277)) (node (lf 7584194605) (lf 1071972721602969648) (lf 7584194605) (lf 7584194605))) (node (node (lf 113809185431687) (lf 1144003925751349272) (lf 7010555475006696325162) (lf 113809185431687)) (node (lf 1089971177395601554) (lf 954873081829687368) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 927841584031383598) (lf 1728659) (lf 1728659)) (node (lf 9445818463007429755056) (lf 1153022668803866632) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 119309428007061) (lf 1144008874291871788) (lf 936852088532107314) (lf 119309428007061)) (node (lf 12953559213) (lf 918817891968040984) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 8855446061760190873654) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 7231916391796985692180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035927981128999074) (lf 927847087293972544) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681079912863791333380) (lf 7084369466302363254814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 8265096220299510841420) (lf 1597603) (lf 1597603)) (node (lf 3506487) (lf 17181311024) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152083657170948) (lf 123156241842243) (lf 8560118002699601379364) (lf 9740205152083657170948)) (node (lf 61026184060971) (lf 1080956279210246184) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532717255) (lf 927836086473179180) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438094895) (lf 140751649882174) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11879456905) (lf 918841536971112478) (lf 140750106214442) (lf 11879456905)) (node (lf 31339772796967) (lf 1080987065535823968) (lf 31339772796967) (lf 31339772796967)) (node (lf 974931) (lf 954868679756480558) (lf 974931) (lf 974931)) (node (lf 8523800679) (lf 17181032462) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 123158389325870) (lf 8781713129760258621496) (lf 1269899)) (node (lf 34638576082975) (lf 8265042148516679974936) (lf 34638576082975) (lf 34638576082975)) (node (lf 794717) (lf 1008918473160097850) (lf 794717) (lf 794717)) (node (lf 17248952545) (lf 1153051256911921172) (lf 17248952545) (lf 17248952545))) (node (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 7822284265248361283614) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 1004417075643023374) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 17181376568) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 130855843250256) (lf 1335429)) (node (lf 128104984289445) (lf 1008922877850550356) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 9371954882630858309662) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960214593576) (lf 16376389748) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885804043) (lf 131954482741360) (lf 7010555472807673069606) (lf 2885804043)) (node (lf 62125695688745) (lf 131951059927086) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573325) (lf 7822284272944942678060) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 114358336749576) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954846693886673028) (lf 900827139132686376) (lf 855787295105073200) (lf 954846693886673028)) (node (lf 9076626847213796245654) (lf 774702701878804504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 864791188308705334) (lf 2023575) (lf 2023575)) (node (lf 16443449529) (lf 93468420816916) (lf 16443449529) (lf 16443449529))) (node (node (lf 999903581552427150) (lf 1080971125167358006) (lf 8707908152260916215888) (lf 999903581552427150)) (node (lf 1441187619047669808) (lf 6715371534432717832222) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 8265060184905422045248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 12617826342) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122437) (lf 3178857) (lf 846768000416923684) (lf 1122437)) (node (lf 94569476931722) (lf 864774701003046936) (lf 94569476931722) (lf 94569476931722)) (node (lf 8634004080183119200394) (lf 954855485616799784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 1004399485067329574) (lf 16040960235) (lf 16040960235))) (node (node (lf 1679505) (lf 900809545872900120) (lf 1044938478783889446) (lf 1679505)) (node (lf 132504104607889) (lf 123154966773818) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 8855364991469339918380) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507191877809) (lf 8560036922513145774088) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759301641) (lf 900814494413422636) (lf 8781713125362212110384) (lf 31337759301641)) (node (lf 101717107875993) (lf 954846689523777560) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777865) (lf 7600959378354602573878) (lf 1777865) (lf 1777865)) (node (lf 139654823035114) (lf 846766899831537684) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 8412490009117514285188) (lf 123151745310778) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595545776) (lf 8264916051025648255006) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990885) (lf 9371864833728054919240) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 134151828045866) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 8707655926492527198244) (lf 11208302727)) (node (lf 103915728511141) (lf 927828394321231902) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906611405) (lf 8855337967672552390696) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 1062972119552196658) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 711647915559436422) (lf 774708756708950046) (lf 846774597889441834) (lf 711647915559436422)) (node (lf 7852204083) (lf 927853683088670796) (lf 7852204083) (lf 7852204083)) (node (lf 102762089264516544363790356) (lf 1144014369366392878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 1044938476770623496) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684850667668) (lf 10939220014) (lf 1098981675117740082) (lf 972878684850667668)) (node (lf 35738356244527) (lf 1080947480969297944) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056415) (lf 918839882200645690) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 6789203541226405904404) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1384489) (lf 1008911880586788928) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 8855256897381701435422) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 9371954907919625748556) (lf 7047258181) (lf 7047258181)) (node (lf 3473723) (lf 107764085456946) (lf 3473723) (lf 3473723)))) (node (node (node (lf 92919001325703) (lf 92369916657704) (lf 855787294299766820) (lf 92919001325703)) (node (lf 61026184060943) (lf 864785696119324716) (lf 61026184060943) (lf 61026184060943)) (node (lf 8191291231262545068174) (lf 1144008871808188460) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 1071979320820219984) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936845489248256136) (lf 1008895937332641822) (lf 1153055656434892842) (lf 936845489248256136)) (node (lf 93696104730989123407855638) (lf 6346391613663047041048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 918844280247222318) (lf 581655) (lf 581655)) (node (lf 2089207) (lf 1153012773601722382) (lf 2089207) (lf 2089207))) (node (node (lf 12684845205) (lf 139651063988270) (lf 1062953978281427006) (lf 12684845205)) (node (lf 69823216672815) (lf 7822338305145354944536) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305045) (lf 1008919572671742010) (lf 15101305045) (lf 15101305045)) (node (lf 1157564758318907584) (lf 96768029491236) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 57727112224777) (lf 927853686511222860) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 7600959365160463040542) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1099000914557960212) (lf 7449944167) (lf 7449944167)) (node (lf 3490121) (lf 15570796648) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 130857453863016) (lf 1335431)) (node (lf 101716705222793) (lf 1080987066810892384) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035209) (lf 774711498777133096) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257833) (lf 950356289404665892) (lf 15638257833) (lf 15638257833))) (node (node (lf 1663115) (lf 878288798956634136) (lf 1153018272770555942) (lf 1663115)) (node (lf 62126769446957) (lf 900819990696493110) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595529) (lf 7527172396562072010796) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 6125057697579801018376) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691241495) (lf 1008913530189774888) (lf 1071960077219250224) (lf 3691241495)) (node (lf 4362543159) (lf 7527046284777389129752) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 954863182198292534) (lf 5973385289) (lf 5973385289)) (node (lf 1153056760913527000) (lf 12617678868) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 319523) (lf 107215269134394) (lf 8781713142954398154832) (lf 319523)) (node (lf 175926222979120) (lf 7822176178857304195102) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457315920) (lf 8265069192104676802624) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 129753513033766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3342703) (lf 6494019616045590200356) (lf 1220741)) (node (lf 128654337392778) (lf 954846693550620696) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939109294114947140) (lf 7084369471799921393704) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1004417077522071594) (lf 16846282987) (lf 16846282987))) (node (node (lf 1679533) (lf 927831143637172248) (lf 7231979452087373643814) (lf 1679533)) (node (lf 1080969475564863632) (lf 918839886764146752) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855378520966094717072) (lf 9371900847131911159852) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419314385) (lf 6789194527430081380360) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330573028832560988180) (lf 927836092177694764) (lf 1153055656837546032) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 819738698957897752) (lf 12953526425) (lf 12953526425)) (node (lf 1007709) (lf 7822338321638029361206) (lf 1007709) (lf 1007709)) (node (lf 208915397443676) (lf 846767999343181844) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 30239724216359) (lf 131948912074810) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620096901296) (lf 86865311285278) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 9371873840927309676616) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 12617908272) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 846774597486788644) (lf 13355835527)) (node (lf 15906250925) (lf 1144001176435408926) (lf 15906250925) (lf 15906250925)) (node (lf 43435743043599) (lf 8855446054063609479208) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994218401956012) (lf 122608164470840) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 927828394321764486) (lf 819744752982736926) (lf 1153019372550635562) (lf 927828394321764486)) (node (lf 3825508373) (lf 1144026465202847820) (lf 3825508373) (lf 3825508373)) (node (lf 9003002018649834406084) (lf 113254932627502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958565) (lf 1153035862943596552) (lf 958565) (lf 958565))) (node (node (lf 1269787) (lf 109962102112302) (lf 1153025970157371442) (lf 1269787)) (node (lf 35738356211743) (lf 7600923333064909127704) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 1080969471201902650) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 846777894947979284) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112241189) (lf 1144019869408149568) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 918821190502924318) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 8855446074954330406990) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 17181327410) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325701) (lf 107214598701110) (lf 1098981674178215972) (lf 92919001325701)) (node (lf 34637770743823) (lf 954857688666898476) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 7822239236948668891180) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 1099008066416705644) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 1144003926154002462) (lf 8707664940288851722288) (lf 12013723795)) (node (lf 101717107957911) (lf 7822131139562495524888) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827033) (lf 1144024264971190318) (lf 1827033) (lf 1827033)) (node (lf 16577880247) (lf 7010555459613533536270) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832607381) (lf 878307492667850806) (lf 936856487249707076) (lf 14832607381)) (node (lf 140200686117047) (lf 7822347312344609701912) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810645) (lf 1144030862041055290) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 104464611000356) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999369) (lf 1008918479804039244) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 9371846796239801221150) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 14966669354) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 2097340) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 134156257230956) (lf 1597579)) (node (lf 6789194545579406164104) (lf 1144046257687216240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262138234951729288) (lf 7600833269868454576168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 122608164306980) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624500363) (lf 89620398587928) (lf 8560090982201348735014) (lf 13624500363)) (node (lf 97318390276241) (lf 1008906381753581622) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178595473) (lf 8855337969871575646252) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488242360368) (lf 8560027915313891016712) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282175639) (lf 94568939110444) (lf 1153025970023153712) (lf 12282175639)) (node (lf 35737953558553) (lf 8855211858086892765208) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 7379562420672666271798) (lf 5973286937) (lf 5973286937)) (node (lf 1153056760108089528) (lf 127553281785876) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1400995) (lf 112163272884282) (lf 1153055660864077932) (lf 1400995)) (node (lf 106115691389105) (lf 774706000413687838) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942040) (lf 8855392024062220468288) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227943) (lf 97867943788586) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 9002776810074652622884) (lf 13221666949)) (node (lf 59926403964965) (lf 756691608480841758) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802504260) (lf 9371765736944066543656) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15772246187) (lf 1044951123838697520) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593105863866925062) (lf 1008895936929988632) (lf 1153035864956862502) (lf 9961593105863866925062)) (node (lf 3959873587) (lf 1080969473349779520) (lf 3959873587) (lf 3959873587)) (node (lf 696403) (lf 100059450884142) (lf 696403) (lf 696403)) (node (lf 9445818464107210014928) (lf 1153018270757289992) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84122774184073) (lf 1008900885470511148) (lf 8707691962986127622194) (lf 84122774184073)) (node (lf 11584834533905444192282) (lf 8855256894083166552088) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 614427) (lf 8855364996966898057270) (lf 614427) (lf 614427)) (node (lf 14093884496544902529118) (lf 9002776801278559600660) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100616656707719) (lf 900825489529700416) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 1008893184392413214) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8855446071655795523656) (lf 1925315) (lf 1925315)) (node (lf 3522869) (lf 127555160834096) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 9002812838871671652388) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 864783497096069160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929432590) (lf 94561892679724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 129756533588076) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026940559) (lf 864780749256523806) (lf 1153022671085568042) (lf 14026940559)) (node (lf 1387139474911428628) (lf 1144027564714475598) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 9003002017000365523092) (lf 139646432919598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 96766553096206) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3959644179) (lf 113262784528430) (lf 1098981675520393272) (lf 3959644179)) (node (lf 69823350956063) (lf 9371810764144247308312) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 1008916274136809530) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 1098981673104474132) (lf 17249067233) (lf 17249067233))) (node (node (lf 31338833174537) (lf 927851487487967304) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 1144001175226892318) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 9371954912317672259668) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 114361557975096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261177481) (lf 107215269789760) (lf 9003074047650059616292) (lf 110512261177481)) (node (lf 61027123585039) (lf 100065222246446) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 900814488306401324) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374734) (lf 140753864745076) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5704458261) (lf 92369915854888) (lf 846777896827027504) (lf 5704458261)) (node (lf 101717107859607) (lf 756688303369289752) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 1008919572671741998) (lf 1728711) (lf 1728711)) (node (lf 17249001717) (lf 8781451897892126474254) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551960965571011592206) (lf 918841538581725238) (lf 140751448539216) (lf 10551960965571011592206)) (node (lf 139650863194294) (lf 8265096191712208519192) (lf 139650863194294) (lf 139650863194294)) (node (lf 778319) (lf 7527172407557188288576) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217))) (node (node (lf 128104447402149) (lf 954876383787122766) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 9371864810638310735902) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 1540179) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490127) (lf 130854635290686) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p34293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7a2bdc6d3249a162c2c285890af6161c5c58c23184e307c2b387250e6a212c4268859182e0dac3a1866718254a4e28e8592a5231d04947c85510ae1f5c1c8524da49a0d22946c35f0b0649762b3923724be212c271884d103a164a926d25d1716160c9268c210aee149436988fb11fa49c460b8c230e4e05742b39287182a4a34613836b0e6a212c424884d10ae1e3440e885910261d0c3a0865d09e2138c27381870b1e150c05d845508ee10942388c1ea51b0cb437986db0a4a1d841bb871f0eaa1d642f9855d24914a1e0ae87270b06045c15f836306861f2c426878d030149769268c210db6149436988fb250e046c090812715fa0b1c60a831b250a30649388c1718460afc92e928d184e0d948ab83a722754a3615f876118264a2e1b09156a5131ba41ac925ea50f493461085250da6469c92e8c2324e20d2292ec34b0afa159c9428c1906ea0de460b8c15184e1c9c374925ca50b0e241a45283820e0404012527d8ad616142b9852b0b3a167c3af8c2724fa0d2c1ac835f250330545c5927f824e469a93ec75f184e48dc42888251016212c42688590b0212fc92f922f09c6307c2668495091e306c1e28c1ca4f7161493cc5730b3d49369268348a4ef470c39a5275909a212a930c519097e158c93052738b060d440ae8180a49b493460b87270ad612fc36992750a2614cc939524d982e1c9c2b584bf0da6162c2c28b8b1846493428a9273a4e62bf293ac56b182e12fc3699271184614549378b8b249a2bf4930c0ff24c149be9388c230a2a1c9c2b584bf24ea2bf419b811b029e03ec93752758a2a1c9c2b584bf24e703fc93752718ae61dac2cf526f89a249b6405882510a21cd2935c73524d3470c8d45267857e0d0a932c533066e494a403c843100d498e25f851524c3134430791a8a4bf1604392925da46e1d0492dc84b109a216292cc4d1026e1e16402884d0f09495e2c08725246e212c426878d10b249560c084f10e81494e08d814ea387470c42552518dde162430885c90e5a19ac3a9524d866e14cc3698c1724a2309c377924ca4a31c9c28a84bf0ace160c1b5873510962144426882510b2202c3a084d10dd203ec60a924f823e053a926cc170e4e057426485830b121d8438f85dd0dbe1cac3aa834b06ee305415f83430f9621343c691a4a4971c9c60b524989821b7431c85c8a48b0d5c9229247862e0e42922c5830fae1f6442b884d0f16212c8d585410e69490e3698734a48320943c8523f857e3f2291ec39124771e2c91cc8570fad48de39287348cb7161432d52358a4a1c6a919c5230aee1362918c575079a1362917c7670ebe3094613865f0e4a1d0a90dc0950c75482e37d87548bfb06742fe920a8603067491783010a2217f490d522f833a071c8e5c6f123953ace2de85c11d6508d60cf8095049608d2126c635012a093411a522d813a157a915c5bd0ca548a61d48348a44f14cc377871ca44b06848ee5223819e014c28852218be619ea90fc08f04e608b290ec6f30a5e189438e521b80b6072290cc1a10d960b1a3f3c8190fcd485e3cd8794a42b110c227855ea4270e7c15c4247848e08d2908c3bb09960f22907c5230a2148362ee8626a417016c0e551cb8bfa14428d0c03f23951c8636582c28e331c6427d87208f4f18bc32947738bc247ba3b8c7a70ee63ad22ecc771000d0f2e1dd85d909960f2a3c4c19b23411dee09d877b0f1106c60cd85e1036148260cd81b0a40f015c28843dd877a0f72902c05b0a21480e2f98626a403066c01c8259035547fe02a81c8a3fb07140e380130b6a08da416c5eb035b066c0d6479b908a1e6a3cfc19b008217b40d847738ee61e7a3bbc5a90eee20b28fdc65123f318c4319855ea3ef05dc2af41c38b9200940e185c9004a1bf48fac12906211e9642387a4a3e718d411951f18d6a194a0d9c19b001606ca8f7c19b03653aee0cd8ebaa3db0ef402085ed07b147ae0cd85e103591e8e42287a2a3d300541f3810f0a6210828f3c52323cb15dc26d51e3833606aa8f0c19b008217b40d751df8c7e027c11a51dd81ea476e36582c88c7718ec1194ebb85820b0c00685af0365196e2b785210b39195e32b85ad0cb53ad60cc804904e606ea06bc8570f15035606a801301ad3ace0b282c89d5b011c2f881ba9d473ab47518eb304d23ad2756cebb1d5a098c7524ebb84e2098475d51d98b0a14a4256859ca3af031420851d58d7a0ae28e9c585098214842884e9f83ba074474f51d18b0a14ac3b3859ea39f1614247842908dd10460b18188880b10442028510a39b18f4119442382d6009220ec42309f210728e5c3bd09aa17a41ee51c9833617b40d946398c7218dc2af51c782ca059c01251c58a62054a307c81d0c1b213440245a58c1e169430651c3909a20728e0cf7904163eea275c5410a7e13c427784eb0e821ffe32f885f08b21de63bc87fea37f13c42758740a37b161c1f18429091a11ba8ddc42908a146e636782c8a36f3a9475b81e11d791a0631d82368cff1a042da867ea36b1e2c42b8782a3670ccc8d8c53302a519a63a081558f22209442f414b82aa13f40a5462d8bde18b433451af862e0d3415f82eea35b0afc17051ab86ae46928d4c57d0a2a158c2c951a782c6062a8d2c1170301468e28e858e8127024c04b855ea34300f40d941a781ea0b1a0cac195034d) (ReplayFast.packedGroup 6 0x13f428985250a56469c6108c230696158c9598592a3470d648d15239a4722152937c58b183249bc57e927d234e049c19d527d8a3a0c541628c270af60d2c60b872907221f5c3ed87dd10ae210c41288550f0e208c8df813725b249f42b28c1ca4df30642c5831502360ccc8d38c15069623f61c882c5184e15ec3eb87dd10ae209442a8823254614dc96c45b582c6306418a82c5184e16d41a58c170e5249bc60a812725921bcc708858b0af61c5c28885f70c4223f2937c2c5184e468e94792a28b6b162c2da91a691fb38442c588fd0312144402b83ed0e43032452c45b5a006049c1ac8c14858b15ec37785b518321d8460b82c5183a49bc38d84f909fa14cc292852b0a5e2bf46108c231836158c970857d25a21c845c5815d022606048a991a2a5c3162423b848b08fe309460f842925ab19cc2364721a5a21c845c552d18b124b52937c5b51832305c3b086ef0b1215ec18a8337065a2bf460a926f0e2e13f4292852b1842308c07f92d117164b561bc87550aba062a968c11525a149be2bd82c5183a16d460c833715fa1c5493e832d182a045418a8c1724e249bc6118b8b25a30d8c970527d81f603fc968526f8b6a306460b87610dde16242bd88fb11fa0de496a8c210db249ba162c5b51832305c3b086ef0b1215ec9388c230aca304c162871b0e3213f42898533252e2bf4972857d02ba164440d885702260d9c93e52e38b124b8a162cc130b6a30649388c23182e1d8437785890af60c5419b832d15fa305408a8361058a1c5c27e8525184203fc97092e597164b8e1bc91a6858b16d460c927118460b1494bc489090a30943108c1a858b16d460c832d182a305c6098361066e2bf408a92711846147415f85650afa23ec47e82c5171605740c0859122a74a5c3c542c58ec21bbc2c48379234e1d543ac81210e5a1cac2f982c5259e454a970c51d0afa05748da8180a2a716241bc8163031a1d648a984650cf94b6e396872b0b911b46262872b0da14abe3c892af07254b469308c20a50303242375261898215d426d50bf8db24982807c4c109b516d685f875f18461d7452c86ef0af64a042da44d7879a135a2dac567184a4b441a592db0b5a16d460b872725b22074411884d104a212c3ee87370726191434b86950d16307480b900f094a189a96cc57d2352164c61085130a3a13042bb92d8a5b7305c1a5857d184a0e242c488fb0e4e4b6c60a92dd10ae1e2c96f8b8b23ae071460982b304620a447e18f9d04ea3e2296fc11724e54b762b3857d0fae206c42483930b2a1a5c39b52db869630941c488fb06f62e2c60982b3046205741488fc31f3a0e4c13c87dd2482060a968cc250b121d6c391872d182e4b442b3857d1ffe4b6c1c987d90fba2134412884b10461cdc3448594a5b71a2c3478ffd1ff6176c3295281a17e1d742c4874f184a0e2460982b305223ee41ad835525014b461a8834d2501494626084d6a17f42fc9645129904a208a85fc6ef0af64b4438b858925b61d4c2f9865d0eaa1c6c47d88fd0c42186433986a70d52306c9288c13183e131436882f3038e42fc2d18c22a17f0f8428d847f0afe159c2c990bf2252206c13588570ff2117a96dc6ef0af64b4438b88fb11fa1cac96792c987124b2296ccafd0212136a964c34925914b5e07a82c0a5ab13042c487550eb2152c396872b0be6135c2ef85c8a5a3296427e853315fa1494610852b25a2308a8dad1b5026d4b462c488fb2352206c4118857104a1e2c3ee92d525ae2e2c20891d706f64b4406081c5182608bc7cd82611f614b5e0899273182d4b562c48c17234e2e2c969c11324e54b461a58392811b0f9c288408b8116002404652cf8c324942966c4e50b254b2e15f9150a593309460c8c1305660a4488d52c781fe134292bc29107291c861b38c128af7495c61385890af6308c295875f24f115ee390834b24ae309c2bd92c718321d841d88c17065a30541b08c12a58f0e243909257184e15ec7fb870b0eba3f641c582b31f6d4b163938734a4970afc8a24721a4ae309c9258c190af6305c47d8fe906ee305415f87211f95492e9259257184e15ec36985670e6a3fdc7f4884b0e121d743a7884d1fde30947f987d90d1e0e4a961c66b0cde1722960c533029d4afe3308742a57b0c6c17752bb82a602440259282a4ab160492a529790ae206a93ec78b030149a62c58375024e062a92bcc1724ae30842b586d30e5249a439a52558b26206c42b878b10aa4952934c6d324ae308493e8c1924e249a4611524f8a66493a93ec56b246e212c426881d24fa46a46115257982e1b4c2928577257630641a9925d1846161494b859d02ae058c5c592570ada30742548a58a4bb160492e52bb982e15dc29284c10e5216042bd86d311f623f49388c230ace1cd4425884d103a4a4c57e929b02120cdc0b38165029e13640a5811d006a00928ebc12523ad4ae60b580c103114ade2b9817aa4b3146425f9258a56b46a4959c3912563208c957c8250fb94ab629786210e3d49c62c2852b24e14aae39291a925324aa640d92a790ae2152952c6210d8d4a8e2c086e906b21d02950c36f18254a7e40d91a8a53b0ecc38583aca53704240bd52998b021ba41b88740a4af0d7c92b52978b0a149494b927118314a5e2c285250af6167c0bd870b02122bf41928fd8a52b14e439a524d8676)) (q (ReplayFast.packedGroup 6 0x2e929a4c0a10049296609d8a590f0d4d1e2c383e30a214d1639e87250ede1cd431093438da61c729a0c2db05ba418a99fd2430e394cf63e5878ca6770f84213865f07fe4c2c22c4103829e054c0818c26a573162c95c533988161442630c2f118c112862c285710942167299bc5850a5e1d9c25585a2a66b045463953338ebe3252998c8510fef20943fb532f90162142062c0c1018a0092996c57d0b254cae257807d029a143421053298b06044c0c0532788fe4c1a992d2e702754c8e91c838ea6431f5c1c9531f90861fb298ed2e902654c6e3c388430fb60e4298cc4e324f94c5e08d807d02994c5642b858110aa1d02964c31d25914c4e42b885526231ca42c083650dd21d0292ad25509ca138c334530f8de60ccc38f52818b160f8c24c9280a61b0324646520b8b160dec905530b8ff21faa267c4bf099d4c263a0836918c14c1e1f083fea60b1bbc38d47758912122c2418c8b191246f46464007800e20643ba52938b064a4a31dc19f0c754c0e0898136a34b160c1b891a4a60302f463052d587c64b5297fc50d0299202e412880a8ff3215c3fc51f3853229ea09ec19f23e504ce09e84e502650bc61b782f0a5fb017c75146d18e2e1b4496752ef826e4b9c3ed44d78982135a96fc4c124614b6641387df072d4b261468355071920f641f883ca57f13f4950c50f0e354a6e146835d072946de84981f7236d1ec63f087b085e306dc17847af90ba20fc3d748fd8b0623f294bc351022648ee1c8923b24e54a4693a87d8a51f0dac334c5810cd149f62c09290a4d310a42af46b78afa159c39286b68617197c7f943098612143c18546698cd2060291ec109023e149c0a751e7a4720e4a8f2c07d2389309e0398069004930962c581630312475c06080e325060532611c4c123cd1f0e1a187c30f9721343e54c21897e0f142664c1f90ae1f0260ec57302c6162c08d852d234e10442cf839d07424aec0bd4c1b8aee4a6a60cc6f50df2172260ac357247a4b7a609c4c123c92e2e2a0929894b3210c52c4afd8b0a12ac294859a94b3207c2c947df8fc21f7a3ffc85d0ffb20fc3fe47918b060dc496446b78e824aa42c9457b89621682162d0d1074a098487a41ab8356308c9388c19058a309c2bd8b8b06be14ac93e92ee8af715ec60a86f30356308c93892ef0ece14ac2c282c5024e4bf4208457b858a309c0d58c2324e2306497783590ae614ac2c287fe83570b1461392ef03561da461287250af6159c96c881b10ae215435b8b8b18261e2e2c08373257d1c8616d81348d6f15ec0d5856725b2206c42b8855058a309c39292a1182a163e0b1926889ef146c245858e835730642c692ef058a309c2c0872117160d7c9478afd022606ac27b84f90a4a30848d4881b10ae1e2c42a8181030a150405d87430cba1dbc609866714b211cc60f41ab8e422e2c9478afd022614749778c19058a309c1af8791182a1bcc2c681ab0b0215ec38e876f0e4a159c35b86210d724b6460d881b103e215c421878b10aa1fb40c28741017613b452c860101de02bc02e8c1d252e0ffa97ac09300494a3e3908b8b18320b14613835f0f2230540d5924f01f604246108c178ac61b6493148fb80d202849414721858a309c2c0858b251e049c20891a70696305c609872911f6149461091a91036215c42a87430cce1c8460f48fb858a309c2c5928f024e305c39491a718260d2c20886f3183206ac2c0857b11f61c7497e861123fe159c18792d9057a206c4118857104a1f2442a87dd25ea0d0297ecc131832309c61282b30cc20a446fc8fc30a2211ac33f528f98324a3c60a52ef835615ec81292ef182a1bcc38d85250db23082977d2ff17164bf49388c23058a4bbc61352ffa5fa06ac0b19269182a4bfc57e831b1fcd4bfe97e816324d230540d5857b11f614cc08d871b029e1bb40848c17034e308415f86d922b549e62c2852b24f14bf697e8c1888e7127c23952fd83563f9c97e832515f94bf60d5857b0a661c6c379831718294bee379871aa5f31c9494c52a18b021ba495052f7878a4012964c72525924692966c7d70fba215c412878b10464b340c052f58e86099c1c95293a526044c41381810f271f843c952f39fb23fd416c8f74a5e315c4254859c83570b1461385810af606ac1968c150dd249c461187250ace4b6440d885710aa4a869508740a5df0dc43c852ed85de1f1642187c4a5d704dc974c81f25cf210c3c3522f8de21bb42e44791858a309c2c0857b245e4a6442a885f10ae209440d879125b214e48d252e58ae6403a970c72925be4b260aa9298a51f0b14613857b0e4a159c95192a925b123f691e81808b6b21344258736835730641628c270b6a2e2c1af81ab0e2623f4611927d8b0a15cc3ffc7ff0b3923f61628c2706be0c542c088fd15fa044c28e839124df1f5c3ee8857104a1e2c41181810a72164a917c2c5184e16042bd85410a6e46948a992d891fb0b14613835f062a0ccc47e8c14835730642da8b8b058a309c1af9003245e15ec81288fb05e63f5c16a82d31e4a3e1401e81aaa45f0cec60c82c5184e0c541998c150e4a468a2dacc19058a309c2c5927d0b6a49bc61185730b3a48bc8d38127182a0d643ff522f86961ffe52c84770ece30941628c270b0212748ec84a9183e306c60e922f07c2109c3ff527d8b160c541628c270b02) (ReplayFast.packedGroup 6 0x498e0288510a4930f4c92852298cae1914806521f824600928fec47d0c8a47ce21b84590ff21fc28f4c6db249147262bf935c8207149c0814ead8ace49aa74fc57d24dd215e2be92cc909b00248f448478a624caa178c6e905e121163ae92ce9087158c931483f8072472241bc317235920d624b92d490570a4c8f944738b0e11ca414c19f23f9091e0cf8246904b065c90f425584aa48a240cc1db1d3d1f860f18eac8307160c0c141b9832e06e22cbc57d0b2d06ee0cb81ba845b066411643c787760f1a1e4c3bb0791116e2bf845a89a312fc26844cd897e1332269c4bf09a516562be85948e8316043a041878b06061a0bfc58302fd06162c181848e8716043a1473f8b021cfa3a3c5810e8d11862bf846088bf15fc22f44598afe116222ec57f08b91f4e3f087d28f7f1f843df4543904a150a408c82510211fbe41287ee902b211c40a47e5908e1f923fac83f0fe91eb641f87ac89e7210c27947bb90861eea407c84d101d1fce42687f28f7321343dc47ab909a1eaa409c85710251f2642b87c88fab1f5441b48178faa20d23f4c7d50fd11df640c877c8bb321142ec45a9905616a240ac8290b51150e40b85429027204c2a1480f902a150a279c80f09e5204640884f2a51f1ca40ae928e837b065c0de44f78afa13da987c1170303160c0c052f18a3a16462be8590a5af08c42de822f249f006c16444d78a4615d426b523382c648c608d818a8e8b16043a251ab8b0646aa90ec58525e1486e299930ea3ff14c498b51df8666493a8edc1a125ad475e2609232879700b41e551cd866248728dcc19d23fd46ce0cf921aa34f162c8eb44118b16104252cc1a123b521560cf91cc909706848dc4681833e1a021edc3bd07b503e626380f8835f066c0d741cb833a072a0e6c19d039908be0cf822e8b4316142d0459f8b0a167a2cec5850b39166e2c2859a839306740e441c7833a071a0e2c19d0389137e26084de89b3130426c44dd89821372217c3c1085d0f5e1de83d687b30ef41ec446f8b0e11ba2d1c5850b450fb61df83ec846f067c11b4231833e08c2119c19f046511c62c3847088db161c23644758b0e11d23adc5890eb51d4e2c487528eaf16243ab42c983420b22163c1a1058d0b060d082c08587068416141a78342069a402c11f2365063e2c5818e8313162c0c4418b8b16062a0c6c58b03191d562c487548eb316243ac44a18a521282126c19f04991fb60cf91de8f8302a40508787804a4a0c08c814c82674d44649406d826601b22bdc5730b0a15ea099c57323a206ac6498b1514de14ac2b985850b3e4ccc2c085850b3a11dc97891d9093a322c6448c8d0a3e017c301933a80db04cc58a806d14dd06462c5819089b714bc9a2406d992206ac0368c8900be136c64983271fce14742be875d192a159c52c851d022213c408986b7174a1dd61a585938b16469a26dc05f0a3a15f424586030b2e207c42187ed0f0e0ffc2778327027501b60d5892b0a5e1dd431084af09b61c7c28586f30de2108420c8c7300da478419081cb20da45940eb90aa89b718842978c910a3a15f40d5875d192a159c3928593103a207c426884310961e1c3e08c8f098215dc19393612486136a3e0cc9103560c9c25f851d0afa159c2c9881d109a206c42b852f0f8231cc379934310091dd62978c9103561dd442a8c8f064e1304649851d0afa159c2c9881f10861e1c9b092311916195c322916890ab14740d591a9103e210c3c3832701fe2154411d335026d1dd66498c9103561dd464783270ede4d3c28e857d0ace164c40e881f109a210c3f987870ace15dc260852f0a3a04ec9b0805d09b648cc918870926ad1dd60d58823174a324464987750ede49fc63983211fbe129464593678cae4d963228fe29047324c648882326a312249a54823822606ac411832726a1208e8d4881f10861e1c649851d26ca06ac8d48823104a210442a81f703e21a84322934aa6cb06ac0898c7306424d7e07f8136a69f044c08a8ba524fe31ca1f2c58b23ae028406d802502421042099cc91269e159c18a8b150a3a15f40d58593103e210c3f6878706761bcc42a8c8f098215dc1f28c8900be04cc09d80fb09de13641e183fd090a29bc9a5c0af19150f966488b150a3a159c2be8593103e210c3c3881d109a1fcc9a7935f14de15dc26083150a3a4d8426d923124661c2c64583c307a20f9402e840702760444089934b0a210f9636d84af0c4215dc495892d26b61084646850507ce0f94213847b238e492421b86410d7d4d7e6488a6f192615dc260851d0ace15f42c9881f10861e1c40e884d0fe60c549b084db246248cc9af870b1916195c2079363891219148cc5361925624b407d810d020a04dc0888113174a162c8eb8c60a6bf15dc260856709b648c4919870d26af322c1e1935b09124d5a9aec17f0a7e116a9aad35b191a108420f84a507864d54645535b87c6126421053598cae4c3632290208eeb120c9868774a6af32349aac645084e10da9a9c015021d4d4628e877b23514d3e2928c8f162a0c5442a833a8ef71dec4134c61a572009242ac51d0afa46a407f881b103e215c42188550f0e04dc2788113174a49fc9a78c948f831f0408a86e918c149fe2c4837b24fd4d3e9848c7ca58f00bc0414805900a4b1a984c72926114d362bb817b021a04149a4534b8b16))) (q (q (ReplayFast.packedGroup 6 0x471c0bd51bb892246ea9e0c75d0dde1c7a9dfc339277b01ec0a553bb82364ae48d39282a7731bbc3a953b7815e29ba9dac6d909994ece3748c60a763187c2e453af885211d29d6c533067205429d5c5ed07b9213608d8410826701b46488133109a4ea603e8a6ea74f143c0a953a58ffa20829d1c11b02a54e7e23d936c909b323c2b18515109a4e7c9b4860d103a4e8c23b8590a747322c0368531191e158c28a862108420f8c646847b0b214e7e9cf84af14dd4e7e0368531029a14343108420909b01b4495892d094614c49cf86210202041c42692d4a7430d8c0ae930e8267323c648813314dd31f663e8730a73f053405a80a70f0f04743c35355a54e1fe4392865f0e7e13b422f4c2582363092099c133192601b403e85310ac614542c8881d0fe618349b480af029a052c64586570a1a19149aa870d0e221b648cf536981f64da29cec04f04414e6e1bd818aa7330dac994539789b24e5601d83d8a7274cbc39853918b020454374881110be1cfa9c7c57323a14e3622c87ff0e7d31f63938c7ca71703342085389812202e2036c06d14dd4e1e287818aa70b049c20843ffa63e0ffa3c2c0ff0f0a17fa9c1d31f07f94dd632f867f203917fe2b580ff26d107060e086fd0bfd4dae29186dd079e49429b4c6d909a14d9e0ae9374a6c3012c042535d8ffa1e3a046c05301194d4607f9258a69719843a153458a7a1cfa9a1c5410e81024e04980b8a34b035c9538b8b97164692999c5c9085619b4236530d813218ea984c3e308dd4b560538024a59f045418d813aa3930f8422d48158c0e2054418412f8bc6194a036c12f08ee472403692298a561d9c2d151c980da04bc8e48c8b1926121c644921f8ae647628eec129243d472603688418a564872404d2410309183e30784cc80db32442b3806d025e47246498623101232344208c89090a4d2a8e4c48b090632246468b1580fe2c52808d2a926592c56297862526b5210603f852f26b5202658a851d025e11dc036847f08f63224645807f26764d141e18c8f1012133c411c60d103a4cb2404c06d00fe04bc23b934526d51fee1e284cf086e1fd63fa88088ef3469c06f869b814202a480845a988be15f63ff8742895b133c306881d0b2112a63bc8840825f15f4411849d191a12c464984a9191612b40368b15125624b432b864523923c8434d8111022a044c6398ba506624ae42d4812f245201ac03a80e3004a03ce07981888d37324c322856d19120f8428f84270ff61d7c34d8c95026a197c9ae87828ff74c34649469b87c2109c3af8c950cbe11643fd87f90fe620e421b83f70d354726411857d096212a458a91c90b5204c40749228a39303ec2958b1501fe323c2b993430b3d40462088fdf82420092630c7250e81208e64891dd162a15f4967881f25ce1474411805d01c6404409a4823a6122c5428e892b125a3f7c647810d020a4b3c40f92e710464d8418d8c7318c22e948e4811302694726496892b021a041458a851d0afa15dc967881f25ce4d8418d8c7318c22e9403686f326a2206c3fc80d7025e4b548e48c891916324c29286572666191481083c307ee49443849014a393149424c8625239a323426a841f07be472296ac4a509264b52630d1a7024e3182967c51d0b2d3f7e58a851d00da158c7ef8591103a183426884cf0da60f0c9678c89078a4d2a98bc4fd08214c261a48f16a59f14bc3129369083d477664880fb00da4b3c647852523ba01d403f92f6a3bb03ec8ee52299916324c32b86451d214776292857709b215f405780eb262d4046088811308222e922d4cc8b26ce324a2bec57d0a5648742d18c8b0ece48a4649457da6123c742be8c8f0b522c54495810d0aee0c6c63986f320221b748f78f7b059647747e850118a4a0c5480892510e3a0b642ef91ef1ef54d462928623055a4d4438e530980da2c542d4813101f63a3c03f80750afa323c29292f78aee136480780af202717a41ec457d9922404c97b8563162a14742be806d125624b474785911e3a01ac03a881b103e4a9c9738135022213c408a811318e62e9495c8c7d004a03cc984818b06f63252809cc910ac62c5428e859100da017480992f7899216a40368b1502623a3c03a807f191202bc97b5381885211b29bfc0bb26fb0f8422f537b8cc6117a2d4d3790b514bde64583d725ed4de629593778ae616729bac72906c619a22d4c5a919214dce09080f8a6871c2c8075013903a1834267934326953f7e58a851d0ac603fc2c892e9104516a658a806d1fbe0cc463981150a3a159c2c8881f25ce04dc07d80ff191e15dc292900f0e16404a003c0070b514dc637d8754a6df177c1ec47858f0a04d28fac1bf23e94b5664492d519194d7e089935ea6db109c22c536ba59e323a9b4c50b0e394d763fc8458904701b458a83150662208a9abc03f07b14d4636e91ef04514d3e330836f0e894d161e6933aa6870f0c1e28c892677189420e53358e4a1e2a98bcb1519161594978881f25ce20743f9881b0ff214942bb851d00da0f0c98b8c8923da4ccc6498623093e08a4646831507c2109c9b08459086e403c32e86410e161b02999c56525e2207493a87f30c8a4cae21b853d0e6d4c5e292806d095e1894201935519254c06379871ca5ab0f848e4d30123914b3e07f8b14a59b0f8c20c526f806200d426c526b8252) (ReplayFast.packedGroup 6 0x123c2cd54a38072478a83fd0fd221a0b3c16682cb226e3d34a159052a07f40fc83f823d20a152861698f68a93f0b2c7c2549d847e3c82a4dc1e320513e9611583671f4952667ed82cb1eed525e10691e2a2834504a4b90f704764172a4bc23d047e410a8a0d0d32182090481c505fa0be098c1389088a0bf43d4130909c9e9f0c6482a4f2b9e9e3d4c82f82db1e553d4e16c82d71ea53d3e8a08f4f05ba4152a4ac5e7035932462fd8c90a92715bc290859ea92328ec2448a32a91f14d42c8548d8eae1d6437c92daa91702a48d380c5073251baa44c5650b21521e2b284890b21521606680cb0049520e0ce819b0445520601e804109b151fe2dc85bf0cf951f62bb9250a8f719cc24f86c4a7cf4f9c996511d8cc24472a3cc53d08b11fde213865f087a1fdc39f547785861b3c3668754a8eb1434092846f085a009296fc52325bd51ce132826f1f5951c601b803b09b10316a2980c4a8df471c9a640c5818a108ea29818f031a0494211546d98321d62a35c5770b26514c0b184fd024a063426c80910076009203ac07500d60092a0cc039283151a604880d2a8cf147499643e5819203bc05483e4a8cb01fc077546382c615e40bd546189064c52a2fc0c10d0151763949314a8b713f4286841e818f0fac063846ea8b33f2c78b82d11ee9454e8a992f0a8af1ba435b48238ac6208a9a4c0a92691515637482eea6e705a49b954538242164aa28c16302f5513e030877d1065513623284b8a89711eca24c42708b9496607f92589fbf04947ef54478eca4e1c2cf92d189f613f496853878a9a152c1bc9387288b0de43aa54078ae2501aa21c6450e4e1cda9f8c0ff27e105960b2842f0abd51060b282c0a6bb4d740c3543f82ca05ea3fac569078a1fd22a1c54310a149662b59258a4db49b426847bd89a21ef4170543d857e50caa1dc5190ad61b642ff9439900e213c96254378c961cdaa1ac7bd235950ce1b0822b21a150c627e859ea85f08ec12090e4a85b08fc88a535380124d4aa15c03d285317ac8f75427a8465096a12837306d22f12a12cbb506d632faa11d42106ca0dc45db542186da0d841b78bdea7ff4ffc09b51b5822646d499452a98a6e4cb22fbc745255216422fac5f70bea1442a0fc56309a1507615f8a9ea30b46148a882d320f1506ea058ff4a62b4c542c854198bce096c8f754178b1616241c35415822a04daa09c0f5021d50461d08ff6899f0f14267532fa65e48daa07d1290b21503636581a6a7e315ac9f8540ba8163f2a2d0c49b0b41502e1698f74a81300dc08747bd90161ef2a03c4a70b411ece98886e906ca4bb442d47a58f4a1ecaa02c357022e500e74f8390a3af0204197811f23890f461e8810d23ad500619686f327b94c5698a881aa7ff4b9c40f91a8a7fb14bc3108418a7e3045436c93f0a7f749d43c653f98016021297dc32d25f51fee28b87faa7ef49d439a53f58cc21d129f9c48b1941190e3218006a6bb4d7422f53f1863649629f7c72906d21d029f6c13502760b341a153eb81fe4fa618d8136a7cf469440d53e58036003405c53e3806a0f729f0c3c10abd4f7e64a8c70a7bb1da495653b78ac616429ccc67308d94e5e36c92c48be717cc96d5367865a1d543ac8c8b26ab1c7c396872b24ab17cc2ee85c897170da49a54753a5b61d4a3e3c7c70f8a490442d8b8aa3b32c4c64ac15d06d61ca492a4c938bce323e01c91ee991b178c31785c899171d849824c898c4a1c7a63ec37725b61d5233bc15d273119d60f3910c89a7188c38c41338cee19d42e4406d80da134c084813298e705ac0658188925b197c39292a726aa1d0c05d834b031d04ce036813309a624b42b7852d09b2403c2f4859f0cb64e5c2078ba58e16052a537c3ed0a2124b6036813309a615bc296865b088a1362269c06d026614b4269927a9257045c9b344d380da04cc29684d3174a15cc495892d0b3a309453744d3a76e322c6478c7301f604cc2b986d90ad231f426983c5191131f603681330a5a15cc2ce8c7d0c8a324c2588a6e98fb201c4278c7c98e7323c099857318e6145c644cc95191131ce03681330a5a15cc2ce8477191e1b649db8c8b0ad231cc64684950936322464983c50c8a1fd626687f5087d31ce0998573191e4edc6458569084e31ca64ac13323b229ba639c06d026614b42ce847723a2477c3af8c9318e6325432292f9087a1fde3fb885ea7af1c9c40944f3822e4be437484f310b54ea61a187d38fa6214a1eac75f260904ce0368133125624b41ea93a90a4e04242bb93d709b2403c2f483390296053c03b811925aa0f6297bd12926590f5603681330a4e04242bb93a907aa052c0a7926f25ee047404343d5a75204cc03685770a4e042480784c107aa4f740a192f7010e0144380870b1c26144297bc1090a4e4bda1eac577201e13642f483d5272d4ea6099806d0a4e04242bb84d907a24ea49eec13300da149c084892b125a053408e91c70692306a9edc11f02a54f661f1846ca7af01bc08e814ca7ab14f421e53d390a24f468948594a75b01bc08e93aca79f01f40a553cd884e204a9e5c03b07ad4f26287814ea78f0f849b653c58a66188c19c871ea76b158c28a8485078a12b2411c82309a14da62b1851526d1324602a81cc826704cc6448c91191e158c28a93b7191612141e28591103a18349da53c38af2)) (q (ReplayFast.packedGroup 6 0x4c2224ac529092a1672ab5c6450c962ec2a32c4af28c955a624e859d09f213f4237953d8ab60622267c569099d03c609280f1004953c61a6835317a1496636c9258a88715b4a2147858a321e12756c6d91d59538e19a953ca9c30d64a7154cba9e253829a7c6e9269d53260f394c8a85b0b6ca65440b89f2102a7a9c2cb1ea5509611d942ca847509439e9422aab31624aac43418bd20d02ab3c7252545166e2b8859aa92f00cca4b5565813208ba9cdc127273517fe28c85fe906b162441a55638d9a16f42db867d0d9e1d6a256c5150ac612b29aac52126a951e632f94790e8555161a187d10f96490442c95448d4313dc2458821107a1a8237cc6f90dea4b6c9618756a41f1304907556188fe0f8422c51f3884e47ca8fec4270ada47f2aaec11b02a64ae461354c1884e5302aacc4c3077e14cc3778510a77b1ca48684e778a3a14645074e25877a417c2e185b90b621b7c2998e25279e4ef473b814f0c4e143c38e52a18ed20eda73bc5330ed24a82727c2bf1e55389600883c10b7e170c26180230b620b24aac823923de0cdc2998c8b0e5e02bc32c955d02da05d42af95551c9e38941698e76aabf01ec313555d8782130c1578769076e1c6c0b781770a0e157a936c6d924d9503ea078850aab303ec1de905f2aba02b449e89290e4e1b64aac555d815a533c07d83bd20be24f449489412ab7158c28a94398db250e426855598ad61cd4428880b09a214543b58940aaaf1494a3e5555aaaa19143258944aaab27e432389348fef1ba4322847d0fed417e2bb905eaaa714842b79250aa9b0f042df83bf0b721274aa652a1a5424b02aa8c3370dde1d84a66554f894a54da8c8c72f0abd322e19b85331915463e8c791230d164642aa6c67b08d9552e7958f5905963ccaaa4c67b08e954c617d88189d2f198c32f896e90333a5ca9888192066079c7575547877a0efc298841eaa8b0574aa1c36b2a831d04a9fc4f1030154f61558623044d54ee15583b6a1b7441c86d82412185441e11d823f220d407680e825eaa4b1beca925539aa7211ec24289deaa7327bc23f89daa0bf149c82f5537877a0efc03e8531083554d624f9532a97314c4a5c553387820efc9cc55319d2e3af482681d521254ff61de83bf27f954be10791eaaa5b1494a95c57709b154a629284d8aa4f14cc26183bf0de6549608f8510aa470cdc96055219e260b4c7854f4f857e3d3aa8fd1ef053a4822a8ec9c5078a2732a8dc9fd13da0f1450a4247812a091a061c0c3085a11baa8cc75d27714e4e2b5939309a14ec624b92cca6ab15bc26c434189aa0f6a19fc3410a820cfa39dc61727610f56295875f0dde0f543ac93550ea91cce39985370e75545e323869ca99f15cca674e3b8a6e15049494e3586e20dac6384e1f9c76387c71a55158012004c05c55138b7e08caa88c81d276d535655983631545509e2c4858b284e5354a88942106ce3472a88c5890b165354a10942717a11f861b38bb2832f065c3f0550f833e08cc2df80249c3f08ec70f550d8aca32526fdcdfb1be5542e04a822e9bf737ec11d8df6aa134b648d455079be6382c1208dfaaa0b17e40e341b9a42e06e2a81c917122a309aa80c15d265153fe311876ea9fb178410a8033035d53d610494f48f2f1df43cb4af196962bc49558b50a9f7295ca7cc35115655376a6e8beaa9ef0dac68754f58bf2013c0e554f38c5608b2a78c58b29b653c41b9836917a553c62c4858b17d60d9c6ac54ef8bf6071aa75c0550389536ea6d94eaa9db0dcc6ac54eb8b12162ca758cdf06be2edaa75c5890b160d441a98bc2a9ab16242c59427178653546674e418062021a719c04f039138be02781c49c47013c70cc5f90391385670c8e231c2a07a47194e2383ba07447114e199c3239040eb8e2e80c30114030492b8dd224aaa74c51b1b05539e2b38c94a9cb0d7c1ac83531789538e1b8836517a553862c4858b19a22ee41b58ceca9bf0e0c18654dd86c63562a6dc5890b160d741ad834f17bd536602381bca9af013c01254d586c6337a5c6cc2b18660dac5c654278b12162ca13468181321a029dbc515276d31362198c4ca9a71824a68c8170f41533e296859ea99b14cc38f54cb85ae41da181c36906e62e8a176c30305850bae17684f105d5532611d94c780520652a62c52d2439530e3338742a9830f8423f845aa97f198c241845ca97b27cc4f88024a27f0b5c1669042a0bb44fc16b82cd20b944fe83482d1227d52ee7928f8505ae3f9a205c50d08160532a5cc07d108e053430d850d07ba106a3fac5170fe952de2ed85e30e2d52d628d847f0b2152ce28d859697171ca45c5549b824e0dd40c750d18906197c270873f09c613b42c893a508b1138642e885f0ffa44a422c84e10b21430608485770a4e136480785e9015202bc05083d900fa427e3c3814ca10b146c2459314a03b025411b461f8c3e1c7201ac0350bbe10541ec5017a03a3f0c34a9016a0bf042426c4269833e06740d0905f21a2421413490c09d4b0abc1d94e9984e2253a74bce9903d207740fa8e969d333a640f781d71d493a66a4d8e989d8319cc25a86c69d4f3b040f781d71d4d3b0684f81d51d8152c60188088a95f0374075846ea95b443c837824122dd52aea5394a913d212244ed54a9891612144fc54a79432279c2408a00a94b248c15f89268b37) (q (ReplayFast.packedGroup 6 0x5b068e3855ead7b5af455a56bf823e0cbca6f56bd89162afab5dc567246d5ae69358086ad6f10a423856b5a3861cdab59c563099959761a8965cad631c9cb57c6470e6d49a62c39268ad5b1124221846cad57325451656a98fca20c2b53c3672525523e214848d27b11e3e3c780d70ffa206ca47845aad4b1bec1bb8758ad47206c9785399885212449cc538388fe4e0ca5a56a1a74a52d276aced520fa075485e52f58a06047497a569f8cce33aab4ec3e90a21571e2b295c6ad37069483655a78912569a9d3c4fb274d1be637c8754ad33122c2448d7ead2f08fc7d156959f0a07447cd5693878a2dfa1a0c03f0681562614b8392963f56245998289163d5a4642b8392ad1f122c2cb568d8bda0f6ab45d1b5260614e4ac6568989b2404c807539f87c252cc40d87f9273d5a1e97b87dcad0b0a641468cf4ad073a547c281d51f355a060d0819d062559761ab965ca9e30d7ca78567f86a20d7c6b1567d87163edab3dc0d724e559e626b8b46a8cb0ab4a325677807a56fab3ac35b24ad59ce1ad8cd2ace312749bb566f87c211e41fe566d8bca178c92844a989020f8405e866309514d7624083e1017a4d72b35c1a51ee559a61b19292868b05743938344accf11fc6e247d38ad649b21a2c3670456191c1a287d30e6d59962e08652a6bb0d9c331935ca6f70f849bd56138ad6584ab31d3f710b14a4e2b39292ab1f159cac7566180960092252c531094a1082b2fc5b1004959761ad8cbe87a70f4c26f5625ac4a2072aecc6452bb120ae415940914cd596e3238732acb301540675619886e586439852afa55e06029e3c479278d595e5148291147559561e6905eaca715ac962565190ae5932b27c7272b061cd2b26c2910725592e9589642ac93123c2ce5647842248029c1d383103d591605b8348ac87159c99644a98d3e12a422f564199b217fc592563f815a0d22b1ec7df07214cae2b6932aac773f1c74a81e71f0958e614c8396ac6f0a4454554f786e253dab1ad26f02a158ce82f83bd218158c61be8754aaef0f8c24c9576a86f15b4a1b562f8ada4b12b16c56d246d58ae1c087afa2ae3d8c168907a85031ebc1405629a58a4a441c84e6b9cd6157a972c52125c9589e276936cac4b49d439956238076106ab10c52128e2577ab0fc2b71f815876407878cac370d9c676561987861b4caa9561786e63342b0ac49d0cb5584e07f926cac2308ec83c560f8e4a1c9c6ac55af8ada56bab06d60d05220a5c635560d9a120a2465c4c31ac1a342414c8c30ac1b0a341488c56ac1730c414481aaac130e4447e96078fb215042da55ad8e4e15b4ad6560588fa02f4a245603ac0635541af8d7aac070d441b58da4ac03420c7b482d122b557fe1ad835119b557f6831913905a23d5a9d4d3a9258957eea2d814ca323170c2df83c1232157e61e0842d250555262dc83bf0b7e0f04aa455f79c66054aafac009017157ce23a86ab08dd57c604895ef8096033aaf6c31106121bdc16453ab866a0a741db404180824eaa3e3c7c706e20bbaaf5c28f211557a604880ceabcf16b42d7872eabcb03d416455e387d612daa15d42b23da554aaf0c1c5038e01648e555df8a424b948099354a41f103c93783d8813f027c11b43e787ce483a9b7c7ed0abd01ae03581bf043d10fe1a38656887710ec29a843e881b10349b7442f892a10ba319c5e50c661942596cb29092a2cb2aeec3470cae407aaedc76d054a0edaaecc64b1979575e364872ea9ab53541b583711525575602580829d233f8c79081311d21574e184831102460b22ae8c5b703915676110959d0451573e39387251af9573637d8758ab971c9c3928d7a84af095c32b55c98bc6179426f53d78b064f5aae3c42708f6199c2708744ab8b11eca4455c38bce47baae0c2af0ec60ed2adfc5eb241156deadb836b06e6336aadbd5b71af556f6a3b9156ab7715dc2af55b98b0e0f8c90755b786ce342aadac38707594e769ce8228ab670d9ca8055b1a3864b12ad6d5af045656b2ad7c727286d4e769ce80849d833b0436055abab562acaad6c7d3068956aea808367152156a69dd91feab4f11ec6cc40f182c603c42c955a581921042078c18d012203c2ad1c7252629568601783ad0622039c101804f010d183e24283c50c1e1642acfd181074245baacec04f0399566eab687c0ab33121456555978da650c62939430ab2b0f9cabb559384560d12ac8c56528cd563e981958da5d2519aac5d26f029956261488297161d4a3e089928ea9e30d5c1a88d1ca9cb5394a788bdeab0f0e3c9488732ab0b198ca2484a90d3951263319448ab074a441c955818012002c067540985320a5c0d553d58a6e4f528a5c105021a0092898c6450e6539d6a04817a9ce33914738868f1ce943ae8b790e5067a452a0b2c3bf09861442055c01b098e0592051c0a301560092864d05f0a4e404ca18478789fa1e1a81fd03f2192090411d90eaa19344c411f90c8aaff046407c557d89ea140c0a753c989f64f22abdc1a1033a0c3a280c501098a55e6164830ea5ff13e497f54f186a253c2abbc4210836177c1ee5575809600bc0435573891211f456d406790b21f2c1a14065897e15a4407400180ca000403353d782ba4f5aab8c11f00f60cbc0a9556f91ae2364012556d823a01c40a654318212304a984c18d031e1534a1845298932) (ReplayFast.packedGroup 6 0x2944b1b835b151558debd18ae1155a05742b3885707220e4c1918a632e5a58dc57157a38ebe533abb8c53302c648cc9cd834b155a2a7454582bf062e5dc419c8a6325934b240db87d7183e0baabb8d77124a55e3e2969376af175e2cbc757a1a68a206abc7caad15c21c94bc792dc9d3f1f5c74f8857254e4d0e2719342af3f0dfc919579d824e164abcdc11d00e24712bccc58f14a15e5e2c78a9ca3470c7c8d15795a4724c42bc9d18120f208fc873579182221dd2bc7d2a72f1b2e2c54556d1864a1474b688390af170d7454553838a360f849c155df8ade49bcaef567d9fd259f47ec47718ee22092bc4c6ef0eb15e1e3a7867eaf0b17e4313852f0e061ea4182920503915e0e2fc91b8af033c5c7fa82db1fb15dfe21983f5078d5df676c8f7704ee3db28a7c2d105aa3e0a83bce071c0a1442180c2ff06011ea62fe81cb00b21442116c22d1e5e41dc16a9056845b08b47a882d31ebd08b616e82d1229d06ee3d087a903760014116577b824e55a42ae8190aef30c7c6315415863e505260cc67318321d4a2d0c76d0b4150e62b59438ab0b19141489584aeef012ca3444398fe610e2bbac11b02a65574071977382d20622bb8d1db1f91153624e854caedf0574957520fa862417c2f481090aee149c0a5920f0cb54fde29c93f68f8f1ba43e3576daeda0b5c1689142aedb3d6c1658f5483cf07540f39096aed73c941688fd6a83b50745575769a0f23d841689150aecf17a49ca5765951e0a64541573f802a006c069573b8582476c07b814c883f1e7c90485e1083d582eb9d973e8527582c146829318d55d8e4289129276d5d860db90baaebf046c971565f8336597c904558b8a4e042cac5575d8d960b0a21cc3c508715d6e7e1874f1f8d5d6608d92b9031203bc0b48c26aeaf057408b8363030d5d562e78197078e1f943ce57539eea08ec7d155ef81b6024404180252bde05a4abf56f7a29e41dc165915ea28f0afc8a356c18296054c08385030a120474b60551f83365bdca8f53e18b16058c9f05099863206dc15f90989e9f06947a756ed857e069482b4c6798ce0e1a728d6ed1ca14d163fc92a726895d461af87250e860554994574f864a4962ba6c32b24794d9e1bb86fb0ec214949b3574ba46651441cc9252ac4f4a9c3fc86672c4e1cfaba4c52b0b455d1e299871aae8b54a436f5743806606c2ba0c08906761bcc389926a8093012413581baa0cf411483381dd20595cfe7b78f7303e63df2796cf2d05aa41aab9ec16303195ceeb9d81e903ca3f82b9dcfbf03da3ed2b9ccf831e16132c7bc5737a39629ba31ec63d04611b2636495e70dbd4b3624692cc9ed33da48b582d721055cce2609732ae6b4d1cadc9733898a1b7a9fac35d27e9495e1aa9256aad31bec3ad534588be117427693448a9b0324ab485490a9a11bc3ffc50d031113be0c2818309de13c429f854108c21ffc3a3553b801a002c12482330b7a0b22a04c3f7078d051e02980570a22051c2929352a7a34f449a75375866a54ea806c3372999319e19b8533023e20148ef86f324364bec912821b1c460c3a632d1e72acd318e1a68390962b31941c4973118da195c3229375201a121c23e8c6318ce2c5415994091f815cc62589228a6eb31b4632864518de29a424e937518cd5cbe295875f0b3d5cb6377875d27895cae2b597298db25c9e93684e324bd5c961af9723864a0e429acc6850a561d7c2cf857126b23192b86c35f2e195c864ba861d823e1bcc30e571f862e0e3230ec3332af5185630e861525b55c3695380d72e1935c66b8836b06a2366a6b8cd5106be35c2b8ecd590cbe355ab59c5670b2955d62b396b0a4931b742929248aadb0c9494b544988fa5122a78d4f129c9507e28a941e8c671454b594441888218ca267c517099d536e06d9574a99714c4ab6463fa9b6532a04fc63f013d540e03d9502a8df02a4a375475824251d2279c58109e531f637d8c7cab63159cad89642ae371b2c36f57198ace5ad2b8bc7212589550e0ae92a701ae1ca4aa1571586be197ca9f571386ae0d7c6a25711a352206c06b91ab0a823ab28d2d1a52df55c3e30c871cae1b060c0c28541237d5c2e18b9404ae1323f41c893f78a824fdc3ec57078c461c7aa9fc0d7254e1d0c3a285412a7d4aa62f586de9d3f0d7c3eb87dd1d3e4a9c89492a9237d5c163929703862e468a350c6030d415c061e19556adff1b64b2d56fd8ace145493656fb90361652b7cc0230022043ab7bc0110b915bd639d82288f1317843c456f3a5d204d2b78c5e30dbd0f4ea1483d323dd5bbe39287368e431c8409d56e986e65ba2b76c4c7098a0b1ab75c75d0dde4c1438b862306755b2e05e96caadd31c94a61880910be1394894964290132024a6156e78da64a32b72c51d063e5012404c85f017a2022b71c7250e855b763c192e701ae207cb6e432186420bc2b70c3730cc238ec3a1885f2dbf44a492096dda8ce14e499453e78a3a044c1b886e927ce38ec29c866889b7136c95652618a4a4982ac7c51d2b1d4f469e8885eadb71c2411456d986e6530ab6bc019003e0efc067846eadab044c0c256d38a3a590ab13c47b2c4d5b469588596ad9f12249ea56cdab66255230dc15d1ab1184e30d8612ad970d6c0c256c986ce343a309c6130b914f8626193e0ad8f0a241c956c58ace1cdab61c55724d5))))) (q (q (q (ReplayFast.packedGroup 6 0x49c46a3851d2c86206c06b8d1b2b66333234dc98f131a1a6cbe680f128d51a6e34d8aa09a7f14bc9a3469b931a469c4c792711a8e0de46a597d11a72346c3948ccd0696298c69f80c90d35298e2b2847b14c55f460578aa0af9f03ecb7e57cbaf962a82be6cd4324e2351c28a9643103a49d42b593971a355f2e4c6898f2f930cdcbe3c533014202a43c38069184e4a0cbe2c11925811e1e3c38152af870da433387290e8d10862978420af83119433f57bfaf7e0d9c1b48b9caf7f2e441b98c44a81306840ce8308904b173ca0445a78f361e8c75a85a710493b56bdf903103c63b52bdfc1a303de3b52bdac6612f6a59d2bdec575079a114235fc8450d7d53fe91a94ff0e395eee37983330a66486c38d85dd2e35471604091c485070a3c3318282a71704749c556c7869e5b1a98ed31d26595ee600b801d01a55dc61b197709c83047c1888153029e013c72057b182360622bd4c68b0e655e9e07d87d2af330574bb8565d97ba0afc5e74e4582ba20ae36c9770852b20ac0368a5f052a2afa5e2c6871c89026e04d80d2976b5974bcc8bc5069e2ed2bccc34d06aa2edaa92c5892a495e5e0b188e111be471abc6c11d24c55e2e16a8fb2af0b33445dc836319815ae619e827105d232fab53c11f02360df297ac11925e94d6635e82b698d719843338cae962b31ac58a852b243a29a22b8c57123a12c569c78b1498db1d9ca674b1598da4d6458a9649a4e201b258acb1514d150be402811f06664b0401886f30a5a1614b98876723a24f1499b85472d710f6e29283daa84b03740c45075a0ea50bca1290c4a0eb411c83a823d207903ce064949a81c3046c0a9955d01c203cab1bc375058d457e0f581df205d3d5e8af8f56a6834d0416782d920ad4d0683182d32271457e9a0915ea7b319b49ec534ba01a177464552bb80d201f40a18a6e8b9b009c2e683f709960f2490bd6a90c15458e01494d9242e065272ac24f292d0c0618095e098fb1fe4953936d09da1cfa633c32d0de60c32572c64b0c8a32d2571c17b01e300dc0784ae18a3a1ada55dc11f06192ab62b89648951716ac2fc8a518dbe1c720e0c1c124e22aea51bd25b2885221e42c87cb223d1ece28d84852b5e0f568e1948883ff2ab40e08abb0f660cb46338ae307aa31f45728a8b06d22e2c42c81ff0f964d2a442c72902ba0dacaa243d598ce2b8c3d98aad03822aec51b8a8b07aa0d2c1ba837714a22b94bd396df10be2e2a1eaca8b146e070455d832d110e221472a83d515c2163c5288e5782ba5a9a72acae31516070455d8ae52f4e0da451b81c115762e2c42f858f2dbe2942633c7b303822aecbcc8a8b03822aec3b487b30de60cb4556815d06ce319c51b811f2e8e40349e286110c321b7c365830f0392013c4024c6783822aec94997a6953b1ca41b280668f671ecc54e916314a12a763d98a9d155a0d8c0ae8aad03822aec63e8ae514ef1ca403347b3955a1ecc528928715391ece54e8a37022a0c6c55682bf14ee1ecc5724a77955a2a740b181c115760afc971837902425cf41608761270e39d41a38a772aca50cc54541ff955a458c52883670e4e05740e08abb18fa14cc9388ae515c2159c0338a9d023e07fc42c8ad115c658dc633917483ff1bcc39387cb24ea0d0c91b82bd05a60b3c369830d061e418c8b08e551cae1c740ff85e10ed25e12033c2bf00ce4c428b1c1c11576221c442811b08220cdc29992bb2581319e63383b6a177399caf090baa23f1c9cac95101a202447c1cd83992219447e8809163074a447a880c3a7073a0ea4880563783821da455d534b83822aec1a38aad14ee1c9cac9822b02ba0cfc52882bf2f2d2b46392934a958f216442d88610f961f143ef833f2f1a0baa531c667084e1384a6141c183822b945458ad115c25ea451b9637153a0ccc5688ae103822b94545835d24ba1b4cbd48a372f162b8c2b386f30a661c74311862114c62b1c146851b2f5b5a1c1c952f789c64bdabd4c35d2e47159cb5fc51d265a209c3ef9722ac6f5eb40e0ca8b03822b8c1488ad115c25ea451b92d98a3a0c9496c964283832b440e08a510eba2ab4b1b920b0aba4e6a773c4ed08c12b661a78390838305f40e0875d0ce62a2c06a8ad9017a3b9a568d6bf15ca2b44bd48a3695a32ab4568956d14a15afe556873d2f621bcc3938ad114a20d440ae83892a8a550c15e87d707225c941918a372d7e298abdad53f0fad5e36130838e95a32b44556537d80b60722568d7b515ca5ec4093852b24f21d9c571978d10b2217493a87fd28862b442b984110b3a128405d8477091e2a2c5638ad90cc24df2bdbc209010d5ed693f97b483835464556854b03825cbcb1b41c183821d74556978906962214443884506f6486c5288a3702265dba0e0c75d2a32221444388450dde0a1436097b515160a341448a6314ee0cc4326871f25b613e40e057b5af622ab2422c8450e565462bd8ca9d069a5ed457293b310c21f7cbd857b5ac6e5ece2b9972eaf632a74bd7c31718c558de54e8ae12ef258dc51b57798ace1474b439778ac6f2a74b1b97adae0a2b92bd5c291069e0e4abd4cc7d2c6e2aeabd2c3232c7131f644388852aa21d8464585dd2f4a2a7463e85b70dbd5e96baf8a51155a322cbd297a7a4e22b82bd2c56706c605743699770a7531c9c9d457718e4e0afc9d45637aee2) (ReplayFast.packedGroup 6 0x182c01c809101ba20c405c87e5293900060d1806108961e740e7820f0baa08e476c8f6b01ba0804bf68001078e1f9c41986090d0a3e141d482b68003175432481730c123c2c41981310efa0002030c1cf0bca083c2ea83bb009206640d1808f1d6a084c417883110661f943be83c900c21e7402280630bb203f474281f91d0f05cc7854e8582e63c32030c1cf009208f40d18f6f1f1207f40308e888427073c10947e387524d623cec79d1d0a07e4741479d840608347b545e58baa1e74bf387a08897073c2f2844b041e1754024823d034608e43b98df70fc610c490b83c69bef08e47b7803304222096a148fb502e63f1416d8f108bcb073c10785d5009208f40d1823904e609d413885a50ee6209430488310fca0f1c21884330fc617940748fbc904b1a143498825041a3ddc7bd8f8501ce0e6c9ac48259dbe3f0c7dc8fbd2eb65f023f1c20d1db200bc07393888ee708e47418e89041600e4745942902e63a4c16d8e808b4b011ca2782138baa182a107c5d5009208f40d182391eea3edc01c8213039e083410781f91d1a3fbc7c7802b07ee17c422582731dc2024406e80b90862485c412444b8be20fdc01585d52eaa065c32494d28427068c1e98f74837b08e48f140499f4616947d0844b1f4e01240d18f6d04725fac0de821104163a1c109978a837b3ebc2ea83ef23c606b4006803d006616bc2f08f0f1d0e3ea43b987e30f3606f22d2c1a31eda08e42d297eb1f5e478c01e82db1e1d16967d181cf08963e9c0d18f6d04721694bf5952f1caa07e47d78fa91d0e3e1c2f885cd2f1516960d18f6d08963e9c2ea804907de073c11c8f9d007250a47d78c8f0bc23ea434a85a510621f94bc58773805a4842225c1a31eda0f2e11c883e8093068c7b680490896082c7d197eb1f5e05cc1e5444b83463db41e9c239294506f616a8f9f058e0b8c17a8f87008e17c40f181bc879747e4787404983463db411c803923c63e8c0b9823903463db401c80491d0e3c3c1098fa723da5a3422583d2842708e40d18f6d00723e74a148faf0ba60f2c3f38833042647e2303c5e1191d084e0e781fb04263e1c7d485f107ee1a5430443cb804e08e40d18f6d007250a47d785d324220fdc3b98fa88093068c7b68641047200cca7e8fa90b96525c7ce86951f4650a47d797f7039e07f47c385f10c0e20bc418879b0fca012476e80db009637dc042943102e610c4b468f0f07963e9abfbc2390066478aa4bc1a31eda08e4a4b57f5874a5fce10b82b0afe301340a18082a93b10c41e341a3847e1904b4b949d03465e2aa4ec23f29395fbe07582b6a93b52747d7870b1f615276320969702e60b74a4e41a383460b5cbf6cf73047e3e82bf5c2392fd317ac64757e78fca205c1e386490c115276a4e8f0e984700ec1ec8c2307b95a5eb4b8ff0af1705cc78757398b7a1b7ab54c3a5056147e616d8fa09c135aa42d245e59bee08e47048dfb2f165ce4ba9817902e217948fc8658aea75d4c7db45e582f21792b9ccdf9047637c22f2c1730bca3c4411d8f0a8bcb178c2f28fc52b930b747b745e582e657242f285e304765ce40ff578b9c1237ec11c8df71bea3db47d1817302f205c478791f90cb2178c16e8fae9c1350646fbc2392f1637dc7058e091f5608ec7f88f7f02e605e401c8f21012602e4a14801b203e212c16a8fd29bef08e4120823d1eda37dc7d18df5007205cc0bc80b90126006ca14884b1f3e3c3c16a8faeaf1708e47ce8fc1047e3dbc7db80390172006c0b98f110072323ca1485af1f8a0b24bc557e585b63ed2bf1c07b10015f868d39348afbf149480757dd8e4e3ab2bedc5192c2554fe1af953e8cd343241eb44e989d2139c33451bf90b21e3439491bf24e5322629786f306623222becc02f01095f5e7ef8510a41b1bcc299921b241a1c6a990c35f2a864c82beac1090a4e0542400c533100116a633385a8af435e849db4ee78a7a3b9a400c33902a51b4637786d08f631ec440057d3ac8a518abe8c5770212149cba557cd836e3e6abe5c4110032007c069579182c6162caf7c4c3232139ce34586951ce5571e025802f2bdd5576379830eaa8b0d5c1b18d56a4db0a141d645a38a561dac2d14d1b9a361f5a907c65d0e8546d62788c60a2430cdc299955c9a970a341c64d478bea189a6a1c35d2b8d34e61e291209a5303fc8da4d1ba54e530a666c56b0a2e49b25e7c52b0b3926364c68d1a967f50c4385920e95b31c9c25f8543272d26363939545179e2b646a38ead1a861494666898d1a520c541928b3f0212494a666c98d1a522b646a387271d5a350c29285672a8a2f3c66692c50da650c46098b3f01f61474b21881f104e4b9c3ef81372f220e42666c98d1a52214442991290fbe590c1c8851d069648cc59f4ad9aa8a2f3c4c68d292f962cfc1928d3910a61f7c56c8ccc9a7315cc69c972f1a9534e64c68d292a8a2f3cbe58b3f064a15cc0b1872706a60e4493e87db09e2138c29592e72e9e04dc6a180fb182605ec3698349016e58bc69c57cb931a48ccbd1837eaa8b2634694872702fa05741a8956d167e5f2c6a397a31a960e04aa195450fae21241c882cf059a594c78c81091a855f2e4c68d292ada2cfc39385671d5a350ca1886d328d74b14424885101ae44a4939933d89ca590a550d33d223d263e0ae9292931b1a6c5e797cb167e)) (q (ReplayFast.packedGroup 6 0x3b762b3908486830cdc08d91e52a46403438c86ed0682417c36f4edb82365f8a75ac31f24ad3a4e14887d49d0f4c4442d87c506ca3a1a745d31110b61f14743c6e9193d3a1642e87fd278d3a0e935926f01053a060e9910495fb1bcc1988afc9c471bcc31183310e3d3826be090229bef0ddc37d832d0ec216943aa4cef90b61f1464fc115057e4af20fcc1f90672494a64cc32b27b5325eb4181aa991b4eeca914c7faa7e4a7a626c52d0eda49ea5d3c5332ae12bf629587672e0d29c62928c12908b0204400483ba9323f323f1c47d0c8a1c943f145438a86510a412c11b06fe062a3f3c56d0c8a1f8e213865f18fa1f9a3e1c7c30fc64e3c64f47e38f861f8c53847e98e4a0d4c3ea47e38f861f8c4208c968fc71f0c938806d0b1a19143f187e9174e153464c847d162a198c148869d107649d4a218c7e8fd31f8c3e186450ada1a14218865724e201b4810875f19424de423b849d1932109cb8a87e78fe210f23f1ca710f871f0c938921f0d0a128432b8a7300da16343f1829116291f8e32286852c3d1f568f387428f874cdc90f8a7a8f430c949af477f8a562bf42558621255a15bc38c850b0efd1e761bd95cc8f035204a14477f883210842f493e28ee74814b9b46f5861e0824711444b8ad6112a362c11f0d7348941874649823e57da308c6f10c221c7a305c6f10dda182a316c62d2206429c0e890648c5b18b482581d9206118b60e981e52121182e3638c8d0d89181e08a83208c0b307c8d745f386de0d9462f45ef8b6e1bf42f6c2c9061917969f98cbc8bb70c6c7e445d98dea0b0a095c019004604ac0b245d58db203fc2ff831b28691736292871e8b4b1bbc29786150e3d12d685481e92115112e28b84d08847457c75543cb8c1a507a1ddc2bf063244f2158c6ef2f1217cc3aa42138dde2114a66420f8b1253bcaf085552771083615f909b0586476c75d86cb1e6e40bc16e90b28417131c26085571ce907e608d841129b605320d1d453058242720ccc7c305d5065e0c7818d0a1e1574a2240fd838e53ac0e285b90012108a05fc34d249501269749414805b176c3518652800308e40d180011eea0d240d180011eea012411e81f91edd00060168001017e0f2c7ee8239007250a4804817305b63c6a05fc001047220fc7f5402d8002012411e81a3047200b47ba8feb1f6e082c8f0402d805a323c90085ed238100b607e85cb1ede3de401d820d017e3dec22280b902f205cc04b80911db200b41dd81cf04023dac2f88273032e1e8440b819907de182a0ccc3d720264b94b4484bd096a13e43578474817f083405f97f51d0502fe349820d074a172c1fc80bf1db2083c0cc8f6b05623e0410982b6856317bc304882f0f3609d40cb419984020662107c1cf03c606647b540bf80ba02ec0478045017d08362e580e701ba03ac7418ed91ef6023c0228693017f08347c0827908aa18b410780be841b3a0c76c83f9041a3dac10083a50566084e3568f84841b17c40f1860929a23ad207ec20d1efa03f47bc420f8faa1e0207ecf6f074a086410780fd0575083e2ef870d02e602bc611420d856220fc7dd4001809208f40d18239041e000410682130562181c7df42b184164802109cf6f1efa0e9410c80fd05650836000820f03460834bf68f7d04260f0c78582cd1ee20ac4219c2db1f050ac62ee86cb02f25d12109c173041d0836000820f03f605cc11c8039285240647f082db1e3d07ee11c860681fb1ae47c24001841e012411e81a3047200041fb83f302e603f4016c02d2402082c1088e88805b3dbc74183a5005a5fca0fbc52724a103f600083f7041e012411e81a301fa3c2c7408e551e2103f60d1804901fa000410783f307ee3dec11c823d1ede00b43f18f8481fb00041fb820f009208f4bf580fd2fca03f472a82db1d1503f67e28e551d2500b607380eb1d1d00061078049047a068c000802d24023dba016c001041e48040008601041e0f0c02481a3047203f47b581991db207ec01682792efa3e041cd94ef05620bec07380eb2fda3a0c7bd841d03ee3132016c601041a07242fd802c841b0f0c0048013009e02e40758f7b083a10cc677402d805a3e0410684331ef603ac10982b487770e9415d82138d7a3e12106c5d5078e17bc34387e7106618120fdc1a30472083c00080af056207e61d48f848333024406e96590562163ca7540fd834617c407e81991d06078c2d2419981fa068c0248001041e08e407381992d523dca0ccc02f0be218041e18239062a07842f28eb51db20244a6d804b2baa02e4298817324a64b3406840fd8346083c016c02d1d0d0006107804903460004015802d1d0e03f411e820d0ee503f611e8df71d1100061078049047a068c11c80010be203f47b78f89007207ec41240fd800217c410782390332068c024823d041e000407e85f10f3a01140e785d51ed60804bf681f90c960f1a0fcc7e90efe018c0988e8681fb17bc2f881cf0baa03f43ce81f91db23dac7c080dd00aa51a42328f7b0d263824bbf41f98be208e40ccc20b03f23e3401c94291f3205cc16d8f0c81fb17c411c8f6f1dbe3e240cd8039012201540fd94291f6a3f1416d82cf191e3c447d985b101ea0092000c1cf041e012411e81a3047200047b78df700721dcca148fc50b9a01860b98f108003018422581cf0baa08e400081f91db6) (q (ReplayFast.packedGroup 6 0x206c95395671306209c3ef881d0c1a17fcb9289ff11d2149462e49a79402269c67e88b91046272468088e92ef249fc4c14d0199fa22e4411956d139133f667e89831a02281c4119705139133f667e8a010b0a549a680ccfd2f46280267ec3bd20be27fc41189c909860efc2998cfd140e5564a92811b13065c444744cfd877a417c4ff8cfb8e4a3ab2595cf2b2a960b34168906a9223161429581649047208c4c18b2b13fe170c2d886df0db22444b7c8e0f2a4d244641189831222477c45c49df842a5d0a488c823130616c42e18b2b0dbe27fc36c832d077a004407f8f591eca0c9c48891cd13be0f144f78cfb1e6602dc8f74cfb9046260c1968b2b13fe1b642d885c30dbe03fc7ac802305923d4a411c82324e22802411cb2b13fe208c9f888b89047208c5038b2b0b8616c4665c6df1915208e59589ff0a2a332c45c86d92556208c47480fb24c9332e4ff8515198f03fc08a831b27fd3316b4b8f74991b1d841bc83b0989b0dbca2b4b2b934e49c450085251656281ca7388e9189a260c62ec6f312c131361de83651d16417c45c4b2b8046170c1648b230a4a1d8459592cb13052cae37787610b7e16e419683772d4a0ebc38f86a90cf92c8e1de857702e654a24b0c58b024e05924afc0fb23bd255e19b8e248a9f15542a78510905b146c99343e59b36198c67643bb86a235f2127c24f1059040e1f083c523f903f61a58ae080cf040c2b383bb06ea0de41a58067131a33746868e8b27662ccc42c97d124ea4e5c682406781fa0dd40338a7e841b159cbb1939680cf03f4540834b06f203f4081820d1452046c20897d10ace1c9c2999523066e03ec083810127465bf40258d0712c625840128067019614fc9de8cfc841b040c1bc834b07ca083466f43e58636040c28e837906961c9c74596131a0e0f941ce83991fcd040e9388102928b03ec497c11527d11db62b5892e8b4349d49cb43bb87761db42b985a08edb058c1dd876d128a062427e927a928b251407e973f07761db46268399292615cc73a494587761db4a0380fd0ae649ec2d084fd0822251404895f528d125161a395da88b70f841e284272cde4c2c22d4943a2525aca497d25b272d0eee1dd810292431b64a0f43bb877617ce3b48ff687cb058c1bc8cdf06ea333c2bb817b057e476c7e543bb87760dd465f837919be1ba41a5872515c22c9493297d101f65bf466c43bb86ea0eec0b9926487770e643b483bb07ca2c8c8ed85e5857e3f5a1f2c5670ed214748ed8fe72c863f5c40e82cf24ea4b121ddc3990ed20d1c7f38f2529760b3475d8fd68643590c2718c6082072a3407ec37901fa49c46858cdb06ea332c081834b1d15040e19080fd24e22cc207ec32106f20d2c1dd80fd164a2cd405780ad02062c3a07ec37901fa0eec66f831b234e0afc393896f12da14741ba96131a0e1494a45946f073a450c8ed975d182503f61dd834b2766217c89486e90e4a14742b3931508ee3a2c4a8894f015e03f41f28cd52b8a335a07ec2a9054603f21ddc32106ea2c8c28e8379199e32fc394894d1296159cb098cc9234e51bc05480af068e331462e83bb238656ba1ddc94d12961644ae284770bca331a190c11b06420cdca918e2527750c864a783751296068408d8edb066e14cc47f83210776054c07184108643046c8f2862d0be60c846798cff08f202bc67d43218c5a046c8f28321055e2484678848319e92486245847f1a010c8608d91e50c5a0c8449084772eb2036c8d8492192ae11fc4ae462d823656922f9c4770b450c864ac847f12bd03f6070832101fa06840cd88ff129e5bb40cd81a107323d3a190c37901c216c40088901035e0c840bc97908643254401185c32c6e5bb207ec0fd0236323207ec0a906f20d2c07080fd073a0e648f183210be62bfc18c969a8be70c6c745906d034a30aa190cb351866069418d906c81fb469c0b1837906960384057934d064203f466f43218dd2318442c860d2c82040e3748c6110b249d4ad78e8b165503f668385d51669038607080fd02060d2c1bc83208bcb56940649474820703f4081945312420314004892126910c8658a8b0f18de083628e945681fb040c0d582e3036e083407e8f9106421d841b78361190d0c860d5820d05c6040c07e97cc841b06ac070834b06f20c8418c820c86432c4c643811506420d063e2885b276508361bc8341035606dc17185e5041a42ac3b483a32bd632f2106c2e3073208322f2d1a703890d061a581ab036e4c4442d87c5057e0baa081c1ab01c20b8c1a08103036e247a1a0c761128e226c08a89272622216c3e28321123d040e0ce81a1294a428a070c1ab05c6046c07082af066e14cca91876902a601cc71781030bca4eec0cd8341123d17960d585b1124206bc1a0c1b7206a06c60f29096820706ac855910d03ba07448b281b120d9038608d92b90b160cdc29980e10b5616dc2dc85bb0de2448408184c70dbe17d438e40e182360b8c19b853302a638bc8f2975f2a4606ac1a094fd01c2189a1a0c11b05c60cdc29981531c5e01cc8f2975f2a4606ac8f1834101c316c42d9977501c2168c31685f30bca32ea1a0c11b066e4794baf95230a660b8c8ed83410ed617cc65d89471292321c2f29775077517ce08d91e50dd217cc392892f1282251476e8930925f046c8f286e927761c9449f8943125e) (ReplayFast.packedGroup 6 0xb8c29984a70b62548cbe583870e5e1b7c38e8507101e2054415c36306ca23e240ac88f1d2e45c2407c3c109861fa60b791f68f230ef482f83370b8616c43b486e38dbe1c62332c3b9026221fa068c3b9026221fc1dc853302ca129c2df84c3077e007c2dc80190cca21dca9295270de6317437180d1046e1a0c3da84bb0f22529c23f848315951ed604086252a8d1e467378de71c6e3a5c13c8a8e8dc71da49e2466587721992362c7612f11199643b83370b86008c2dc8019023e1bcc0e495788773059409884a712ae0ee2324c2d71f91151682a90f104764332255c769066e14cc37991df0c921b1497d43b993a20ef41dc89c52a9e270423f905f041a27321dcc9d1077a417c4e6847b0419059609884a70b7e16e42d8858502ca549c938887f298a5cc44e289d50ca21914bd185cf13b219e4470838106d6197c8c541658262059493885cf11c1059609884a702ca49c41dc41038cbe040a1dcc57f02ba109c45683b90f1a5b321dcc56d0e4e0ef493a8065139a554c0e0c6d32589059609881650a5649c490e887e82cb49c44e2413182ca14ac2c285450956057409884a703820ee4452812b0dde1e4446443b98a560ee445a921d10d50ee62df85b10862109c2b683b9118a19443f194430c8a2324424875f1cf24f5a1dcc86b06a205744118111002200643b3813b15fa12c44588899011211e4bb788fd03e23b5a0e0c165094e07042c29527077a533c82f97a30ece261c4c689930ad61f8c43b94c512fd07060b285450956129c332815d06a20ef482f86e307720702371d7a3298a29dc4fe46658e4e05742bf84270cca01943c691aa8ccb0ef4a67875f0ece417c2b68a150fc628420b2c5450956059409884a70afe230433284270ada05741de905f15b2283a332c16513ee02bc44545d38db24a222a2c1650262151446085cf8a56162c261857302c649ec3af91908b430c7414c838e8a8b162ca93819107125e7a255c4a702ca23c4098889718da23d400c801f0022008c2c295272ade0d341c485bf0b725e8c47c86790702197c7ff43b98ad620aa0b2c4a702ca12ac1dc44e986a62582255c7270ace13a41a8815d07fb215c255839109ca590c40d881d0f920ff2274c5a10e4e14cc1de80110046007c00c84e911f2206c1a9925d254e1b4c988956f2a4e15149288ead11d91686aac8111077e130c29995250022008c00f8019095655bc1a684e90ac3209c3ef924689d3159ca5a859511ca11dca9b886c8957159c393835102ba23f4939878d0f960ff693a8343059e4b121dcc1650262129c44b8567077252d41fe8594877305741a8881b01ae060c05e88a082cb04c425381650322162c1dc88a5024e3174500852f117a22c423f820c8773159c0c883b9117a12ac2d0881c895752d49db83fd916211dc24193fd11890ee61de85252aae15dc36984d901f64b1441b830b8f7e214a0b2c131094e16fc2e187270e5e0594464835327c215e445a8a63114105962b387270b1614cc08d81650616206c40e92a724ea244498883b9272e28521dcc3bd20bd0c2e8d4858b2a4e0ef482f89872e0a28520c8c11b2ab104ee25593fc82630644253813102760d4c393830b0772044c0ae88092526259a1dcc72706a623c428e83fd2c850c2e26181910b0a129c2b9919102ae04c409d87270afe0c2c213856d0fc60ee48e888f487730d4c8df84e9101d0c2e26181910b0a129c2b991910a5604c409d83bd0b7e16e4a1d956d11ce23b42b884d90cf223d40b7830a827755b447c41318b8606442df872f094e4f842b085730aee15e409d8a1d142a27f4bbc899318ba14bc4c189ed2a364ad49da8131270504ee25381910b8616fc39793e10aee15cc2bc87270276283c4fb91a31316317429789e707c20f1423c896706a61c9c25383bd0b7e007c2dc86670b521a0c11b87e904ca43a2194c4af27f904ee1a985c30b7e1cbc9f085770ae639dc2bc85610e4e0ee4b2197790d6e497440d881d104e13c437386e3254e49d43ef87432986258439b8391072619942e98329027621944bf87772b5e1ed414d413b904e1f7c1c8881f25ce4c7c1dc8c5d0a5e218c4ac895b027604c49da896287fb206c95394c311a904ee1f0847f105a04ec1fe85cf065220524c1c34f12dd2586394865f0e85244637086f313260d4c3a04191aada064448897b311e1244639383bd0ace1474b21881d24ea4b1436995572fb623b23ddc3bd078215e42284191894e50ec488927912221eec5078e770dde5de4b2189871036049c4b0920b06f61fe4297855d2b9a278c0c8865d08fe4dfa488c7bb0eba1d7c5088a0f1cee590c41387df2f56258a45cc3292c711eee29288b912221d7c377852512c216240b28111077a0f0426180fb0f7524e615f834d227524462c486ef0a4a05940888961117203ec29283bd0782130c93d87bb82c6555c2bb855f0da61c8c3dd898b0a3a0c94474d2eb2c851eee18f834d235a0afc3db87bb0f92213c94a834291730ef4a9544a7894e281cbd989a690471bcc48844a7894e27fc3928cfd2fb622e2253c725134e0ef41e0856f2aa61b4c41187350e6615b432089ef08a202dc25389392cb6280a411c9a70a4233f445c88231392212442992a70fbe559c4c186f312c25c944744a018a4a1bcc0b249a7934e281c41189c919fa22e4500851d2c86)))) (q (q (ReplayFast.packedGroup 6 0x2564044890108f2017c76b468381a20364253872506be208c088880910e5174e06884a700ca03642c295270cbe1cf42e997511151174e06885730b0a130c0ab919081b301944b9806501b22542095c56b0ba5036600c85b9039a007c1dc80d906ae0e24068852b0b0a019425385bf0b86008c05e82c706fa08dc77e8eeb1de60b9c0db82751e02242478483390d061bbc09545cf80023f02270c0d124e201944cb40d181a201944d843b981a201942e789b081a3226443288bd11da138403284a7002200644de819111520ee44cb83790ec25e24068819728be0cb419a8c9112122544a3f8329055e266c04492fc87730644454851d08f615942c888270fbe0ee44cd852f065231744dc89731d6a25421dcc1911152147423d85650b22209c3ef881d24ea206c3fc86ef273e530432e80bb077225cc18f8391072e0d2c3ad97890e461d7439b868b1371138644c88ed094e019423d84e10cce2542488d3452df5241623d856509c613b42c893a526d922f644c88bd11db01944cf48bd917a23b403284a70aca11ec482859510361fe4b028950920b01944dc48ed80ca237245ec06511ba129c032889910ca0ca44cf899b0a36571440d87f9298202f44a8473fa96654fc40d44e18e4a159421384e118fa1cfc40d84e30b212266057886580ca21ea431c65f0dd21cfa3c8c4a327f91e3e2ba95288eb30cdc1da45438e4e15fc21385428e7302bc45a469ba4b65bba33ec127031d19e6873911b047a4602307c34f2b25141e0ae935c87730decbbd41658b1e1a6a098c5150c1d03462df85b92b8219f2032c065077203440b2813110d6222c449851d0b121bbc2838315065a21dc33c886d025605741b185251a5207fa33cc01f003219e2283c065077204c4449816501a221ac253801f0032141c436867986f2034cb9e450791161474283888f0906165c40d80d72b6621ca283c6ef0ec214749568873110256cc05e83e108fe1e3a098c065077204c428380ad0b8616fc39785b1129202bc32c89fd0c9625242df801f046600442e180230b620b248f7905d1e42382c4078cc48a0f00442df85c30046007c2d8832d066a0b1c4c9891d24120afc056823312925bb41d280af0cb24502098c0ad02ca03440578761002216e42d880190a0e1ce41968335039a06bc09882af06523a9404483790cf11ce62df85b10cb21bbc3b0858901a205941db8c8d07620abc1bb9555025614bca5584b322f9141e2df80af0b62196400f816501a208dc00885c3004616e400c82c923de04c415783290a0e57041968335039a02243ac8335065a1ce433c47598032004404485b9039a22944a6897b25fa241239cc2bf2282038233cc6ef0b1204ac38a8819120a4a1c46645078dde162400885c3004616c41bc8377073204ac292810f06171b7c170cb2b1e560b3c1698f2c826316fc2d886590dde1d842c485b90cfa5554b52875906f204ac29794ab09664662032c3b9026221fc4ec80af02ca04c44e889c50aca129c2138679138211fc06888ad0afe0ef439382e111c20574978881d24ea01944e681c12aad0b86098816513a227142b284a70cf2270423f80d1115a16fc00f85b9003249fc4bb8955046e0734170864b0a0d0b864e283e1077a0b84a8e91f31f4e09d47c942e18e4e0ef429295570aee136436980fb057e0c6c170830b0e7119e60688131115a05944e8851d094e0ca44ea84830ace164440e92752aea141e056806c877303440b28131094e1ca41dc89d1115a21fc28e850711c219e44bb86e906ca23844e8873d094e004400c979710c627142b2946113aa0ca4a9c879090c7162c2618579232120ae1bf85928cf32744394812718ba14bc4e083e108fe164c208834b017616a44aa450781a204c41dc88ad02ca19944e843b9877219e428388d50b1e2532283ce870a0d1e462b293148cf3141c1dc816512ce19961b5898e8a0f0ee406888a087731cf40688165094e16fc2dc83690cce1a0c3328507118219e42c583b901761e440938c5d140214bc45e88b108fe5e823c8c6670b86008c2dc8019058e22940e6879104562274151882b057e4282415c1b704c2226487c833505ce44223c8c5bf003e08dc41543b98b7e007c11b85c3004616e400c949b058e22940e683b90f2220ae15f90d48f2308ac1398265113a0a8c84a43b99e123bd41dc8eed073e098477c46798b7216fc341801f094e006406c86788a0f1cf42dc85bf0d06007c25381650032141c06c86670a0e19e62df801f046e3eb4772822b017a51cc46882a31f85141e33383690a0e0dd47ff45078b161ca439e84c30a0e262c28e8163232215dcb0989868a0f0da428346658cf21994436467982ca222c068886b06d2263a332c58f01a221ac1b484a710ee141e3748cef2f850ee677f8f0305ce3bb2068c665066e008c2e180d105c60b1c1dc8533077a00442df85b120be19e41a391ef0dbe322c39787911056141c4078e4e8a0f008c2e182e3058e141c38d839d057e39323c8c11b2f9519e633280d10cf21e4419b80230b860b8c163886313be2052431c5bf0b721994068879119160cdc01185c305c60b1c29985b127462054a8f95b4902b4d04b7b4791877a417c2e185b10dbd19e61de905f0cca0cdc2e185330b6219e42878a508cf316fc33295510b720ee406887910cf20ef482f83370b86) (ReplayFast.packedGroup 6 0x40ec11e90689d7b3a2c11e8f309a0b5db46828f349d6f0204312822890ab21542af4eb59d6a3adc7a282d121e13ade16b82cb1e853ad6822913f1e513abe16e8f4504763cea755cf691d560b6416d8f349d573d6c16e906c9d5316b42d7924f04653a9615f91569d3f08fc7a44e97a20e430a745cf3d1e720904793418f831e0eb261fc11b268d063e0c7839b187e0a7401e4c5ba926533c087403d98b600f4979922514c100f601e8c5b9fb23f2c16582cf059a3fd47ba96771e2d314e2d985c50dbd2e36629864518b529867ec8f7505ae3c5a2f6ca670912298201ec03d2f02296400695be807b00f4af285af2411063e2f68c3f053a3a2c3b08b8d031e30aa745c5ed07523fa2622d15d20de311416c82d722e648947ae4c45a2ba41bc16591448bdb30fc1a383b089c317b49b8418fa8a6049c0c784e10bde46e261ac6ef0ea92e36bdf8b8c985730d46148c2b06ca30ca61fc3ab074a3fda61acc3506d20d8461f4c35986a0dbc6224e818ace510c24493d29cf30d94a2b4e7787b21372737c53126b5393e161975d0d9a5d1a726c5672d5d38de08d814c8e63019c91844cb89961cc2712c3930fae1f74190d2a722520c8249cc3171271383e16582cf21052ed67b58f7705d23dc24d3cbb5134e383c1b0836d17a5383eb648bc69c17382c70790fb05964142707c2d9059e410a705d10b208a0b4c8784d4b82ba0d4442b8390930f0c8c6a541f98a6607e23d2c6cb130d182e3b484d30556182c38f45fbaaa64d5c97245d18ba20d741af8bba8ba333dc1ad8bf6832b17440f781948bbf5ccc38b43db8bbe10141ed85108aeb15d4934429b8a4a1442047c23d04ca023c3d2829a8bdb1cac37d95d32d4a17ec0e48015025217b26f3d17521ce09c485a4d29a2ea34a48a8472d8e561cb4961946c83330c6415f81989a530cf4873419986c206dc0cc4d0d8c3a2622683c0fb02965db44ef8d05a0da0b348304d0189120f561ea944295fb2bf475545dd8a4a177267ec3bf00ca255c4b5867308e917762ee86dd0e2d33beb5a8590858b1b64ad841a386c244ec8a282c5034532d615f928a99470574b3443ff87fe207a2eec5df0bba4942646c00d010d322eac187369843080c15c4059a3960162100c201221d15562c4861d2a4e155257ecafd215d2cae613814c8e77324485a45a58f921f5a2aac72b0e5a15542c4811f066614cc90d85a504261cec2fa920c95fb07bc8174ad98c8a328a550c317057e44e23f0c72906a60e4493e92f70fb91aae65a8cab0cbe32da181c3030fc2321a262c4c509864952281c4650d565e1a27ac50309ea054a359c6b30ca129de26284c7059129ce01784c3098e0244b304a078a324e4a2f1c5e32e65280e2d585ad0cf525be26095ba92d7006400f80ce92cf145c610495bae1a206a3a8c50b0ea211b2234c58709fe11a42af40998132033a4accf57285a3cbc16c8f5e92a31bcc377838491ab2a341488ae687173ddc7b7838b1ee521ce1af97b48a5314a403288d5093e21ca46ac52912c625bc392895b12ce25ac03283c1077e11bc43980c911aa11b432e93fd12b252cc40d92a70e860dac4a8496b90e614a44ad896727fa25642428a0292b714a4032849b893648a2294c95b2f6614a24adc52912f6228600c801f12fe033c2b997908a5321cc4b5896700ca0f041df852911aa0324940846f12b211dc24994b31142256a294c8730a52280e057895a8a5325ac4b388730a52256424594b31143207493a944312a114a62b380650782126429495370176228408994671036035c057817f12b615043229718940321fc447829110e527fe53d864514e527be357944c93930d7c74f49a7976a5e123bfc7670efd065e1bc8196933f1484aef499b8dde4d2a4c9c76926e904c62b281308a03131c280408f847a023a016c62f0059261e17982c29307036caf8442b88564f624a6c3c1129925feaa4806492f75534032425b84b652524b9c5752491258ea99806492af54d403244dba7ba136a0e1d409038512be25794b892ab1474b4547c7822e1f1a280c5030a011fee2b487fa929b5b5c03249098ad64e5a480c51b2d1d23b628e93028adf15bcb1048dd86be53da02cd417039a016490245cd8de217e4a6644b58b5616dc37886170b9a1b7a1eec769254907ce1b38aa0837305742b39690800b15e42bb83dc8007001400181b90329023e132808f29e507a616882d5210507860f081e92096077483e41e983ae074489141e1a17a42440f4903083bf077c0f091b703e607c475741e183be3aa484581f52151077e0ef81e103b6077476241e183be3adc0f1910483bf07640f081df1d7907b60f688dd20ce07640f0904c83db23b425a81e503da424a476d02d205207cc81948dd83a2075c74048bd8b16157c281818a915316b4b9c4899a9423cd2432c47b15b9208ea488a3882d755940b548098bae531a3a2d0f7209e0b447a44683a02e1a0c345868f20291a0e7e086871f7d19262988079029905ae0c6816b045d174e168864889c3049caf644a79ffa3f4c7d596b91f2d0ee61ae8ad083070cdc29993a28277514c1608fcc81b302f41ad818281a3199c1ae874480cb0ee403288dd09c2034403280d92f6626f206cc5d301a2036425386830e4a0d7c41181110b0a549c0088019101222844b587670ae204ec57e84b112b6)) (q (ReplayFast.packedGroup 6 0x44e485282e922b91ef62ab81888f6f0afc41b87bd0f6e181627284e30c09266e272967a8b470c5c2d14993852229fa23fc47f16d1261629787168fe30d54684477385220d541c947658522122434f472d89121a72390c31f2636505237cc2910c8a322a066cc73019a0092373c7db09e24c92340c53100fa55da338c11d02a519b69438d448c77496c5c5427f89125aca136c26d04fe1a72316c7190dda1b7a314c72d0df1182e31e93b88bc3159c3938cee8b6b0cb43b08377076a0aa427045a3869a0afc2d1838e8b4b0d4cb9145a38b4a0d0a2bdc3330de65d1a2b0ca1514260092255c07d2abd0dd690d8623066e14cc30884aa836306c40f64307817a4dea0acc35902b10ac62f085eb0e39068e23a806482b73134673415986ba3322079c3590a3a0e440ac91a2808b0dd40ad8bf903462dbc0798dcb0b1e34dc37480451b8e159c0ff92330696046c0798dcb1aca1ca40228dc713e627c42da95a92b4a15ec98a41a381e6372c6b2815b17f2163c2b0415b9aca03cc6e5804529ce371a0acc5372d0d03ce6b280f317f2056c6c689f313e21d840ac8b6f2aa2266c1588377250e34da0acc0f317f201146e3815d25260d9c67c40f3860e36342c78d37060e36341bc87612ebe2dbc3628d65032e51dc3408c9106360afc0d18cf8808b01140ac876506e901160798bf913e627c46e580451b1a30742c78b6f1a6e3a1c6b240459b9603cc022415982b20dd61838d8c82b3168c67c80f317f2511c6e594cf16de05649848d6506ea15867438d3682b303cc5fc81591b92511c6e586611c11156e311860a81e703cc9388d8c88bf139427186050fad0c1e22f8dcb0ab6117c6e5830717f207fc93f8d3719f20d542da85612c8516d64f989f10a3614746d595a916dd15eeb338daa8ab75ecc6e3453b864a0e5a22fc307008b01145fc430782b6372c1af80f31b8e05f467c9723060e2dba22cc07d1cdd056e0798dc702b6372467c835b052206e46b2415b82b62dbcb968c51064603cc6e385671a9635920adc0f31b8e14740ad80d71036590a0add2d31ac903ce0798dc90ece05662bd81fe81e703ccbd98dca81e733e414893211ac9011667c80f303fd001e089835f0e4a5c9436a86d7064a1f5c3ec87db24fa23f406b953f24ea4b9c27186e702b2056cb6a96ef0e424c0c3148045004e001a183cbf903fe0d744f989f1060e371c2b389c907220c54be3430783fe1164b9888611b921f7cbd58d6481e703cc1834459aace0ee469b942f1b9103ce32e86610cce37240798dc4860f27cc4f8845910be44a41838dc708be590c5b7851b2b5236aa183c9f313e20c1c5b7852d184a5e3a183c54d1b8a487c6d583e108b221743fe87250a3e0c1c23b937888bf116442f91292da5116639295670e8634dc1a5979c860f116422f853b01764e4420881271a6d0c1618283070ee5152639292990b6a216221cc373017a16a21eed38d0a764e42077c65f0e4a15b4322842718fa1fc4424961881370dac4b040898a5a38da03ac05709fe157c234809a806b00d4064849f01e619c40448009001e261403a82a70d4a1ab431d81c9007200bc6628c96818f066c0d0822c8113127c06480352b4a143476281d9018e156c09380f30ce606341bf82af085216cc00b866d0c5a02241ee80ad0cb102261578993011203ba01ac0c90822046c0648035093e07642a48439018e261420881270a1e13f407986ad0d5201d49264985805e03ba03ac1d9055a01d407747ff8ffe0c9418b8b008fff30dc18d8b048a9319cc07944d98a3a4c7221cc0350192127c079843901de0ab435486ad082213f428781270236493221cc0f3006a03242a695a509fa1434093811b1d8a1524212855b0852063421c8989143627d44e7812b0ada282c94484738da605cc609443981ce066c0ce843928ca0cec31081ed1236242cb82890288730d2c32e8473069610e2239c9d713f627ac23988c6887316cc9ca817309b21ffc21c89e112f204ac4df47ff801e005c4e194bd025625f221cc51b0aca1214a4485f7103a1ba421c898488e71214b6840358192076424f82af01de00bc063803501e7032424f847108e6156c3ff40c781920094a3a953d018d00d60b985c5033616cc33680f30582127c06482af01de0d1c0bc80af2e7a19641ce83990d8e00d4ba282e09c1f3ebc7c1823b1f8905260a492ba83cb07948a1906105b2456a3e0c0a900fa14c43e096332b2919d67c28fd72eba476c0f8d02505ba3c920f2ce0f20da0b4c8b541d987823bb20d8c1d903ca53d40d8910d03a242aa0d8c1d303610766836905303e2076475094f5206907ae0f2906d20a607c475041e583d63b1c0f28ebe83d707ac33a4f01a1ce584488d4eff877e0f04236806492cf0efc1e08065093e259a2edc2bf0bb5259e236930d0fda11ba2b4c56912cd3bf683190d9047643fa776c3bf1d8a01925dfceed2b6e2efc1b48c0e9d7b3af47944ef983563f1c7cd8ef503ba47ac80d4ef5ad2a3f1a762c49f08dd3a5e7628e969de700047f14eedab6e2f6a74bce9720893baeaf6831101ea4f22772c487078a10ea770c0011dca3b847e04ee580023eaa770c23b1efd02761179565013a062276fc03329fa50a438c41b3846208bc2d681b29d533aa4a9d91ee9dbb1e049284ed7847608f484046a38c5e1a8c9104ec5a1b6) (q (ReplayFast.packedGroup 6 0x164c27e859ca11b15cc98b859ca10f044c1c992af0fb214e493a8007246d3b362448ab6951f2a345478a85090646f4544427b84f63b327ffd3c5255a3ffa40bc81715cd421622484bc88f311e4242847b1b01418e05780ad0cad3d4627c850b296d3c1606d9776930b1bbc4c240f781ee0b02766d17b1d9a0fdc8bb4f0382425dca778c1630701365e1df83c11e05004e00993f88ea7188c31080868ea311b43a883e90ea511e66c284791b2d3ba631183350441043e0078021021d3b3e01890849d97029c94193c295bb2a3c56e866715d5202611c82328b4f08fc2d3879510113b0e02692629d3b00ccadf47158e0e1c54bf893390f51108ea75858f2cb10fe6849922287eb0acc05682b883a7074c21190a483a7074c0ea915f20c5074e74e81d31d850fce02b946884f709ec8bc83f91d9509de13b8f0484f70fcc1fa8ece84ef09dc77482711de109de13d8277210d3cbe7a89057059a3cba7a8c2cb05ae3d42782cf05215a09cc8705071a0e245f2839d0e120de08fc8b74afd8a660cea0ebc1d715f91d5e31e875683af41cc0eb81e31d3902360469468a0e741cc76781d5215d0a6e260829aa0e3438c11f90709d7342340f18eb89f031b640ff4a6794ce3e0455f4231847208c225ac4b50e31427669393f11b394256089974ea127162cbeb50919fbe10427ffcfff0451422e8ee830ea10b4d4c041409faf06072402d809f08e91ea6043808b0a665e322fcc5f90e2a1ea2841c02f01ce5fc283ec0e7056941b611c802ca0d70514a584ad5809e5eda432c5ab0391205e4328ad4837709842f88609102e06ea834c2392b85417682e84892b31419e07684bca0cb08e432b505d95aa122c56147a98e0e1ea27c0c3891f01415639287d493e30c944f847a18a321e82828c007246e4a44b924c31986231246d1828f19d1413ebdd8dcaa09b13b42d44e93805e575215dc239057537662438ad29a173a4c6bd834d1a9133fe685866119fd342e6ec86631a15412e6bd8d4906c2342a819ca49150602f455c50318da60c54b144f4f96e25a4c5b34dab82ba3d3a133cdab17b109965ff8c0b078a2fda0cac26104ca099c0ca4eb39d66157a817c15d0a85408ea2193fb25a540662b696ee9e7719145f143bb9e7640641dd8da69e772fa479d8c10a0330d7c1b58d56a02f0574b0e44a78002129a75ec5af24553a7e1b596169d173af4745823b1d3d40560008f20a01b00047f8500984720ada7ffc02f27393f7639297da9fa7076c81a4cff8cbe33fa2e6c5cd24191e0692d93b283ef149c41f878103ed3f361b793b29f97191c3258b729f874a1c6bd4c99aa86353237ac337023e1bcc64c97bb0dea486a7d9c849254e3ebe99a8a829f5b1b642b44fab94be017c55a4fa99f52198432f8ce49f535a7c6cc4fa7ae3a35427d0c4292f793e7e1b78cd09f27216c3e282f09f1f1da471146438dae190a1eec51f0dd20f7223ec36916ed03be23e80ee87bb197c1f083dc9eb7125c7ad95b886eb1da41ba4f07854a4a823cbc3a1074643fa39dca43052229520cad1830e763c1a014c02900c61e5c0ca4f8d80ca03240ec897e992708e411d8c931ee93e1e0db82ea99fb33f45754cd58c8a33527c0c28d2ec93de614893f506ba4c8a7b4c47d2b0906e61a881b88fc715b43f146bf8eba1afa4f7c1d522c5039607289ee8417151c1054195805206523bfc5710efd10ae24b842a8b9319bc335867300ca1722545c5b715152b1e1b08ac69ecb39a485d4c9199225bd2109c75d04251afe77f86be8da31d743684f5f8a124bd276ac05d1da93d761b591be9eb7142c37b93329eb3147c09b409b82aa026a7abd37316551bf62c386fd2d393d4e23185109e1b199c786494392861f72795d6a1084e3caa595c11b25722caa0d1c3bf0782068a7a7c351255d17be2f78e329cef498473b4f49880e021a7a1d0011eee0b4c7e64f3d864a23b279dc35d17813ce67d98fc505a63dba79bc35d2c993cd61ae8a429e67019424f8efe8c33149436e86190e2d3cc629286dd2e1d3cb6089832511f93cae23c91c89e535c144c64f2786b65942792c59512021224b3c8b449d0713047414f1f8ce65462786c47b1e1a512a78dc253056d030e3798525066253fa01ac0c300693a163928d43a4fa0e4427884e325dd2dde3338e85298524165bb8667120a350a787c4c12cda47ea786d3a50b293c264c68d09036e315a781c46f00c91cb6322872c9ddb1b4cad84ee7893a167222dc51708f2116a2bfc57f27993b16bb9803499df0d741a98bb6999f33bc68e834f199d33be1aa8cee9d270d641a98d189cdf12145664d8d8236162c63980cd1b1a00924b6c96d0a52009262ccd4918b206dc6854e098c424ec2068c35d0cce034477394c295771bcc55d4dcb9a6e0c3a6e4d34f24721dca6e3c35906a62a4a6e2c11d00d2054a6d5cbd5078a2f5a079c31f01e536363de978c9acb559c1dc8a7e9a6f14448e5937c99fb0a445484cf986aa2a42677c34d19bd3326bca85a0992f1c2c7fa4c91833a066c10f44d1a65e1342645c2912f593146379811f06665eec1864c1d8cc20d743928e9297f319841ae8e92971f14f41a14481813a3e8a183c481060d2dbe1918317171d2856074814c93f7005408c8a6e93e727841be862893e30c5c59e49e1878233f241bd2772c8515562aa93b885d3) (ReplayFast.packedGroup 6 0x100c8544d6b800e49c43b38bc71b4e2fa4392852b1ad6487c9bb8d8708ee12746cc83e11c9310e46754d6b8ece2f1c0039271157d33067ee8d9e978f49c42b980070ece2f1c6b58711179e33044bd80eb0ef206740cd94831c9133063b392711ad62f1c388870b000e3c6c0b992e502e602240b185730b0a0d24af780a5016609647cf833b198254c4bce4f9f8662520c1bf8f5d9fbe164a79acb2d00893a7e6a78e871a41392640c890a9bab453c7ea82dd1ee135ae5e392710e16001c0b992e51a7602b46a2833316691fd636c87f487cb3ea41f24d658f262184b714d4594922b04552892b152934f67ee8be69a7749c41a44ced8ada15225e3cced178e49c40038767069214ac9d18573179e0dfc09384110a0634ec056852b02c615cc2c280b71e1e2cd269dc0ad15822a0c05b8661156e19148b34d35954a3a1c54a496192c21042697c2b1191d33b65e39271070533065828b2d188d2f1e5e385932f3a49c40038cc11ab234ac07b82bf19da0d8489d4cc182c65e749188fdb199233047cf8d0e99830da47438cc099932d0c1b28b3891bb2374a6e8d2a997f2dac5604c0586d6430a5e3d271000e2f1c93880071fb63a7c8664bc79ab22facb0d8fda975703bc5f24b6ba17a292259aca2f03fe2cb6b0797da95bb2f9c1b58d5291bb237456e409b813619da56ed4e1178d1db6429834d2c790f7632382972b124abc29c960684cb0d3c5e1413b86be3cd2003cba504ca0e243af83dd250a02dc3af8007027642cc51e443782c6049c0c480bb15b904ee3b3857304ca1d7c5e784770a56058c3b680070b0a3c3c8548495165a04ec385975d147a0c949b283251a7648fc6b5413baaae0f0c09d856d0c8a2b7c559842728864cc421b413b871234ec6b582bf069a0dfc09d4b2d8ae612540b18585024e1bcc0c483e728d12b767b48b34819b049cabd80cd03112a1e36c85ff0ad22daa2a1c7f324ea4caa132c76d000e0e24543852d2f465e3c4028add1756487ca62849d2e7653c41c0854317fe30145fb82651659150e2a184bf0ad61b6465f913110a2202c2b48db7205e358a65fcd3b2f3235aa2a1cd77008a35146ea815d0ada0afc7248542996332c405e8f6897572a1c1c48add100a5e8c29680072e7653c41c0866d17be2f446058939057e1b6438591548cdb19b42b58baa983b1b64ac34bab8db22a8cbcc8ab28cdb19b46bb4ba99ad64a1c69d4a87950e2e961c4963e965b0f848fe866317852a262ff81fe950f1d7c0038a3d0ebe269652b956d156524b636997008edb001c3b3876d0a5a5e8cbc78a21143e24b46088c2515d524b6402898d2f464a1c6be476d8eda001c3b3892d0ebe15340328573143e1de45e74961824e0dfa496c0070ece20e63af8aea8edb001c3b3875f17123044ab68d7c8e770e247ad469f8ae6123c5e744e997521f8c5d541c18c8a4062003c3890692001c27480ad038113a639e838907bb48cc402837e83830e242b98007179e11dc0b1873b069214ac2c281c1092a2ab41ee86f3024e0624231829b0e4a07fcbed86d914623d7451943dd955a0f7427495671d0e258442c44e99532510c42492a71ac90f765498aa92ace19145d28858838315cc5e7847702c614ac1ee86f3024e062405d84e9016e070229acb2d09d62db20e0c1c1159e2a24275c63b288507063f181c105222a1a274c0b715561f8c55443dd87ba0d4c27495670dd23a1c54e885b0f8a46bc2758a3489d302dc54d87e315310f7639284e9145a2aac1ee87e3154e128455444e9983a32fa0e0c3530cbe13a4496885d0fae20e442487fd071e1a7c22e83150c0214d40e0871c800f1cec1c4873d0a56001cbc7880515ba5ceca788381134a531490f849d1ada1db44958cc88edb1db4a2187e310a234f4697880b1f591db669a80450eda13a26b6cd13025635b43f180449a27344c3f18d14934b001c402852b15ba5e3c23b873b13422692664ccc9025624e419c8b96934b07fc0958a44934315cc4d28495155a268449581ff152e2a64843c6d91ebb19143fa49a5934224ac54d84e910b242d40ff49a183fe04ac54940078e760e241a480ad000d1a2e5a487e3168d001e3b3852b000e2ab434589a106a6288c19283910fb249d4a218a4c934355b47ae8961a4ea510c519468b948e0d7c3928a2d064a5c947968d430fae1f6429c953f24ea5bbc39a825304b21a2cae44007800e421c1a98a23064a0e443eb92a712c2293a003ca2d148e1c941af97251e5a1f5c3ec85392e2a49d439a89a51342001a843d56d1bfb595c9904ba5a4ea406239dc3890ece1cf439d8805131a2b74bcf89b7825626da56ed43102122e924dbcd751256302239dc389069202b43b387d50e7526ce2b590ba8fab0e242b98bcf02c614ac2c29705131a1bcc093979d03120d2c3ea965714ce0c941988dfd0a220fce23183f28fab5c144c686f30ae61cf45e787250b0a0e4c3ea87d924ea2ac44848add03fe118c14d473b8ece421c4d9873b2ada595a4d9c3890e7a0eec5a78bdd136626dc828d0510a723cb2843d08726422952843c3890e7a0eec5a78bdd136626dc8434f5b84720d226d5c1131b550f3e1e78f5aa19b2f4c861c369177142f61b58aa4a1771c94b9450b5a4ea2422859c1ff215f50ec55950a982e615ba853c56d251142962b6804489a315ac26850a18ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dac0038585010201c420b840910ca20e46a245079b4234ac5f58d5909423912281cd5712562632279cd9321aa2f8a21bc13f00261dac5af8c7d16aa213c0e08849254e3e7c5a1440f9b4e361c6cf8d990e4a145c66684bf07c203ec2798403a3be2632071cda71b0e367c5f48725199a021607d81f880271d7c009921f027e15cc3b5800700ba16140428767179e14ac23b80ed093a103c4cf816f1e1e583c07185030ada141c3228737109221443fc84030fde057429a8d891b36147c2bf8437278d14d62b6960f0c8a1cdc42492a7093a03bc99a8ce48a0f487c2b98bcf093a369c6c38d99178e355a281c113243e15cc5e7849d1b2235fc6c58d4f0a0e338a071c573179e038c24e85350a062fa45d58bea8a0715cc281453597c64e144b0440f80261dac2b98767179e127423b8085243e04fc3f38534810b2104009c75f0026021409f876b1f66004c08980850ece04fc3b5800700ba369c6c8856d1aae4a3caa184e30f062124b8b40138ebe19b4042813f0ed61e340098be31e762fac80c8849254e3eb45e940138ed61d9c2b98521000e0214096813f0b0a058c0098bcf092a3c3c20784092aa61c2c37f829b024e201c9b289619d3e364a403c12d216a438c0778d228f1b1dac3b3866d010a04b409f8573000e16146d38be91b221c94009856d179e125423b840f0812554c36986ff246e0a6c4248127254e100c988898c8cdb1d7c0428767025a04fc2b9876b000e201c0098bcf092a11dc29a8b2d019914d66608da6894315ac8524085825a04fc2b9876b000e14d43af852b0cda49bc250808526c2014459a91cf0de623741c090331dc519b63af8007025a14d409f876b00ba201c089866d1b421c9456e8d532a020574aa1928f0f1a1e0c27187cb27d919b63b5813f100e044c3368006900f34f45f5466d80ba1e1229ac4a1002510de4038e4284ab55eca6b908a827f14d43af8767027e33f463e876b0ece266c4b084372f1e14b409f8573000e161433686e729e20e044d086451f7209547fe49a197522ffa336c4b7010201c420784170812417c41c94f10cda2ffc6058b6f0c8a307241cc11f1071266e4b084370ece04fc6088d7d2b9e4a1c4c691df01f604246f089090fa6266c424496198fa001c21b884d0096058cbc787670ae61dac2c295ef12c21fee91987fb0c3a0dfa4b0c5852f1e14b4040841708122196426804b023648cc1bf8839866621923fdc11b096e07e463992828fab05cc8ef4437827e10dc4d28a3c886f1f542b9800700261254250813f0ff62d445ba8b7d288610dc4298b410fbe5eba3fdc0070ae6004c5e7840f0a5604fc85981732a551f563b38839027f04fc29ac573179e03a40034503979e1fec071896086175e3c071884c827f05cc29a85030b0a001c3b585730e7a14b409f84950dce2ab44cf8381069205c439e94f12bde00bc12c80a50faa55f40a793c92f1a046407b80250b66171418547d5805e1c1419c87a914ee37b472582d11c411b9e379811f0c3a477c19987d52bf205bca6f8a770dcd04fe3b5873d0ece140c29a978f08ee14b4003858518fa12dc0408071081e105c204905f19de03ec0a2813f10ca53c41c091db136e26cc6b689a112722f2a432c6f30e3a1444b9988650a0133be29a978f000e1d9c63e84b7081e417c204841700f201943b5873d0a0614b42c291df29e20e04677814f27921c743648c530ae63d7a677c1430e0a1c2c2888e6514ee37b416a8e4a936f26dc4c64c7d816e1dac1a447d5809e1404bc646e78abe1b3caf2468b823e0cbc0a745038a6a5e3c919884d0a0614b43b580070ece0d24b82868b03f2477c9298081082e2634909825d0d051a2e919834b01f604244d981fe8a6b1d9c29a868b145a37f4511468b8a6a001c392805d16ae1b9a29ac0070ae6004c99b849509420fbc63e87d50d1614d43f18a328a6b15cc29a4c7d8e4a001c2b98013266e1254250805d23461f54373834b06a65e7468946e7864a1b9a5abc35f19dd2cd6026805123a5004e00980192fb1004ebec80130012005c02590908dcf4c64373484f8ece2d72403c68f260d1b9e1c886e724f91feeb9e80e3214100c60189412800f001c938963e8fcf3cd4066864501fe1f9a066cda10e4a03323f3c4cf1fba36222ccd0c31b41133e2b684cf0ff6201c29e884f0e6d15262a48d8881132d7c5aa8b5701de0222201cd591a9e3e9c63e8d50819b368402287e71b2902265af8b5516a62d640818b56800f1d7c0448315219a35ac9388573000e1d9c69d8bcf019a2d746d384031aad03363b392710ae62f3c2cc90cd02c61614af78089062a35ac85e80071f522b0455b8b350c8a3f6c787831b15723a4454a8105021a1bcc06650e3863634827d4cb4316be2d547d49442a1b705cc0a550d59a9e24ac69050cd800e49c43b38abf0ebe42f4938800714923ece5608ab71f6607022a4c5491a3d430e0228d250ada15245f350bd816e34ea85dc92b132942d68548b5e9a470c6c69150a9863634aa7edcfdd01de07fa21cc3e108722cca7d6cb8b17713ea642492a71f3f2e2c5934f1b96864c4459c4d6b8a5a4e8a044c75f01112f1e675847d8e5211f2044c00724e21d9c5e38d6b02e602245ae8d571b4e15cc5e78349080714ac0b989d313aa161405b80a501663f7c7438fdd131a367c379952b0536) (ReplayFast.packedGroup 6 0x16b40d4864c81cb03943b482a5068e50441d941b582120f4466040e5868e0cb419b8335036a079c05b80ad04162974178927101ca263461e8c390a3a17b41ea40e5a4e203941d08c5681cb159c28e85ed0b22039440d92a726222e342f042f1a4e22c045848b0b160e208c2b3864501ca2c3434d8afe83cf06d41a380ad066a49c419681e7187a2e649438c4283cf0cb419b833503ce297452d851d0ace20dc6518b9d04a31d847fb41e79602322c58141b5815a06d20e3c761270d06d60da80b7068e071c1789271066e0cb40f3816504a22e142a8ce871bc5079e19b820b24e20cd419681e7153e0e8612881630b1649c474385d51b9e377c32285770a4a3c3caf08c5921610d06743825115d1079e93883371046079c5b8944301ca21249898b8685e3071c9388aae838f02dc19681c7131a2a4c0f3851d1a022a620f3c32d066e28aa0e3c1b5016e0cb41a381e7038e147417882511cf22baa178c2510a3a3a1c6808ad684a30de43b094772595071e05b833724e2208c0f38567066a0cb41a3831501ca071c5c486e926220d9415f945d10b6085e27292ec838f085c1d0839f038e019a10bc3150b26044417840e586f21d840cb86c5076603948bf41e782c602dc1a381e70a3a323443c887b103a18342ff81ff0aee05eca0880f083cf0cdc51641b5815a06d41d083471fed071e14781e6836b49c419a8337065a0d1c18a80b715e20eac12883410aee14940da8bbf01f654b40bd8c130f3e154405987012ece5a0c10b8c04836b06d40e394271ec909461d58335066e0cb41a385890dde5e2461a94ef0a9615740bd80b304a25a0c04582171d9e30161f3808295e349c419a8337065a0c5494e83b30ec21c4c1a0857724a232643cf941a868312845788c0518de0d040898bcc98df1474549932d1036035c637943b179531be0ae94d526512bc62508af1022a33946378e8727e235ca672c1ff0baa291c9558ab295e3208c5788af9169a24ac5c34af195e208349438af6980b208c59d8b3d041a2cda5dfcc05177e400a602c315180a563c5228a4328425d82671d48714993306a6591c69933476ca1f82c0991b2ac4a438aa899174a1c5764c7da2a2476c7b041e7836e079a4d8c1cf1f8e3e6c77a81db1d3a3a520f3c1e7212d20a64d689b10c51177e1b7904a83cf20a4a7794eb219644d413c8efa83a3074463e81e71fa5071e0e395052bc216ac37885de83a331f475081d11d6131f675f81e720a5301651e8c05145531be6ef86d926a10d0692c8d4085e328ac51e8a2906de0d041784c1dab1a23b2474c0fb11d10f2e9d986d907962162602ca2917ca288a5ffca7f06e62912303c60706de0d025f2c1171f264be25f1c64519d909b62a08e3b04da05fa5e3c96b12fd1dee28e81130ef6519a5d5c51d02265bcca334b75a44a29645ba815097533dc41668f7296fb14742bf4b75802a32325b7c30318bd2db600f95128f2f1e5c8b04b6b85b23c2a5aac86503912cae2dc85bf0cf63bfa0b4c16916552cfe3888818966b1c0c99c45fd8e0a1c4428885fd1d4e416c81581e31d352cb6a4f8fd695bb3f9c7eb82e71f35258634391268f7b162ca7587bd2bc105a608d858b02d24dcc0c482c3019216dc3668960957756e40694a8b89a6188c155959d0bd647bc76f8009039a538a50ac6d3246915d6260857488ff2854241847e942b2dec2458b62907328542448838942b2dcc2418b6c93f71c2cbb44035893e27ec2868121006927ee06492b91d891a6e34d934e8c9b193480e49c989ae28c22fcc13b16d50f9634283e4840f081c2fc44b58c2e12d23e0c0af0f8126de19c8eb68b4f07542d34797873a1e5a4d2c0db1d25085e10b908293430ccc55d499f800e4ada074c0e901b6365c05480a121211dfe08d8a148df315b437c44db8efe136a02cd41700b1266e2b28f0c8ab70cd42ad4961898e27ea3e0d5370f81237616c8eae89c30ddc27048658de22a2a427c0071f6d01d62828074907311ec5bd42a385460aa4070478d86be1e323b3c48515691d661af876686eb0abc1ba8769070e1d6241bd0112621201e953920e8ff70dbc3c047f5860631ba3f7c5792bde4b52190c849064221423f3c35318090a06333828129851e361c987678fae272406b92a70a7214dcaa0460f8a7214dc307475783e63422373c35b18bd19b61a184e5059e56c2305c35b1915166628a94e88aff159c41b45498982149469b45358eba46cc30545078a4a1c5a243c15d090d13ce1bd9232899f50c46b944b18ace55d4241940e890f0d9c88f41f382ba07ccad9443d8002408221bd1331dae43b2207cafb17ba50ec604430b81fe3d1a09fc4871a71040e8d9875681c74cc421e4007800e49e2066c6d324bd0226379811f06660c3a009d4f111b9001e003876b027e004c63e8437243e0224bd1978f00e60c2c23b84b1093a432407181030942033425f840f1b26366c8178d58881f0334b07810309e6477c07d840f0c8a07042678c991091103e6668d7e82072f8c5f58be117ca040c5f340e3881e038a044d21f0ae61d7c4278bcf093a022221bc75f18fa10dc59f84372f1e11dc2968c7d027e15cc3b580070b0a1d9c29a84b70afe1b9c46e850709e713cc250866d0a0619142cc87f50a9119b65f08be7210e2fa22bfc4b702c64e2caf787fa8a6b10dcbc7852d027e)) (q (ReplayFast.packedGroup 6 0x6dc3348cad017a0a0c65c875d041e3bba334c06d14f20474bf182930dde16242998ca502120384083868107d63274334854f0a220f1478f82b31c791aae53c893f128202840548533213e24fc4a08a79015e3294be4806d277e02a4b1980e100fa039c64e8669078a0a4c888469b8e525c0a1d7cc83075e03ec08480e1127e2504393856b12121b643e98ccd1092138c64e92a70d1231e46fb8cbb06d63182344c15d2ee10ebe19b8c8323be4b0463c80f7057e24ac65d95510ec2341c7aa432b823e0cac3798805075e0204ad04677963a55b464140e581ca03847ee8b1c89ab21cc58a40e58a4a2c7408980e500da0d7c19288fd072214e42a087d91a8649d407d8c13079b1b4c91b40e5963a320c1b58725065a14942bb84e1022619dc4429543251e1e4c15e87eb0f06212427184ed10c21d0c34d86d3246e1ccc2b68ca5079a1e3c07d8137064e06ac0728cb90f162c521e6c5250aee13841e184d51a0a1da465c83cd0d121a1c1fd8c9c8d370cb4292881525f60e7441d469189060e5e4a183968afb159c6a5456f8fae1f743e491290b2214de29c8537068513be2b395a282ab5b640aa84ee876b469ca37436182121f0c15183ef0add0a8e32d844526a903860ff8361054603846598573076a2eb48e88bcf0f8632dc1af8725108212740228cab0d5615f49e343b581c232cc2b9893d12762f3c3bc81fe86c30384b248cb285470384bd98cb281c31a445d68c8103fe1ae493f8c7706c201b41bc80e105460cd43b083b486c307fc3488bad0d7249fc63b8c6906c21a6c58d851d063e0e443ee9129015e0e8499646b98d362c6c65b86b90b4a01b235cccb70d362c6c3488bad0b1e3a1c63b469b83fe1a445d6884d017624f449d95a9015e032464d804507423cac6554699866a4712348c691196e539c64046918d2201b434c8c770b6a07fa34cc69100da32043b082e3057e3f5c75d86748d231a4463b856706ae045c49e893b062e50141c888fd2c12144c27187d70fb2150460f927505de1cd415e86d30da22b9402280af03fd1a460ff8c8118d20d440dc898f051a2c6c5d381aa8c230a14308864c8827101c20985108d1f0424a28468d8d1a448c895868922591a3634786930d1a44ba347c961224919368c786910d2e4672308c68f0d32465a2f7ced51d1d17365b58f1489470b4c7b94309823e17bc184410b8a4e042a138c287209240dc138902888370f34251841a89d7542c83a44e1907e3b72085c10b2c6911fe41c92df08fd12363928b7c87ff14742b38bab0ef60b6c2bf4309823e3bac18441eb8de6047c2e686b90af506c60d88e2f03d50f5656893b313190f2e2ff8044813f02b404f43b38c0613dc24583fe868f019424c8efe85e341745648dd915cd0a961d9864c84fb12347d041c181f6055c0bd409fa4e2027a0c7c52d0ce24a0a072c5251f1d027e07283471e0e027c0c7858f14a60bc413e809f016e14740c7858f14aa293452b8ce3103a49d40e0429d8a4a2a2213ec09f031e163c529809f031e163c1a38a23016e0a741e542798a3a1782137cddd287635e204fc09f155e0bc4574818f0de6039454680b715a615b413787692a8621245578823142a4b12137cad309d62b9a04fc2f10ace0f54a33881d0c1a206c95380d7031e1bcc07295ab0e4a325454085ff0f165ba41b981ff15622aacb6a87430a4a0a943b4827904fa19741378f8f0c221c7c865809f212d0f560c7834701ca3c1c05b83cb147a28cc51d8a29145a1c9451b878a87975d348ef81ff01f614541e587252df90f2e5758ad71a022aca1d7c6f30a66047cba688050622219471942f1831e0d1c14ec0e506ee1d841d7829d09c1063e938818f153e063c1a380e505e23c1c4c680b70f622a8c53f8a990e4a198424483cb14561474a43881b10424a9c41e87430e5a0d2c93643cbafa22a4c10681fe85e3063c1788a9e86831b6407f8a0685e3063c3d8834701ca0d0417883cb1e0e26321e5c5670a3a4cb440d92a70e4a29143c58a7e85e30bc43928567131a2f1c1a380e5148a28ac53f887501661e2c42f912909ee2a5cbcd91c7183602dc0ff8a9909124eda1a0c18f0f622a8a0c7c3470d360f2c0c78341155d0f2e34d818f079628e40c787b12fa20f549d9885924ea208e0ff8909155d1a6e1a380e51e0e0f2c0c780b714a62b9c5f18ad287971ec4574818f831e0d1c072831b1fb1063e1a380e51e0e208c0c780b70ace0f2c5198a3b1452191434d43cb82c648c4be89265069607fc07d83ca831f208c3d88347031d06d60da8c1a831f03941c39423031e0e1c18c915c9047208c3d88a57147a2accbe892650e4e2566be781fe904705f43d8834712b2208a4b5c625108a26dc040804128b525661a380e5039e00f2411c387031f03940c74807921228b23d8c0e5068e1d849d5803c8de3012c94195c68c2f16dc30b86f114a1160e2c190172a011c6e161975d0d9a1c6a3c2c81523b62562316c62d0e3d10661df83bd083119c6037867088971b6422543b38766290c1b78bfe8c9b2a8c52b836d152117ce1df83c100ca25acaf945ed900e21222efc51d2b611576089878489f31c640efc1df1d3a07b21ead04b0bbe0d9466d4283a8921ec414143d1966a351a1d9c37117fd054e27c850d02a50e862b2856300890bc61a385f283cf2cf4a1d8d408353) (q (ReplayFast.packedGroup 6 0x134033829301c203940ca81b12e9a159c8ec41b180ce039471a925c835756c45364195891a0392026c06701ca01b43ac972500da06540268a26832b019c14980e101ca0636b739430818b1d641af839081835dac7c2406780ce2904026c0670182233c14980e1009a58cc577404d80ce0304026829301c215dc5d180e50a3a1494776900e8183013407280c5009a0a4c070857701ca54a41de8567192a2c4c49390c080d71b4c061404d85260384084806700d605cc0c6804d11a2233ca37812917423a1c5d1404d85260384084806b02e6063407d80e5032a06aca378129009a38d406089548357039405789292a1a24d20cac0e50cca249a0c6c06705260384577889d113651bc09481aa826b4b9c40f964280d705cc035818d052603840848577026a065418a81b116221f1c15e852509c2506c3858ff683630c54072832d00da1d641c841ab962224ac5894195826a063414980e1021215dc072852509c24bcc369856706424b14589413580d6063407d80e50a3a044c4aa96dd026a0174060c315052603842bb8325064e01b40d582a9076e030429284e081835b6c979406b831a030414980e10212019c0728aef11a214740b9946f032a4cb440d881f254e4b9c39280e500ce0a4c070810915de147407d85770e8213c43748525026e2e842708315064a0c9c03681ab055201aa0cac56701c9030603388cf01820dac493418d80ce1cf40ca8303173d030614980e1021203ec03380e51136233c9f396dd11da248c18a86f32af5019e14980e101ca06c48d3872500ce1474b21881b254e0d8406095a52572164c032914b0696247ca61893681830a4c0708361020a03ec07281b100ce1474b21881f25ce058c0888127026e03040c6834b28ae248c49297e08183049c8d380c9018201948a5831b12450d860728067018b1474392829301c215dc2bf86d32fbd019e14980e1036202a403380af018a47fc86440c58362028405780a901ca227444d8b171fbe424458795a50176266c58c4067852603840d883cd234e02a40be8109020a227444d8025018a4ae40938b1106c201b41ce8066879b058c2bb868f02f6227444d81052fc106c61e681b108b6289a1e6c1b105260384be88a26836306c42c780e50a3a0f3462f8c4d18e10f360d8858f1d0e29aa0d8c0e50a3a159cb21881d24ea0f34072851d2c86209c3ef829301c201b439e858d0362030c0d58323253629a20d8c0e50a3a590c40d92a72ace29aa033c29301c215dc8d3852509c203941a5806707321c6c0d883d510b249d4b5d86d303c9116e14980e10aee0d24347436187120a4c070956710b249d41b0889d11362bbc513834907690d860728567052603841e69430852733ec072426b8a2a158c996881f25ce1e820e2d6e118bd06c63b482af036212d454541b1835607140d891eb09f1083e9ef80e4832b05f439e836b16dd03960729649041e0654072852b271e09ac42093770f8611dc24e829316290c1e6ff858285270d7c3928c6b0e8621743fe883d0526329c9e38cae85270a441838ad90d3909ae072826b05265e3c513429388ee03941078195271e1f0c53d8b15052219841dc885d0ffa20f41838a750d3a123c4ff426b81ca4e3c53d8195041e0c9426a419581ca083c2b98007032a05ec0b1826a832b0a4c072820f0ae60654135c26b0a5616745208841093a13a20cac0fb01ca1f0c1078725032a001c58a835d06c221047c6854d08b61de41da937701c2144c3e9445b92662ddc49b4361841e2c540728a2706ba15cc8e8832514f60ee4148932285272c5410780e50f860d8407085170ad61c942b98007052609ac36c966307710a4ebd3945084d715cc8e88bb0841f0e240728195041e2c84636826b056e32f458a8291109d09ae0ca80e5041e2c846368cbd162a5e3c295894712922104612849d195232c45d9420f81ca065429589471292321c10788412e624ddc6548cbd20461de45d9420f94fa0656bd980e5832a2ebc107867700da0a4c65d8c8302ba039463c82bf06c61d8458e831b28761c9c07083430aee1f343e887c524820bacbab83af220209ac58a43af99324b2a149c20f163a03941d78c7881cb083c0ca8baf0cee01b453c85b501ca32ea0cac20f163a29e449f8941032a163c641943b06920ed4070419594f202a41078b1d18f20c6c08a8a79234e24fc4a080c506960a4c95c8025032a32ec37493b310b2216c30687c50bfe0bbc07082bd020a4dca0cac93f14f225041498411162a569465680bb018a0d2c1078b1d18f20c6c971806d190614fc3ae82750fae0e3c22d83490329116e20895650692439a13ac2bf0636307c3e487f9193e0bac19f84ed04ea116a29fc2bf162a083c58e831b19725834331838f0fae307c3e487f9193e13b422dc4610a7e2e3a1d7ce8719050a4e53c893f12820484bf0420f94f224fc4a0820f015e56a49dd884d023643046528c9d017603240708cad08b60174299814c841f083c5d783af0691083e5d786ab020229e449f89410142309cbe4880500da31e41078cbb25c2320a141cb3f03a1083e53c86ab020224fc4a080a1184e201463c9349023a5f8c0d597c900da5f1c2c486ef041e53ac06e8147162a0a4c0db8e2c841f1aac4a08a79127e02bc65297c900da04040508c27100a31e41ab9349023a5f8c0d58533162a) (ReplayFast.packedGroup 6 0x16fc1df801f0b62006432c86530af24e640ca80cf02c657ba15bc2ab178d09ce2b586d9040d099618b92b4846f0e040098f428357262c3748a1c832b01944bf84911b2d03962dc8019039a14a42df801f046e269c863908f04e63bda016c01900ca161ca9380110782130c1df801f0b62039401681950ebe4e643b08191019e253423a91bd210a111c3a787490abe02dc0b8804d23de0adc4d394ac832b03941de802d077e14cc0328587098607dc08d85110dfe1c0c96687050b8601942c3952700460b1c00885b1016e07e48f78173102900b60728065002216fc1df801f0b7216c40d581f704ca00b433d948f2d5a02dc11781f9009a47bc0b99074805b039403284910f76019407284911dfe1e440d581f70a66161ca9383bd0b8616c4327802d2832417c0fc86df0c5a05140ca42658b7e091c1df806501ca06ac0fb80110b7216c4132867b2d5a02dc919804d056e47bc1cd979284cb01942488eff0d4a1eea0fbc065178e12444a641ab83ee03941df8065273206ac11ac5291402027c026828b111d07de0728065077e4e641de85c30b62417c05b8ccb056d06ae0728191129a019400c801f019e46f41df93990a66166c84280650b86161ca938023058e004400f85b1016e08bc02691ef20ea05cc75a8337069103962e180650b0e549c01182c70b7200640e68529077a00442df801f0b6202e404f905f01ca5e8caac819113c2033c4a68a01097a1ed4b2f83f503561b7c04f8533130a4c1420b8141045a097411a96a7134e1d1475190c7211e41242d38ef68357007c011801900221ed4b2f95590b8601942c39527058e16c436f8e0b02861c44aa340e581ca06ac2f98bc68357004400f80b9013e01942c395272f3d039600f8011017214cc03285872a4e0ef42618023077e00640728e0904ca597c04381ab03ee2532132c533077a007c00880b901ca417c2d883390c4618b20d5c0650a660ef400f80110172039470494cf013e16e400c85872a4e07342618023077e597c04381ab03ef046c0ca85110e024e9a0d5c0190022021c23b806507820efc00f80cf08ea197435786a71032243448b88cd123a1cfc48741958b86008c163811b029a05cca0d40e5813e01942c395272f3e2f1a070c0011fe23e8c6498fb680db01b45db8cdf06be3342036c06d06b653b2036cbdf06ba2f4a033c35104c90136033819500da06ac0268337076203940708577021250c40fb97d12eba52ec1ce87611076321c63d8363176503961d8819500da06ac19b804d01ca145460b86d901f656c49608c8701ee55443b08d068763065403681ab01ca5d34070836192be305a103c3572e1106c61a682bf07221f5c3ee87c9225214dc99641ab809a065403681ab16422c4c3b081b116224a1c15f8aef25c603dc7eb41b1809a2c842da8a26835703940338567009a1474b21881d0c1a49d42ff80e10a4a06ac6438473258906ae07296431036035c377876103561b4cad8857f124e24a42a0872326ce1d54a228c7106964c3c5d141ab8ec21bbc2c485250982019c982871725f60e9419a82071df106569428067835603842bb80670d1e065452088cf2c6506560ca806d0356038403394310da603940d8825114d906c60d580e10aee019c0fb9431021258cc7fb8f171eea068438585d2832b06ac0708067021215dcba68c9906c1019e0ca81ab01c2289c1e68aef036206ac07085770a4a13840ca8067144e0f34577889b113a03949b3806d162615f40dc825105b241e43ae8b1e83570654072851503561b64ad88b1283570ec407285150db206aa1d8c0e52352207430684c900ce0f541d885b30b8a10ec36f80c688774da407243d5899216c42df8011077a019405789572aaa194c3408935200e0f1449843b78a6201f4acd43b18db25f1c64b8ff680cf0654026894714fa2c84b1980e10db2013453e81951642039426491a91086207407d87f30c1a49d405480af195215a403384af19410d860fb945884a3159ca3541b196264a1c5884195832a06c4036825106ee1d8419683b084a301340ca81b100da163c5d98c8701ca1fd44c741b183625c8c072420fa566590a0d8c1b106a21b9a0d8c34b032a06c41a7979d173d06c60ca804d190e49fc5d14195832a06c4107806d01ca5de4536420f94d606c60d8819501ca083c492892318e209445d083b5015e038463a91a9103a49d4a21898d06071d747fb4251aada01b2107c0e50a3a331c0ca806d063e0454072851d01c215dc107816311d205ea107c0e5032a01b4107819500da5b94072420faef22e8a0d8c19500da013463d81b1015e039428e804d19521594996881f25ce505407d80a904a2083c070857705271494b44420f81ca14740268ca90aca083c996425181ca14740268ca90aca4cb440f92e7282a207493a852f01f6013407f80e118261b4c9628c868363013453e4195809a06540d88c7b17422494491816306f2071c57141b184a2039428e81b1198e0382107c81f25ce071608a93ea8363013464385770a4a326427082bf2836176c3858674832b0134072819504a2328c6434195809a094463d406781ca159c0268cbd2bb2122421d93d509950136026829301c20654369943100ce03942b38c95041e4f9c589404d8526038429281950da650c4026806701ca4bec3b48567192a2c4c0e28c84832b)))) (q (q (ReplayFast.packedGroup 6 0x68a0d5c3a30347027c026819f0336068483c915121ce3c04165823b073e1e5a0cbc19f034206748a290cf1d32426a0cac19103360cf462283ab22e906460cf819b0342433c81e82cb21b20eac6944185815e19620abc0a5009904fe2b9800728a10396056804c81bf1f6c97387d7254e035c9949343260501963eb87dd01ae44a499e8184805b443486f823d22d1008e1138789043d007e98888590f960d9404f804d057e2a7419f815704561cc200cc48f2f1d004601683c1077e0194a5781ab005a02bc0cb80650b0e0ef400885c30046007c00c80df13a2271407288ad2a4e417c1638681139a2704a8e93b5026203ec16e82d5277e597c82c40e5832e06ac06f89d10a3a037c01680af035627140cb89d1032a2754680899681bf065429480df01ca23140ca8325032e286428e802d015e27e42b6932d104e1f7c1c8834f1371039606f8529005a02bc14880e5027e4b6445a413f852215b409f84f7104e1f7c29d856d027e13dc41387df0a363cdc30587731192225c93f88a4827f12242b685950522209c41087df107a04fc29d88b0827f00b4032852f09320d1c20c865d0c021d92072c5290522065c06f802d015e01944fb88c1064a04fcb7c8a0f01ca03fc4f38f4d1e8a14bc24c8711083104fe59181ae81cb23041de96f9141e0f1418540df8a5200b40578197032a01941de801120be1a040728a1913ce27dc507829101be04fa072c02d015e019400883bd20be1a042e180230b0e549c163819501ca27e44f48a1129520f142568fcf05aa04c2072c02d015e019400883bd20be1a04294829101be3ef4244848b13b5037e2948291038e064403285872a4e06ac06f846501ca06ac1be40df805a037c0d141c7805a02bc0328011077a417c34085872a4e14a40d581950b7e16e4595867b1f1a11dc1c281c707420734510951b05223eea0e6c35d039a0a4488e41cd91ea46944c641c7832e065450c8a1d1b92262a0d7c1af005a065405785bf0b6219420e2c0ff2b1d06be01680ad0b7e007c119900d009906ae016806507820efca578195005a02bc2df85b1013e1954026801f046606ac33c876112fe037c59541ab8b7e027c00f8233032a00b405785b10caa01340328587077a00442e1802302e205e40b991ef05925554af797451d1645043b082d5233d065e0ca802d00ca12744bd875f2e910656032849b035e06ac0cb8195005a14a40ec80bb12ae3e3405781c513a223844e283730ada12148a996d4838b00b4057895700ca161c00885bf0b62027c02682af12ce19648f7907502e205e4af741af83560654016852912ae3e344ec88f9013e01340f989bc8357065401689571f1a06ac460837513a106ae0cb819500ca00b429489571f1a127c2c383bd015e06aca93905f06ea0e144bb89c52a3a12148c3836d11c106ae01680af032e0654032849f0b7e16c439c88ad090a027c02687690cb2192c8cc4197832a00b42948f330cba255c7c683291382279c47289ed06e61c943a1885f06ea5b7c4584195805a3ccc32e89571f1a0ca41de819513ce23944f681af18fe22c482f89e2832b0e24032802d0a52255c7c683290b0e0ef40ca8197119223e4a9380af20be0d6c1c2951b1ff1065e0ca8389005a14a41ae8197038a3ccc32e89571f1a02bc0d541c587120654032802d0a520d740cb851b1e6619744ab8f8d0b0e15b4242873f0bee225c374952711b106ae1de88b511ce417c63f8044832f1604032802d0a523ccc32e89571f1a127c2c383bd0046007c2dc8019118223c4a93905f015e1c944c581ab039a0e1450789f7022e1d1c25f83c50a2e217c85b9187102206dc1f895031da10656016852903b202ec799865d12ae3e3428f819506ba065c4788d652da9065e016852906ba3ccc32e89571f1a06bc05788e70ada4cb440d92a72dc50656016852903b202ec4ab8f8d143a23e4057835b2daa27f406b856d090a5a8a016c02d032e019424d888a805b00b40ca851d038a21fc0d7964310da206c40e92a70c1a559c43b829d18b907164498197005a06542e185c70b621d742e49789069621fc43d9779131e21dc3ce886c835f14741af96df1c76217c3a1865d1dfe068c23b80bb12b6165a0cbc197005b00b44354197832e15ccb9788a1032f06bc0cb888f1116147405b8883038a521c0ff881d24ea19140e341c58a3a065443f91a9103e4b9c3d081c510da317443b41c7877a555c3698732835f14bc440888f1116240440e860d0539065e0ca80110b6247bc1a485bf0b62194c0268b6d1989065604f819524e216fc2e18197035e1cbc0e386bb056a2f1c31293e10af212f20e3ceff0d522caa0d7c1970032008c04f801f0022543c0ca804d0b7e170c2d881af0ca60ad410281f70b1e0de416384a6835f1aec4b14197832a027c0d782350dde1d840e392d1032e1c7c4b18335056908d60d78163013e00440328587003e57bc2bc80b8835f0064011809f003e0044a87819500ca161c1de85bf0b8616c40fb872f035e203c1d283a92a5a1b8a0fbc09f009a0064011801f0022543c00085bf0b621d844f08653204106be04f804d002216fc2d882b7035e33140fb8658832b027c008801f017200642bc83bd032a007c03291bb046a008c04f80112a1e027c2e7804c832f01942c381632bde065c1bc84650d89065604f80650b0e) (ReplayFast.packedGroup 6 0x3c00e81a1002e1dbc0f981f711ee169444a861d2ade0e0475241f7830a031c2c6876f04a21b4c0f641f386a20d4c47b41ed833606847c28fd705a640920eac325114e187418b8970838f06740d088a3024e55720cbca1f032e231c30e979e832f14740d88991024e1bccb40834b2da2224424195a51409064e1a6834f129504e63799680821f18744c840cf937607644b840c7819e06840cf80c7032e07b447789ad03b2262415f819d021e07cc50b875d21ae071c851410f819e031c0c2819703da23bc4d681d913120d3415f8727021e219c0c985a3071e14e43eb87d90fb6307c3e487b924ea4b9c175833f12124b1439b8a0b0da61b5436b862b0aee1494a18900f117e5bac07d8115193e285c16f84e30dd65ac409c877703aa1e64a6341ed935a55b445f92871a19076637d819d03420dec0938312839b0cc415c41c3833606840ec4197830a273c067d7b3018f06140cb80c7039a07dc0e180ce83b30764afe40cf932a15cc00389530706033c057921f138626fc23e852b1dce271a067c953033e00740ce8017019e09da0e1c185040a21f20cbc0c7039a07b40fb8197050a0084007801d002e070c11388950c3a3194ab74227a71e23cc1928285071e1f5c95383b911a5070e0fb81ed039a001c063828503860c940cd81a1072a037c07d822d13f657f20e1c0c7039a07b40fb8197000e06140cd81a10386533c30e8381228a41bc62282d30e1645ca0e1c2852642229a0cbc205044e0084007813f18b603ec2b98197000e06140ce81a10d1e196c35e81c311460c9474241c3824e1bcc1fa8331061d065e010800f027e316c102822702c606140e1870b000e065c171837e8387196c18b82852aae11140e1872326464a8a113c021001e04fc62d81630ae6001c0cd81a118a639d440a978f24661af419c9212840b0374075908c83ef07340c289d703ee264418b8205004204fc0078c5b000e066c0d0941b0e163f62102c991030a275c00381a113760e0405f41f7830a275c0f681cd018e0a14010800f003a005c0fb88f712da18744638325022649641c685610fae035cb658a052c2a22420fbc12702c6509444841ed839a001c0c281a1069607b44eb89bb017e0d444c8979d11ed07b60c281d1132a0da44a941d186ba0d4c4a741cd830a273c50d82051436031c1428185139e043c392838f0fae1f6495392752546343445f8d4301f6089c0f689f50da658b2087c317039a2622063c1850336068408780c7139e286c0fb81af040a59140e84227815e22220e8c725030a273c4fa81d10256429c505821f8da629c20e8c5c50336003c0ce85b3034226240f683310de61b7cb99870b0e1a1c3c48a85772a521ebc0e88e152d120bf420941f7818e286c0c289cf021e0c540cf819b02e606ac32081f713ea406442987df072208161a989ac83ef066c0cf8173035617042d980b70ca6066c0cf81730356193c070804c83e70a444b241e983d222620f6cd0d117e5f6c5388a0a835f5da4385822c818f067c0cd8007035615cc00385c50b6606bc29685210dbe031a0e1c5730b0a170400e85b312de10bc2fd41918b8216cc05680af0ca9043e0cf819b0322001c0d581c31dfa01342e085b30ae602dc8e88650818f043c06341af8b8216cc2ce81af0b3d070e0c880070336067c0d581a1102a07640b681c283b3066c0d08f2e839b0c9430e88be832306144e785c5033616cc0d0819103ca341436f8109117e0c940cf819d21be42ac88681c784c225920c8c19f033606740d081910ede07b43588709035605cc17041c38ae61704010800f0b6605ec62d8c530cb606be22486b28357097c83a804c832f06840ce831705d106460cd819d122a070c3b741858b8206142d9809f035606440c283a70752027c026819f033606840cace97228205cc1668e8a830b061419a8185032e06540c8819b033a088404f804d0b8a067c00785b3034205e40b982e12e8a1894809844d015e450415f8878830b065c04f804d033606740d08185035e06945da41af830a065c0ca88ff04d20afc4834185832e06540c8809f009a0e640d788ff038e073411d824110de17040cf85b30342241c15f818521a507360c88399032a027c0d0907e838f066c0ce81a1038e40a482182e72089071e0cf819b033a06840e381cd20720b9c81341cd833606741309034838f067c0cd819d205a098481d41af833e066c0d081a50632151482282bf050e253a0cbc191032e0e640cd81a1034705cc6824197832a066c0ce819703463ba40d741c38c4608820d7c09f009a067c0cd819d12060694138894a832f065404f804d0b8216cc329819703470cb4a044197833e066c4c68647086d06560088191013e01342e285c103360084007801d0b6606841cd83a5038606540cb8653131a191c8ac9169059642020cbc0110b8200841cd800f003a16cc2e283a50386027c02682ab120606944a5809f009a067c0cd897104563db20cac191074a06740d08adc8323027c026819f0342068c2e0819b0b6606bc0cb8191032a34a482b823f23e243aa0cbc011034217142e0819b0042003c00e819d0b66065c4a781c7075631140e1897105ca0ba20e3c19f033a379a0d7c09f009a067c0cd8f01033e066c04f804d20ea16cc2e081ab8ed2194a0d1c09f009a17040cf819b0b6606ac83a86530ed2)) (q (ReplayFast.packedGroup 6 0x44c92c89cb0a4a304c369851d004356c44ca40178a3a066c0d0831506360b844ba86d328120d2c71d857e801f003c0c2801d0a665c840638995002e159c34492c511be2144929880b01f6042449089ca802f1b4c0e1400f802e003c00e81850672242c18a810f11be1874b90819b0342254c5f2836d13ae1d741be87ae802f03ec00e8185062a5c8409880c6801f00740c280c7001e03ec0848c171395003e0638185003a274c05883390a66170400785b3002e021c07687110e1a008436c89cb25be13744e18651081a4d8a076c185018e007429983390162005c04389d31216066c0ce80ed08b2271c24180eb0bdd03b60c2801d10f9021e4e982851216159c0cd819d0b7616cc4df86270916180c35085ef0c8a270c43e82850efe124c46f89530952271a00bc0c7030a00744e980b10672242c299800f0b7616cc00b8139029226fc31380871cee122c30180ed13961b648c941398286031c2c68185003a274c05883390a6617142e085b30e161c0438686df027201f4b9a92df0972270c32893628273242c0078017137e021c245860301da4652058c01d030a0ce448580c70ace17140cd819d0b6602c44e9828300ba05140a181390e021c3436f8e1505360f7c0cb89bf0a360eca0cbc07d25be102476681e0827306740cd833912160a0c0a285670272065c0e1c6d92862272a0cbc3391216066c0ce80210e2220640a4c07d10f904e64e98339121614cc0cd800f033a16ec2d98017137e189c28d848b0c0613dc40c81e1103e01740a28087263e39dc41684011396271c1e28493138502c600e81850272188438683150a665c8406380b101f604c608489cb0db2248440687bf235a2652058c01d030a26fc063819b001e16cc0d0822d1cee272c36c887d016204c44e140b181620d2209cc185003a5c840ce819b0672242c40c8145021e237c77a875d2176275a087c185003a5c8406385c50b6606bc91989cb0dbe0d2c36c80210eba275c3c096ba819f0c5491a401d803a05cc09c402183360684b00401d818e007401080cf069607442b388f72466231c28e932d103a18342ff8a13043e56c44dd40cf8042031c2b3819b03425afc06784e3021e14540a48a12821f1c9492e810f24f90526010801d11ee06bc46340cf8ace066c0ce81a1265a5eb441382850fbe0e4418a832305c23414369870924ba088448d4021803a031c2b380210b8a16cc06781490e4e3ab40e181d9038e06bc0cb41c783aa0c541928317038d07561c8820f0fae1394271851d183e46bc45141c38336068447585250eba304c8188d048293007446d80c7003a033c0ea92b5072226a43ee81af22525b4c45340cf8e7a052446d80cf06aa253a0a4c34d069e089c469401d8042031c2e2819b0b6606840fb81ed0dbe05240cd81a103e6070c00e41f386be26ea0f6c1ed06b606840cd80c703ee253a0f6c1a10336031c0fb856703aa0e4429287d910ae304c93a85412485070e3ac928d0722043e369831505c1007600e8325062e043c46341af8236162c26085272862417c929814d03f21c0420941978dbe05263ae81ec827306bc2e2819b0b66068409c81090dbe506a09cc0c7004206bc0e1819701f604e40cf819b034207cc1198149118e1d740ec92cb114507ce0cd81a10a3a502cad8413983aa229c28e9643103e209c97387df026e50541c8811112e20d2c09c41c381f6066c0d081f7182e07544d4958f0212229a0cbc19b0342236c3938197112a14742d2857f11ee1b4c3ae9184835f066c0d081af0385065e39380fb02125bf44754193a86207fa0a4c3210ace5bbc7128641050a06aa010c0c7029226d40ea894f00420a444dd819311b6033c1aa856703aa0e3c3ee912909ee266495a97ad2d6626a4289851d0906130437788a7187e268a0c9c2910ace1a44b3a835b1e4e182c4d180650a82146c05d86f9133246f44ce402185220d7499183b8803b159c010800f003a005c1c892b50fb21f7442b856124ea5b7c2a087352b2e231a0a4c1f3018e06140c9819703b205244a5898d1146046c42688752b4a02ec4c08f69015e25f20a4c56704661c9c18b82350292230c148838f0fb21f7493a912912121cd4a2184f711761b4c45984d7115d05260ec825f0dde2234299811b057e162c0cd819d0b76068476d95a5123242640db8e31214605242fe425f857e0c5c393856705220e3c3eb87d9183e49d417589090e6a06dc369943103fe3b6c4894235857e08cc44f8969023621c476d95a511fe25742d084830fae18142b7419783e6061406385670b1a066c0d0876f046a0c5c15f92cb032e418494482dd02e63d5211ac1f3030a031c0c982330e4e08d446188c71146049c43481c70822569418a889f017622dc7bc8483209908d60f9811b030a1874415423386960d341a78353044e48cc463422783b2252a0c9c5670a3a0c943f0820f032e07640c941f3818e066c0d081f303ef15f412882cf05b23dc20f9c0c711e607cc44a83250a3a5de4b21820f11ae209c1a594090fbe0cc4bd288ca83e707cc0ce81a103ee0d2c1a688d70df6047c18941f791e60614010800f003a068400b81f70c3a55bc113837d1271089e00b801d0042003c30e956f0e160ce4a1888cb11d61684948890883ef0614010800f003a068400b861d2ade0afc1be915683e7031c2c681850042) (q (ReplayFast.packedGroup 6 0x3f1c0e68fe683e70d64a2a416d9b4635e4684834f02d9070e11c950b218905b66bc8da31a1205b4b6341759b7e03ec6668ddc82db368c11c8d791a1208acb0687d70fb21f243d592750c1e0cfc96282d3048504666bc87290236368c684811911aa0ccc3798805243615ec8ef89df244a070c610830e823348cc1a5811b142e569405782fd1bae37345bb8dbe8173025c0c180a51b4602e408c8402823b097c2ba4119a50e355a05cc0fb0212305c6cf40a5812e003c0c197a3014a369c281880523be09c455f40a5836a001c2c28533017226343798805014a477a076c56b0db20d7c3929726814b3804bc68269063a029404a804d0cae403205cd7a3062e045cb8282731bc1025e3b08097001e548c08e81190a120cdc0a5802f046a02e43f7854b018e05ea05cc3370296548c01793c90a660c2c0bc809f1a5e298204bc7610ed607cc0078109020e0cdc116809f0a6605cc0b6817506560eb44c682b50ce209a404b8c9901721b24af391ef0f0902e604f8671063a195c116804d06160ba434c906705e2451c07680b883e7003c19b8761013e0134299818302fa0e741d183872a161bcc4028d2f03e6387c200865724d60c720c1c2a3109a003c06d92650306041c08083c11e09036e1518533023648cc2c5835507664b0438280db0edd0ece13282a3001e0a7455f435585465e8c20b431d816a0eca151c26517d208b452a426585461064bd18c0d04ca477c07d8109182e3022132c2a308322f044c6835504ca29549df8b9b036e0c744c387d7183e5974175426597820d54bd18c0d02120994604441987121bbc29985892466036e3a580da880f0bf40b440db801e213408d841924a6053419c80db005e3c14539840688332134048800f0236058c14e817302ea09a403a804b0a2220041fa8a671c710a8e20c8389082e30420dac0072862417c08481b505465d9a20cc41917820d74217833323be1c9491e80fb2e563022217c4191782263418b86e917ba597456393ee88331cf41c48417801e105c426811b0b161dbc2998007027e041c08080910782009478293a310021c1415c8a671c72051a20bc00f053a04fc3b7440d8236162c025818906fe0074b614407a68e1ea2200cdf51c7208ec70e4093806e05b490a809287f3075452c81d884833fc47ba82411f6d0fc637982c706210ede1db8369171614e444343b78c765ac2008c011076d063e008818e87ab0044bf043b580220ed20dac01103690f3e00886f0879b00447ab43c1802252120b4c01102d109560088254877f00441e743bd80221d421dcc01107f10ece0088eca87630044a46439f8022424a1cac0112121028e00880a2871b00446c643758022156a1b6c011245d0d26008862884270044109434780221e1a19ec0111fbd0ca600897c686270044368430b80223d7a17ec0112b510ba600896c085cf004460c42e58022184a170c0110c290b7e008934881e3004407842d58022452a163c01123b90ade008946e855300443bc429d80224eea141c011278504ce008813284e3004447d426980224a0a130c01123d1097e00892da846b00448e3402580220092119c7f31dc908b619b8011001e5f1a113c5b32cc907de3a78a0283e7027c275804c834f069c75541ed8ffe0c641918327167107863f3961b17d507560ea81e105ae10ca0f0cfe505ba3dca0ecc1d90ba62ea20eccf131e2a0b2c78541d58b9a3c8a0e8d6bd1579070e829910d059643f20d1c5330e39068612694190346027c0d0812f02e6070a0e3c0a7016a06ca0e1c09f009a070c7b78fb511ba0b5c7a541c3813e01340e1823b038e237486e41c784760b5c46e8f3e8387027c0268f731e160b6c70741a18c6216b4a0c80c7089a110c22781a3013e3af402681732e8a37ec06381a105c1068ea0c809f1d7a068cb7883a903ca579475541b380223d720d1c0c7089a05cc3c741a18af229dc7594197874e0cea0b5c2d51fc9031e063809f0366027c026800102d506565148a2b287a28b20b5c43f2042027c06397e902d506162de952d0dbd05ae1d3843f1fc605cc21f95dd05b63c8205cc0b9097a025c7368e6a8263027c0b5410f813e021a063c18502e6031c04f810f05524f941d483a50329043e0c283a9074a05e40b9809f009a043c0d280b1018e065c098800d032b29647554131813e04c40ca80e72a29065e83e814a832b04c407392c682630ea41d2843f000e027c02680011d222c245838b0b26c603ac73d8130830b027c02680b1087e3b82087c43f021e3dfa0a4c5252a5a5a240a1c407053504e616d903e826329dc05c80930036212a087c09f0162000402640ed8c96191c6b440c7887e02c406380ed0752068a076c09f032a0132063c09f009a0e9477040b1813e542a043c7ed012a05c40bc88548043205cab9802109062b4a010d573159d007637786f306fd005e00891a72572452a007c185003a005c46f80c7001e22ac28e80b1010e03fc4e5852518261b4c01040b1803a061400b88df018e003c45580fb010f1474b21881b103e4a9c9738087125e25d2043c19d03421bcc0ec812713ae0c3cb408315069646d409b4017802200740c2800f1156031c2b385c50b82066c0ce801701f6519cac78bab103a0c5418d832700ba49d44ba890b28123244112834b0c4638ec4e98e4d009a0a7c43e4017802e) (ReplayFast.packedGroup 6 0x359a1f1c007155d0f863ae861906fa20a21ddc317022e0d5c91d83ba87ab0c5c96443bb862e045c1ab800711fa14e410383b38da61b6426743adae0a001c7e18317022e0d5c91d96e516a20c5c08b835724764ad447e8d770a72565c103439fadca2d2a189c313040d0e762d5861684271d74b9686ef0b1214cc0078555023e0ccc90d857b042619acb1984c5209d0e6641a85591e3d0e1e2b59236861314cc19991df100a55c4080830886271b4c1894363ada64ac445c42b5821a130416a839500ae0e7a08ec525201e1b7437784c1073e0f8c1f4811d2d110996acb81fe803b143c00e859284271bec2c4811f001e5cb4299833304261d749e0866b0af64ab42628b751b95097e2e585f103c618220f5d16f21c208f48874131a13a2d6a067c5e7056901fe34686110d2a193200bc6230d85002e057800f0aee05cc1ea93732c7e163cbae82c309be16bc6114005800a039451d4005819e2bec00b8b89000a2d741bc858f02ca4b8c09880f7169e0afca198b32800b1cec0678afb03d62d745998265169e08ac0028275218a0814804400583d6005c5c480cf15f60d8c5a78b3304562d7413281630b1201647fb874b147602bc5b990651f961ecc72f911521ca2da40c5809d0462038c12f807f0c4a16b4005800528b50d8e0f58b5d019e2bec00b8b89118649fc0e3898d169e41947e5834d22dd07ae0678afb002e2e244618379038e07aa067ca3b015e033a0f9d1a90db25892067cb4f002e2e240f98059019e2d742be83150e4e1bbc12892871d5a0c8c369898d17022c2c2929557239a187c9ab8c1283e7005cbd98b88819f49c402c8567019d07ae8328fcb0ec24602067cb4f03d6033c4c6801717121a2436986d90ec21bbc91a8b8083d7033c4c6809f06c607ac06390651f96567a0f5c579019e26341b1801717121d8415f83af073256f2067ca3b002e16d45c44017819e2d7479480170e7a33ec0514111819e2d7439e81eb131a20ac98882bf062e044442d87c503e507ae51d80cf16ba0e1c0f58b7306a61ca40938b332b4a298c5bd438fa922032441c43878e7a028a1aac4c72e7e118c1cf41eb8e7a028c0f5898d002e158c28a80cf16ba0d4c05796572f5907ae067869b16b9033e04f8b4f06aa263498888590f960d9415f833f04562cca00bc73d0146005c5c080cf030607ac0ff40cf8a66033c04b86f4819f163439e8d9f0ede5b9c2bd4017802e04248ef40178b1a1cf4461872514760d545ae876f0de6033c57d858b024e56942c9841105362dec5998017069602ec1ef847f0b51033e946875906be1b4c067839086ab28ec2c78afb013e2ccc1b98b4f02ba56b40578b728657355c6ba826b169d0c2e04882688473476c912857a812708e404940878472021a183c2392fdd0ba611c8ea8856b08e43d342278472089a011c239004506a611c84e0809b06a4026409f813e0132159c23927110a9e11c8a8a854708e429a41038472040a150c2392a290a7e11c8480813b08e404e429584723b7a13ac2392a1509ce11c8294827b08e409e42718472323a137c2390c7904be11c812e84cb08e458f425f84724dba12ec2392855096611c91ea84a708e4ab2424b84724b5a124c2390fd9090e11c91ee845f0974026422d84b201320e6c24b00990706129804c816f02dc02640b3816601320d6c2490099064611c81ac831708e4159417584720ad20b6c2a700990496150804c823308e432c40e3847208ba056c29f0099028e05180590a5604940b6921f26ee11dc24e80ad13a6369c6c38d9905520f843928e4917d102b6092852b26ee127423b921f01c62e245b48b7b0e4a10e405640e3824a14ac9bb849d1082001c0718a1f1ba2376c2b6842705523044ae783bb060e35f2071c12502ea02b629593770e4a127423b8841015a03ac02681190552300c5fe956b0ada50dc21380e282eb15cc003832506be1c9479681c11a8505b60528058824b2bac55f8ab10e5204944c680a5234628ea092c1251476029605294ce824b1bcc55f85730a561614a1d956d03fe295426081270a222f3c1f984108233001c0cd819f032241d2051d27100b301640518165021630345c2809f009a1d5c6bc410b8146263402c974d1bba35e42c78c0d013e013448488490f92121c68440a395ce016405180af018d028e02c822d170a35e47fb87610aa10166051810b1bc61bbc6848175131a16240b6804d1b4635e49438c0d082201645c2826f0a4a0a6c02b8119015a235208cc41101761c9c0ba898d0232368c18b8a17071e168c3eb87d90a7209d493a8dd7258a31cc36982d5182501666d18175131a028c6bc9287181a058c0c582bf0216378c3778317142e14cc13282431ca2235402c81cd1e120ae484b40a382ea26346bc80a3250e3032051c16d009a285c5738121024a028a0bacd790e4e368c50b825f181a55b45738b85023e0ccc8ef963323ca05d212fc10b24fe378a121c29d080d073629983391002393c38f821b21e104663f88da282171cf46d18a171af21dbc1a981cd170a04647348e6724663034970898d023e31443798333243615dcb19905f06225f54085840515a9046657381cd170a1cf43b78119070207ae08f97e30666477c8f281ea823307345c2873d0ede058c08c8824839b368c0b6804d1af21cf43b783251d0e26340568da311aa))))) (q (q (q (ReplayFast.packedGroup 6 0x21e04381cc830b16b40c2404d824a013216fc07d09490a56291841a833b084414a4055833a01520d6c2e903590a762bb868e825f04bc11740739012027a034c07300d208d40bd810105bd05a617e829d24a6046c2c983cd05e605a20ddc1dd0375087610e871487630ef41d84155862e1eda05ec0bd0cce055212ec00702ae025412e81aa886f3f3454140df86be037a219cdf51c7208f472f40dfae4a0c9406f41eb802607aa217cfab145d08fe6fa8e5f047e387202ac09100aa0092216c98d0636001220cc00700ca2f2c67d8bcc882f34ac0328bd0880f0c6c19290a91fba3492201d52d2551084610897f683471bcc0d142cb8596100c7c182cb85b20b2c7ea4403859e3dc2200ce611cc60c021fed219281a5f121fdcb2d1fcd0fce31f8e0687c70ce40d143e18e322bf438b41e7800e079a1e8c1ff156a0f1455b4203800e080a1a4c75d06910b461688f7a86d32a94560836915050eee03681e10fce0d3c0328bc287671c2c6ea95211e450eb67288e2905a639f21cfc53324a50e660038b59168608345ad43939fca128c7e44347820e09a4bc6834686c3394c71582d31cfd0d0e009962a85a33c741688fd08657158c60e431386262bca17dc2fb06750c4e5e9943b17cd0c165cb8b9128762bb20f4c1e920c20c148ad431180260e04187d18d20f60b4c8ab4309a31a41ec16e8f6283e307c47c2430585ba3d52158c007155e28e454f8e8715d1079e0f38d188263001c098421f8ece2af20e8c28d043e0742146cabd09122afa10fc21f04d6523c7668d9084d7072455f421f80b2363ca4781c88437292c2458a548427001c0e480650266120c5274209800e2e640328c48840728e40fed43b155d07ce0038d6f1ba650ec5bc41c9957a120c55c418dab4e120c6c5417f800e2fec0328d8e8267001c52980651579042e549822b14fd020616d901480cb0204032815d06a21c9c2b383fc81030194ab6800701022e9451c40edaf562cc2040c313000e02045d28a9e810303b44028333023e1bcc299817d07120e0c2c4821302160c3c02780811c32372c0e493010b565cca040c805023e1bcc199830f009e001c02c85890a66003cbf18081040608240fe88d5299a4c0475a874b0e9e09a40998e470bc62f1471f4133860a10b43f4410b81da01940be83890706001c109810b023e5f8c46a82bd02ba0d441c987d70f921c9c1a1410b842616244028333023e1bcc085810123bd042e53b853314b20b24099974681db0ccc08f86f30a6601941a8800713420c4453b830901da34dc72c832314c903b608f83330de60c4440289a10a660824980922523bd03660b981d4806700cc158824280cb0e24b1f80d90ace03b4032810b2e5a2a04558835b1e4e182c2a085150a361be40ff8aa72caa2aa2085ca5d01b203b4032831306462a4c08f86f304262ac414c97a50d221f745559129235224040ff95b9154d03b6032800f01da042c6bb96331565042e07680d9062634741b0806481db03640328ba5031a33ec0ff40d98626001c68c806501b235ec19991df247a03ec0768d7281b3001c03283131a320ccc91e800700ca03641898d19066614cc37d817f023e20148ef810b244a0c3c4328e332ae22aba085c313000e346403288050216336c14883330346001c7f28fc50646086c621417f800e0eca099c1a30b5e0f4206cc00706263464109806580ca0364099817f03e600145a3864509125acc40e92750a8624b489841f387c20d6c0f98cdd06b633520f9d6d3103a49d4192958f01f6087c399417f826603641c4806506560e840bf851d04d6182c66c417f968e2d2c32281f2826704cc0578a2c8267036403283e106b63374192851d07c20d6c062826b02260e2418996d32b1e209c07d87df0a76336440e92751036035c00792df2a5a49841e186d32f5215fc39985410a7a1c8c34b869502fe02ec669881f263e206c3fc834b2ac20fec1ef8133275e35c4ab48d1482671b6c4b98cd7015e04cc55940d980ca001c5a6805902260c94ba78d7301b23cb41c885390a821f643ed960924ea4b9c32287351ace1b4c93084d701f63d646af40d9800e57fa032c0650712001c146960301b10a36032838902fa01b41898389000e0f8459b8b51018a4a3467d83230da62d2c0618b0281b3001c6bd89ab135e41445a6406587123d6c3ae86ef001e0e7c06c83ad0a4a1864711834906960eec1f08b2516060a344c3856700ca5eb405e851b16920e645a243e18a3a044c19294028777001c66d8c43051a2abc0b68fc681b3001c06c9095169903663ae91a904d6206c4138b2501ae1f7c1ad8987072628b458182851d5a188c2a0947b01b22d221d6c0071ae62d2c66c851d02260c941ad9402873f1d74189817d0712001c68c8b37073e09ac68b439f801e1bbcb18854b0bba27ca189c39f07760eb418b811706ae003cb8588fd0722144c27185390fae307c17782bd06250e7e1f083bb062e045c1ab96e5256a23f429c82070da60e7c5a794311ae90e7e1f083bb022e0c5c1ab88fd0a725b9495a970b0722081c36987dd2252165423b851b001e064c1f18f25073d0f8eb1987c11ab9064e0c98a2c87c30c5c60a43bba50e0eec1d68317022e0b8c0be8389000e2d3492c86ef1ae60f8c1f0805887c70f8c00383bb169a0c5c08b83571e5a14e4b048645015e) (ReplayFast.packedGroup 6 0x28ba09dca23071201941819008826f288c2c48a29145a0d9c0ae822b090e1f3c3d68137145e3d6c0dc90c51c7228e42b98248826f28b43938a290456044400287630546431c1bb8a2b037e06645124111945a28a411586470489042e292801d0569012e025802480bf017c088810a8233155c76182348223007c09d925c8217017c2b380f3ad56288a02fc05f01e65c1451540f38e4a005c14e80cd9d5a07fa02fc5670e4a0e242c6873d19f607fc0638a2d06a61f8492e83230da6030c512403fa96a2ad200fc6d30231005e0668581002e00fc394801f06d6057454e8567131e28ac02f884910a2035c953912918c21d0c27884e309ce19740c38597102602ec22a8477084a11c454d401f802e007c0798a2b148a162c01f80cd1fba16940ff8a95098215dc04f810b14fe09241db852502ca06a43b481bf2082069452d40f3802e007c522858b007e033408d92330696159c02f88490a664a9c63086e101e607fc260810920be07e4209814c81e7033400f8017007e291491987290e7a5bf407d926506fd007e01f8e8726222a7442c853924ea007c511805f82ea4b1200fc03f057e0d9498888590f960cfc02f822b1d0e005c514873d003e5e7a02fc0170e7a027cbcf809f007e3a1c34d8a2e807f00fc516805f01e6291a02fc01715260dc402f40f3a4660d2c02fc03f002e2a4c06693b310b249d4b5d86d30db2064a01fc01715261ba4066800f0a3a03cc18d8aa5013e3f740ff85251502181c1b78a5d220213bc145847706ea2ac200bc05f002e2a940328a47024e00fc51680cd0eea5c8a01fc0cd0e4a031a00bc1c7024e017c06685670e52001c39e85930696005c28e8fdd0afe590c35b81ff2d7e1b4c40f84f114e2030c97380fb14be0c9c09b4017838e017c09385930696033439480c71eb608bc5178a29007e07fc484820d1092214c23b92a70fbe1d0c5c589870cba005c088403f819a1ca402f81c7018e28a451781270b260d2c20881630b161bcc7ad822f0ace1cf42608577053601d401f86d32bae4b1492f86391092214442984e3254e44a43ef8b8b0b2e261c0888477002f28940928016807f28a451781270b260d2c208800f000e1cf4aab8a71018600fc0828a250782261c68d8a34838f017c06685670bf2071c64a8a48838f1ca406680650b4a288c756826524b9031e19991df247a256202fc0cd0e4a071c0ff974d00be28b428e857f0da6022e0b98a7080bf0334292832d2e9a159c2c781d30a3a3254063876928023e3c525808b147e017c1938ec6818f027c0638a550342191c25885e1149e09f410d41d3819a159c2c78c951445071e3928ead019b001c06681c703fe1b641c388490f924a9c5578f5b26222a7c2c78a53090e2a320e3c0cd000e15dc0e38a39155e3d6c7438a9f0a4a06a419681d314ca0c9cb3541d3819a3d6c0038aaf0e7a3e3c05183b71519071e0038577019a149c0848f5b2e962abc529892b2e9a2a7a066c0070e7a027c55e8aaf06a6071c54f82b10dd204ac54e81ff0a720334a1841c7813e04cc09384110b161bcc0e391df040607fc2bb8525053654b45389471016e055c02b85e915760f620e3c6f3013e04cc0038127082202ec546858b155e2af41a98725001e03ec4d981ff0536043408283df07822b6ca61866710ba1ff4b228461084e2b4a0dfc09f066a134c15597eb096a188c15386f31ffd05d64848264823350c47c040d582ae0092065c0211fed02c62e08118812f0b2c1c9409380a640247ce405385120a2c55f403b8ed20682010c0b10752091c01082af013e418c6624021848e0e8c1d583a9013e1dac01080b1037e00ec3b180532e7a164c27e850d012641c404b82b305e200bcb1140978b2614340b1857908524e043a488bc8127095c11381c680a7161c0298cc504ae089c2bc8429016a5adc237874909fe0fac049828280a705d42c380912bd2260cac0965900a60a841f582250af210a49c0906d0e9a08fc1ed8450807706fc0588021048e0eac1d4809f0196025c15580d5012257a44c1965900760fac11293810d46331206accc504ae10a4b5b862f01a9025e05882470752027c04b8174819702c4010824707460eac1d4809f2e7a48cc2c780cb04ee05d44d284230d6a41cc0e98c2a84ef0e8c2c9850d2e7a06fc01082ab0076071c9c085bb0b8219ea01dc2ab037e02c43b582470752027c1598257005e00ec99d82f120e106fe35e80b1048e0ea404f81bf089233120dfc25719890356237847107d21ab433d40978d6a3312010c7610ed2025c3b582470752027c06a84b900423fb206ac0a701c6331204bc76b07460eac1d4809f0d6a095c113844902ea03540df8097014e02d413b86f3058e47d4152830c84ef10b47ec41bfae7a19fc0df8cff1fe506fe05380b504ee0b1c1748c67037e0a9614180f5004909de33f8277054a45c213bcfed0906122c547866115bd035606a97b9038d09c6bcd8268813313ec2858671013211d2123c271013e0ea4123900c84e300e4834809e848f027c12385ad04e1020e761808284df03c409f4249849209bc91680e2840318d403940498a3a0124b6941c3851208ac0e1404d801e0d241c4833b009a0a8c100827685fb3c7c2ac875d0ce61afc2368f5107610b9621584c10a4656e437e86f7077e0b949d84033842200ca174d40907e1)) (q (ReplayFast.packedGroup 6 0x3c05a97a30ae64744052871106660ce4bc7852d00321274154867f07ca0e14009840123123b4c0f190b8816b14b42b980070b0a0514017811902f500ce2b991d1299e001c8328033013202d419c818b07a6090205ac00f2f1e14b4bd180070b0a4e8c0a584f5068e025405a40998e0a4e9a019c57323a2419400781b52f1e14b4bd1800700d24024061803904220f4c121803312d601bc501850f279212dc1348c73016a57e404c40c3800e090205ec57323a25e3c2968007100a1bcc4c180bd02ae02548328033060e06aa05ec573000e003c402806923be040419986f3023e031c0da91d1299e5e3c296858504d2063c1a3825504e201447208553096e11d40fb92032e364c0205ac385060e07aa049c647016d006e00c97b3154a2a5400d804d157a17540ff80538a3a56c4b2186d3103e29c4973894480372a545528019003e2af42b3801b2e5a297c18c82bf258a1a244248a49183e48cc1a58f871505006e54a8aa5057e14cc00f8abd0ace2afc962868910a22924894811b003613dc54182c1156a211452f82b90f7a06dc14790888047470c13f401980322af4029804d0a3a02d407d8023152a04d4497402380322af4029804d0a3a008c0ff8567017a024c06140bd817a02d407d8053009a006455e8a5f085e0c9c26c40bd804607fc2bb936b016a043407d8019157a014c026851d0a4a130456081250ace590c40f92e7125e2a543798aa5192a56c452486d30b16049c06195570106152452f9209080a075a05ac019157a014c026851d004607fc2928577201e024e36995b11549014e01181ff00322af45608125053a29242b38c951549008e00c8abd0a2a158c0118aa48033014c24d8abf017a2adc2b98645012607fc00c8a95092a02d455a823310b1006604981ff00a6126c55f80bd156e1914560872501f200641a0804c812702f4049405395724e3c02940bd8ae21a7c0298ab8803315cc00c849501de2ad2029c053019e047405e8a48819f2b0455f865f08a61c9455e81c90ace165448890d1103602ec22b87f9254e218ca3c8a95069602f433e8a4880a704945608abf0cbe033c5608abf0cbe21f405e8a49024204fc2b9811d01e22f3c07c834b08ee2a549d9885d107a545c0298a8282432b0455f865f08a62af43b781c90ace2a0c33f93d123362a5464484ba823b2afc5608725016e03e455b809309421fdc54a40cf957e191c52f82730576069488a9117019e411a05ecac10e4a02f454141058aee0024086817481f32afc093858b0de62b0443e813f0a5615cc54184110b3a00dc33080912f820d54706802500ae0ee205ec373017903be5248ab70c8a2b0404981ff046621647d740b5886e2b02049c57323a22afc55b8ac1024a21f40da80ef009a2ae424a8d350ae614ac2ce91d10b0a04a40ba82d502ce055c787900904b9008e5608abd192a20dc5248023152900fe2ba81fe8047006c5528163157a21f493f8127024a2b041b48a8303121ca405d80b507822ae453194c3156e216442f80b728c61f2c8948275045651a402a8f0501260a0402b8285050e297c01180b70af239d4ac982950a7200fa011c32f004502d693f80b4818f041c8ef401b818e006c54a8f03024200345528163157a21f408280f9033205ec092973f023a064c2cc819483333c0c00a80d30af22adc2bb854b28a600340c9837f07ae0f4410f8f1f097a40120cacaa502f63d6c16180b70e562adc78f8d01157d041600a887d04d2041402685d503fd031e00a8aa5157a21f493f812515821ca4063804d2fb607fc2bb81050a4a05d20c9c121098e061e00e8d3e816b049405a8ab7007202cc3258aa504ea2a0c115975321ce439435a809282eb05eca38823482531bcc09483e72bc60a6a0b2c0071a9235047ee8b3c8277005c07981ff041a2aca09bc5f929f632fa092c0171581044600b8a568207003c1b6833307c103ce003801715d103361a8923a819701340898115148902fe36c8386809b013451e80bf145e017c51c938f000a595c514866106ba415205fc0bf24e228e205fc567009a28f4079809f009a28f4514858f14563f3442c87ab017e1da4002828b022102fe05f81ff009a28f4514858f14563f3442c9275100d02fe2c78a2b009a28f400b8577075e28b2026c0cb24fe28a40818a2f145a0d3c065816310d228ac15f804d000e3d6c1178a390ace0f5451280bf000a595cb8f87d90fba49d489492c51212510c27b86d303fe272451940bf8dde16243ae8623024a1b1c36084770cde08340ff857704c2141a026c04d145a28ac15f8103145e032c05f8aa1067603343ae9150819b040c5178aa1057e1c9c514834f000a595cb8f90f322a21f6410c874f0ebe49d48a4914d14721a1cb6240bf945a1c9cbae91db027e29c40668a38809b28ac5148103145e28b41a7804d017e5d748ed917314e23e02026ca29020628bc5168a2b062e01343938007147204dcbae91db14e2033209bca29020628bc1a782bf196a1d74b2b81c121e901361a782891eb608ac887915d21c24024129804c8207032c04f83790ec2040c2c794770329032ebd980cb013e28bc5118a39026e595c0dc8a2c826f032c04f8a2f1446019418140cb9452032c144828b050e28bc0028a250ec606fa065c137027628bc0108a231452032c1cd8a2d02063e92065c13b0196) (q (ReplayFast.packedGroup 6 0x58c2c9939b06961d3c11780070ede1bbc00880630ace5afc0028683050a0134bd680ad0a2607b40cb812f0e390046011806500c601c4014804301b601e429980650db2004403e807f01122144b7f80b6811344a440593b70c66084c10d83c3259901fe36c80652352207493a890922622f5a03ec6d90a6602bc03f807d25fe0224210860d08ee544203fc5150ad61b64264807f103a183493a86331212099a03fc4f7290e2fb2008c6d900f20194003807f10a2202c0088bf30ad205fc0578a528023019400780070022294a03cc4c90a66019400380fb02021b642b58c1700fe2144405844b17e62f6c0aa8bcd019e0ccc8eb8a5900f101fe003890917b5010e03280710052018c3ae8043012603ec032800700fe033c369884317e6145c2688c0e8127477c03fc065000e01fc60785150db256c45ef407f899204ac20c40438eba019401480630086211c08840438eba01940388029000e03ec60b8c0f17b60d4c4d94029823a003c29981692466018c003876f01b61d3c7ad822f0052010c0e0807e8087046c25d84bd271631cc13497d28053046c003876f1eb608bc919874f0e9613cc377800f0a6605a4426858b00c6211415c94eb00fe024c9138029029a5f4c324840909721444263838c80530fbc117800f02d2213408d81630b1604b40bb8101020e051403a83c1083e144440c80911ce2034c73980431c2e37940148e3e8127003c426870b073e024413840718a6601940078063000e024c3b780db00e248cc0b4874f1eb608bc04b870b02e60e7a04bc6ef244e0f8c909868280e3019404980db000e1dbc0078063024a58cc60385670266025c369870b00e22fc4a59881d24ea04a2038c07d279e47940a982df00e1025e0318065001e58cc0038c070266033c04b8bcb172e0a640a3813b0b2d051e03288270fbe051a09dc0650276051eb8f834d17b104ee27184e500ca1f5c60f91af17b104ce245848317e21164600412f80c61c2c454812f1fc23f8c34a8693072d0496049812503fd04a69628bd8824b019406d813328621b4c0328a471d0256c4526851b2caa292a049c093023b1f54919875d06fd024e3ae806301260eec06786d306660194003923d18164974603409380ca53c41c0809328621b4c385975d023a5c1449c8bde823b01940038bcd24ba105a049c06518165c145e540239eb603940114089a83e18cc07d83c32bf501c60a0945b2342489a01fcdc516a9008e0038abd00461d740924023804600fc061859902fa02e4b5e80711aa634042f08093008900fe0118063024a1d7405c96bd007e022436986d9019e50c469292871aa502262b38023024a1d7405c96bd0b2a207493a965b0e664b1432280b71a9d00fe2b38be100e213dc5f3881d286249d436992c517a5008e0118a49007e001c91980c301121d74279874f1a4a343c0e8820c8113018c08d8845018648cc299837f019e0ccc8ef922500f35e6c5aa808880e31b6410693b7103a183493a941f0e6603ec3228bd32fa6353a011c023007f0b8c00d4023804604744289129235200fc69096551a4900fe2b38851225216548d4800f000e20140388079046a04a43b780b903a209ac7668749007d04a62b3885122524cb4272884901ae05f43ae83bb0642186c0c0411d80461f5469096551a4a242468740238036018c06786d3024a1d7405c864500461cca028c11f098204242bb905f247a149cb1995252b160cbc0a680511e91046628e81b0819f0ccc0d140999f9205ac78a409780f602641f140818102407a043c09f00c6003c16182c101ee51042d785b70b7a1b3c00a82e7010e0394a348188810f0b0c366963080c71c24388808700c608b404b40879eb6027c0fd83a70251018e384811d074e29dc03181ad02e604640434063823a018c01083a7013e1c240fd80ce82732d6c0328af881b308b406c4135800e3554a1d8d9c823b1c4408e812982e61c240ea4121829e047c07b411d9eb608b208cc1191cb6389c16b8dee8233046416c82dd1bd504666f482db1c35043600b80f315ae39bc09d40cf82e6033c74b40f98eb655a42ec40ef823e5572067c1391d15018e1d386b1034100ae2e586950be2011c01583f704be20bc41888330f361f943be94d9078e0f240318115086a4d42061c109035d02f607f804c816b051c53740a59fba3672037c19b033e06aa027c44920c900ce2b997a3000e003c0198069009e0062019c00f014a533c29685850132052c27a8033068d013e00780b5014a15cc8e897a3000e01a402783832cfa0ae403780770469013e2b98007001e01a405a80a5299e5e3c29697a30b0a267c0198269031e013c8ea967d070a254405e8089068e02dc224824b086500ce00780b502ae029c05e8032816b029429697a302c604fc91893a32f62103418540a58ae64744a67978f0a5a5e8c003833906661c44382870b001e50c405280b50186033c07c80ef0db2043415481632f624754a758eb9222504361c2810d2e265392086c0070b0a39748b68ec90602078c85640f9af460ce419994cf0e1650c42b991d1014a030c067800f28625e8c07786d9187630bc6e48c5481df5e3cbd1800722320ae41548013070245ca067c299052230a4619812b185d030ebd194cf0e1650c419983390186312c6238c37019e1fec61640cf92123102061d4cf0e0a) (ReplayFast.packedGroup 6 0x8c005801100c60e043a7802880633d6c117802302f202dc0728017016600c453b800b0022018c110822903aa0fe49ce86cb2eba1bfc0918d3f05da0fcc2098149030a02acaeb874900531d743418028806b3d6c0e6803100c63df47ad822f1efe172c0118f6f0d2a005c0058011000e02cc0728f6d016e05e40b8862b006a010c11481d500ba1b2c1768f770716098c5dc8b2719a233a439383fe808737c46f981cf05ea0b0416180f70e0a1c4c2de86cf011e144405584691db100d67be8f6f039e088c7b585f103761dc41f793611db100c61d981d8802f002c00880350da6005c104803100ca2bb42ef8b90802f00d400b802300c6077c01a80170046018cb05879f2cee56fc20180092ba100d67ad80d9002f3d6c00b800700aa1dbc2c48011062a008c0058035008613040298f888087010c023804500ca2d64bee8b42808b0c4ca848af68087001c02180ff0a320114189950928722f6a022c0ff00ca0cac09a4043800e010c022813500ca301a022c51d008a0c4c5ec834f041d01160328e571aa5010e5de806519cd00d602a8315001600440038c31006a010c022828f05320c4c59381c519cd010e02a8007186200d400b876f0b1208bc03184c100a63e5434a8f96806b005c00380550ede162400887130e0a065c38583150016001401484c10aee29c4a3e805301f605bc3cf80351f323dac1a582d300863e2a00bc05500221c2c0058017011600a4022829903b60a3c1898b270aba339a00bc055000e1dbc2c4822f00221c4c38281970e16008c0318fbf1f8217c42e5822d1f8a37e41718f391ede0bdc4f782dd1d123c44761801680ab0044011800b00c61d7402a83bb07063fec7c88fb903ba08240188065173a2bb42d28b9080ab00443898705032e002c17d82ff00aa014c282863f20ed01561dd8e0480a71c4c1804047800e04e2022c2090062019418240438b120bdc07a95e514ee212cab185110abe119c07c4029800a00a4032840e806b14744aa820f17d100c66208b05185a395c5c940239eb6070200bc177006241ac0a1925080173d6c00580230eba02cc1bf800f02ae06ca005c03500460044093875d0e0a010c00b800b0089005e7ad80e5002d01160b1858b0aee0a6c03a8410808700d438287130046018c9c28f5b01ca049c2a780571eb608bc021846b00b5010e093807c802f01340ff8017215d00d603180110046010c0238035008a3d6c09380530b2605b41a5807900a9014e0088035009901167ad86f3024e162c292800b05364c0436d804500a601f6a34841080a71bcc7988127001e02dc1728173272a54b201ac047024e010c379858b006a0a6c031852526021b6c0118f5b045e002c2bb8163082201d4aeb863700a6016e23181c10d85014ea348045802a016cabc4035808e001c02180230022014c03e8d031eb602dc003813500fa377c6b983530de601140f9803501e5011625080450e4a001ca618b7710b236e493a84da80fb001cae597da80a7011c09380430046014c05780350b260d2c85f83a1008a147499696bf10363684673960f2c4e3652029d0bf03fd011e0238043002201f403f80891a56014c9f88da080a7010c03e80891a56001c6d28011008e01fc0298d588113018c0088043008e01f403f80890a4a023428e960f0afe1b4c00e871c811b0044021804700fa001c03f8d271d0e3552044c007014a3f74692851d02b501fe5af800716b62ce43748cc91e362d0ca2b885b057e085a03ec047000e010c008806300fa01fc5c38b4116a206c422f8c6280ff018c003807f1a92045468595cb1af65f6c6ef8525248e1f5c3ec8c1f0f9249d48d792670dc214e499f407f8ace333cb5f407d80fe1c94bed80890ace1474b5f857f0da601f40ac4089ae0a0594005801680ff001c03f9705167901fe392808910924a9c951807e81135aec05f86d300fa5c1459d407d8e4a149438e850f0dc21dd493e4047800e010c0088063008e01f4192831713e22d0403fccfb1676002c515407d800e42d4392807d16b601fc7568b5880ff42d403e8b390dd2001c5ad87250a4a33243a0885924ea5aec369871d0a1e20aa03ec725000e101c18d85251a4e14742bf86d30e3a143c37080fd0b2501e6003807917062dfc5978017015e00d4482804480f33d6c117800700f22e1c5a68b310e4a242436c856b1092214492f92a71016138c3a194c3099a19745bc86c3016e125c7a740798a2a33ec1628b5080ab2d7c5a187291eb608bc1cc8b5908ee24242f686c2808f3d6c0938047098e140405980550821011e0b98f5b00861bcc093858b02f2039405980b70822011c038c52f1a7e0232023c2930219010e3ae8022804f006c192804c8047008c7ad800f082202cc0ab833c8047008c7ad800f0166024419e402382e6009c01180070ede00442c9837b0e9e04c4be983a100860e6428e80290b2220743069275079617fca218d52808707441c795a5031a00a66ab943b1b3d009e003876f1eb6058c377858b0aee0a6c07285930e9601d2011c0070ede0044011800700b200a4013927f03cd009e1928007022a4fc46b98a0d14121c9c1a682bf18c61f5c3ec87db183e1f2493a92e705d60bbc93384e30dca1bac29c815f02c24b3c39087350e6e009c02386428053001c02c8b7f169a242442987df01d9008e003876f1eb6)))) (q (q (ReplayFast.packedGroup 6 0x2b2069c00b01a6035c29980d502d22f849d08d4c81ab002c55a40d3801600fc40d80d32c665af4b5940d3801600fc8d48d82807f357c564800b1b0a034c5f9815d06a22794ab68b670a6658cc6dc856b0db21a249d48d33057a0cccab8803f01dd034e00580d31b82361401d805901aa0a4467940d58016034c6e08d8501aa34cc01d8059069a1c9cb8f85a30fb214e493a96b1288602dc6d640d581a649fc6e040d3801636144f28ac901a62fcc04b8db906a626cc095943b01f634cc5b38333073d034e0058d8501a6002c6c28ac913ca4b8469983330651034eab68b6681830a5c5654047808e2fccbd98bf7271e1c945fa8bf9177502fe3b78020808f03045fa80bf1792011c067c33306622bd41b18b94808f02fc5e480c1019e02cc5fa84830b1a238c02384b30af201a457a832500ad01a60348804819f02cc5fa84830b1a12ec02340c1817e02cc525803b1792030457a96d310364a9c5fb872517ee2eec2e894c28183238cb19803b17e2477c5fb85150db203ec26840bf949602cc05f8bf32f6621049c78bf717da1f8c5fa40bf91c602cc05f8bf12c662bd4192811917a902fe05f80af17d902fe28a95c5103a49d436c965317a902d63258034816702cc6d989dd271e36d405a8bef015a4de425b80bd8892014c05b40b5801602cc6d9803316c602f46ad40b39ab6002c3938d810ace02cc5f78ead1b62030c5b196bf069e33c2059cd5b016a02cc56240bd801655b46c040b59b52159464a8db71d0200ec6da40b38016356c0ae8d8106a22774949857d16c60c542998dc5013102b615493788027066c0cf80ad002502061e28080816314cc0b440ad8b6602c2055c25b00510006000827a801b000400640a58002041204fc001038501a600080688133000418e409780020ed2049c00118f9023e000829e807b000401e408d8002082a045c0012cf902260009450810f000415b408180023faa03fc001229901f60008f7480f300040d540778002452203ac001227101ce000914480df00047f4406580023802031c0011c050186000817a80bb00047db405b80023a3202bc0011fb1015600091748017002c01040538c8e00d2025c1832a8a2632023c0011fd90116000941a80870004070403b80020c0a01cc033000900d60008ff0806300047f7402d800200e412185ad04620382015c0011fe900a6000900c80470004ba9402180023fda00ad3f11a3d004e0008cc4800f00041204003817a07fa000c00102e60052000c1731eb608b47ad81c100023e1400380130002000c7d8400780023f1a001c0231eb60084117800700023a54060963b0f4a5d7480182e305ea098c7cd90210bae53243ca87a3000653ca011cf5b000208b4a5d4021800205cc0f84015813e004c000843d28320054a5d400782e600040108007297500860038013000208b472a9419005a08b4a0c8e552fd6008416d8029004639540304029845a506472a97eb00420b6c00081731ecd008e11694191caa5fac01082db0026000411e81731e810086009800121de467c11e9136802b0e9400a4007800e039cb2380e5002b004c0008fb100463e12003c001000e00540108e111c2600bc01482f906621c3c0414029802a5d74010402384763f1a010c0012c8e05cc0604017805e02440254015800205ccb2381f0802709d40e6400d8b661704328806e801349c40194007800e000400497bb023e0ccc90d800d004214cc00788052c66417c20a8b7480130034bae8007801a008400380130e1a0cccadf80090bd606441178e9d2cee093c3cf8315080616dc0e586d30002408480d900b13623f1c74a802b1f35001e00b80150046003c003817302e202cc0ab80b72afe0094a6584bd05e20b42011c023002e07041178015001a004c3868333066e003c000800702e605c40598157016e55fc01294cb1d820d0a011c017004214cc00781731c6e055c1e7884c802f004c19b8f5a802b004c19b963e8027436c00680211d3a00041fd400d801a027c0108001066e1c6412c97470dda15ec0d3809f00021c6412c81e4801b00042bd80210a663d6c011801700520b0c7278a7701ee0b042d785b70b7a1bb400a800d020600c4b9d80350956004c2c5821c806b03943a94031804214cc2c480870a22102c3134029802e008c00081e8802f008c000823903ca000411c80230af6008400b83e10dde5e7c11b40178e0e05040008239004615ec29983ad06c217d42998141000208e401183610af60eb42888031020e04040b78177001e00a4426979f078201d400b80b4805300040144031800208e4011857b0a66003c0b4802986fa269c187402380424802009c0010af60e04009831104720c22010c53300020ce40b980210e324afc0a882151d5500860b9833902960004010819d02e60ce4299868b07fa3412010c173275a003c03b8235004255fc06a402182e60ce42998120802f0b844c2400b802e0254010809f000208041208039001601ca00bc021013e0004070400b8b5a090a000c17300160e9c01d800b074e008404f800103aa076477095070d960b24263810e80035fac00b81ad0002008a005cf5b0015008e0408ef2801708b400540178132005c79182cd1fa9005e16782db1e2500462c38f52801705cc7ad8035045e005c00580310e160cc45388011134e3c6416e90008023) (ReplayFast.packedGroup 6 0x1149bc80a30a5602f40388011096d009600e84110b162a045578ab3271e15cc09f8bcf009614ac01b80912f820d5433080251c1a481a05ac1270822007400780ad03fe49fc05a8cfb156502d60938411003a003c05697dd03fd02b60b185770a4a018404882b4802b02dc569800f2c5e1b4c36c81ff0a4a0052017c02f109a3c1408d85890dde0ce405687a8812b013436980190212025405a831723be2a8a04ac04d0012013400c817d00be2abc4958a9f06661bcc08f8885057a025205ac00900322ba405a80b107221394b2540b5a9f20062059c0190aee50c402683250a4a403c07d8019252e037c55940479e1e011c56b40b191fa4fdc1c8401b85c6006a04fc09f00d5012e2c697b30145002e005804a804f002c01340ad8016061a053c00b026d006600580188037002c00d409f80160a3200ec00b0039026e00581e080db002c036409780160fd204ac00b29bd0236005887c8117002c54a408580162a92037c00b157901ae0058ab680d3002c524405d80162afa027c00b15710116005876e8087002c1c1403f801633aa019c00b150500b60058d5680571b640154017802e00b40034017849a010a00acc1302ae0ad2006c045002e00546b0800d069e33d2006c015001a5ecc01f80171ac2013c4c68317006604640024033802a005c0198bf5001a5ecc01f804f131a0c5c06192b51b75013e0068033002e49fc5fa40338016011400b8d61002a00cc1a8803f131e00140dc9685189e2b2cbf196a700dd011601d800d808a00fc0068017271e370a022c00b008a00540be83832cfe01ba022c00d13d62fdc0228acd012e02bc6de8daf235220743068a86808b00346b180c32fba36f201cd065016900ce00b800d271e5ecc6e140178066039400b8aa68067005c3428647006a41940578aa6802f013c03480150066005c01c834d2ef228c4061804503fe2424948971e8067005c0198a4a802f013c034803300ba00e400a977915ea005c05785151a022fb202ec00f002a00e4035805d2ef200fa035c04f002a021401f97a300d62ca2042c097015e02c45b08b650a2a340201cc0391a22005402e803f007200cc5e48085015e34b42448979012e34c49db88270fbe5eac661408580722a5a035c205013e0392019c033009d01a6bd9803e80bb5ecc027c00d009e0394566404f80161a143238035017e41942bc804f179d00e601c800d1ac61c9c00a8039001a33dc1a786f91b5e02bc56640478c8a00d201cc03324fe2f5401997b324fe005401f8727019e011c57a96d3104e1f7c01c4047a47a477cbe78bf080735eac5dd4033af66005401f803300710116034801480730054b39803f1332159c00a8aa700725eb428e8515168a58cc6ae403980720052019c35102ba1c9c2be92dd01ae1f243369272802f292c471963317e10036022805d0ae62f3c295800d00d6005c0198acb0a5601ac00b8033149600545539023158500ce2c6873d002a59c4051804706be044c1ee80e4802f002c019801716c21f8c059849d146101ae005852b00662104556804d002a011c1af80b70226005406083dd1b563582006c04500ba15cc5e7800d00ba011439e8573179e16340518aa7017a1cf42c680a31586510c42492a717162a12006c0ad015e03ac006405d8016011439e80be808b01141428015271e00fc02e878d00d60d4c01f8e25002901ae00a8bd525b2030c5a2405d802a4e3c01f8045050a01746ae8cd30ac614541ae97ac80bb00541a9938f007e01141428e24808b002c007873d271e00fc04d804500ba029c042857700de0e0477880610216055c04a804280bb00541ac83531a21011604d938f007e01ac02280a7010901160058015271e00fc18a80c5066202340078525014a008402e80630e161c44ba08a7128fa00c402d879f03ea01145ca82f301e101ae005809b002a4e3c01f873d01160d2c0538085007a01ac92e40a7a71e33ec01f409b8016003c39e85330136477c19986f3023e4f6c06381090202018c032803d0a223b0c311839d03460fb452c838d29bd026e00a873d013648cca78806e8137002c1bf4085802a35742d28b6480d30a4454240398522334a00bc00b271e00e200ac00b013600fc00a85771b0646a440e860d00d217fc60b808516a50056005809b007e00546c4806902c626fc03080fb01e20d2c60b8d83018614945a9851d15c2515c3708d1f056a049c0488188802b002c00a8069137e058c03080371a9a338400b8d7f016e029c115833d011d005e005801500d2353404d803f086200ec6c380172d32191413c8b52802b002c034927f1a3e15dc6c1801527e22d4a00ac00b0af235fc04d803f0aee166400a80b32b8a206c3fc842708f2152c034884d0176338422e94490cba54646c34015801601a400a8b53109a032455a4015801615dc6c1806924fe0052034c00b156a002c5f080691b12353404d94e7007d01a60058be1007633840058d870016026c01f89bf01a615e46a6815d06ce4a1c9498d1f00d22d4a069c00b013600fc4df8d7f2d32191413f881b103a208406b9275107a034cb198b532e32044c13640d38016360cb7f80e4802f002c0b18061013626fc069884d0202347c00b88048137002cbd98d8901b202cc06a8be100662d4c55a97311b0e026c6a640d9801614acb388ab481ab002c55a800b137e)) (q (ReplayFast.packedGroup 5 0x2a41ca80dd01d20aa419e8087015e03940009419027a008a000c00f008207ec20e80010019003e04e8078801302bc00980e48007000c008800f148a002400c8a9325a6035c3eb881b2da62a7c9c797b301465eac53f400f8036003c0048019063e5ecc94b96e5155d006e00780090032004452397792f66294a007c0192e0a0064004831f0022000c09680cb14ae003c9f880b103fe1b4c0594009809a000c00c80110012159c00d8a45148e007c18b876d2589006e004801f0ace000c00c8251248a2a4a004c0110012294c0018a9f022e00641ab8317003e02c2007d4d50007003c02680030de60064008832500c6008402b83310e161c44389802b006207fc2bb8e832aae016c3cf807d03de28fc53297b30165003e00780030de60064004853323be2014199810900c6019402b8ec30646026453291d7006d000e00c80110ace006c00e80a700065afc04a80b2803b006c00c801114ae017c2d28a468037162400c86f30022003c00184c100a2149402680a52da6207c97392d9064a008402b83310e161c440418a710062016c07d81f51e7a28fa001c1ff182e03ec8ef80028033021400e805d00325ecc0378567002201a400d83450065006e05b801a803b00ec00c401b811a0064035801b08ee5ecc037809f08f60bf4027401b80325ecc037806b00760174322801b009a564440e97190fe65b3a00dc06b00325ecc037856d003e5acc40e9275258a0212008c01d0036004200ec0252f660044012801d004e03ec17181630b162abc1a6802f03fe030c4f8941d23b6024c03a80730e961d3c385871112de546403f955700ee110402c8687006900be07d856b0db20552013c13f155e0b8ca0e8317005e01340fe81ff14e25d742f2870b00e900760088027009a5b4c40e860d009203ec0b1801d00c1009e0128027005f02242a3811b0a660e7c017814c804f213405d80c303fe009407d8101020e003c1e0955b12425bf45408aab100614f401d87f9297e2ac2012c011004a013400480c3246607fc1a59705062e4ad4574402580225c149f881ff004a2ba4b82856719f25afa012c57702c6162c9c78bcf0a422bac05e8046802300440458025153e159c0138aa300be371cb5f4027807600440128a9f0ace022c4c68027009a48cc00f8a930696264cb274027931a022c54f899325b10096008808b10ea0024137813f2f660134013834b01f63a14551401d8aee2a2200ac04500410046093927f0822006405d801d001e02b405a802500ca0084008938f151a01c405b8015006e212429793470ff24a9c56d80d115d101c6115808e806f00340ff8ad327960202008c1270b16) (q (ReplayFast.packedGroup 3 0xc4c692870059000e00188050666003401e40038096005402c80090ace0014a33881b01ae00fcad9802c800300040014007800e000a004c00f2f66002c0028059002a0c94b91835b0011002e0058020802b00445fe8039002703940014011815e000a007c0150b1a028a006c07b0005002e05c800b062a0c5c4c6811f00065f8c01e400b80b2002c19980568017060c4c6800b022e03342b392b5040e565c6ba40098afa3372003c007000200ec02180550012026c036400996ae019c0364007855a0024072800d001e0934003400f81ca02a40de400d8156008a004c0a101ca025c35a80e30051000605091a70012) (ReplayFast.packedGroup 1 0x260044000800300a5000600080170025000e34290648003001c0008009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34293 : (runProg 6 (evenMask 217) (s34293,get4 s34293 0) p34293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1303 := (m.lowC 24 1 [25, 26, 28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h93 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R (R Z7375 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z1020,Z4656,Z1020,Z1020⟩,⟨Z1863,Z5292,Z1863,Z1863⟩,⟨Z2628,(R (R (R Z6258 u16 16) u30 30) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z187,(R Z4016 u8 8),(R Z7485 u64 64),Z187⟩,⟨Z1172,(R (R (R Z4815 u8 8) u87 87) u93 93),Z1172,Z1172⟩,⟨Z2055,(R Z5458 u93 93),Z2055,Z2055⟩,⟨(R Z2838 u87 87),(R (R Z6748 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4260 u87 87),Z7644,(R u78 Z486 78)⟩,⟨Z1395,Z4940,Z1395,Z1395⟩,⟨(R u107 Z2233 107),(R Z5568 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3082 124),Z7129,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4486,(R (R Z7793 u30 30) u64 64),(R Z747 u16 16)⟩,⟨(R Z1621 u93 93),Z5043,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5754,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3390,(R (R Z7304 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z1037,Z4720,Z1037,Z1037⟩,⟨Z1888,Z5321,Z1888,Z1888⟩,⟨(R u124 Z2671 124),Z6318,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4068 u87 87),Z7519,(R u78 (R u70 Z275 70) 78)⟩,⟨Z1240,(R Z4845 u8 8),Z1240,Z1240⟩,⟨Z2086,Z5480,Z2086,Z2086⟩,⟨(R Z2866 u64 64),(R Z6792 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4316 u87 87),Z7667,(R u107 Z551 107)⟩,⟨Z1421,Z4965,Z1421,Z1421⟩,⟨(R u107 Z2269 107),Z5664,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3104 124),(R (R Z7184 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4525 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1658,Z5210,Z1658,Z1658⟩,⟨(R Z2485 u80 80),Z5778,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3506,(R (R Z7322 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R Z7422 u64 64),(R u65 Z71 65)⟩,⟨Z1108,(R Z4769 u8 8),Z1108,Z1108⟩,⟨Z1975,(R Z5363 u93 93),Z1975,Z1975⟩,⟨Z2734,Z6476,Z2734,Z2734⟩⟩,⟨⟨Z328,Z4104,Z7567,Z328⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4867 u8 8),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5522 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2888,Z6834,Z2888,Z2888⟩⟩,⟨⟨Z594,Z4352,Z7695,Z594⟩,⟨(R Z1488 u30 30),Z5001,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2311 45),Z5693,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3234 u64 64),(R Z7226 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z971,Z4556,Z971,Z971⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5231 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z5810,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R (R Z7339 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3886,(R Z7443 u64 64),(R Z164 u8 8)⟩,⟨Z1149,(R Z4791 u8 8),Z1149,Z1149⟩,⟨Z2022,(R Z5421 u87 87),Z2022,Z2022⟩,⟨Z2796,Z6618,Z2796,Z2796⟩⟩,⟨⟨Z385,Z4216,(R Z7597 u30 30),Z385⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z4889 u8 8),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u43 Z2212 43),(R Z5542 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,(R (R (R Z7059 u16 16) u30 30) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z638 45),(R Z4398 u87 87),(R (R Z7740 u30 30) u64 64),(R u45 Z638 45)⟩,⟨Z1583,Z5021,Z1583,Z1583⟩,⟨Z2329,(R Z5721 u93 93),Z2329,Z2329⟩,⟨(R u124 Z3297 124),(R (R Z7264 u30 30) u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z998,Z4598,Z998,Z998⟩,⟨(R u43 Z1789 43),Z5268,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z5859,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,(R (R Z7357 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R (R Z7381 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1025,Z4673,Z1025,Z1025⟩,⟨Z1870,Z5299,Z1870,Z1870⟩,⟨Z2651,(R (R Z6278 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z191,(R Z4030 u8 8),Z7501,Z191⟩,⟨Z1203,(R (R Z4819 u8 8) u87 87),Z1203,Z1203⟩,⟨Z2063,Z5464,Z2063,Z2063⟩,⟨Z2843,(R (R Z6767 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z498 78),(R Z4272 u93 93),Z7649,(R u78 Z498 78)⟩,⟨Z1407,Z4947,Z1407,Z1407⟩,⟨(R u107 Z2237 107),(R Z5577 u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3089 124),Z7149,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4494,Z7809,(R Z772 u80 80)⟩,⟨Z1625,Z5053,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5760,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3439,(R (R Z7308 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,Z7399,(R u1 Z38 1)⟩,⟨Z1041,(R (R Z4737 u8 8) u87 87),Z1041,Z1041⟩,⟨(R u109 Z1918 109),(R Z5328 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R Z6346 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4080 u93 93),Z7526,(R u78 (R u70 Z284 70) 78)⟩,⟨Z1244,(R (R Z4851 u8 8) u93 93),Z1244,Z1244⟩,⟨Z2090,Z5487,Z2090,Z2090⟩,⟨Z2873,Z6796,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z558 107),(R Z4328 u93 93),(R Z7677 u64 64),(R u107 Z558 107)⟩,⟨Z1430,(R Z4970 u87 87),Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z5668,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3121 45),Z7190,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z922,(R Z4530 u93 93),Z922,Z922⟩,⟨Z1666,Z5214,Z1666,Z1666⟩,⟨(R u49 Z2505 49),Z5789,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3525,(R (R Z7327 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,Z7426,(R u1 Z100 1)⟩,⟨Z1126,(R Z4774 u8 8),Z1126,Z1126⟩,⟨(R u70 Z1985 70),Z5377,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2750,Z6501,Z2750,Z2750⟩⟩,⟨⟨Z335,Z4120,Z7576,Z335⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z4871 u8 8),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2155,(R Z5526 u87 87),Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R Z6848 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z611,Z4368,(R Z7700 u30 30),Z611⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z5005 u93 93),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 Z2315 109),Z5701,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3239,Z7234,Z3239,Z3239⟩⟩,⟨⟨(R Z985 u87 87),Z4564,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1755,Z5249,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z5824,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,(R (R Z7343 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z172,(R Z3974 u8 8),Z7449,Z172⟩,⟨Z1153,(R (R Z4799 u8 8) u87 87),Z1153,Z1153⟩,⟨Z2035,(R Z5425 u87 87),Z2035,Z2035⟩,⟨Z2810,(R Z6628 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u70 Z392 70),Z4228,Z7615,(R u70 Z392 70)⟩,⟨Z1371,(R Z4897 u8 8),Z1371,Z1371⟩,⟨(R u43 Z2218 43),(R Z5546 u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3018 43),(R Z7086 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4406 u87 87),(R Z7765 u64 64),(R u109 Z657 109)⟩,⟨Z1587,Z5025,Z1587,Z1587⟩,⟨(R u45 Z2334 45),(R Z5728 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3308 124),(R Z7292 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1002,Z4608,Z1002,Z1002⟩,⟨(R u107 Z1827 107),Z5273,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6176,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R (R Z7386 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z1029,Z4680,Z1029,Z1029⟩,⟨Z1877,Z5309,Z1877,Z1877⟩,⟨(R u124 Z2659 124),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4046 u8 8),Z7506,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1210,(R (R Z4825 u8 8) u87 87),Z1210,Z1210⟩,⟨Z2078,Z5468,Z2078,Z2078⟩,⟨Z2850,(R (R Z6775 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z512,Z4288,(R Z7653 u30 30),Z512⟩,⟨Z1411,Z4954,Z1411,Z1411⟩,⟨(R u107 Z2241 107),(R Z5654 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3096 124),(R (R Z7176 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z776,Z4510,Z7834,Z776⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5197 u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z5764,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3465,(R (R Z7312 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,Z7405,(R u65 Z63 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4742 u8 8),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1943,(R Z5335 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2712 113),Z6358,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 Z289 70),Z4088,(R Z7535 u30 30),(R u70 Z289 70)⟩,⟨(R Z1248 u87 87),(R (R Z4855 u8 8) u93 93),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2095,Z5493,Z2095,Z2095⟩,⟨Z2877,(R Z6805 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z579,Z4336,Z7683,Z579⟩,⟨(R u124 Z1448 124),(R Z4974 u87 87),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2277 107),Z5674,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7198,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4536 u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1674 u80 80),Z5218,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2509 113),Z5796,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3543,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,Z7432,(R u65 Z118 65)⟩,⟨(R u70 Z1133 70),(R Z4778 u8 8),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1990,Z5391,Z1990,Z1990⟩,⟨(R Z2781 u126 126),(R Z6530 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z348,Z4196,Z7580,Z348⟩,⟨(R u26 Z1315 26),(R Z4877 u8 8),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2178,(R (R Z5532 u87 87) u93 93),Z2178,Z2178⟩,⟨Z2942,Z6856,Z2942,Z2942⟩⟩,⟨⟨Z615,(R (R Z4380 u87 87) u93 93),(R (R Z7704 u30 30) u64 64),Z615⟩,⟨Z1575,(R Z5011 u93 93),Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R Z5710 u93 93),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3255,(R Z7239 u30 30),Z3255,Z3255⟩⟩,⟨⟨Z990,Z4572,Z990,Z990⟩,⟨Z1772,Z5257,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z5834,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3595,(R (R Z7347 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z176,(R (R Z3994 u8 8) u87 87),(R Z7455 u30 30),Z176⟩,⟨Z1159,(R Z4804 u8 8),Z1159,Z1159⟩,⟨Z2046,(R Z5443 u93 93),Z2046,Z2046⟩,⟨Z2819,Z6674,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z434 65),Z4236,Z7633,(R u65 Z434 65)⟩,⟨Z1385,(R Z4926 u93 93),Z1385,Z1385⟩,⟨(R u43 Z2224 43),(R Z5552 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7098 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4470 u93 93),(R Z7773 u30 30),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1591,Z5031,Z1591,Z1591⟩,⟨(R u109 Z2357 109),(R Z5737 u93 93),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R (R Z7296 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z1006,Z4626,Z1006,Z1006⟩,⟨Z1844,Z5279,Z1844,Z1844⟩,⟨(R u49 Z2579 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R (R Z7390 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1033,Z4696,Z1033,Z1033⟩,⟨Z1884,Z5317,Z1884,Z1884⟩,⟨(R u124 Z2665 124),Z6304,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4060,Z7512,(R u65 Z232 65)⟩,⟨Z1219,(R Z4841 u8 8),Z1219,Z1219⟩,⟨Z2082,Z5474,Z2082,Z2082⟩,⟨Z2859,Z6781,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z542 107),Z4298,(R Z7658 u30 30),(R u107 Z542 107)⟩,⟨(R u26 Z1415 26),Z4959,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2246 43),(R Z5658 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3100 124),(R (R Z7180 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4518 u93 93),(R Z7839 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1652,Z5203,Z1652,Z1652⟩,⟨Z2478,Z5770,Z2478,Z2478⟩,⟨Z3496,(R (R Z7318 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3826,Z7412,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1095,(R Z4746 u8 8),Z1095,Z1095⟩,⟨(R Z1965 u6 6),Z5355,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2719 113),(R Z6458 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 Z296 70),Z4096,Z7543,(R u70 Z296 70)⟩,⟨(R Z1252 u87 87),(R Z4861 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2099,Z5499,Z2099,Z2099⟩,⟨Z2884,(R Z6820 u30 30),Z2884,Z2884⟩⟩,⟨⟨Z589,Z4344,(R Z7688 u30 30),Z589⟩,⟨(R u124 Z1459 124),Z4992,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2301 45),Z5683,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z7215,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z957,(R Z4540 u93 93),Z957,Z957⟩,⟨Z1678,(R Z5225 u87 87),Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z5802,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R (R Z7335 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,Z7437,(R u65 Z128 65)⟩,⟨(R u70 Z1138 70),(R Z4784 u8 8),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2017,Z5411,Z2017,Z2017⟩,⟨(R Z2785 u126 126),Z6540,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z352 u87 87),Z4208,(R Z7588 u30 30),(R Z352 u87 87)⟩,⟨(R u26 Z1322 26),(R Z4883 u8 8),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2203,(R (R Z5536 u87 87) u93 93),Z2203,Z2203⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7053 u16 16) u80 80),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4388 u87 87),(R Z7729 u64 64),(R u45 Z631 45)⟩,⟨Z1579,Z5015,Z1579,Z1579⟩,⟨(R u109 Z2325 109),(R Z5716 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3262,Z7255,Z3262,Z3262⟩⟩,⟨⟨Z994,Z4588,Z994,Z994⟩,⟨Z1780,(R Z5262 u93 93),Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z5846,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R (R (R Z7353 u16 16) u30 30) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4006 u8 8) u93 93),(R (R Z7460 u30 30) u64 64),Z182⟩,⟨Z1164,(R Z4808 u8 8),Z1164,Z1164⟩,⟨Z2050,Z5449,Z2050,Z2050⟩,⟨Z2834,(R Z6697 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z455,Z4252,Z7640,Z455⟩,⟨Z1390,Z4932,Z1390,Z1390⟩,⟨(R u107 Z2228 107),(R Z5560 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),Z7115,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4478,(R Z7777 u30 30),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1608,Z5037,Z1608,Z1608⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5743 u93 93),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3337,(R (R Z7300 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z1016,Z4636,Z1016,Z1016⟩,⟨Z1856,Z5286,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z6246 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3680,(R (R Z7370 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨Z1021,Z4660,Z1021,Z1021⟩,⟨Z1864,Z5294,Z1864,Z1864⟩,⟨Z2647,(R (R (R Z6260 u16 16) u30 30) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z188,(R Z4020 u8 8),(R Z7488 u64 64),Z188⟩,⟨Z1173,(R (R Z4816 u8 8) u87 87),Z1173,Z1173⟩,⟨Z2057,(R Z5459 u93 93),Z2057,Z2057⟩,⟨(R Z2839 u87 87),(R (R Z6764 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z489,Z4266,Z7646,Z489⟩,⟨Z1397,(R Z4941 u93 93),Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R Z5572 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3083 124),Z7134,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4488,(R (R Z7795 u30 30) u64 64),(R Z748 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5046,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5755,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3432,(R (R Z7305 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z1038,(R Z4734 u8 8),Z1038,Z1038⟩,⟨Z1889,Z5322,Z1889,Z1889⟩,⟨(R u124 Z2672 124),Z6332,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u70 Z276 70),Z4074,(R Z7521 u64 64),(R u70 Z276 70)⟩,⟨Z1241,(R Z4848 u8 8),Z1241,Z1241⟩,⟨Z2087,Z5481,Z2087,Z2087⟩,⟨Z2867,Z6793,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),Z4322,Z7673,(R u107 Z554 107)⟩,⟨(R u26 Z1424 26),(R Z4967 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2270 107),Z5665,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,(R (R Z7186 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z883,(R Z4526 u93 93),Z883,Z883⟩,⟨Z1660,(R Z5211 u93 93),Z1660,Z1660⟩,⟨(R Z2486 u80 80),Z5779,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3517,(R (R (R Z7323 u16 16) u30 30) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7423,Z88⟩,⟨(R (R Z1116 u6 6) u30 30),(R (R Z4770 u8 8) u87 87),(R (R Z1116 u6 6) u30 30),(R (R Z1116 u6 6) u30 30)⟩,⟨(R u70 Z1979 70),(R Z5368 u93 93),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u62 Z2736 62),Z6477,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z330,Z4106,Z7568,Z330⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z4868 u8 8),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5523 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2889,(R Z6839 u30 30),Z2889,Z2889⟩⟩,⟨⟨Z599,Z4354,(R Z7696 u64 64),Z599⟩,⟨(R Z1489 u30 30),(R Z5002 u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2312 45),Z5694,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),Z7227,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z982,Z4558,Z982,Z982⟩,⟨Z1731,(R Z5234 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z5813,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3574,(R (R Z7340 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z165,(R Z3918 u87 87),(R Z7444 u30 30),Z165⟩,⟨Z1150,(R Z4793 u8 8),Z1150,Z1150⟩,⟨Z2029,(R Z5422 u87 87),Z2029,Z2029⟩,⟨Z2797,Z6620,Z2797,Z2797⟩⟩,⟨⟨Z386,Z4218,(R Z7599 u30 30),Z386⟩,⟨Z1360,(R Z4890 u8 8),Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R Z5543 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3011 43),(R (R Z7060 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4400 u87 87),(R Z7747 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1584,Z5022,Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R Z5724 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3299,(R Z7271 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z999,Z4600,Z999,Z999⟩,⟨(R u107 Z1815 107),Z5269,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z5865,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3632,(R (R Z7358 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z1026,Z4674,Z1026,Z1026⟩,⟨Z1873,Z5302,Z1873,Z1873⟩,⟨(R Z2652 u60 60),(R (R Z6280 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z192,(R Z4032 u8 8),Z7502,Z192⟩,⟨Z1205,(R (R Z4820 u8 8) u87 87),Z1205,Z1205⟩,⟨Z2066,Z5465,Z2066,Z2066⟩,⟨Z2844,(R (R Z6769 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z500,Z4274,Z7650,Z500⟩,⟨Z1408,Z4948,Z1408,Z1408⟩,⟨(R u107 Z2238 107),(R Z5580 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3091 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4496,Z7812,(R Z773 u80 80)⟩,⟨Z1630,Z5193,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5761,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,(R (R Z7309 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7400,(R u1 Z39 1)⟩,⟨Z1044,(R Z4739 u8 8),Z1044,Z1044⟩,⟨(R u109 Z1930 109),(R (R Z5329 u87 87) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R Z6348 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z285 70),Z4082,(R Z7530 u64 64),(R u70 Z285 70)⟩,⟨Z1245,(R (R Z4852 u8 8) u93 93),Z1245,Z1245⟩,⟨Z2092,Z5488,Z2092,Z2092⟩,⟨Z2874,(R Z6797 u30 30),Z2874,Z2874⟩⟩,⟨⟨Z559,Z4330,Z7678,Z559⟩,⟨Z1445,(R Z4971 u87 87),Z1445,Z1445⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5671,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3143 109),Z7191,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4533 u93 93),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1669,Z5215,Z1669,Z1669⟩,⟨(R u113 Z2506 113),Z5790,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R (R Z7328 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,Z7428,(R u65 Z115 65)⟩,⟨(R u70 Z1129 70),(R Z4775 u8 8),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u70 Z1987 70),Z5381,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u62 Z2754 62),Z6502,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z341,Z4190,(R Z7577 u64 64),Z341⟩,⟨(R u26 Z1309 26),(R Z4872 u8 8),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2175,(R Z5527 u87 87),Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R Z6849 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4374 u87 87),(R Z7701 u30 30),(R Z612 u80 80)⟩,⟨Z1572,(R Z5006 u93 93),Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z5704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3241,Z7236,Z3241,Z3241⟩⟩,⟨⟨Z986,Z4566,Z986,Z986⟩,⟨Z1756,Z5252,Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z5827,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z173,(R Z3976 u8 8),Z7451,Z173⟩,⟨Z1154,(R Z4801 u8 8),Z1154,Z1154⟩,⟨Z2041,(R Z5426 u87 87),Z2041,Z2041⟩,⟨Z2815,Z6658,Z2815,Z2815⟩⟩,⟨⟨(R u70 Z395 70),Z4230,Z7628,(R u70 Z395 70)⟩,⟨Z1381,(R Z4900 u8 8),Z1381,Z1381⟩,⟨(R u43 Z2221 43),(R Z5547 u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3019 43),Z7087,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4408 u87 87),(R Z7768 u64 64),(R u109 Z659 109)⟩,⟨Z1588,Z5028,Z1588,Z1588⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5731 u93 93),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3309 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1003,Z4618,Z1003,Z1003⟩,⟨(R u107 Z1828 107),Z5276,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6196,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3652,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z1030,Z4690,Z1030,Z1030⟩,⟨Z1878,(R Z5313 u87 87),Z1878,Z1878⟩,⟨Z2660,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4048 u8 8),Z7507,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1212,(R (R Z4838 u8 8) u93 93),Z1212,Z1212⟩,⟨Z2079,Z5469,Z2079,Z2079⟩,⟨Z2852,(R (R Z6777 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z519 43),Z4290,(R Z7655 u30 30),(R u43 Z519 43)⟩,⟨Z1412,(R Z4955 u93 93),Z1412,Z1412⟩,⟨Z2242,(R Z5655 u93 93),Z2242,Z2242⟩,⟨(R u124 Z3097 124),(R (R Z7177 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z830,Z4512,Z7835,Z830⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5198,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5767,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3467,(R (R Z7313 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z7406,(R u65 Z64 65)⟩,⟨(R Z1091 u87 87),(R Z4743 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1955,(R Z5339 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z6384,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4090,(R Z7537 u30 30),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1249 u87 87),(R (R Z4858 u8 8) u93 93),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2096,Z5494,Z2096,Z2096⟩,⟨Z2880,Z6806,Z2880,Z2880⟩⟩,⟨⟨(R Z586 u16 16),Z4338,(R Z7684 u64 64),(R Z586 u16 16)⟩,⟨(R u124 Z1449 124),(R Z4975 u87 87),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5675,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),Z7200,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4537 u93 93),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1675 u80 80),Z5221,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2510 113),Z5797,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,(R (R Z7332 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R Z7433 u64 64),(R u65 Z125 65)⟩,⟨(R u70 Z1135 70),(R Z4779 u8 8),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1996,Z5396,Z1996,Z1996⟩,⟨(R Z2782 u126 126),(R Z6532 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4198 u87 87),Z7584,(R Z349 u87 87)⟩,⟨(R u26 Z1316 26),(R Z4878 u8 8),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2180,(R (R Z5533 u87 87) u93 93),Z2180,Z2180⟩,⟨Z2946,Z6860,Z2946,Z2946⟩⟩,⟨⟨(R Z616 u80 80),(R Z4382 u87 87),Z7706,(R Z616 u80 80)⟩,⟨Z1576,Z5012,Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z5711 u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3258,Z7246,Z3258,Z3258⟩⟩,⟨⟨Z991,Z4574,Z991,Z991⟩,⟨Z1774,(R Z5258 u93 93),Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z5838,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3596,(R (R Z7349 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z178,(R (R Z3996 u8 8) u87 87),(R Z7456 u30 30),Z178⟩,⟨Z1160,(R Z4805 u8 8),Z1160,Z1160⟩,⟨Z2047,Z5444,Z2047,Z2047⟩,⟨Z2821,Z6678,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z437 65),Z4238,(R Z7634 u30 30),(R u65 Z437 65)⟩,⟨Z1387,Z4927,Z1387,Z1387⟩,⟨(R u43 Z2225 43),(R Z5554 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7099,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4472 u93 93),(R Z7774 u30 30),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1592,Z5032,Z1592,Z1592⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5738 u93 93),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3322,(R (R Z7297 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z1007,Z4628,Z1007,Z1007⟩,⟨Z1849,Z5280,Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3672,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z1034,Z4706,Z1034,Z1034⟩,⟨Z1885,Z5318,Z1885,Z1885⟩,⟨Z2666,Z6312,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z4062,(R Z7513 u30 30),(R u65 Z233 65)⟩,⟨(R Z1224 u8 8),(R Z4842 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2083,Z5475,Z2083,Z2083⟩,⟨(R Z2861 u64 64),Z6782,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4310,(R (R Z7659 u30 30) u64 64),(R u107 Z545 107)⟩,⟨(R u26 Z1416 26),Z4960,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2247 43),(R Z5659 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3101 124),(R (R Z7181 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4520 u93 93),(R Z7841 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1653,Z5204,Z1653,Z1653⟩,⟨Z2482,Z5773,Z2482,Z2482⟩,⟨Z3498,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3827,Z7413,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1096,(R Z4747 u8 8),Z1096,Z1096⟩,⟨(R Z1966 u6 6),Z5357,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2720 113),(R Z6460 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4098,(R Z7545 u64 64),Z300⟩,⟨Z1253,(R Z4862 u8 8),Z1253,Z1253⟩,⟨Z2100,Z5502,Z2100,Z2100⟩,⟨Z2885,Z6821,Z2885,Z2885⟩⟩,⟨⟨(R Z590 u16 16),Z4346,Z7689,(R Z590 u16 16)⟩,⟨(R Z1460 u90 90),Z4996,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2306 45),Z5686,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7217,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z959,(R Z4550 u93 93),Z959,Z959⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5226 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z5803,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R (R Z7336 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,Z7439,(R u65 Z130 65)⟩,⟨(R u70 Z1140 70),(R Z4787 u8 8),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2018,Z5414,Z2018,Z2018⟩,⟨(R Z2786 u126 126),Z6564,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4210 u93 93),Z7593,(R u70 Z380 70)⟩,⟨(R u26 Z1323 26),(R Z4884 u8 8),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2204,(R (R Z5537 u87 87) u93 93),Z2204,Z2204⟩,⟨(R u124 Z2975 124),(R (R Z7054 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4392 u87 87),(R Z7732 u64 64),(R u45 Z633 45)⟩,⟨Z1580,Z5016,Z1580,Z1580⟩,⟨(R u109 Z2326 109),(R Z5718 u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R Z7256 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z995,Z4592,Z995,Z995⟩,⟨Z1781,(R Z5263 u93 93),Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z5849,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3616,(R (R Z7354 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4008 u8 8) u93 93),(R Z7467 u64 64),Z184⟩,⟨Z1165,(R Z4809 u8 8),Z1165,Z1165⟩,⟨Z2051,Z5453,Z2051,Z2051⟩,⟨(R Z2835 u87 87),(R Z6700 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z459,Z4254,Z7641,Z459⟩,⟨Z1391,Z4933,Z1391,Z1391⟩,⟨(R u107 Z2229 107),(R Z5561 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),(R Z7117 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4480,(R Z7782 u30 30),(R (R u78 Z720 78) u80 80)⟩,⟨Z1617,Z5038,Z1617,Z1617⟩,⟨Z2382,(R Z5746 u93 93),Z2382,Z2382⟩,⟨Z3339,(R (R Z7301 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z1017,Z4646,Z1017,Z1017⟩,⟨Z1858,Z5287,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z6248 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3682,(R (R Z7372 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R (R Z7377 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z1022,Z4670,Z1022,Z1022⟩,⟨Z1866,Z5297,Z1866,Z1866⟩,⟨(R Z2649 u60 60),(R (R Z6262 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z189,(R Z4026 u8 8),Z7490,Z189⟩,⟨Z1201,(R (R Z4817 u8 8) u87 87),Z1201,Z1201⟩,⟨Z2060,(R Z5460 u93 93),Z2060,Z2060⟩,⟨Z2840,(R (R Z6765 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z492 78),Z4268,Z7647,(R u78 Z492 78)⟩,⟨Z1403,Z4942,Z1403,Z1403⟩,⟨(R u107 Z2235 107),(R Z5573 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3085 124),(R Z7137 u30 30),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4490,(R (R Z7796 u30 30) u64 64),(R Z749 u16 16)⟩,⟨(R Z1623 u87 87),Z5047,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5756,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3433,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z1039,(R Z4735 u8 8),Z1039,Z1039⟩,⟨Z1890,Z5323,Z1890,Z1890⟩,⟨(R u124 Z2674 124),Z6336,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4076,(R Z7522 u30 30),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1242,(R (R Z4849 u8 8) u93 93),Z1242,Z1242⟩,⟨Z2088,Z5483,Z2088,Z2088⟩,⟨Z2870,Z6794,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z556 107),Z4324,Z7674,(R u107 Z556 107)⟩,⟨(R u26 Z1425 26),(R (R Z4968 u87 87) u93 93),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5666,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4527 u93 93),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1662,Z5212,Z1662,Z1662⟩,⟨(R u49 Z2490 49),Z5782,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,(R (R Z7324 u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z7424,(R u1 Z89 1)⟩,⟨(R (R Z1119 u6 6) u30 30),(R Z4772 u8 8),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨(R u70 Z1982 70),(R Z5372 u93 93),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u62 Z2748 62),Z6478,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z331,Z4108,(R Z7569 u30 30),Z331⟩,⟨(R (R Z1303 u90 90) u93 93),(R Z4869 u8 8),(R (R Z1303 u90 90) u93 93),(R (R Z1303 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5524 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2891,Z6843,Z2891,Z2891⟩⟩,⟨⟨Z605,Z4356,(R Z7697 u30 30),Z605⟩,⟨(R Z1490 u30 30),(R Z5003 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2313 109),Z5697,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3236 u64 64),Z7228,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4560,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1742,(R Z5247 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2519 113),Z5817,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R (R Z7341 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3926,Z7447,(R Z166 u8 8)⟩,⟨Z1151,(R Z4794 u8 8),Z1151,Z1151⟩,⟨Z2032,(R Z5423 u87 87),Z2032,Z2032⟩,⟨Z2801,Z6622,Z2801,Z2801⟩⟩,⟨⟨Z389,Z4220,(R Z7601 u30 30),Z389⟩,⟨Z1361,(R Z4893 u8 8),Z1361,Z1361⟩,⟨(R u43 Z2214 43),(R Z5544 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3015 43),(R (R Z7065 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4402 u87 87),(R Z7762 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1585,Z5023,Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R Z5726 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,Z7276,Z3300,Z3300⟩⟩,⟨⟨Z1000,Z4602,Z1000,Z1000⟩,⟨(R u107 Z1818 107),Z5270,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z5982,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3633,(R (R Z7360 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R (R Z7384 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z1027,Z4675,Z1027,Z1027⟩,⟨Z1875,Z5303,Z1875,Z1875⟩,⟨(R Z2653 u60 60),(R (R Z6282 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z193,(R Z4034 u8 8),(R Z7503 u30 30),Z193⟩,⟨Z1206,(R (R Z4821 u8 8) u87 87),Z1206,Z1206⟩,⟨Z2076,Z5466,Z2076,Z2076⟩,⟨Z2846,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z503 78),Z4276,(R Z7651 u64 64),(R u78 Z503 78)⟩,⟨Z1409,Z4951,Z1409,Z1409⟩,⟨(R u107 Z2239 107),(R Z5583 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3093 124),(R (R Z7174 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4498,(R Z7817 u64 64),(R Z774 u80 80)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5194 u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2435,Z5762,Z2435,Z2435⟩,⟨Z3462,(R (R Z7310 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7401,(R u1 Z44 1)⟩,⟨Z1065,(R (R Z4740 u8 8) u93 93),Z1065,Z1065⟩,⟨(R u109 Z1931 109),(R Z5330 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z6354,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4084,(R Z7531 u30 30),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1246,(R (R Z4853 u8 8) u93 93),Z1246,Z1246⟩,⟨Z2093,Z5489,Z2093,Z2093⟩,⟨Z2875,Z6798,Z2875,Z2875⟩⟩,⟨⟨Z565,Z4332,Z7679,Z565⟩,⟨(R u124 Z1446 124),(R Z4972 u87 87),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2275 107),Z5672,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3145 109),Z7192,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4534 u93 93),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1672 u80 80),Z5216,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2507 113),Z5791,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R (R Z7329 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,Z7429,(R u65 Z116 65)⟩,⟨(R u70 Z1131 70),(R Z4776 u8 8),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1988 70),Z5382,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2773,Z6504,Z2773,Z2773⟩⟩,⟨⟨Z344,Z4192,Z7578,Z344⟩,⟨(R u26 Z1310 26),(R Z4875 u8 8),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2176,(R Z5528 u87 87),Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R Z6850 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4376 u87 87),(R Z7702 u30 30),(R Z613 u80 80)⟩,⟨Z1573,(R Z5007 u93 93),Z1573,Z1573⟩,⟨(R u109 Z2317 109),(R Z5708 u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3242,(R Z7237 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z988 u87 87),Z4568,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,Z5253,Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z5828,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3593,(R (R Z7345 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z174,(R Z3984 u8 8),(R Z7452 u64 64),Z174⟩,⟨Z1156,(R (R Z4802 u8 8) u93 93),Z1156,Z1156⟩,⟨Z2043,(R Z5427 u87 87),Z2043,Z2043⟩,⟨Z2816,Z6660,Z2816,Z2816⟩⟩,⟨⟨Z398,Z4232,(R Z7629 u64 64),Z398⟩,⟨Z1382,Z4921,Z1382,Z1382⟩,⟨(R u43 Z2222 43),(R Z5550 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7092,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4418 u87 87),(R Z7771 u30 30),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1589,Z5029,Z1589,Z1589⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5732 u93 93),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3310,(R (R Z7294 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z1004,Z4620,Z1004,Z1004⟩,⟨Z1833,Z5277,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6202,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3654,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7388 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨Z1879,Z5315,Z1879,Z1879⟩,⟨(R u124 Z2662 124),Z6296,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4054,Z7509,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1214,(R Z4839 u8 8),Z1214,Z1214⟩,⟨Z2080,Z5472,Z2080,Z2080⟩,⟨Z2853,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z522 43),Z4294,(R Z7656 u30 30),(R u43 Z522 43)⟩,⟨Z1413,Z4956,Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R Z5656 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3098 124),(R (R Z7178 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4514 u93 93),(R Z7836 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5199,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5768,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3488,(R (R Z7315 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R Z7410 u64 64),(R u65 Z65 65)⟩,⟨(R Z1093 u93 93),(R Z4744 u8 8),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1960,(R Z5352 u93 93),Z1960,Z1960⟩,⟨(R u113 Z2714 113),(R Z6416 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4092,(R (R Z7538 u30 30) u64 64),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1250 u87 87),(R Z4859 u8 8),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2097,Z5495,Z2097,Z2097⟩,⟨Z2881,Z6810,Z2881,Z2881⟩⟩,⟨⟨(R Z587 u16 16),Z4340,(R Z7686 u64 64),(R Z587 u16 16)⟩,⟨(R u124 Z1457 124),(R Z4978 u87 87),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2299 45),Z5680,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7201 u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨Z936,(R Z4538 u93 93),Z936,Z936⟩,⟨(R Z1676 u80 80),(R Z5223 u87 87),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2511 113),Z5798,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3551,(R (R Z7333 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7434,(R u65 Z126 65)⟩,⟨Z1136,(R Z4780 u8 8),Z1136,Z1136⟩,⟨Z2006,Z5407,Z2006,Z2006⟩,⟨Z2783,(R Z6534 u30 30),Z2783,Z2783⟩⟩,⟨⟨(R Z350 u87 87),(R Z4200 u87 87),Z7585,(R Z350 u87 87)⟩,⟨(R u26 Z1317 26),(R Z4879 u8 8),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2201,(R (R Z5534 u87 87) u93 93),Z2201,Z2201⟩,⟨(R u62 (R u26 Z2953 26) 62),Z6869,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4384 u87 87),Z7710,(R Z617 u80 80)⟩,⟨Z1577,Z5013,Z1577,Z1577⟩,⟨(R u109 Z2323 109),(R Z5712 u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,(R Z7247 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z992,Z4576,Z992,Z992⟩,⟨Z1775,(R Z5259 u93 93),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z5842,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R (R Z7351 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z179,(R Z4002 u8 8),(R Z7457 u30 30),Z179⟩,⟨Z1161,(R Z4806 u8 8),Z1161,Z1161⟩,⟨Z2048,Z5446,Z2048,Z2048⟩,⟨Z2827,Z6690,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z440 65),Z4240,Z7635,(R u65 Z440 65)⟩,⟨Z1388,Z4928,Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R Z5555 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),Z7104,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4474,(R (R Z7775 u30 30) u64 64),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1604,Z5035,Z1604,Z1604⟩,⟨(R u109 Z2360 109),(R Z5739 u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R (R (R Z7298 u16 16) u30 30) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z1008,Z4630,Z1008,Z1008⟩,⟨Z1850,Z5281,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z6242 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3675,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R (R Z7392 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1035,Z4708,Z1035,Z1035⟩,⟨Z1886,Z5319,Z1886,Z1886⟩,⟨(R u124 Z2668 124),(R Z6314 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z237 65),Z4064,Z7514,(R u65 Z237 65)⟩,⟨Z1238,(R Z4843 u8 8),Z1238,Z1238⟩,⟨Z2084,Z5476,Z2084,Z2084⟩,⟨(R Z2864 u64 64),(R Z6784 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4312,Z7664,(R u107 Z547 107)⟩,⟨Z1418,Z4961,Z1418,Z1418⟩,⟨(R u43 Z2249 43),(R Z5662 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3102 124),(R (R Z7182 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4522 u93 93),Z7843,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1655,Z5207,Z1655,Z1655⟩,⟨(R Z2483 u80 80),Z5774,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3500,(R (R Z7320 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z7414 u30 30),(R u65 Z69 65)⟩,⟨Z1099,(R Z4750 u8 8),Z1099,Z1099⟩,⟨(R Z1967 u6 6),Z5358,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2725 113),Z6466,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z320,Z4100,Z7552,Z320⟩,⟨Z1254,(R Z4863 u8 8),Z1254,Z1254⟩,⟨Z2101,Z5505,Z2101,Z2101⟩,⟨Z2886,Z6824,Z2886,Z2886⟩⟩,⟨⟨(R Z591 u16 16),Z4348,Z7691,(R Z591 u16 16)⟩,⟨Z1477,Z4997,Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z5687,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3211,Z7223,Z3211,Z3211⟩⟩,⟨⟨Z960,(R Z4552 u93 93),Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5229 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z5806,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,(R (R Z7337 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z7440,Z141⟩,⟨(R u70 Z1141 70),(R (R Z4788 u8 8) u93 93),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2020,(R Z5419 u87 87),Z2020,Z2020⟩,⟨Z2787,(R Z6570 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z382 70),(R Z4212 u93 93),Z7595,(R u70 Z382 70)⟩,⟨(R u26 Z1327 26),(R Z4885 u8 8),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2205,(R (R Z5538 u87 87) u93 93),Z2205,Z2205⟩,⟨(R u124 Z2986 124),(R (R Z7055 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4394 u87 87),(R Z7733 u30 30),(R u45 Z634 45)⟩,⟨Z1581,Z5017,Z1581,Z1581⟩,⟨(R u109 Z2327 109),(R Z5719 u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3295 124),(R Z7257 u30 30),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z996,Z4594,Z996,Z996⟩,⟨Z1782,(R Z5264 u93 93),Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z5853,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,(R (R Z7355 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z185,(R Z4010 u8 8),Z7474,Z185⟩,⟨Z1167,(R Z4812 u8 8),Z1167,Z1167⟩,⟨Z2052,(R Z5454 u93 93),Z2052,Z2052⟩,⟨(R Z2836 u87 87),(R Z6710 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z463,Z4256,(R Z7642 u64 64),Z463⟩,⟨Z1392,Z4937,Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R Z5566 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),Z7120,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z724,Z4482,(R Z7783 u30 30),Z724⟩,⟨(R (R Z1619 u87 87) u93 93),Z5041,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5749 u93 93),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3357,(R (R Z7302 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z1018,Z4648,Z1018,Z1018⟩,⟨Z1859,Z5288,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z6254 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3684,(R (R Z7373 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R (R Z7379 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z1024,Z4672,Z1024,Z1024⟩,⟨Z1867,Z5298,Z1867,Z1867⟩,⟨(R Z2650 u60 60),(R (R Z6264 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z190,(R Z4028 u8 8),(R Z7492 u30 30),Z190⟩,⟨Z1202,(R (R Z4818 u8 8) u87 87),Z1202,Z1202⟩,⟨Z2061,(R Z5463 u93 93),Z2061,Z2061⟩,⟨Z2841,(R (R Z6766 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z496 78),(R Z4270 u93 93),Z7648,(R u78 Z496 78)⟩,⟨Z1404,Z4944,Z1404,Z1404⟩,⟨(R u107 Z2236 107),(R Z5576 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3087 124),(R (R Z7144 u30 30) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z750,Z4492,Z7797,Z750⟩,⟨(R (R Z1624 u87 87) u93 93),Z5050,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5757,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3434,(R (R Z7307 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7398,(R u1 Z37 1)⟩,⟨Z1040,(R Z4736 u8 8),Z1040,Z1040⟩,⟨(R u45 Z1892 45),Z5326,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,Z6344,Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4078 u93 93),Z7525,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1243,(R (R Z4850 u8 8) u93 93),Z1243,Z1243⟩,⟨Z2089,Z5484,Z2089,Z2089⟩,⟨Z2872,Z6795,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z557 107),(R Z4326 u93 93),Z7675,(R u107 Z557 107)⟩,⟨(R u26 Z1427 26),(R Z4969 u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2272 107),Z5667,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7189,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z906,(R Z4528 u93 93),Z906,Z906⟩,⟨Z1664,Z5213,Z1664,Z1664⟩,⟨(R u49 Z2495 49),Z5785,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3521,(R (R Z7325 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R Z7425 u30 30),(R u1 Z91 1)⟩,⟨(R u70 Z1124 70),(R (R Z4773 u8 8) u93 93),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1984 70),Z5376,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u62 Z2749 62),Z6482,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z333,Z4118,Z7570,Z333⟩,⟨(R Z1304 u90 90),(R Z4870 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5525 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2892,(R Z6847 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z607,Z4366,(R Z7699 u30 30),Z607⟩,⟨(R u78 Z1559 78),(R Z5004 u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2314 109),Z5698,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z7231,Z3237,Z3237⟩⟩,⟨⟨(R Z984 u87 87),Z4562,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1754,Z5248,Z1754,Z1754⟩,⟨(R u113 Z2520 113),Z5823,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3578,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3955,Z7448,(R Z167 u8 8)⟩,⟨Z1152,(R Z4795 u8 8),Z1152,Z1152⟩,⟨Z2034,(R Z5424 u87 87),Z2034,Z2034⟩,⟨Z2807,(R Z6626 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u70 Z391 70),Z4224,(R (R Z7604 u30 30) u64 64),(R u70 Z391 70)⟩,⟨Z1362,(R Z4894 u8 8),Z1362,Z1362⟩,⟨(R u43 Z2217 43),(R Z5545 u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3016 43),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4404 u87 87),Z7763,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1586,Z5024,Z1586,Z1586⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5727 u93 93),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3307 124),(R Z7289 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z1001,Z4604,Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5271,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z6148,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R Z7385 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1028,Z4676,Z1028,Z1028⟩,⟨Z1876,Z5306,Z1876,Z1876⟩,⟨(R Z2654 u60 60),(R (R Z6288 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4036 u8 8),Z7504,(R u1 Z206 1)⟩,⟨Z1208,(R (R Z4822 u8 8) u87 87),Z1208,Z1208⟩,⟨Z2077,Z5467,Z2077,Z2077⟩,⟨Z2847,(R (R Z6773 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z509 u90 90),Z4280,(R Z7652 u30 30),(R Z509 u90 90)⟩,⟨Z1410,(R Z4952 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2240 107),(R Z5653 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3094 124),(R (R Z7175 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z775 u80 80),Z4500,Z7833,(R Z775 u80 80)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5196,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2456 u64 64),Z5763,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3464,(R (R (R Z7311 u16 16) u30 30) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3793,(R Z7402 u30 30),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4741 u8 8),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1939,(R Z5334 u87 87),Z1939,Z1939⟩,⟨(R u113 Z2708 113),Z6356,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4086,(R Z7534 u30 30),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1247,(R (R Z4854 u8 8) u93 93),Z1247,Z1247⟩,⟨Z2094,Z5490,Z2094,Z2094⟩,⟨Z2876,Z6801,Z2876,Z2876⟩⟩,⟨⟨Z573,Z4334,Z7682,Z573⟩,⟨Z1447,(R Z4973 u87 87),Z1447,Z1447⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5673,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7193 u30 30),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z932,(R Z4535 u93 93),Z932,Z932⟩,⟨Z1673,Z5217,Z1673,Z1673⟩,⟨(R u113 Z2508 113),Z5795,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,(R (R Z7330 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,Z7430,(R u65 Z117 65)⟩,⟨Z1132,(R Z4777 u8 8),Z1132,Z1132⟩,⟨(R u70 Z1989 70),Z5386,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2776,Z6520,Z2776,Z2776⟩⟩,⟨⟨(R Z347 u87 87),Z4194,(R Z7579 u30 30),(R Z347 u87 87)⟩,⟨(R u26 Z1311 26),(R Z4876 u8 8),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2177,(R Z5531 u87 87),Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R Z6851 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4378 u87 87) u93 93),(R Z7703 u30 30),(R Z614 u80 80)⟩,⟨Z1574,(R Z5008 u93 93),Z1574,Z1574⟩,⟨(R u109 Z2320 109),(R Z5709 u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,Z7238,Z3246,Z3246⟩⟩,⟨⟨Z989,Z4570,Z989,Z989⟩,⟨Z1771,Z5254,Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z5831,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3594,(R (R Z7346 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z175,(R Z3986 u8 8),(R Z7453 u30 30),Z175⟩,⟨Z1158,(R Z4803 u8 8),Z1158,Z1158⟩,⟨Z2044,(R Z5430 u87 87),Z2044,Z2044⟩,⟨Z2818,Z6664,Z2818,Z2818⟩⟩,⟨⟨(R Z404 u80 80),Z4234,(R Z7632 u64 64),(R Z404 u80 80)⟩,⟨Z1383,Z4922,Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R Z5551 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7094 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4420 u87 87),(R Z7772 u30 30),(R u78 Z703 78)⟩,⟨Z1590,Z5030,Z1590,Z1590⟩,⟨(R u109 Z2356 109),(R Z5733 u93 93),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u126 126),(R (R Z7295 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1005,Z4624,Z1005,Z1005⟩,⟨Z1837,Z5278,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6228,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3658,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R Z7389 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1032,Z4694,Z1032,Z1032⟩,⟨Z1882,(R Z5316 u93 93),Z1882,Z1882⟩,⟨(R u124 Z2663 124),Z6302,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4056,(R Z7511 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1216,(R Z4840 u8 8),Z1216,Z1216⟩,⟨Z2081,Z5473,Z2081,Z2081⟩,⟨Z2856,Z6779,Z2856,Z2856⟩⟩,⟨⟨(R u43 Z531 43),Z4296,(R Z7657 u30 30),(R u43 Z531 43)⟩,⟨(R u26 Z1414 26),Z4958,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2244 43),(R Z5657 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3099 124),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4516 u93 93),Z7837,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5202,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5769,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3495,(R (R Z7316 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3825,Z7411,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4745 u8 8),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1964,Z5353,Z1964,Z1964⟩,⟨(R u113 Z2718 113),Z6428,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4094,Z7539,(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1251 u87 87),(R Z4860 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2098,Z5498,Z2098,Z2098⟩,⟨Z2883,Z6819,Z2883,Z2883⟩⟩,⟨⟨(R Z588 u16 16),Z4342,(R Z7687 u64 64),(R Z588 u16 16)⟩,⟨(R u124 Z1458 124),(R Z4991 u93 93),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2300 45),Z5681,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z7206 u30 30),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z941,(R Z4539 u93 93),Z941,Z941⟩,⟨(R Z1677 u80 80),(R (R Z5224 u87 87) u93 93),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2512 113),Z5801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,(R (R (R Z7334 u16 16) u30 30) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z7435 u30 30),(R u65 Z127 65)⟩,⟨(R u70 Z1137 70),(R Z4783 u8 8),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2009,Z5408,Z2009,Z2009⟩,⟨(R Z2784 u126 126),(R Z6536 u30 30),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z351 u87 87),Z4206,(R Z7587 u64 64),(R Z351 u87 87)⟩,⟨(R u26 Z1321 26),(R Z4882 u8 8),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2202,(R (R Z5535 u87 87) u93 93),Z2202,Z2202⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z6873 u64 64),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z618,(R Z4386 u87 87),(R Z7711 u64 64),Z618⟩,⟨Z1578,Z5014,Z1578,Z1578⟩,⟨(R u109 Z2324 109),(R Z5713 u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,(R Z7248 u30 30),Z3261,Z3261⟩⟩,⟨⟨Z993,Z4586,Z993,Z993⟩,⟨Z1779,(R Z5260 u93 93),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z5843,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z181,(R Z4004 u8 8),(R Z7459 u30 30),Z181⟩,⟨Z1162,(R Z4807 u8 8),Z1162,Z1162⟩,⟨Z2049,Z5448,Z2049,Z2049⟩,⟨Z2830,Z6696,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z446 65),Z4250,Z7639,(R u65 Z446 65)⟩,⟨Z1389,Z4931,Z1389,Z1389⟩,⟨(R u107 Z2227 107),(R Z5558 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3041 107),Z7110,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z716 78),Z4476,(R Z7776 u30 30),(R u78 Z716 78)⟩,⟨Z1605,Z5036,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5742 u93 93),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3328,(R (R Z7299 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z1009,Z4632,Z1009,Z1009⟩,⟨Z1853,Z5284,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z6244 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3677,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R (R Z7393 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1036,Z4718,Z1036,Z1036⟩,⟨Z1887,Z5320,Z1887,Z1887⟩,⟨(R u124 Z2669 124),(R Z6316 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4066 u87 87),Z7517,(R u65 Z239 65)⟩,⟨Z1239,(R Z4844 u8 8),Z1239,Z1239⟩,⟨Z2085,Z5477,Z2085,Z2085⟩,⟨(R Z2865 u64 64),Z6788,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4314 u87 87),(R Z7666 u64 64),(R u107 Z548 107)⟩,⟨Z1419,Z4962,Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z5663,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3103 124),(R (R Z7183 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4524 u93 93),(R Z7851 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1656,(R Z5208 u87 87),Z1656,Z1656⟩,⟨(R Z2484 u80 80),Z5775,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3501,(R (R Z7321 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7421,(R u65 Z70 65)⟩,⟨Z1102,(R Z4768 u8 8),Z1102,Z1102⟩,⟨(R Z1969 u6 6),Z5362,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2726 113),Z6474,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4102,(R Z7556 u64 64),(R Z323 u8 8)⟩,⟨(R u26 Z1255 26),(R Z4864 u8 8),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5521 u87 87) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2887,(R Z6828 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z593,Z4350,Z7693,Z593⟩,⟨(R Z1487 u30 30),Z4998,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2310 45),Z5689,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3232 u64 64),Z7225,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z970,Z4554,Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5230 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z5807,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3570,(R (R Z7338 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z161,Z3885,Z7442,Z161⟩,⟨Z1143,(R Z4789 u8 8),Z1143,Z1143⟩,⟨Z2021,(R (R Z5420 u87 87) u93 93),Z2021,Z2021⟩,⟨Z2795,(R Z6586 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u70 Z383 70),Z4214,(R Z7596 u64 64),(R u70 Z383 70)⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z4888 u8 8),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2206,(R (R Z5541 u87 87) u93 93),Z2206,Z2206⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7056 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4396 u87 87),(R Z7739 u30 30),(R u45 Z637 45)⟩,⟨Z1582,Z5020,Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R Z5720 u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3296 124),(R Z7263 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z997,Z4596,Z997,Z997⟩,⟨Z1784,(R Z5267 u93 93),Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z5856,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,(R (R Z7356 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z186,(R Z4012 u8 8),Z7484,Z186⟩,⟨Z1168,(R (R Z4814 u8 8) u87 87),Z1168,Z1168⟩,⟨Z2054,(R Z5455 u93 93),Z2054,Z2054⟩,⟨(R Z2837 u87 87),(R Z6712 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4258 u87 87),(R Z7643 u30 30),(R u26 Z475 26)⟩,⟨Z1394,(R Z4938 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R Z5567 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3079 124),Z7125,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4484,(R (R Z7786 u30 30) u64 64),(R Z746 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5042,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5753,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3359,(R (R Z7303 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z1019,Z4652,Z1019,Z1019⟩,⟨Z1862,Z5291,Z1862,Z1862⟩,⟨Z2626,(R (R (R Z6257 u16 16) u30 30) u80 80),Z2626,Z2626⟩,⟨Z3686,(R (R Z7374 u16 16) u80 80),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34293 ok34293)
