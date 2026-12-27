import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s42184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 16040419495) (lf 8264979101420431556638) (lf 16040419495) (lf 16040419495)) (node (lf 1679437) (lf 1071944681372106760) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 140751448309840) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841255) (lf 927841587118587958) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858317001) (lf 134151156957196) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 107763280150566) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832607381) (lf 1080969474624847936) (lf 14832607381) (lf 14832607381)) (node (lf 105565801365676) (lf 9371954907919625748556) (lf 105565801365676) (lf 105565801365676)) (node (lf 5973385289) (lf 1153029266276384782) (lf 5973385289) (lf 5973385289)) (node (lf 16443580601) (lf 104466221613116) (lf 16443580601) (lf 16443580601))) (node (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 14966784056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 1153051256911921172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3350935) (lf 7674728343549600366652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 92487031319406406267060242) (lf 8855364983772758523934) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 130306960629957) (lf 97865662087176) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 97867541135396) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394254614662) (lf 17046986878) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953526455) (lf 918836586887086138) (lf 12953526455) (lf 12953526455)) (node (lf 696403) (lf 936842186350477324) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 1153052357631524902) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 105014166282391) (lf 1144046257687216240) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117051) (lf 14966390792) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584825608356753915930) (lf 140748226986004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389615675) (lf 17181474884) (lf 8389615675) (lf 8389615675))) (node (node (lf 101716168319113) (lf 12885917760) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 950373882530496562) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 11409817642) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 1153035866970128452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (node (lf 7852236851) (lf 7527172394363048755240) (lf 7852236851) (lf 7852236851)) (node (lf 131405666967751) (lf 7231970428395444469768) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 1153019372147982372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704425477) (lf 107212987924510) (lf 5704425477) (lf 5704425477)) (node (lf 103916399648939) (lf 8265060184905422045248) (lf 103916399648939) (lf 103916399648939)) (node (lf 8117540287063797563540) (lf 1062947375842476044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846348531) (lf 6936804527508742930474) (lf 16846348531) (lf 16846348531))) (node (node (lf 417827) (lf 94569274638376) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 1004417076045676564) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 97866467393556) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 7674674294856513683506) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15772000427) (lf 123159127523406) (lf 15772000427) (lf 15772000427)) (node (lf 99135754491495030974873608) (lf 1062965524495695952) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443580645) (lf 2097312) (lf 16443580645) (lf 16443580645)) (lf 3522869))) (node (node (node (lf 4899282953) (lf 3473791) (lf 4899282953) (lf 4899282953)) (node (lf 11363716799950965997588) (lf 8855392013067104190508) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 53331750412361) (lf 1062927584632881164) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 8707800041680603316260) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959644171) (lf 1144014371850010678) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 7600977402648716738632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827033) (lf 140753461166092) (lf 1827033) (lf 1827033)) (node (lf 2023655) (lf 107764085456946) (lf 2023655) (lf 2023655))) (node (node (lf 1026915284114751620) (lf 112161729380396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115557171361) (lf 950357388916310052) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843423) (lf 1153019371074240532) (lf 1843423) (lf 1843423)) (node (lf 9445881521099197104318) (lf 7674692312553558081592) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 59927477723173) (lf 7822176178857304195102) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 1098953083653816328) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 855787294031331388) (lf 15638257863) (lf 15638257863)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 12819161231) (lf 7600923336363444011038) (lf 12819161231) (lf 12819161231)) (node (lf 51132458639373) (lf 6567779555349635563528) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145189) (lf 1071986464424575084) (lf 16175145189) (lf 16175145189))) (node (node (lf 5167751181) (lf 13691543628) (lf 5167751181) (lf 5167751181)) (node (lf 7010591510958326464662) (lf 7527136375461634375738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178595529) (lf 846766893925957644) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 134151559610406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120958896832666) (lf 1080976073842098252) (lf 120958896832666) (lf 120958896832666)) (node (lf 69823350956091) (lf 8855446074954330406990) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777877) (lf 738678309751390228) (lf 1777877) (lf 1777877)) (node (lf 17248755897) (lf 129754989428796) (lf 17248755897) (lf 17248755897))) (node (node (lf 31338833174537) (lf 113262180548666) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 13959323728) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 828752502127525924) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 8707800054874742849596) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 133603213598867) (lf 1008893186271871006) (lf 133603213598867) (lf 133603213598867)) (node (lf 1062970472298815690) (lf 107761266884616) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846282987) (lf 107763145932836) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435924489) (lf 878296495940796446) (lf 5435924489) (lf 5435924489)) (node (lf 1531963) (lf 954865383906115642) (lf 1531963) (lf 1531963)) (node (lf 1728659) (lf 12348489740) (lf 1728659) (lf 1728659)) (node (lf 141303419347153) (lf 103365502009386) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191075032088930599054) (lf 94568603549726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 122606552645644) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 6789140490831622602772) (lf 2056413) (lf 2056413)) (node (lf 17114816699) (lf 134154378182736) (lf 17114816699) (lf 17114816699))) (node (node (lf 1044936279962468516) (lf 116561655005256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13490512007) (lf 1099000916571226162) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 1044928582776586282) (lf 1597603) (lf 1597603)) (node (lf 3227943) (lf 9003074071839315427408) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 4094107685) (lf 8265069178910537269288) (lf 4094107685) (lf 4094107685)) (node (lf 131405532717199) (lf 1153024867827154952) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 9002839860469435924516) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116558232961156) (lf 900827139401121836) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393259) (lf 8265069192104676802624) (lf 138001394393259) (lf 138001394393259)) (node (lf 729171) (lf 936852081955274764) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 1153024870108856362) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 109962437656616) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 122606956314666) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 114359142055956) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 7010609522600271380530) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550758539) (lf 123159530176596) (lf 12550758539) (lf 12550758539)) (node (lf 110514274869385) (lf 140753327775852) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 882803394237464626) (lf 15906676933) (lf 15906676933)) (lf 3359035))) (node (node (node (lf 109960357789828) (lf 10940039198) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638307680295) (lf 8264979114614571089974) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223439) (lf 846758097832804364) (lf 6510223439) (lf 6510223439)) (node (lf 16175194347) (lf 9003074047650059616292) (lf 16175194347) (lf 16175194347))) (node (node (lf 1532059) (lf 918841538850160698) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 8855365006862502707272) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728711) (lf 90169483231246) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 130853829984306) (lf 17114783975) (lf 17114783975))) (node (node (lf 10847144904496058220550) (lf 131952938975276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 869299194305118368) (lf 950373881590972452) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 1153022669609173012) (lf 1843297) (lf 1843297)) (node (lf 17249067233) (lf 7674701319752812838968) (lf 17249067233) (lf 17249067233))) (node (node (lf 103915460059301) (lf 9371702681051725103134) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262138234951729288) (lf 6936615357632695353352) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 1062952876890751036) (lf 16040911015) (lf 16040911015)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 104465014505614) (lf 9371810767442782191646) (lf 104465014505614) (lf 104465014505614)) (node (lf 100344827885064449117683724) (lf 9002749773083725561864) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145161) (lf 140753864228980) (lf 16175145161) (lf 16175145161))) (node (node (lf 5301854223) (lf 14228676692) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651826838) (lf 8855301948771138011194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353741) (lf 140748494503948) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 7674692302657953431590) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960965571011592206) (lf 954876376337989667) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576148511) (lf 9372026966613175435342) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 828750302298963988) (lf 761931) (lf 761931)) (node (lf 1153056760913395896) (lf 114361960628286) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 57728185999397) (lf 12483264570) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 15571083368) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 936838893184614436) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 1153051259596275772) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376418857106) (lf 837761897989619752) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929465414) (lf 130851011411976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 134151425392676) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 878304192522305566) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232299) (lf 9372026955618059157562) (lf 67624059232299) (lf 67624059232299)) (node (lf 102762089264516544363790356) (lf 13959299084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 127554758180906) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8191210140077751713934) (lf 109961766567966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 116012436029452) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826971) (lf 7674584206371291693076) (lf 1826971) (lf 1826971)) (node (lf 68727329366077) (lf 134155988795496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1044936279962452104) (lf 139651399532616) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8486430125394151096454) (lf 1098994319904112696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 12617777212) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 1153051262549065832) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 7852204069) (lf 7822239236948668891180) (lf 7852204069) (lf 7852204069)) (node (lf 8781650092566125297806) (lf 1153049057083326472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 8707709969688055742500) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 1080971124496269356) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610987) (lf 8265096213702441074752) (lf 138001528610987) (lf 138001528610987)) (node (lf 680007) (lf 140750239547404) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 8707800044979138199594) (lf 16443662549) (lf 16443662549))) (node (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028280) (lf 122607895838776) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843421) (lf 134150351650836) (lf 1843421) (lf 1843421)) (node (lf 141304358953199) (lf 9002866889763781591090) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 666607512983797768) (lf 119311039013061) (lf 119311039013061)) (node (lf 15369543845) (lf 1098976176351641650) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 109962438189188) (lf 13087604776) (lf 109962438189188) (lf 109962438189188)) (node (lf 105015777091763) (lf 7600923349557583544374) (lf 105015777091763) (lf 105015777091763)) (node (lf 5436448841) (lf 1098959680723648524) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 93469628776486) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627475) (lf 1080971125435793466) (lf 12550627475) (lf 12550627475)) (node (lf 4362575917) (lf 9371954905720602493000) (lf 4362575917) (lf 4362575917)) (node (lf 2023647) (lf 104463134605326) (lf 2023647) (lf 2023647)) (node (lf 16577896681) (lf 104465953177656) (lf 16577896681) (lf 16577896681))) (node (node (lf 15503532199) (lf 105565330604086) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620096901280) (lf 140751649669156) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1585320401457348688) (lf 1153024868632461332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17248952545) (lf 1153049060304551992) (lf 17248952545) (lf 17248952545))) (node (node (lf 103365704237220) (lf 6863008537417445982238) (lf 103365704237220) (lf 103365704237220)) (node (lf 5302231115) (lf 81372987424776) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 140750240350270) (lf 1908841) (lf 1908841)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 130854635749518) (lf 900806795214782494) (lf 130854635749518) (lf 130854635749518)) (node (lf 130306155323595) (lf 93467615510536) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855486620552901755048) (lf 6936741473815424745508) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671480967) (lf 16107724912) (lf 10671480967) (lf 10671480967)) (node (lf 3825655849) (lf 8855337977568157040698) (lf 3825655849) (lf 3825655849)) (node (lf 1080978823360118984) (lf 11408850956) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107241) (lf 9002947947960004640806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86441664369572064459407374) (lf 1080987068958376032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11732696719070832541726) (lf 1080987064193646688) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 679963) (lf 936836693356052500) (lf 679963) (lf 679963)) (node (lf 2056315) (lf 127556503011396) (lf 2056315) (lf 2056315))) (node (node (lf 92919941079177) (lf 113262583201856) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 2097375) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 11141382182) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1153049060707205182) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 3825623061) (lf 8265006128515753967656) (lf 3825623061) (lf 3825623061)) (node (lf 100949364644899552838074382) (lf 8560090965708674318344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930637) (lf 7010564478907416199204) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 954852741804097566) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 8265042170506912530496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704738771093) (lf 16375513100) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 17181261866) (lf 1990771) (lf 1990771))) (node (node (lf 123158188531870) (lf 123155906297886) (lf 123158188531870) (lf 123158188531870)) (node (lf 140200551866527) (lf 14161182740) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056395) (lf 91269397528596) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 17181802604) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10994736873683535806474) (lf 131955086458956) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729259970569) (lf 950373883738456132) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 15570567272) (lf 7315693605) (lf 7315693605)) (lf 3227955))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 7852236821) (lf 7600959372857044434988) (lf 7852236821) (lf 7852236821)) (node (lf 44535523156041) (lf 765690004797243404) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218401956012) (lf 9002866882067200196644) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12282159239) (lf 878304194132918326) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1008911877969543232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 581655) (lf 140751447654412) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 1153052357899960362) (lf 8523800679) (lf 8523800679))) (node (node (lf 774711505958748292) (lf 100067101294636) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 141300197744829) (lf 17181597856) (lf 141300197744829) (lf 141300197744829)) (node (lf 794719) (lf 7010564470111323176980) (lf 794719) (lf 794719)) (node (lf 140204578824383) (lf 9003074055346641010738) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 33538124898317) (lf 139654083887216) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502109321) (lf 828737101985054728) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 936849888300892216) (lf 7047274535) (lf 7047274535)) (lf 3506497))) (node (node (node (lf 10403045515) (lf 13087719478) (lf 10403045515) (lf 10403045515)) (node (lf 105015777091735) (lf 9371810780636921724982) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192777) (lf 97867272699916) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 97867675353126) (lf 17114718443) (lf 17114718443))) (node (node (lf 12684845205) (lf 918839888039215168) (lf 12684845205) (lf 12684845205)) (node (lf 106115557187757) (lf 927853681746493516) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023575) (lf 7674692289463813898254) (lf 2023575) (lf 2023575)) (node (lf 17248985321) (lf 129754720993336) (lf 17248985321) (lf 17248985321))) (node (node (lf 15503646887) (lf 116560447045686) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 14966669354) (lf 1663171) (lf 1663171)) (node (lf 141302345441441) (lf 8560226080294565445652) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162371) (lf 7674701321951836094524) (lf 3162371) (lf 3162371))) (node (node (lf 1062952877763674276) (lf 8264961087021922041886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772278987) (lf 10738532360) (lf 15772278987) (lf 15772278987)) (node (lf 13282128667113555558440) (lf 1098986071956291652) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359055))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 12819193999) (lf 837756400431480862) (lf 12819193999) (lf 12819193999)) (node (lf 42336231399437) (lf 1098966279136378888) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 1062977066146562152) (lf 15638257865) (lf 15638257865))) (node (node (lf 909820593553129611) (lf 13087801408) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015642841239) (lf 954863184882860086) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573325) (lf 17181179916) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 114360350015526) (lf 17114718415) (lf 17114718415))) (node (node (lf 103364831690900) (lf 1080971125838446656) (lf 103364831690900) (lf 103364831690900)) (node (lf 1564735) (lf 9372026965513663807564) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 8707800029585975410702) (lf 6510288969) (lf 6510288969)) (node (lf 16443449529) (lf 107764756545596) (lf 16443449529) (lf 16443449529))) (node (node (lf 31338833174565) (lf 105565599039546) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 14161510460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005126304) (lf 1153055654958497812) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178765) (lf 8560172059089269456956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 8265096195010743402526) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898132676) (lf 101164197019656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 101166076067876) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739465) (lf 17046683715) (lf 1006739465) (lf 1006739465)) (node (lf 12416639145) (lf 8265069188806141919290) (lf 12416639145) (lf 12416639145)) (node (lf 1745107) (lf 1062942977795899404) (lf 1745107) (lf 1745107)) (node (lf 141303419363537) (lf 1153055656166457382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 105014166282383) (lf 1144046259834699888) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575607) (lf 950373879711924232) (lf 12953575607) (lf 12953575607)) (node (lf 1827037) (lf 6272631656766815633428) (lf 1827037) (lf 1827037)) (node (lf 8523833403) (lf 127557308317776) (lf 8523833403) (lf 8523833403))) (node (node (lf 128105521160357) (lf 139650862661696) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912860231) (lf 1062965522482430002) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 801734202898137130) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1153051260133146692) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 3422855189) (lf 8265042157312772997160) (lf 3422855189) (lf 3422855189)) (node (lf 114912858267791) (lf 7674692286165279014920) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016382146554406048989228) (lf 6936804524210208047140) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1243039678052057092) (lf 1144021518340046878) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 103916399648923) (lf 8855355995265201438784) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002018649834406036) (lf 140749434142732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 7674674290458467172394) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 100066832859176) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751548574) (lf 1062965520469164052) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 101165002326036) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 8707691962986127622194) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102815948431499) (lf 131955220676686) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 1098994321514725456) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 828760198708920370) (lf 15638241477) (lf 15638241477)) (lf 3359031))) (node (node (node (lf 110512261111943) (lf 3506559) (lf 110512261111943) (lf 110512261111943)) (node (lf 1499191) (lf 8855446056262632734764) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 738671705165299724) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 9002947946860493013028) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1302683) (lf 1144021519950659638) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 8265060189303468556360) (lf 1548349) (lf 1548349)) (node (lf 1777863) (lf 140753863868428) (lf 1777863) (lf 1777863)) (node (lf 2023607) (lf 114361155321906) (lf 2023607) (lf 2023607))) (node (node (lf 1368103) (lf 113261241024556) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 1004400584444756004) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827023) (lf 6936804515414115024916) (lf 1827023) (lf 1827023)) (node (lf 9445881518900173848766) (lf 8707709980683172020280) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 59926403915789) (lf 8264898036627138740254) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 140746615259144) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 882808891795603516) (lf 15638257831) (lf 15638257831)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 16040583335) (lf 8265006123018195828766) (lf 16040583335) (lf 16040583335)) (node (lf 59928551661581) (lf 6789140484234552836104) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 1099008062188847212) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797121270128132100) (lf 13691805772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925158) (lf 7600923351756606799930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353743) (lf 882795691481792524) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 17181229094) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120958896783508) (lf 112161125793868) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738356211743) (lf 1008919574550937678) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 747685509006147604) (lf 15101272265) (lf 15101272265)) (node (lf 15638143161) (lf 130854501072956) (lf 15638143161) (lf 15638143161))) (node (node (lf 57728185999399) (lf 116560715481146) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 14161674320) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 846766900637040676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 1153035866433257532) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 837769598262853778) (lf 9371954882630858309662) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1062970472097464516) (lf 114358336749576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943819) (lf 114360215797796) (lf 16040943819) (lf 16040943819))) (node (node (lf 149538950201356) (lf 819744752982736926) (lf 149538950201356) (lf 149538950201356)) (node (lf 34638710399027) (lf 8855446063959214129210) (lf 34638710399027) (lf 34638710399027)) (node (lf 1744981) (lf 12616957964) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 104465013653546) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8191210140627843104918) (lf 100066161770526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 1728524) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 6936714443421567451156) (lf 1810587) (lf 1810587)) (node (lf 16846315707) (lf 17181573200) (lf 16846315707) (lf 16846315707))) (node (node (lf 1044928033423917192) (lf 123158724870216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503843527) (lf 140751649783858) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 1062942981286101034) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 1153051260938453072) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 4094107669) (lf 927833890537193512) (lf 4094107669) (lf 4094107669)) (node (lf 131405532684431) (lf 7674701293364533772296) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 1153022670682914852) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 918841537910636588) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 8855365002464456196160) (lf 105015911276715) (lf 105015911276715)) (node (lf 729159) (lf 1062952873400696844) (lf 729159) (lf 729159)) (node (lf 8389566579) (lf 1153025969620500522) (lf 8389566579) (lf 8389566579))) (node (node (lf 1351717) (lf 112161460944936) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 1728672) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 127553281785876) (lf 8389369933) (lf 8389369933)) (node (lf 141304358985975) (lf 8707709977384637136946) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 15772115115) (lf 131955623329876) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035271) (lf 140753327874156) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 936846589766008882) (lf 15906676901) (lf 15906676901)) (lf 3391803))) (node (node (node (lf 900812293645844612) (lf 10603749406) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93694038668630720082395158) (lf 9371783759039157452854) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7583965263) (lf 882786895388639244) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735783) (lf 1153051257985663012) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579283) (lf 954865386523361338) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 8265096218100487585864) (lf 4094124077) (lf 4094124077)) (node (lf 2023635) (lf 7674611224670521081870) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 134152364916786) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120682653817520134) (lf 11543740460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 1004417077119418404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 7010609506107596963860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067201) (lf 8707718987882426777656) (lf 17249067201) (lf 17249067201))) (node (node (lf 130303739125925) (lf 6715389548831227346974) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 7010402333927667777544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1098981673909780540) (lf 16577781927) (lf 16577781927)) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 130854635782310) (lf 7600959365160463040542) (lf 130854635782310) (lf 130854635782310)) (node (lf 100344827939109294114947084) (lf 1153011673687425032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145129) (lf 91270471270436) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671480971) (lf 15033720928) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 864793391358541882) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353737) (lf 11140382732) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171728) (lf 8560136018197622521894) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777399830) (lf 954876376337989699) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705591) (lf 1080980467123880020) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 846764700808478740) (lf 1007709) (lf 1007709)) (node (lf 1108019664322756792) (lf 129755123646526) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 57727112224777) (lf 139650460008506) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840311429) (lf 15973638254) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1062939682751217700) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 1153055657642852412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273685835922) (lf 9371783751342576058408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 134149546344456) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 17181212708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 878307491057238046) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 7527172407557188288576) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726248130400632852) (lf 15570108428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837136) (lf 129753781469226) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12953329823) (lf 112160789856286) (lf 12953329823) (lf 12953329823)) (node (lf 140200551866551) (lf 134154579509260) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728715) (lf 8707601874500905631764) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 17181769832) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400875) (lf 113263388508236) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 140752455139384) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 12751994942) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 1153052362060709992) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (node (lf 7852204053) (lf 7379535393577343860780) (lf 7852204053) (lf 7852204053)) (node (lf 8781650092566125265038) (lf 1153051256106614792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152652) (lf 9002857874867945439268) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12282159251) (lf 107213927448620) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 954868682440998976) (lf 102816351084699) (lf 102816351084699)) (node (lf 679959) (lf 140750642249740) (lf 679959) (lf 679959)) (node (lf 16443547861) (lf 8707908131370195288106) (lf 16443547861) (lf 16443547861))) (node (node (lf 125905692598437) (lf 131952670539816) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223011896) (lf 116011094507580) (lf 175926223011896) (lf 175926223011896)) (node (lf 14832804045) (lf 17181081620) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953151) (lf 1153025970157371442) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 33538124898341) (lf 15033401440) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035269) (lf 765686706262343688) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 140749435043890) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375425))) (node (node (node (lf 1138699) (lf 11544059948) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192781) (lf 140747420631052) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 6567806593440074252326) (lf 17114734831) (lf 17114734831))) (node (node (lf 12550627467) (lf 107214866972730) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 9372026963314640552008) (lf 8389140541) (lf 8389140541)) (node (lf 1826967) (lf 114358739402766) (lf 1826967) (lf 1826967)) (node (lf 16577896633) (lf 107764488110136) (lf 16577896633) (lf 16577896633))) (node (node (lf 100616656707719) (lf 109963377180726) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 140752454975524) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 7674701299961603538964) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17248952513) (lf 9003074058645175894072) (lf 17248952513) (lf 17248952513))) (node (node (lf 1062952877763674276) (lf 7084369466302363254814) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893214411) (lf 7231790284410349322248) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 1044942876427747396) (lf 62129453998121) (lf 62129453998121)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 8265060166213724373022) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 8560054936911655288840) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 7674611236765148987428) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 1335420) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558569) (lf 900822188377571386) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080987069898670284) (lf 828755793682972684) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419363565) (lf 1153035864956862502) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88521357615247) (lf 123158389555296) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691405495) (lf 9372026976508780085344) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 1044923084413141012) (lf 1007691) (lf 1007691)) (node (lf 8523849851) (lf 129755526299716) (lf 8523849851) (lf 8523849851))) (node (node (lf 128104447402149) (lf 116561118134336) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 950360688390766642) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 801732003874881574) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 1153052359242137662) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 7852204083) (lf 8855301938875533361192) (lf 7852204083) (lf 7852204083)) (node (lf 114912858300615) (lf 9002812823478508863496) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 7674647265562168016932) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013756563) (lf 1080953531370700830) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 8855337980866691924032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134705007206549) (lf 2097164) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 6936777505910978658346) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 131951999451166) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 950357387842568212) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 7674593213570546450452) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 17181818990) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10994736881380117200906) (lf 13691224140) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874249) (lf 1098994320709419076) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 15839002732) (lf 7852564517) (lf 7852564517)) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 7852040213) (lf 8855337969871575646252) (lf 7852040213) (lf 7852040213)) (node (lf 53331750412365) (lf 9529573388) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 1153025969217847332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 819742003734659206) (lf 878307492667850806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150620029082) (lf 9371954901322555981888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 974871) (lf 140753058463756) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 101167015591986) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026915284316102818) (lf 102266124582956) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691389089) (lf 17181696160) (lf 106115691389089) (lf 106115691389089)) (node (lf 778319) (lf 7674647256766074994708) (lf 778319) (lf 778319)) (node (lf 140204310388927) (lf 1153051258925187122) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 59927477723179) (lf 17046683772) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 846751500762972168) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1062950677867495480) (lf 7449927719) (lf 7449927719)) (lf 3522881))) (node (node (node (lf 11476787339) (lf 12482723875) (lf 11476787339) (lf 11476787339)) (node (lf 135802505339063) (lf 900819989354315830) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510223433) (lf 103364830920716) (lf 6510223433) (lf 6510223433)) (node (lf 16040943823) (lf 101166210285606) (lf 16040943823) (lf 16040943823))) (node (node (lf 12684894357) (lf 918841539252813888) (lf 12684894357) (lf 12684894357)) (node (lf 12953559227) (lf 9371873843126332932172) (lf 12953559227) (lf 12953559227)) (node (lf 9076798002143725928598) (lf 1153024868229808142) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985305) (lf 130854232637496) (lf 17248985305) (lf 17248985305))) (node (node (lf 15503515783) (lf 123157516910646) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 140752455024682) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 9002947938064399990804) (lf 141302345375905) (lf 141302345375905)) (node (lf 3187075) (lf 8707718990081450033212) (lf 3187075) (lf 3187075))) (node (node (lf 129754989961380) (lf 9371765731446508404766) (lf 129754989961380) (lf 129754989961380)) (node (lf 13893197963) (lf 801728703729385480) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960348811304) (lf 140750643003460) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3408207))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583339) (lf 9371783745845017919518) (lf 16040583339) (lf 16040583339)) (node (lf 44535388872717) (lf 140748226887688) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 1099005863165591656) (lf 15638257833) (lf 15638257833))) (node (node (lf 5167489035) (lf 13423108168) (lf 5167489035) (lf 5167489035)) (node (lf 135802505322675) (lf 9371954895824997842998) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178595533) (lf 765702099425329164) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 127554489745446) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 120957017735316) (lf 107215269625920) (lf 120957017735316) (lf 120957017735316)) (node (lf 35738356244535) (lf 8265096221399022469198) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 1153035863346249742) (lf 15101272277) (lf 15101272277)) (node (lf 17248887001) (lf 114361826410556) (lf 17248887001) (lf 17248887001))) (node (node (lf 22542605918217) (lf 109963645616186) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 14966816828) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 11007164452) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 1153029269363392572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 133603213631667) (lf 954849990743326750) (lf 133603213631667) (lf 133603213631667)) (node (lf 990906280989769924) (lf 103363220307976) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906726091) (lf 103365099356196) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435940877) (lf 17047249022) (lf 5435940877) (lf 5435940877)) (node (lf 12953526441) (lf 8855364999165921312826) (lf 12953526441) (lf 12953526441)) (node (lf 1728707) (lf 140748897206284) (lf 1728707) (lf 1728707)) (node (lf 141303419347177) (lf 97867943788586) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421577519247) (lf 139651063988348) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691372703) (lf 140752454746120) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810643) (lf 90169885884436) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 129756331606096) (lf 17114816755) (lf 17114816755))) (node (node (lf 128104447385737) (lf 112163608428616) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 1062972119552196658) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 846770199171924010) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 9003056057440805912656) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882795696851320965) (lf 3449251) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7852154917) (lf 8265060171711282511912) (lf 7852154917) (lf 7852154917)) (node (lf 131405666967695) (lf 8560136001704948105224) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873101) (lf 7674674287159932289060) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295408787) (lf 1144006675268616232) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393267) (lf 918839885421969472) (lf 138001394393267) (lf 138001394393267)) (node (lf 9002984002601856041108) (lf 846777889042399244) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 8707691958588081111082) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368227) (lf 102265856147496) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 140752454844436) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 103364025614356) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 9002839868166017318962) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 129205167038635) (lf 13825441870) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 140752455336016) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 846774597218435122) (lf 15638241445) (lf 15638241445)) (lf 3408183))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339772796967) (lf 7084387493895012302902) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465225) (lf 747678904554258444) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735787) (lf 1153035864822644772) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 878307492936286266) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 8855355999663247949896) (lf 4362575931) (lf 4362575931)) (node (lf 2023641) (lf 10738581518) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 127555295051826) (lf 17114783987) (lf 17114783987))) (node (node (lf 10846928731713944436742) (lf 116559775957036) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 141300197728417) (lf 950360687451242532) (lf 141300197728417) (lf 141300197728417)) (node (lf 2089183) (lf 7674674278363839266836) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 9002857885863061717048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 59927477723149) (lf 8855193846986918133790) (lf 59927477723149) (lf 59927477723149)) (node (lf 7969930299079227113608) (lf 6272532570977943535624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 936852087324147772) (lf 16577847527) (lf 16577847527)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 16040386703) (lf 8855301933377975222302) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114947140) (lf 6936714436824497684488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 140753327358060) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 13825761358) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 7822284280641524072506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556937) (lf 936838887815544844) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 6936804525309719674918) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120958896832660) (lf 112163273277516) (lf 120958896832660) (lf 120958896832660)) (node (lf 69823350956087) (lf 9371954909019137376334) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843417) (lf 10738630676) (lf 1843417) (lf 1843417)) (node (lf 1153056760913527000) (lf 134153036005436) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 57727112241161) (lf 123157785346106) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 14966980688) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 855774099891798052) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 1153049060572987452) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322978) (lf 7084369471799921393704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1062970472298815684) (lf 127552476479496) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943787) (lf 127554355527716) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950201352) (lf 878301993499017246) (lf 149538950201352) (lf 149538950201352)) (node (lf 34638710399019) (lf 1008908579434659898) (lf 34638710399019) (lf 34638710399019)) (node (lf 64327135043605) (lf 12751192076) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 107763548586026) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8191210140627843104910) (lf 102265185058846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 1826828) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827019) (lf 7010501419716539875348) (lf 1827019) (lf 1827019)) (node (lf 16846250171) (lf 129757942218856) (lf 16846250171) (lf 16846250171))) (node (node (lf 8560118005452542083208) (lf 131954818023496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893165191) (lf 140752455090226) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 11946688562) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 1153052360450097232) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 7852236857) (lf 6863008545114027376684) (lf 7852236857) (lf 7852236857)) (node (lf 8781650092566125297862) (lf 1153029265873731592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 7010609514903689986084) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080563219) (lf 927848737165393964) (lf 2080563219) (lf 2080563219)) (node (lf 138001528610995) (lf 927847084676726848) (lf 138001528610995) (lf 138001528610995)) (node (lf 974937) (lf 140750105313292) (lf 974937) (lf 974937)) (node (lf 8389566565) (lf 8707746001783609655338) (lf 8389566565) (lf 8389566565))) (node (node (lf 3020234789) (lf 113260972589096) (lf 3020234789) (lf 3020234789)) (node (lf 1441187619047702584) (lf 1826976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305045) (lf 129752305074196) (lf 15101305045) (lf 15101305045)) (node (lf 141304358985967) (lf 9002857882564526833714) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15771984011) (lf 14228095060) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 140753864646772) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1044932980823097394) (lf 16443547845) (lf 16443547845)) (lf 3506491))) (node (node (node (lf 900812293645844612) (lf 13087522846) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123407855654) (lf 7379562420672666271798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750395977) (lf 936830091722391564) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 1153052357497307172) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579275) (lf 1008913531397734458) (lf 10671579275) (lf 10671579275)) (node (lf 8389107771) (lf 9371900862525073948744) (lf 8389107771) (lf 8389107771)) (node (lf 1728663) (lf 101164599672846) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 17181327410) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282306727) (lf 139649520484396) (lf 12282306727) (lf 12282306727)) (node (lf 1153027620231151776) (lf 1098994318561935396) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 12986944728738600517712) (lf 7674692292762348781588) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 9002947957855609290808) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 130304812884139) (lf 7379472335485979164702) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443753096) (lf 720657313366704136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 140750106132540) (lf 15503777959) (lf 15503777959)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 130853293572238) (lf 8265042151815214858270) (lf 130853293572238) (lf 130853293572238)) (node (lf 100344827939109294114897932) (lf 91268592222216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 1153012775078117412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955787) (lf 15033983072) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515577) (lf 9371810782835944980538) (lf 1515577) (lf 1515577)) (node (lf 8855446076609906966728) (lf 801731996492808204) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1657386792662138960) (lf 1153024869840420902) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10551960982613777399822) (lf 1080977171206242382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705567) (lf 9372026969911710318676) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 855771900063236116) (lf 761883) (lf 761883)) (node (lf 1153056760108089528) (lf 17181425726) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 57728185999369) (lf 109964048269376) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 16376291444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 1098968479770247204) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 8707800055974254477374) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 4094107699) (lf 7527136365566029725736) (lf 4094107699) (lf 4094107699)) (node (lf 100949364644900102929465358) (lf 17180983304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 6789203550022498926628) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 918823944785068062) (lf 10403094675) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 7600959383852160712768) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134704738771141) (lf 15838576652) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731804368) (lf 130853293113386) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 15100813471) (lf 113260301500446) (lf 15100813471) (lf 15100813471)) (node (lf 12819325087) (lf 17181696012) (lf 12819325087) (lf 12819325087)) (node (lf 2056403) (lf 9002749779680795328532) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 130857722298476) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10994520700901422022666) (lf 116561923440716) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729796874309) (lf 140751649882174) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 13154648132) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 1153055660595642472) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 4093943829) (lf 7527109346167288709164) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092016033906830) (lf 1153052355618258952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152620) (lf 1153024869706203172) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671546503) (lf 1144021519279570988) (lf 10671546503) (lf 10671546503)) (node (lf 138001260109995) (lf 9371900858127027437632) (lf 138001260109995) (lf 138001260109995)) (node (lf 778263) (lf 1062963868517138444) (lf 778263) (lf 778263)) (node (lf 134706416615636) (lf 9003074050948594499626) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 125905424130181) (lf 11275305000) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691421881) (lf 122608164274236) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810645) (lf 6789203541226405904404) (lf 1810645) (lf 1810645)) (node (lf 141304358887615) (lf 9002947954557074407474) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 24741897609229) (lf 139653010145376) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 9126903816) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 846777895753318456) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 2885787659) (lf 13087637548) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957911) (lf 8265006136212335362102) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 90170691190796) (lf 6510223437) (lf 6510223437)) (node (lf 16175194319) (lf 8707628905994274553894) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805797013) (lf 1144016570873266234) (lf 10805797013) (lf 10805797013)) (node (lf 68723839311917) (lf 8265069198701746569292) (lf 68723839311917) (lf 68723839311917)) (node (lf 2023623) (lf 134149948997646) (lf 2023623) (lf 2023623)) (node (lf 17249001705) (lf 114361557975096) (lf 17249001705) (lf 17249001705))) (node (node (lf 127005875314855) (lf 112162400469046) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 14966636582) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 1153025968144105492) (lf 141302345441489) (lf 141302345441489)) (node (lf 17248821441) (lf 1153051259327840312) (lf 17248821441) (lf 17248821441))) (node (node (lf 129753983303844) (lf 7379517371482252951582) (lf 129753983303844) (lf 129753983303844)) (node (lf 15772262603) (lf 8707529810309797806088) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040680) (lf 1062957274937262148) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457357)))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 8855355976573503766558) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323589) (lf 8707628889501600137224) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 8707628904894762926116) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 1597564) (lf 13892706439) (lf 13892706439)) (node (lf 4362543145) (lf 7600977394952135344186) (lf 4362543145) (lf 4362543145)) (node (lf 1080987069898670280) (lf 846770192460890124) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107217) (lf 1153049059096592422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282395) (lf 1144037463741677664) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 1144037459111149664) (lf 12953575611) (lf 12953575611)) (node (lf 614427) (lf 1062937482922655764) (lf 614427) (lf 614427)) (node (lf 8389615731) (lf 130855037943876) (lf 8389615731) (lf 8389615731))) (node (node (lf 101716168335497) (lf 123158187999296) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172895966150788) (lf 950362887414054962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1098969579281874982) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1153055657777070142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 4094058533) (lf 864783495753891880) (lf 4094058533) (lf 4094058533)) (node (lf 131405666967755) (lf 8560117987306438590472) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 8707664933691781955620) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 1080971123556745246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 900825486912454720) (lf 105016045559987) (lf 105016045559987)) (node (lf 134704470204565) (lf 882803388063301644) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 8707664936990316838954) (lf 16846332147) (lf 16846332147))) (node (node (lf 319523) (lf 10604216350) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 950362885400789012) (lf 17114325175) (lf 17114325175)) (node (lf 2056347) (lf 93468420816916) (lf 2056347) (lf 2056347)) (node (lf 14020088509751603462204) (lf 17181868148) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12550774955) (lf 139651667968076) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527527676485877828) (lf 140752455237700) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 15973220462) (lf 6778560549) (lf 6778560549)) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716799950966112276) (lf 8265060173910305767468) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 62127843434573) (lf 846754799297871884) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994217999302828) (lf 7674728330355460833316) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1269787) (lf 918841538581725238) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1080969472007602240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511432038938879508502) (lf 1099008059235991564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 103366038880306) (lf 2023667) (lf 2023667))) (node (node (lf 8412490009117514285188) (lf 105564659515436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744825) (lf 14161313828) (lf 141300197744825) (lf 141300197744825)) (node (lf 1040479) (lf 8707664924895688933396) (lf 1040479) (lf 1040479)) (node (lf 9445881521099734106334) (lf 1153055656971763762) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 59926403964941) (lf 6862945487022662680606) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 855758700151930888) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 1098979474886524984) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 918834387863830582) (lf 101717107859607) (lf 101717107859607)) (node (lf 7583965257) (lf 127554087092236) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 103365233573926) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14832378005) (lf 927847087293972544) (lf 14832378005) (lf 14832378005)) (node (lf 12685107373) (lf 8855446073854818779212) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 7674701296663068655630) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 134152767569976) (lf 17248985273) (lf 17248985273))) (node (node (lf 127005875298439) (lf 131953610063926) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 14966734898) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 1153035863748902932) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227907) (lf 9002866895261339729980) (lf 3227907) (lf 3227907))) (node (node (lf 12819194023) (lf 7084387480700872769566) (lf 12819194023) (lf 12819194023)) (node (lf 15772246155) (lf 846764700003172360) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960214593576) (lf 1062963872007028816) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457359))))) (node (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 16040419471) (lf 7527136360068471586846) (lf 16040419471) (lf 16040419471)) (node (lf 59928820162573) (lf 90169080578056) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 140753058922600) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5167489029) (lf 13423370312) (lf 5167489029) (lf 5167489029)) (node (lf 100617327796375) (lf 7379562422871689527354) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085573321) (lf 11006148620) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 129753513033766) (lf 1974385) (lf 1974385))) (node (node (lf 990895282853200020) (lf 1144021520621748288) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 35738356244511) (lf 8855392031758801862734) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 1153051256509267982) (lf 14564368585) (lf 14564368585)) (node (lf 17248886969) (lf 127555966140476) (lf 17248886969) (lf 17248886969))) (node (node (lf 57727112241189) (lf 112162668904506) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 14161576004) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 801730904363253796) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 8560226102284798001212) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 133602945163411) (lf 8855446048566051340318) (lf 133602945163411) (lf 133602945163411)) (node (lf 1062963875027697860) (lf 104462731952136) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726059) (lf 104464611000356) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435940873) (lf 774708756708950046) (lf 5435940873) (lf 5435940873)) (node (lf 105565532897448) (lf 927843786141843514) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990867) (lf 11945787404) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 101166478721066) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105014031999119) (lf 92369580261406) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117047) (lf 116008409006092) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810635) (lf 6567779561946705330196) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 130855843250256) (lf 17114816747) (lf 17114816747))) (node (node (lf 828755251310133384) (lf 113263120072776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503794375) (lf 1098994319501459506) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 855777398426681386) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 1153049061915164752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 7852154901) (lf 918826691282436136) (lf 7852154901) (lf 7852154901)) (node (lf 131405532717255) (lf 9002857859474782650376) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873069) (lf 8707691955289546227748) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408773) (lf 878301994438541356) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 7822347334334842257472) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003002017000365523092) (lf 1062950674377408524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 8707709972986590625834) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 105564391079976) (lf 1400995) (lf 1400995)) (node (lf 35738356260921) (lf 122606553661476) (lf 35738356260921) (lf 35738356260921)) (node (lf 6241820749) (lf 107762072190996) (lf 6241820749) (lf 6241820749)) (node (lf 14093884494345342271550) (lf 1153022671622438962) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 129204227498123) (lf 139651802185806) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 1099008065611399276) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 855781796473192498) (lf 16443613413) (lf 16443613413)) (lf 3424567))) (node (node (node (lf 92368171745412) (lf 10603487262) (lf 92368171745412) (lf 92368171745412)) (node (lf 34638441930791) (lf 7822257256844736544822) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192783) (lf 9932275724) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 1153049058962374692) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269899) (lf 900827140340645946) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 8265069196502723313736) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777815) (lf 846764700405825550) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 129754318340146) (lf 16577880247) (lf 16577880247))) (node (node (lf 10847144912192706764834) (lf 123156845821996) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197695649) (lf 950362886474530852) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 9002839851673342902292) (lf 1826975) (lf 1826975)) (node (lf 17249067249) (lf 1153024871048380472) (lf 17249067249) (lf 17249067249))) (node (node (lf 11068532865973856059428) (lf 756691607138664478) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560226109437932765320) (lf 78074452492296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1044938478381236284) (lf 16040911047) (lf 16040911047)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 16040583311) (lf 864777998195752990) (lf 16040583311) (lf 16040583311)) (node (lf 100344237589254090412032012) (lf 7231862342004387381256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 140753461575790) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080497671) (lf 13826023502) (lf 2080497671) (lf 2080497671)) (node (lf 9076626847213796245654) (lf 8265006138411358617658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178579145) (lf 1062939679260966924) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 8707691956389057855526) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 1144026468625399884) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 1080977168588996686) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777865) (lf 801728704534691860) (lf 1777865) (lf 1777865)) (node (lf 1153056760913526968) (lf 17181409340) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31338833158153) (lf 131953878499386) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 15570985064) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 882795697656070180) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 9003074060844199149628) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (node (lf 1089971177395601554) (lf 7084387486198430908456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1695823) (lf 129751499767816) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 129753378816036) (lf 16846250155) (lf 16846250155))) (node (node (lf 149538950184968) (lf 837759151492251678) (lf 149538950184968) (lf 149538950184968)) (node (lf 33539064487979) (lf 9371954898024021098554) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974726248130400632900) (lf 13153894412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837160) (lf 114360618450986) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 8191210140627843072142) (lf 105563719991326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325111) (lf 116010422517772) (lf 12819325111) (lf 12819325111)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415)) (node (lf 1144052310303654074) (lf 130857453863016) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1044936279962468488) (lf 13422788680) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503777927) (lf 1004417078461595704) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 12349341752) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 1153055658985029712) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 3825508373) (lf 7600878308063751618604) (lf 3825508373) (lf 3825508373)) (node (lf 8191291231262545068174) (lf 1153035862943596552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 7674692301558441803812) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691241495) (lf 1008913530458210348) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 9371873836529263165504) (lf 105015911211163) (lf 105015911211163)) (node (lf 729111) (lf 936853181466918924) (lf 729111) (lf 729111)) (node (lf 8389566549) (lf 1153029268155433002) (lf 8389566549) (lf 8389566549))) (node (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 122607493185586) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305037) (lf 130851816718356) (lf 15101305037) (lf 15101305037)) (node (lf 141304358985919) (lf 1153024870645727282) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 8633913990596238000266) (lf 139652204838996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 140753864745076) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1062947379332612146) (lf 16443547813) (lf 16443547813)) (lf 3162431))) (node (node (node (lf 109962438189190) (lf 11275624488) (lf 109962438189190) (lf 109962438189190)) (node (lf 93696104730989123407855638) (lf 7527136373262611120182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843418185) (lf 1044916484389896204) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 1153055656032239652) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550660251) (lf 1080966176089964602) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860077) (lf 8855446071655795523656) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827015) (lf 103363622961166) (lf 1827015) (lf 1827015)) (node (lf 17249001717) (lf 103366441533496) (lf 17249001717) (lf 17249001717))) (node (node (lf 11342766215) (lf 102266795671606) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231119008) (lf 1099000915631702052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457348696) (lf 9002857866071852417044) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358904001) (lf 1153035866164822072) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 6272559592575707807752) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1098982773421408318) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 130854635782286) (lf 8855337962174994251806) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912724082885) (lf 1153012773199069192) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638012073) (lf 93469494558756) (lf 15638012073) (lf 15638012073))) (node (node (lf 13892706443) (lf 16107462768) (lf 13892706443) (lf 13892706443)) (node (lf 4362543159) (lf 7822320309438543102010) (lf 4362543159) (lf 4362543159)) (node (lf 1008921229322191048) (lf 140748628738060) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657386792527921232) (lf 1153025969352065062) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10551960982613777367054) (lf 1144030864524427348) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672799) (lf 1144030862041382996) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007699) (lf 882793497827508244) (lf 1007699) (lf 1007699)) (node (lf 1153055660596461752) (lf 114362363281476) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 101716168335525) (lf 112163071557696) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 2097363) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 140748495519780) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 9002947961154144174142) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 3825623077) (lf 7822284270745919422504) (lf 3825623077) (lf 3825623077)) (node (lf 100949364644900102929432590) (lf 6936777487219280986120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 6936777502612443775012) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013707411) (lf 918841536971112478) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 7822320312737077985344) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311307415701) (lf 15972810764) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011597586640) (lf 134151828045866) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 15101075617) (lf 116558836432926) (lf 15101075617) (lf 15101075617)) (node (lf 17114325179) (lf 950349691261059092) (lf 17114325179) (lf 17114325179)) (node (lf 1728667) (lf 1153011674492731412) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 134156257230956) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10994736881380184383522) (lf 123158993305676) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535120437257) (lf 140752455188542) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 13959954512) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 1153055660864077932) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 7852236837) (lf 7527172396562072010796) (lf 7852236837) (lf 7852236837)) (node (lf 1712209) (lf 1153055654153191432) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 7674701308757696561188) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282224791) (lf 837769597188259894) (lf 12282224791) (lf 12282224791)) (node (lf 7010609527555859234970) (lf 8855446067257749012544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 974919) (lf 1098992666072973324) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 1153051258388316202) (lf 2023543) (lf 2023543))) (node (node (lf 125905692565637) (lf 139649252048936) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421857) (lf 17181179987) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810637) (lf 6936777493816350752788) (lf 1810637) (lf 1810637)) (node (lf 140204578889919) (lf 1153035865762168882) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 59926403964965) (lf 16107143280) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 801715503818178568) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 855785095008075832) (lf 7449944167) (lf 7449944167)) (lf 3473729))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091751) (lf 864791192335286326) (lf 105015777091751) (lf 105015777091751)) (node (lf 7583965261) (lf 1310732) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 1153014974235623462) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12684894363) (lf 1144021520219095098) (lf 12684894363) (lf 12684894363)) (node (lf 8389107757) (lf 8855365009061525962828) (lf 8389107757) (lf 8389107757)) (node (lf 1630359) (lf 17181032462) (lf 1630359) (lf 1630359)) (node (lf 17249001657) (lf 127555697705016) (lf 17249001657) (lf 17249001657))) (node (node (lf 12282290311) (lf 113261912113206) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 14161362986) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 7674728321559367811092) (lf 123709622460577) (lf 123709622460577)) (node (lf 1157564758318907584) (lf 1153055657374416952) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 129754989961386) (lf 7527091324072197799966) (lf 129754989961386) (lf 129754989961386)) (node (lf 13758980235) (lf 1153002877594271752) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 1071964474192019524) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490125)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 7717969971) (lf 8265069173412979130398) (lf 7717969971) (lf 7717969971)) (node (lf 130306960662733) (lf 1153014972222357512) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960491) (lf 1153014974101405732) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892837519) (lf 17046683683) (lf 13892837519) (lf 13892837519)) (node (lf 106115288719529) (lf 8265060181606887161914) (lf 106115288719529) (lf 106115288719529)) (node (lf 1080987069898653896) (lf 882798990016725004) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363561) (lf 1153051258119880742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88521357582479) (lf 131954482577520) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691405471) (lf 14161084424) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007643) (lf 1098966279941685268) (lf 1007643) (lf 1007643)) (node (lf 8389615723) (lf 134153572876356) (lf 8389615723) (lf 8389615723))) (node (node (lf 128105521160359) (lf 131954281152576) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 950367285460631602) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 140748629737510) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 9002947964452679057476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 4094058517) (lf 9371810772940340330536) (lf 4094058517) (lf 4094058517)) (node (lf 114912858300559) (lf 1153022668803866632) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792429645) (lf 9002812838871671652388) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1220629) (lf 89620801880094) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 7600977398250670227520) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002018649834406084) (lf 1044932977064558604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 1153019372550635562) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 139648580960286) (lf 352291) (lf 352291)) (node (lf 140200551833759) (lf 950367283447365652) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 8707628896098669903892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 6936804531906789441586) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 116562057658446) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 1044951125986181200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 16375873652) (lf 15906709733) (lf 15906709733)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 11363716797751540088852) (lf 8855355984270085161004) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 5436465229) (lf 855761998686830604) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999))) (node (node (lf 3959676955) (lf 100066497888310) (lf 3959676955) (lf 3959676955)) (node (lf 9224218816401005428890) (lf 1144019866925105216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777875) (lf 140753326931980) (lf 1777875) (lf 1777875)) (node (lf 2089207) (lf 104465550524466) (lf 2089207) (lf 2089207))) (node (node (lf 1026913085091496068) (lf 109962706092076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744801) (lf 14966620196) (lf 141300197744801) (lf 141300197744801)) (node (lf 778271) (lf 9002812830075578630164) (lf 778271) (lf 778271)) (node (lf 9445881521099733975230) (lf 7010609525898806263864) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33538124849165) (lf 7084306415907579953182) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311039013001) (lf 882780298318807048) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 140749837697080) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 11476885643) (lf 13087752250) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 8265069186607118663734) (lf 135802102669479) (lf 135802102669479)) (node (lf 7584096337) (lf 129753110380556) (lf 7584096337) (lf 7584096337)) (node (lf 17114718439) (lf 104464745218086) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832607393) (lf 1008913531800387648) (lf 14832607393) (lf 14832607393)) (node (lf 12953559213) (lf 1008918475039309900) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 1153025967741452302) (lf 6510288981) (lf 6510288981)) (node (lf 16443580633) (lf 17181376568) (lf 16443580633) (lf 16443580633))) (node (node (lf 8486322021408760414342) (lf 12214829110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 14161477688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 9003074038853966594068) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3252619) (lf 1153025970828460092) (lf 3252619) (lf 3252619))) (node (node (lf 11476983951) (lf 7379535385880762466334) (lf 11476983951) (lf 11476983951)) (node (lf 8634004080183119200394) (lf 1062937482117349384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145191) (lf 1098992669026058320) (lf 16175145191) (lf 16175145191)) (lf 3539279))))))
set_option maxRecDepth 524288 in
private def p42184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c87f81128f371f743cd512d9baa37ac1288d8aa2571e54894c26f0f8f21143e351278dc21b742d551258a1a448e2a8910ea14f0d3439180df0fa6216c8534fcf9f9e433a890d0970225437e86f834c909b213c4268738a23f1f4c3ec885b103a1e4440d81130a2a15ba862c30d218a434a849d09310b144762b383351f8d446e338844ca2331594196812b0a7a1d7a88bc565065a3efa874d0e90f21445639387250b55444e25387250d8d1e663cc90df069d44462b2872906721d92261c4a30aa6130a887c4a3098512fe1c284bea21b1f4c1a7510b8b7e1952884c4a3097d441e40e881aa20b02dc11551038aca0d04339876280e30ea427d406f80de001c03851018e520c02851c60921453fbe2ee85bf1fdd43fe267856ea1fb17c414a8714a1f708747a750f98da21b4c87bc6790cfe16aa87ac0e9021543ce339875ca1e31dac1b650ef8e420ba439b50ed843a3d22875c6650cd616aa857c2f3215d43962ae90e4a1d3216c40950a78aba429a192c567064a035c09550e785da1cda872c56f1026216c853c79110b2429a860c55d2181438e7e0834d21c3206c86fc81d0fb143761799090a1b7143c3088714a163158428690b0a1b31c6c7e090cf21af204c86ac85b10b1434e2ae86db061a1d0a868c36d0dfa0da2867c55d0db60c5c3a150cd839616aa865c33101ae3f1a864c179052542c609b90b0a18f1d0c862c85910b61f4c1a650c3861e157c860c545212242ac42684cd109e20542b750bf81be1c842af80cf043a0c4415c87cb109e1e4c08950bd8ac215442c050bb817e041285cc3a507d542de7f28736a16b213c42650b38abe0c1c06f8112a16315443ba85809007202440e88550e6d1fae401884f0fd542be39b8fe51f8120164228804a15b128427f84b30bfa3f02855c55d0e3642443a190a9909a213c42e50a78226136c3a150a5866e1d7a190c7290dbe15943b583210ebd3f967f2884ca1471b7c2b285ff0b561c9c332875ca1430244056509f89461b4c7f585aaa13b0a5c1a6509b8d921cda84cc81d0f31425e1a690958f22424e42d87d2a1231c6c39b508f87fa14fa32ec5610cb942362848710829f00dc0a7508b8a0e155426050898aa60e1426050878bda17ac27d50858e52420e375875e80b705142f6805aa103167c2d180bb046141fe2e3865aa0fb01fc29f507ba02214fa83cc59f0ca91eb60a487aca0ef014c27d500589c61394802407780ee06e283ac6e30a1e185c3895073819241c62aa8108a0df0dcc2058382a0db052435f822e90230524362822e8fcb20443f2506b8f4a1e72834c1490b2208ba833c3a90045419603a808aa0c70dcc2568380a0c31a1c329505f8a0e13ea82ec5c10c31416e7fc86189fdf1a6430c405b80b605fa38bc0411fdd1c3e38784e50e2d4166310865481e303cc0788022a0af1a6c32a40498f621dfc02447798ef2001282ac5cb0ca93eee0a18fbaa0a7108420d853ea0a314e421447b98f72210c3d8415f828617140af504f8b9641360a1815ea097015c27d439d86ea0e72824c05b09f540562ee86188ef7187409f877a9063173c0adc14302b51dee03a840b0ef520be0a190148f5b02dc80f477b8c8620bc3bd87ad03711e063c088308f4b211c3d2503d8286010c2e8815e8f5340f43d2477f8efe1ea2412c7b30b161e04412444b86ee015c22585e70761411e32990458c46189429f5043820214fa820c5ab004605f42d580230dda40fe06c829082c3050c2e786bf02c2002c117503d8ef6209c2fa503b8f4e1ebe42487aea07303a416d50378286058281ad02d0f0540ce1ba80430ba20e62818c375008617441cd4167827a059a817c1430b8a056a816c8470f5940ae3138656a0531b8c14784e70e2510b62738290884f10b42938426a04f0dd41ce80230aae0fdc21450259fd2042a811c5072043155426147e38f0a210c3f1501f8d7e08c280ec07503ba022a0acc14302b1406e0a180430ba205723d0c8430f4140663188081039d405e05b86bf058208c280ac5cf0d7e08c400581608cbb1534282857e8cb319642c7865c809304fc0248168a027216c3c85011829203940748230a01f011c2ec8168a01b05247f48023016e0412805c4e109be402607380810a7d401e03e853ea00b15842bc85770eba14e422647ef907a1fba801c5610946141427d50018ac214343b885809fff158424183f3089d3ff607181289ff7158c7ee4ff987ae0f1c27d4ff79fd61a127fac2df1fe71cb439585aa9fe33f2409883ed81da008a1f3c3ed09c60f9a7f7c375097a17341ce4fed828617440b04feb8c5618a429f4fe981ca039c01145fd902a17ee42788028b0b17f42c285fa9fcf03b40414fe5909e2052207c3f1081d3f8e1fd84549fc3159427d874b0a7d1d5e2b284fb0eae14fa26ac4db09aa1d0a7efc563074a0fcc240844e9fbb0e942294fdb8ac212342a7857c9fb3159437587290eca3f5e10382dc9fab1ca436282309fa73054611818b18593f463a18fcf8f3220744314fcd8dda16aa7e5c6310a7d0b66163807f039d0b5e16c853d05ad3f2606880eb02613f1e077812a9f8b0a5c182821d04dd097610e82e504b93f0e1858fbc9f83156427f85410add3efe071812a9f7b033c0894fbb807e05827dcc0b7045d303e09d814e97bf303c017802917bd303e6458027181d) (q (ReplayFast.packedGroup 6 0xffa8fbc3f7084947d61d08432a3e717d44058828872f00f41cb51f1841a1d928f7c5c70ca947b61fa853e90b7036442d51eb90c6426408b51e98a1a1dc42be51e78cea11422fec5fd095d47962fd88150add478e3fa8806a3c31d7421e853ea3bf12c42fd88150ad91fae2a3837d0fd612c28eec0d10045476e38d8742a3b318e434951d789ce3ff28eac5f10e25474e2e68398a3a31b2431a873aa39f0fcc22651cd8a1a15442bf51cb8e460c447e851c987e210ca8e3c51d0865471606880bca387170c1cc51c182da08628dfc16d052140fe0b9903e8f1f05b40d747798ef21e3a7f6c0431fd946f61f88430a377146c39c51b9a21246de0208398a32b05b4144511f883214fa88dc661086100160028784a1ff1b8c38950af874a0f8a856c6c90e65428e036909f807200f4260506f81b2409e02884faa01f0e3c8844ff18b8e172438684f507c53f662a6857c90b7034c011484f8082409a424c6d1213d211e2a290ae908b156488f47918ab21e42421c5671fe120f63b390a2905b1504856477b83ba1dea411c32f1fb1097614b825c904309648ca480f8912446a406c55921fd053e2de814e80ef04f403b47dd8b6e41ba2b9c18d201d04562af811482cb04f40b2455b8ab215ca110c141044105a609e8168837304fc0dc41b5827e06d20dbc13f036d06ee09f81ba86ff0dcc1bf438186e60e021c1c373070510ce2ad84328967128425944af894212ba2b8c5590ae11d0e2ae87428233157c08c41118abe044208bc55f022d1d162ae87448e8315743a047498aba1d2221cc55b087110de2ad84368863156c21844358ab610d23e0c7dd0f81001642180049017212440547e190921f823cfc8490f3d1fd641e87f48f1720f43c544dd908a13723dfc8450f7d1df6427877c8fe7213c3f947bd909e1ef23dac84f0f69148642d85208f93216c3e447d18fa220b23f3c7d10fcd1de642387788f9f211c3e7458b9046162a405c8210b15148640685208efb203c29044dd90161372002c77d0009456639180df22b146d62ec816b827a05aa2b5c5590ad546ce06781138abe044a2b6c5590ad946c600c8230a35f1afc05c8275045d12fe2838553097d1d1e2ae87469f87157c7e151858912461288bc133222d44160a49104a117128c8455075854641d27fec5671ff9407e0a4901e9fc7158c7f14fd582923f521cac37507290e6e1ba839a8d8f129c36342d9828e0b6205ec4a9017905760a1815c82ff05140bf45838ac2160a2c0c5610b0115fe2b0857e8afb15842be44c78946131a260c4a30981131625184c487ff0de41ff439786ea0e5a1ccc3750731113e2b1844e87630ddc1d841cf828e073a228c56308a111362b1844c88a7158c22944558ac611523b2c5650ec91d762b2875c8ec315943b04231829208c2119c149046508be0a4822e84570524115422d829208b27dcc1491f7104be2b3812e9f7f159c7df41298ace04a27e3c5671f8d04ae2b3812a825b159c096475f8aca1d7a3b1c5650ec546462859190a2af0cc48ab432582660c92889c6e5222540660a390189fb7142c7ed4fc98ace3f228d6c009014146ae28786110e2546a606b833b0263159c09851a7874e13ea8d2c5570209468e23986391f5546861f8840ca33f00e4036919d802603228cdc3f3085146660bc85eea32f158c1d284faa32b094c12d8e42a14b159436f90a4a32712b45ca51918ac2153c246857e903b21543fbc81d0fed463e4048854a25f1584897518d8b8a18628c5c6df0ece46262b290a58e5242923f5c7eb077915be2ac856ea30f0f3403747ed908a1fb28c2c6751fb9216642d855d10b21d0a879c56521e5460e42d885922fd460610e8edca2ff1c8c2ae83130db61d0a872d0e522fb133c2668fd0a107159c19f90829fbb159c04f8fdc89631284258517b80c230d28a7c55f229d45e641a8694a2ef1b7c3884fbd8abe0c5c7de50858aca42128bac1951825446e1d2911a90132074404478d8fba1e323fcc85b0ff145ce01c8066a2e31774342516f80c2257a8b6c70d2226428a25fc4a3097d42262519088a2d7207c8b4c7db06a520ee41e883aa2cf139c27c8710a2cb1b842ff870ca2c713ec3868611076139fe6138e7f030a389a8b0c7d306a13f4e74281951fa5457e2448ffaa243157c8905095869a4254859515da16a1f528adc33301de3f648ab5159862a3f462ae8fd0a18f157486351578ace035c0778130a2ab0fcc29f50d78ab2151438d90d685170bb46f64289851213e41454fd19fa2044a8a9c5290a560b6a865c56721954546174834ca10b0ccc842514f822642541a85093a1260d3a3e2c0df0f89408e25190228f8b09bc15c87c50f97213c3e5514d89420df425747c390b61f0a33cc67922971b9437485aaa29304cc2b29117065a13e43af5021894640828a3c51f219d45162b084930a1615f286fc23d1b111f6e3ee87da9037206c17490dea28721843fec83d0ff9450627a83e89f9f157c18b8fcea1af1d0c86b856ea27f159c19c8fc6a26f158409a9136a19b3fcc866513d8aae042289dc31b05f60da2192c0e3064915ae28184790ad544e6253853ea19b0cbc16d82dd044a433289bc0d706763efa89ac093004544ce3718710a2631c6c867512f8a9e12442be4fcf8e363f3c7de50ff8a0611ec2b647918fa61f6442d881d0f22) (ReplayFast.packedGroup 6 0x4e0688a86798ebe19e43b0537f893638029bec733011249f29bdc2fb06d94de62c8822ca6ef038c8d253758bee4dce3e887a2a6e31c8c42c536f9b5a36c41578da0a6db03bc096536b89ce13dc1f450e9a1d246ca9b4c47f131d4cee9b4933b048608fc6c553699a1e371412a8d86a1af1b6c86b50bf85da42fa9b3c6cf105947962a091e484df090413753658fce0dfa8e2c0eb23894d8e0688fbea6c3038c083535f837a07da9aec1e31a994d6e4bf821d13214d66222849aa6af0fc421a5355837a0b5a9a9c5390ec14d463308746a3bb03548ee511b88de0fc41d0911a9ab308f46ac511989ca139c88c52358a5614a41969235269f0cb43af534d8ce61aba985c2f926154d2e17186350e714d2631c87210e714d1e0779345813e04b29a1c0e507fe14fa9a0c0e504554bae9758118a67f0394083533d81d20bec083533b9a2608f46844803900612ca99cc1cf040e4cde3938764a66b32e40ea8eb6a6673ebc7ab82451cc92016402885121cd4cc63208738a65f4cbc9988ea903be3262998c1d303aa32aa997ce25190e076470b532d8166036a995cf0d1972076475b519d800e4672994c03f264f173c81b532580120064064532380820e72990c5130add0f2e1ee83cb09f54c7e2f085df09f54c76227820f08994c4e3f98412a61f4c3c98953118db6216642c856ca61f4c3c1209310a62737ac9898dd0a63702dc06444b186fa12c28c7d18f21214c663618fb8a62f1afc7dc5315900a214439d5313847a3652988c2571b0d4c3e9878dc48b07122c2c1530f848a362a986c5150a263f42985c31d261306f416e5307837a07c2982c1bd05bd4c0e0e285aaa603142c2c052ff8db644a442f52fd88fe15c297dc30b019e21141a652f981d24aca3c0c38b018e422a321c7810c854bde15086e325bd216642c8812a5eb027c7ef52f38a1e18441f152f1801201a2899c2a122654bbe03d8022a5db027c22a50558c4e4152250c95d026e1282975d211086d4ba63398760a5cf3f04972d1471025295e23a847b14ad4b367dc810aa56f00f41ce52b586f214fa950c6730ec512864ae813325424adc4b2896712d625a449485410ee612844b690d912b24b1415092e112b5156603080ac89431dcc2a086df0642256c06f872109424ad496689590a1e0c9c4af876308f6203432f86711026258c3fc83a1012210da250c5650a821564250879320261df440983ef25b62034234895f101e258a951c2a125454b8e3b982a125c30bec52d52df8ee6436a96ec557017e042a52dc31d06d5296652d867114b14b6e2a0856ca1d343a47e052b792ba04dc95b52d98d9e439a95ad0d924a24ad44b652d786561a0c3b152d58bba4452969c4f902614b460b6903f0512088c01152cf82ee008a966c87510e61dac36f832112b649444ac832725770a843af876325764b2e38a87270e4a17742e085aaa59344543ae4fbd90be3ef2963c95b258b037c18a872321c94b0e0b681a8a5830194011460f8c0e183c2d552bf8b8e4af631085aaa56f4adc4b252bb8ed645da95bc96b12ba152436789671f82205485a90e712b64a8407482fb0bf612cc05f92b712da1c6c399863912c24ae62ab810aa56f15243678fc1102a42d487392b58642256a873c72121cd162e2c587e506fd4ac600492b0a5671ca416d52b18aae4092925c091249610d2957c6170e294ab631c8fa2a557072c16e52a981220442953c5570a7d4a961fa855708494a8e191836aa543259427f8966a53f18e44b047e78fce1e8a94ecf21095a354a33ec6130e1d19de33e86770b554a6e2e48398a5331ff421952918eba1d7c32f8303252210da076c0ed012a04a294bc3b109f5472e06791caa52b212c39951e3812247d2207c547081e478c25752938e421482948c7ff0f360452947c37b0855495692a8110a51b0eb404e8ffea51717341ca52898ed245da943c3f708554a16883856ea5071e3442b52818e521d920d6c16d035949fe1d2844ca4fb146c209527ba20e15c293cc6dd0d8d49de29d8428a4eb024408a5273874246f2938c54109fe11b41be91dea3cb4794259526f87361724214526d826249ae04980990045479e24283f323cd49a63b386df0e29499e0b7805ca4cb1b7c3ae5263844a1b1a930c09f0261497e36d91daa4bb18342d5525b8ba20e7292cc7190a7d495e3fe8818a4ab1364219525388b646f2928c31101be46ca927c661249b10dc21a84d9249714740885249874a126a923d0d50ff21c6c330874109ae10da922c04f0351490e27a8454a4830cfc095523f8d8a3ee291ec4af231e1cca91dc43122861d0291cd09f036148de2a88108a46b13e4095523389261544285857ea463038c917c0d7067604aa916c0d71ff948ae0208104a453035c375833f0519489e29c842aa44b1b8c38a5223807a01a2910c5070da60e24884521f8dd60cfc3b2521d811a04c290dc6170c1a0e628e5c0df239548660258068a42f0d0490ac7290ebd4786074872923c1484e3af875d0606197c08b843524231ff43cb407180a601c2907c71b0e81483627a8714a41700f421351bf867646fa904c51b0e81481e28f8742a40b072416e5147a02643547ded1471f79480e375833d0ebd3f662828fd8a40316ac1fc8667089947fe0778130a3fb00e403451eb862e47ac86751fb8c6a1a4a8fccfeb0892))) (q (ReplayFast.packedGroup 6 0x2528fbc55723ed49062869288901f035c920414f8aca203a09dc13b029d1f7601887dca02f052480b51df89fe15048ef54678a0a519a9d0c66127421d12a42c71b061e43923e6c2b90f9a1f2c84c885d2909529e3cc8114a94b15ac23c8819294720ec34b50eb8dd21b9488a90eb0ec1417e251905ea94311841d084308a43404c2af87212166037c2698520a93f14fc8fcc07d23f1527602883c907614fb61f893eca7ab1b7c27d4f8f8e464f527b9c2e9269139466d983471b5d391e3b98370921b3dcc486824d04ae391a486cf631f1e094472848d3a932234c486863d123d3dce7b98e6904923e3a401c6cf100520162a084ff0d9e2014259549b8a124e92a4cd4990c7219044685499921218ec46554978aae10aaa4ad0b52121524e1818368a92314142a69108919b233446a866111a1523e2a78580a91b0cac1b7548b8e5e14faa44c37506f210aaa43d3bb1ace08dc69a548581be520e18a94818e8651fe26d8112a8fb052c64481e1191d0b3e167853ea4eb0c5493a547b81c614faa3cc7f51031387e70f8c2d1c5a061474252f386ea0ddc97954778a1251d62aa84c0a8e71424260547181b613eaa37cd0f048a3422a36c76724c951ae9f186530c461d728ecc47723b142be24490aea8d3197c2f886aea8cf153426052cb82da0cbc14842b7897a0e6a15ac2b70a3e0ad292ec60524b918a62ee86290b551cf628687690dbe4a243b192cb0ebd1cd639a85130e79519631d8692947f08040d44a2d947e277c18b8a2ca8c711c455c54618cde19a42d5545f82da0a3aa2ec149028e0b7aa2dc6330b5515ce09e8572a8b3013c0335457828e073c2d08022a8ab150c9625453a2d63f02a28cb7b03aa2cd2a27c4f10aca15842708777289b1a94389544b87664dd2a24c20305bd511e5968b5f03be2e12a22c5670271510e2b285612883184c3bb543f8b8a06940aec03b02b950f6298852f2611507e0e081bf2866507c0bf543b8bd205faa1cc98b125a43644c9543787e21c6c9ea543597022d7c0c78b20a867166c0bd8022a8632d7c5908193172150be027804b04294b3e0df92cea84715942b39423285e5064a0bd417142150bea1185650ace27cc53c8a65862a29925bacb8116be060c5ba477b8b6e1deaa16c04f02fd50ae30e81b8a8532dd4590818516bd509e5af8b91030e2dd28e5c6db239550961d98494956f140c55b54238ace508c4f8c30f061a0c244f854238aca159ca118a6b060e27eaa11c5650ace0c141858a04a84315942b08776a60b14c429785650ace4c141a1541f802e16aaa0ec315147d506e18489e8a8330c5c18989fca817011ca05541786222a529f7c61d27dd5056023816aa827187c0dc541185960d0a519c30f1465503e2ee85630aca188434c8684a81b1dfc0b4540b8bb605a2a04c68727c5501e32485aaa80b15c42ad8511099610ca96dc4ff25b5500e2fb94018fa21eaa9ffc04b014109b61368b80a7fb092c1278e5284db2e440c88b5e84d709b426d826aa7f7064c61153f98a1e01b29fbc5cb03d6196a9bac5d70b6a4dd49fac02f181d4fce8198399007a06c29f8c3d520654fbe03a81b89aab4fbc6aa82551c694fbe11f823d1a514fb61d0846108654fae04f9156a7cf4f9c6b28e4504863d02574cae915ca118457b53e9849e08e471053e7a7ce356c1278e3aa7cf08dc11c8d3095c311cc57053e588ba118c5714ae188ce11e45704ae988b611b457453e38c42194a9f0cd7d1cca093c7b7466d8cda0eac22644238aa60fcc242864b071e108a04ac0951fcd4f7e1ed85c3007a0e6a9eec5bf0b8e1c329edc50308c215b29ecc5030ab54f5e4ca84bf132d4f56233866127a61d0426684d70ada495c21853d390c2218c3fe91070862132c2b653d18aaa04129e7ccab1c4a078c78453c9807a170c1ed8398a77f07ac9db4e1f9c3e064c0c38c149c3338647874e1fa77e301a70cce3303be32ea665cf071966077c7164ca38ce2125c35b4c9d807201b2648cc911c3e32940ef8ec8992332740ec81d3192132769e48e549913328c6658c9d03ae3222665c1dd1c31328e6658e5103aa3b1a647cc8f03b2077c70e4c8f9946074c6474033806600dc0178c6a9d970abc76553cd8f1a207a9e5c4830af94f2666681d51d9138660f18e18a78f3bb477f823b047208dc79e8d53265238ca9e2cedb1de20acc75353c3848a360a9e0c2371b2d4efe0c68e12a77b375c11b8d8ca7774eec9de8e3f04a6349a9dec251049e357a9ddcf451aaa096c71a53b9994e075471053b78b96056a9dac54d0a0a16029d9c47508fe26e29d8c133270d4ebe21a85110ad94eb63b087630dd244529d5c5430ad9026e04d809500454ea60a2814303554e9e01f804309814e962aa9108a5cb4b942b75313a62620529d1c0e902114e8628d8430a73f04bc29d84f708a94e7601c81aaa73708b436286c30ebd44d69b193831f7e038c09680c701aa44d29ccc5290a560b729cbc1710bdd4e561ad8dc0a7270e9422283eaa7231274844849aa71f3f249c78131108614ec1d6844ea71f13dc06a844f07f6008a9c6c45308a213dc29d8130a113141c844538b8c4a0ffa9c4cbf9077236d2086c555018e04329c3c0e3021148fe16e923f05ad41c67f4907087db4d8c097812d01aa0fb29c2d14b0ec54e0e2aa80e30209040e081852b0219) (q (ReplayFast.packedGroup 6 0x58763ed834ea4eb037c93a561b85ea0d3ab0cc091060e529ab09c3912c25585e31d8734ab331034acc8732ac2b0e2cb09d09f274e01123ccc7990225160e2c186710916149c294844d09ea1d72939c45924e5584687b95a0ac1f263cb06c4d1138549661fb9258ac1746748fe560985ca2ab2b03c4e90a7d58161c290892c0747dcab152f9866e4be2b00c2e90e4253b439b54ab8a9e120ca5591ceabff0244a5355fda1c257c2afdc4830afd57e61f78430abef03a429f55638f02558ca6f55f587ea072c31955f38c9e10a2af8c5450add57be33995a0abdb11ac23e89a6abd726b423289c2abd3110427d55e78d06568293ec641011249f499855e58a961ce428d840cabc706f40fa55e1889613eaaefc45b2391577634d9280abb70e84a804a65862e2992ad8c3f12b61576617e8106abaf0fc420955d5997630d40518cf6aba70cbc8e055bb8dda469aa80c09107e256ea949d013019e037c188929302320fbca8055d185fa042aae7c6eb06664a02ae6c5c90729572e19794d2a663152c17a9330ab93152c87755c7868657167a98d750486396aae1c4db022d570611d82b8ab7f05b40d555bd8a16121c2be41f3a06607cc1cc55bb822e4844ad854e585c6033ca7255b98dd60cf480255b7a1de45741a646318c620ffaadacff30a7d134e4c982fd12d9134604883f10a96157c06f83070e420454268879309a61df2ad9c65f250156c622f8432a3c711c41f891e2ab5f09d427d55ad81420842833c37720cd56ae85a873483e717240f955a98c6a1cd2ad3c787015956960448cdeab4717242df83e2ab431bac19e8764ab3f1bac19e92a0a9d71e2c05650058eda4a82209c477011218f420945838eda19c42458583200a15f2268c55f07e2024422f94eb02221344acec77d0f25566e3b69144ab330dec3649490ab2f1bac19e8762952b1c6c3908a94aa0b152ca82558d8a525632426c7d50a3e2132acac53b0215564e1d785eeab23039c29f558fab1e2a3c1878aaeab1f0c1c18a8adaab1b14f4085558b8c9a173c0fa556390b6558aac4cf6504aa39226aacd551c863cfc1218d62ab0f14cc22a5585a10e05faaa4c58d2a91522e2d285a106f2522aac1c4550d46113aac0c29105121b9c118557f96e62d141218bacaafb01844a7525b8086496aabdc69d0eb955e61be898aaaef00fc8265575875a008a055c089015555ce0728232aae300fca93556f8b1e1644397556d816e08c2ab5d24500c606c2891c5052246474ca33556987aa427c1cc55678c7a022465a5565847a392aab1c3a920bd558680c853eaabf189c0e7555d8286051c0f8555b847a392220ac2ff0cb11046208851108295566aac831506222a12aaccaaf062e29a2aabc23f1e8d5556777823f1db5528ea518852a3870f4c8e15553816e0a32aa8c0e90e520b72aa7c5c90c4a194aaa6c2ff0cb2382aaa5c6270ca555262cb8652aa8f00fc064554589ce0a32aa1c6bd0e5d55060b781aaaa7f0244219553d8096019aa9dc2890522034c118553982ee0a42558c7210e362ac2a9bc285050613eaa9ac6eb0ec554ce3909293252954c6390871b155d54be270853eaa5b171c2e484c6aa5716442cf8652aa530bb44c652938abe4a4aa46c76f29194eae22d93aaaa4f172c81b5525837a48faa91c64105ee1cd2a90c175035d547e2e7904ca9e715547ded02329e51e563ca8fbcaa3b0eb422a551b8aaa14faa8cc1bd042d545e2b183a520bd54560de8212aa2701ec10c5511813a008a922d2450361543e7f290e6a9631224a58550d874e17ba875d0eb254154163909504aa17191c2d5442d89ca10b2922d24500d1328e65186aeaa130cac950550786460da2967c219259e085aa82c2ef2661540e3208089082552e624494b8a4930fa492483e6aa03023422a54ff8e362162a7ec5c9264517f6236837d0bfa15b2a7dc6830eca14e42288455074a127aa7cc5c7266f4f8c99b8652a9ef14fc7f5868307fd53d60328044a6fb42d43f9854b0c824df2a79d033098d0a7e14f878ea9e3139427392ca94d703a417e8108940b0c2c1838a6a93e327c44fd8a04a9df0d2c8ae8734a9db45741a748339bc215ec7bc480b901620caa75c3f10122044490884329f133e2479c54e9a2ba0d4aa73c2f106a5539618791210a3e431aa71cf3d1b7e15ec7944f899b7615ec7924de99f1237a293ec51324f953861188292a9bf03140638022a9bb18e439a54db9b623c3c2bd8f049f133e442bd8f88a9b33bd42bd8efea9af102c78b54d5866e1ca4a69c0e905fa4c22a68c0e70211533e0e7858f206d53361bb84a509f54d0e00c84a92685532e31e8692a99332e42568c66a98f3c6c0ee8eaca98b0ea493354c38a5214f408243fb81ce0fec04154c18292051414754bf9e063c342568d4493f70c1c4fd54bd81ca052411985a51fd152ee42e87cb057152e633a927ea527037c94954b7812e3f8aa5ac8ab115a008aa59c33526d952c633a8ffaa95f198491d54ad8a16121c2bf54ab89c615fa258c547096127ee182830913f54d262a59348a67301ec99c51f98a4e47e28f5c0cf23d51fae28087ea9fe316fc7f848478d9e211aa19c14528655066186941895d32b8457453e588ce4f929fdc19127f54fde31393f6a7fb094c9fe42b78b9a0adaa54c71b21a54f2e2a793caa5130134996409587f6) (ReplayFast.packedGroup 6 0x27140de96bd295f07dc82781f0a61b156c2b893d9099613342898511135e1204a5789c4a0831b8c150831b13ae226c44e8509018a031c25180e90aae404c3fc924f138a158c1f984810a7e1cb439596bf29361c4cb5e838f0c52186482083ab296d4c1e4bf961f0db60c5c8a38813261a15c2778c509018e128c17d80e90aae151477888a51142276497e8813102a5a2485a90ad12da549415082fb2df942b617b96c69de3151406382fb0e363bc4b78831b05425914b6092fd102a42d417d80c7260e0bec18d96450542142417d81bd2df607dc1ba8635215a526ab60c5450a125bfc2b8880d08d25b02b7fc8990e360bec40a90b52dfb06f40f896fb85f603a498581bd0a7207dcb3e8635209e5be685696dcade30bec0749525863a5492b60c9ad0902270a778c54509460bec07485572de23bc4b60896910ea11fc2b88813102e404c3fc87ed249e258c2b183f309025af429f895f12821cb428180610be65afc1e196f786f6526ab60c2fb0636591437196f10a8a5b04b7b88990a8a511cb608855220e15c440684572c0a26b2b60c2f70e361ce431a93ce9de3151477889692d822562778c2f72df225f47788317063a3dfab7cc71b0a8a18ec39c96f790aa5bd688392fc9de325f418b8ef0ade71b8438a52e7939a4b9c4bf56bb8a8a4d7c40a90b52d76273c4ec96eb8d9e585ab5dc71b05ee424439c86cf0c76272a9afcfc12d7615c2778c35f06ce3c0477882491c4d221617d96d9017e2214b7596f305ee4d7c25056f3a6ce273c3b98ccd0e365a9452d871b0a8a5b2c4bc886323d6441c0528570ad4b151427f8802910b0bec074855714b622144bf89db113a5a9418b809108d247ac8e385132ddf204c2b8488585f64d7c17d8a5b0ee62214b76896c910b1c6c3b982fb01d2155cb7785032de612fc4b98885110e47ac0488423134d5bce38d85450a12031406386c9097a5bcc867885d10c642d488387330ae218d422b8426ade721dc4b9848f0c220f8c8fb9066ade3031c9949037071e526ab77c54525ca2564b76c2f71e1d5bae4e684ff0a82296c4ed92e512fd5256a4a8814add3008400780c8adcf02dcaa356e5807e07ac064822305ad5b8e2e28fbaaa8b551438956e182e206bab5fc4bd2d7d5b7e2e386d4adbb1cac396925d1fe61b8438956db8e66093439c56d985f603a495c56d78e361ce29afc64f26bd5b563649090ada712a4253822eada300ec993429b85360d429d0c74709ae4e828bbc7670dbe45dc38696cf8c260a9ab66c61325851e3e309878ead9725e489889ceacdf0decb48566587e6547255dd66f2cca2aeab37c4792cdd4ba63b792e8ad931b6c7e856c78c761ce2b62c6e30c2653c438944c38a12130ab61c61107cd5af61f985630dc60a8418d82fb01d2155ca78816d207e5af414481a9035e1c4c112803b0b9e01a424086d4ad8344c423f927ba4f6218ab5fd1ef08555af6b2286050c1a3fcc9559138ad7711fc4e54a5b8ee60a8452d51c78ff2404c0488117022a13648e350e188fe43842ad56b9846a3d5ab5bc4f705215ad62738292ad670a5414656b1a9a62572b57c3f701054ad625292b4ad5b076475c56ab8a8a1ce258bd5f11f822c5ab54c47f0ab55a9e24089c4ad4b226c21189c4ad470bcc7c556a188d22ad2b4fc47b08fe2aeab4ec42b084e0fcc24e557b8d5255ea549c2eb15255a6e2a29090ad331734215445187e61142b4bc2f312fd574607495d0ad2b1c842a295f12d273f9439c56918a8212bab03c3f32c0e1152b11c7210c76588ab47c2f506a55a360bc8212ad17123c358466d818a031c42d95808847128c2b183f3090a19b421156898e3258844e391558ac64552b10c469012249563fc90130a3e146c92a54b987e652e2240c3f309025882927c091249d5a1e0de81f8aa23025ca88528f8aae14ec21551df8aae02fc94791deacff13d402e524bacfe492ab42c5f706fe5a0e3f08828a49711a49255681812249328fdc3f3090259e4214865f23f559fe26c8436acfb155c32881fb0ba210aab3dc2ad1d5d59e61f9848124fd56d619b86788847108cada51398b563fcc89c56778a2a15b2b3ac6eb064e1d8ab39c53908a958862ab9620a75f1e5c80987fd10264ebab38c3f3029d5656aca8424817b088c05e566588f25992b37c467156959b629d8104acd70eac27d566980820f92902c0f1240a008a864c32f2191599e0b681a6accb118456556638b920e72a2ec0e928b959860a68946acbf1444218565d86fa272215bc041056d596e0b9805cacb3078c6dd56578f220d3ab2ac4790ab5594e10386b094670c1c51956518982474c887525387424f6440987f924a554661979518ac9f40f40fd5285a50a1f62b26c03f02b155e6abc8986ac97033c1858116ac7b43847e040b5816a02dcb1e5649829205141494a05861e2812811d4df2045591e25f8986ac8b05240a382d6ac8700fca8f56418a521d7ab1fc273043158f6375833325020a4c10082e0ac770e8422c83beac73084cb1bc2172c6b01540bf56338b92171c88441118ffe1e6c08856318b921952b17c801095d58b62cb8654ac57189c16c56298a760422b13c5a30ca9589665481dd1d4d585e17b9616ac470bbc39c5621870a109283bc05720ed587e067897ea4df49bc212514f8616033c8a755ef8e5257baad5d5ab1029)))) (q (q (ReplayFast.packedGroup 6 0x38bc64381e5279d5c6e6dc81911b5d5c666ca8d09095a363ab8bd087252d5c56a3086ae8ef30be41b440c38ef2030ab89c6bd2ade1b52b88c54308ea15c241fc835107e1fe488385710ab614442658430ae13360c7bb824f1cdd542625184a70da9482637587648e9310dc21a84d72411044623494c510265c240884439822e045426c84db0a3a147c21c91430e914ebe23496e9275e204ca84570f826a3efab86c7290eb94c5e12a8257047a34e474493171cf15c2e0058007045e16640bf57058016002416081e9039e167c11856fb87720dfab6cc1eb2a4d5a9e029805709f614248ce5691854a0dc26b3d69f157211f456b4d639ac6359c12b8d28ad030c34b3bd093295145461829150acdf14343b48580ac6345ac97e480390061334855562381be0c1c08a550f861e543ab10c6c921cd584688a9610aa9f182c3019114a2fb037c391917d0ab5543e86a90132df5542608b8115099e59daa62c7f920265a029d7c797275e1ff42658436822315c42ad8511022152f62a28570a49b024480987f9238e0c0c3b1865f249952e6187948588d248468e388132421507e92e8714a697014c996500f8da6142480752e980c65312502c0e9297927c650289f0a3f314ec8fc4ff18a1e3fc2968c32b25d1498e3739262a547106caa744b18a0212c28b1d16522c5491e0a2941ea4870cbc96851e18ac647828fdc545290941c608690709ee7152c7b95133ac62109286cc6df0ed65422541d2430ec5299e1d5845489031ad420e86ae871f12041c78a8314ce276a58bc3f50c65299e5338481071e2a0c4ec847f162e273c576caed1f812c5e25f86c913b61514a87857095db150440a90b525b12a0e9628315290615142a0881324225a9c4e6438f89022a0c4ed810f0ad204e45338481150622144ec89b12de2205485a8813202649444c0838f139e150496c438f93b60a8419188a1114a151439082ed21ce588c39c86c912da18d4261949b05fe07dc0fd80c7071e06fc826816d0cd92a0e96294830a8a204cb7889ae8903299c4428a830902264a54cc61707d1120644285570902262c4c78fc108fe204c40c90130ff220ec92791fb13112a5e35f86d4890322142408a97131e26244c880910a8a491cb774a9788fe11a45524a83910a264c4428a672e1a2a0c4c5854109fe205485a85fb0ad2155c4c8871b0d9e5a44b828732950722145338993110a2a0cb868815216a204c3fc9013021e15a409c9147131e25bc927898907e6264437182a110fa21fc2ab85450e3642b44ad832305fe2a5c54c84c3293610740fd81f7207a06fc81f94de95331b8c36486d10e6654ec31a816d2c9e10aa54bc4290c6a5b6c77a4a8388fe11ec54c4a67821e15a409c8a6710263f0454b8aed2e164bdc54184cf099a45644e74a839f8257c454191cb162d2bb654b8a6710265bc4b1092c50a8a26ba54bca6710263f04087856902722214b86970b1315299e08785690272404c8998a672906494454b92f713012a5e54b8fc12de22bb254bc815216a273c2a092d913b5299e8998885152e52e45338fc11315299e24788150bf6264c4c584ff021e15a409c89912db243641b0850f0c221dcc96f870f09ea1b8c36483e32cde299a54bd133110a4a8c7e096f1152d4a8e442810f0ad204e489992a3090a205485a89911326262c2a08773228e25bc38d82a1064619d41b5934b0d654836271920ca547264cb868815216a262c4c896d90a820b8c3679090a267043c2b481390ee62214284970b2546520cb109133090a5c3c4d889db05da11ec7c55621ade226c2899d01324a2520c40a90b5138e26044ed962105da44cc2a2909aae1714243b9848f0c220e1484483e707c613d40288715054a45ca951c10f0ad204e4442970b25465c3e24283f30946155c07d80f70986455421486452a854a8e3b98993228e4a8c4b7570b910a5c2cb86d6f113095c2e4428993021e15a409c88152db242d417180fb09861b24b4d8990adb3451c3b9896f13120a84b74830306d5520e06f90d520261c8ca4156c9819e5b22908c09108d25b642ad85150a22132c08a92112a7d5126a2482da8223133c08857098a2a15c2088c091022210d2b83c81f0fb64272b82c37b0c6a5a72b81c6832d75492e04884692db215c418188130eca404c3fc865f2495479627f824b049a4792b0ed61d103d5c068a396eeadff182438956fda7be00f41cd85cd0e255bee08a81170a3e1352b78c47b27b15ba623491c6adcb0a741a956d988d215c48e38812ad971aac3528426aaeb0ddcaba56c78c9e123c21456c581d20bf495c56c18c9e06f417e81f6a5f70a5c97d56bd8a1213eab5dc33725015a262339464a96f19cca3654a58c261c52442c8850ad2043c1908138910b15a4087888526bf0d1409c4747a02643543a287470a3e51fa990c6bf261b173c36a4845861e1f4c3ec884521aa441c99084d4a5cf1c6c17991df852e4312820c2a30e253bc615196c4910b221408785690271221617d88852db23bc482089d713b64b9c8ef8fc11399477e8ef85411399477e40c883b10261fe4809847f249e5ba42ab89cd138a0fcc8fd96bd23be26bc4aa8635260f17cca525041817e1514b5d936726be128440990d52d960c6c0de81f72dca07c2778c2fb018e3bc44ed889d13ae11fc983930d1026404c3fc9041249e) (q (ReplayFast.packedGroup 6 0x18d4bfc581983a200ec0ac5817809a019a835d06b28151ea62ec87a8b02b55b48088104b027167c2e383010daa15540749044b02313d4386580f8e1a1b8cc06c6dd045d602e0e8957102055006a0085f8b0131e942b958078b9e074428490370aaa4e9a6face03077237d2c02c5cb1f7653cac01d7f91b4231dc0e881d51b0a172c7dd8d0d005a196432d98031b7e167c81b93b70016091c1298dad1b5e0a8c11758038b3e1a1c41893270daa0604021803b0c2612ac6da8bf91b7216cc1dc83812d075a0c2c258018b3e196a25acfbb264e1b5464584b5274d5ffe1d98068aff35fe463b57fd8d8a08c2bfdc2531b5d5fe66dd81dd1b415fde0bb9716906720cc7bf57f5861e1d1a3a4c79b10ca1e5c3fe80910cc21d2226ac85d0f261c8c26a90b2afe7143c37182a3255d5fc62de83810fcf1f9c09d57efa3fa0412bf1d7e309615fb68ee84faafd70c3ca4182e9221910460448641082110de1d08465086d5fa639c90a90e895f9e3918744aa070fc4a81516d8dbe45b29e6d3cd0ab157f617495fd069d5f96371828eafc720043fc9272afc3207439c57df81de14fabeec70d0e22497415353538dbe485a541d35315055f6e2a7848308495f6636f8769242d5f5e32f8744aef34c7c30c563dac7a0b94bbc57d5853a0d42be9d4d50eed5f4631583feaf9f439c42588552026441c85984cf2be15f36b3c820f1fbd5f2e2e1870caf9316342ee86d50e195f1e2879196af8b022463f574b8aae5d2abe1c50f07d529ae2ab8a6aaf83155cb14842aaf7f4e649d156418dbe5904b3757bd8292051414456fb8b665beabddc0ef0e520ce416e40038bb6187c00147a98f5205a25efc02b17bd5ee62df86528d5b5dac35657b78ac6155cb0357b58682027c3b285390a7a115427b8130a8834234a208712af674064313907d039d5ec624d84bf09395ebe181900494070b941798a02a06b187403a808b206a06e2bd6c149028e0b82bd5c4a704615ea6071880e877b103434483bcaf4f1d5410a55d981d25762bd2cdaf047636b2bd1cdbf1b5a09146c257a198ee028c5fc579f8a96540abcec2351dd51f8e3f1808aaf335e646c2579b83ba385ab16c58d2c595e666d081d518ed5e5e27d9795879a01441d85589828a051c10a54f78aca1d34a7b45df8bbe4c7c7fc92958a120e6a87dc5152529358e17690fa9043358c41095889c6b095c71a579384823d12721ce430476094471b4e439c86091479f5791816e3ee418d8230a48b00e492252eb8742119404892eaaf1f11aca62578d8d425daabc5d6830bf15e26014941520d6303abc3c66108d61c6c8ec8835237b1fe486a91bd09ae1d02530c6410c722982afdc54f2bf55e1636a8712af070ca41b65781903a1ceabbfc32902660da23e6c72301be0c543e6577d8e460c4ca5dc21d297645fabbdc09f07fd5b460b692c32da206ba942d285069d5de6184834cad67204c80980df060e42cc06596b2aeef122c8f451898dbe1da48c451eda3da16aabbac48308a15dce09a90caaee31dc4bb6576f8a1a5db62a881350b015dae41e872528d95da614b9150aecf0cf439e509585ca4252903c1391be121163e988450f2243542669206aecb035cb87574786765d1a8bed17d2906204abb1c0b301914b4e9698764aec30c3c3a3910ca12f0a5c84b91b2aebf53b47b9575d8c9616aabadd09f2ca15d662a6909f22455d5e2df870e8b170dcc2c54e519ca236c203bc31d039d01260248076aeab1b7c3b143fd87fa18cc29e8082a8b7129425385330a6a516aba9d7531a2637ac1298dd4aea75d4c688824d1a3d5d4e12582591bb955f6abe89a88caf074432b4d5f89ce09f46af4f4d8486091c6ca4da59b4e378415582b31b49394eb9e8d969b4f0aac1578da69c7f178c6afc05b02fe016427d4c8f9c7e323c7a68257047a357a71fd7531c7e394c1238e369c7f08fc12c8e3eaea7349c69582411a693d366478d57048a35ba647c25b04aa090c7a64c89814a31da642cc89191e07940ed8c848f671eac3d9800382d2000c0dc57518a7a04c2ba7c0cf022d5d36285857cae970bfc9d8534586524d12094c3090e8903ae0758128ae9334448828dc2ae8f035c04f974581c604c2ba1c27104555d06ba0824f04863d1aba0cd69046e3582b9fc1851d155cf669082431ba55ceeb9a9249093d395672a973b1a6e08fc720573b84aa08f46b04e559caa35c41218f4eae7331241dc8f84ae6f0e9c1f457358a1e143424f573387f211523bcc31d0ef15cc6330971ea6270fc422d8639262615c284dd09b22495c6eb8d8d84ae5f06d481d8166ae5b413c0fb8158ae57215488392daae533ccc3468f2aae4f1afc116411981be033c1888118abe7155c1f984852be55c962d9857306fe1f843d3571dae3a080c0f8571d807e413c10181f6ac2b11a4a5e41e183c25c72a89d513039d3f5e07787291fae4442aadc5072c293d9631781ce9e8b3d9471f8f4d04923d127b2d55b1ca608dc7b2555b846a556ab91c56701c64ad2b90d6d317555ace409881f0f921f6c15c834d04365aca965c6e305464b2ab8fc7f921aa1d2295dc3270dd61dac28492ba9a5f14342a8857c991751cc36a4c638076057a019c0331a5e318c01a8c8a9a5f00b40188d2e9a5334a41238e48a79f038c09641e183c232d40ef93ce83c307840f18caaae3b) (ReplayFast.packedGroup 6 0x223c234859b068a585440a88190fe642d441d88cb24fa234434287771f5a233417e96a291a31b7c88894d50cbe476446848cb92124fb436f911129aa197ca3288caa7db24243bb93bb121d1f06c418883111e10cc43f854508d2485c2b888130ff24fb43e058878a1e0fa29f6c88f30f6455c287808d11164fb44435883ae0e0becc3fc13329114b8610c87730b36005c17d92e114b65e0e152817ea86f150ca1b56a5906a5192a44c7732f05162e17b96a487470e8c2c552a7911e11a4b8392a7114a522444892db102a42d444e92a7114a2244007802101921b3cb62969b05ee21d2a44c55706ea1424884889d0d92151438d8571102a42d439986352911248e4be8923123e4b9c48158778cc21b6c3a05707886621faa66c55328e5519e0de83370e52169401094668f8322743e08879114a204c86a94a8a42f1b7c3b39216a54f1ca42b28379094a03a49535467845e0b82929c5072749205e3309092877b119c96d88170fda20543f985410a060e841f8837d077a494a957c49d24dd3b5e7358cdf03aa3b5a8fdc0d72e893926a339329292110ce21988831c921b7c2b291fb299a1424447987f08d2620a8fdd1fb1c9261fc95786df0ed65c1c27387150ed6223c23498770c26127479558778b36164c86c8618ae0f003c00b92af00d2223cc3f84691c9247ec152888710e20184b8352af9c921dac36f85650a1e53349579876b1072274b958890b0ef008400b96750ec60cb406d52af9c921b7c2b2850f299a1dacc3b837706ea005c00792af00ce0fa42f8888f30fe11a432f8899107e1a52957c50f255d61fe8fd8894a55f0a9495758778a1e0dd4007837725be1844152981707d15c1e86c98868bfb13fc2fe53bb911e16842cd86870cc21a1424d8fac9b4f37846d38dc69c93223c8fd88a5055216842d2889d0e5e22542348545258a21b4b9597230aaa2242694ce49277608ec1228d28ad670bb49a453ab90264eaaa3ec32b06d53216a3e8c849c4f61dc7134e359e8a5acc71a8e42ad673d141268e42ac331be472a553386f21294821c0f9208549ee93d917ea6231dacbaa52f3849e370a90ec6c92a6547ee21990b1110510ce44e843310da223c174885981be5862219c433055222542868567094a1544071976d0ed2522a260c79110b20d3426795f1102620543e484c09f875c1cb0a48598a8a0ba4390830701be448485987930f96130685a82b9047643ba219c433111e21b406f889d0e420ba42a291fb114a1b7c3e088130982404c7e188788f834f6c3e0857089830cf4b594433911e10cc44e85670e420ba42a284c110f2035cc3f889110b2205485a87390c6a621490e88988983151417487210dbe13044488859102a42d439c8635243a620c44c521d86ea0de47b99497111521669ed92db0f83221c22b846725e62262260c3750a12526c2aa86c9098202fc877825d0f82215a219c2a9111e16842d2889d0e42151439788a50612038cb9185550aae224444584ff08b60fc49d5931110b2204c43c84d706761fe4219512f8a1a1dc489744338866035c90e478f85461e3a8dfc2a3237d621e24e8c2ab10b1b7cc41c7672205620628687692ed94ad62b0855101d24ad2c3fc5090dc65332c3ec0e90685521e38d88469c934eeca43823904863922631c1a518c561ee371987a864f1dac150832706d561ee2b380d7299961e629a852f09f561de65681d51d5561d617d82d6b0e7078c7115871a74e057ac37c54f0af961b627884eb01fe03dc822550b8c9a542ac35d045221500d62d883b9006961a628687690e193f3635f9727203e54ec0108fccb0cf07a416094ceb0cb0684a8f572b8a8a5cac96c5863aa3e1c32c30d5f1099a476a8e8d1d10d5d4de69bc904ca0cf0fac1f3838720cd41be837909f00cd060e0c18ef6a40b5174902585f8dc60a8ca52585d8dc6184c1518714b0671554074810b29be072404b83fa8edb0c9c37582a10ed660cc3af45838eda160ac2dc6e7044a0a32c2cc6df2501615e186829ab0ab1d9cacf54a58a1a1dc4a52510da9064432c26c46b30994e8686a87f90cc211ac9d050bd8a1a42f2c29c771228961462849020a77b4ef46e3584fa1622572c26c30f3091612e22e86390e365b5c33091bd109561263308749012210e2980d30112bd611e04f94b2a603611c8c889610aa24c04a56896312d65e1c3b4896ca127424c3a25847a46625a28dfc0d70dc646fab1dc0a32c756116364962eae2f4e9c99352b7802a006c0509588a387173495b5049a0925c5a248cfd9224a52442e1804123860f4c24886189f973f2c17044b38a9212cac21c6e10bfe1c52c20c6e10dba4afe35b92bf0d6960fe2849224b07b02fc081583b8f863f1286fcdc321be3752c1cc6e504595bee01596fab06f005c01080db299960d62848714b0671b7c287954f0e2912ce28084b2a5ab1b7cbaa92d50ebd60c67388e7d055e39e2c17c537021160b619e832b054d60ae01c80c8b05301bc70f44238aa6108a9bdc13326f5609e099832922694d3e097812d09f214f49a7582592b2033c49457f784fa09fcbfb50ed860a43b23e2c21d0f89608e2df86990ca9608615e822cb013175c2fb9809104d607e1298d94a80706342ec83b9005616dcb9285730c7a500a831c1d102b100d601a9062b03b07447f6416b808e17640c6816ab037))) (q (ReplayFast.packedGroup 6 0x3ed40c68c56a6af208415e8d28a29b14048a6534f8aae49ba571c47708fe2b8a3adc4f50eb611327a2cf6f1f1609347d74d6f88e25e7a410c8211a6a4ff469582511add38d671a8e431e8938d6bc98e34a6275a7424f4d3590424ff4124824d1a694bde2ed9788a5e70ecc94d52e38a9e4f8a81dc61f20754b8630f80752077502c81d81b8859f0b4416752d9a99232ba967c55b0a8a5a4a753cca91c46075475352b5854608b2959c0ef25654ac61ca928b2f950e061dc8380908b0c3c4224d5f89f2357a953c7292b693f5e19c8fd6a53b00acb92517d860e45f248dc0371235498e0f488e891c7152c471524f865a4d3a908c0372fe13dae28297588bfb150c2fe45bd803a3daa1c1c5bd070541560f59054a3f35c14c3351d98dbe61a28d1c621304545e6138982097bf017c5ef51638a6647e28a7c03b30c918c60f6962a81030204318500f8aa6403a8a1c43322c54446ac492ce816b02cc05a50e188d6493a864c0072ad542662b19606a00311dca654fd3abda57aa7b5c01b25613d0e2a492d89d07140cb2a4e7b8dda4322532c30f14c90e0e01b83829c131d048a184369bef16342cc86e10c0a3416c1a86d49a074f344064c618f320d3c26790e09803037c2a282e92cad2a0e8a783510a2a5bd43ec492582f20a42491c72b24c5247e69e81d518cd24762ab85550739246e2de9365027502ee16180bb203d246612182471cdd243e2a9961292134a7479e49078932523c24e49059d0638ac0c38f2283173d0c1348f6a831306247e98e7b03130624611818d1ded06260c581891859060e48281831c46062c71649059c2639ec0c88e848307061c0c149038ace14fc276812a91ff189c83f48fba78634da47bc59f0b1e1b52479d3b313a211dc4db48ed828e002400e807b07d923a60ad81590b1e00240e748e79eaa35ec11c8f6c91cb11d423889aa91c7117ca8148dd9b7a36ec3448db891b710a424e83870855236612192f291ab090c12d824f1db65c9c77e48d183d24ca2467c2371b09231e1d983b0911f44fc27c911090c71a0cbda474b86821a0c04f8a832f6a1d2c969483f88ce20fcb4447c18aa65afa2cdc4a5291510ce219859b10d910ce3e0843311051f0685887c0886710cc43f8863118e2292431c43310fe233c18787c110c6166c447801d002e0284048832f19fe1dc444c48cfb09a223a431c86310f123262359848918f46243e048638f82166c21988c7119223cc47b830b0ac21294a54886321321544a4580dd2365232628685610dbe60da463c7c12312227497388a48f831f0444a474988d61d222cdc7c10b3622523bcc08919a9166e09a87790b3622943b483412c81166e39f850d30f6223c2d0859b118e1a1c342889d001e005cbc3888b232201a4330846b06ea37dc6008879110e0c341dc93a122f1231e39f83450aa2400449147798ef242c4461850d30f610cc44785a10b36164c47288db120611ac09a8905256a1c6439489070d0a61dc3308861107651944ae8a6b11f6194c31c8e0891871434bb847798f8223fc09987c1086623b4190891d111e230c3bc8661118d230e21987c111da0c7c19085a10b361a143b9937a8ef30c7c077812d011a432c190891d0ef2233c46188c792320beca4448c388d65c7c41a946512351de62cd80170ef25e0ca8a48c1811a5c7cb7748bd8a865c0245bc08d2ba522ce0c88c069163140c93987f927551f069538433111e007400b87c1014222f445988c70cbe22dc08888b0916f197c447846911861b7c3b3921506064ebc45b88c126ae495cb0a48c38cbe223c2348111116e2304461871b11e1231e23488c7118223cc466892511a24b84482830f2421231e46388c91162230c466c6df0ece5c32464c8cd0a8a11a4a4294bd102a1fcc46448d188d20c0c90848cd91d2462c48748c98606540c46488cd0616234446c985511ed23468c588d52a32238a466c8e512ba535448348c9a1b2085c47b81bd11a9231e2a288b308d21c6c4669211297a47ac181830f102620543fc87f31192478c4638217037a239c46c92f711c9232646888e8918f478ca8188c9118e4bdc4ae48d188d2484418788dd25c623ea466c5a10b2622dc45888cd1152196c320808918c122ce2348091116e22c4460918b0a86230c38d88d111e2197c46688a92a06190404487f519be214c3b99331116523c62a183f127a646f43a08813099a15b2468c091118211a42d085930cb6232c466c1bd001e008400e80172a32085ca5a830324be218c883961491971a7434d8f2a917b23442b4849b002e0074050888f08d210cc2d085930ca6233446586df0e5223c4681891f117a24242a1924a923f11a448f921102220c0cad9491f916e18e446048f188d2024445b88bd11825aec32f883f23b1232e2c985a10ca615a424d8017003a0284447846927da232c3bb91a31a0a024445e48d18ad2126c00b801d0142223c2348433119a0c844688091116e22f44619437118123462348cf2919b164c2d0865311d223cc45888f1012218e468147c1a54e1f02465c9250eee4eec48f47c1913a5c1c2c985a10f82194c2b4849b111e11a446590cb1bfa526446688d10eee3802468c0ef28cd233617c8de50e621de470086fd1bfd232e09988cb0f82151444788fb120650dc989890701121ca41a096b0919716843e085690936) (q (ReplayFast.packedGroup 6 0x18f44b54b1394c218f4589546b8dbe4f74a3558df8a7214ec16d547d8ed651f2c6ec70f0dba1b52c6dc0910742119494858d98a7214ec98558d7906a1a5ac6ac68d1e0d634e787835f1e0138263308e089ae33d9c6b88f4f04a6407c7c956418a8a1c841769640aa070c14172821d2a060d2ab54d631069a14542899502a2b3520c40996a9099e13348ac5503aa060ae2c68c3cd09395876b0e92fcb19f14a429c8424b19b11fc93d4b0788d22c1abaec6452eb9502e2e2940ab197115421958c98c9207040fb58c78c9e1aba412c6cd1049631636f8764b187027c10b583b9e1e0d9c6d855a7870e4daaa5dc31501be1c8ca5d513b854244ea7a2cf451f163dbc124824b1cca590c6be55999e420ee461a54bb85da52ea91cc4cf099a60ec3e951bd8122471cad3481d91c6207499850cf83f607c4b19954a8f8f4e9c91c426f8e361b6c0678317219e217442f90b50f8e1ccc39c96db04dd1fc6330871b0a9618e41f891bd0fe2212cacc58c185920b1c040853ea6cb4e9c9b2951f1f791f9e2a7915487071f9c1c150578b46165482b57df8ace08bc11596d30d8a5f7ac5fc46d27b14e3619a938cb17b251c14b8942a71b19d49c658bb848e3b6ac5cc52b05bd074e7578e2b03a63c12737ce6f1e8e39041288f5cab6b096c77553b9a87608427a7cf4f046a56d27a7cf4f04963582690ce1104b63482737ce6f1c9609147bb4cdda7723a92660ccdd048e3302c5bc1dd1dce091c79b58b5b12234f2c59d32d0072561470f58b189c613942f756ad9e1e5ab465d58af8a4e14ac04158ad9d6232cc0ec8f06b1573c0c65781d91d5962a6a308212b14f38cc61a818f1dfd62961bb8379089a10cac51ceef1952079477c5559aab227e45008313145560462719810b143518435a4a3f947e1aba8a6c547229955e6abc8984b13f116c48254618cea10cca30589d97aa324c0c68cb2aaab5554c4e8d42aaab5554c4ed89d049608e476e589d9a8a08d46a04b85970a2cb40ec8b78b137089c14954e18b321bb4a705899af7a2382c4bd81b1bb5625693583ec9b57606c6d556599b0a596463b543f807650fc993870eb12735046a8823b1a85056601d819902b1624663381dd1a99623e7dd85912ad9622ea93937aae0b46c4b829036af375c5c88457418dc6459c1484e2f888a4e0264cd88b1c652e967178b7d96fa078cbcd4b7d990e075c64c4b29974a2df45945689ae825a2469b4b7d970208dc5be4ba597022d7c11b81e3174962363718290a7d34fa4c468d4304863b6ac46c24f046e35029f4ce2327d23492c45ceb903aa32eac44cf393107078c65d587b84762d8286fd4cb21bd61de1b083652e135c24c3b825104a634dac3bcd6904b6392a8d8c58f0b2246c40e75869833640bac33c22d0456167c00c81cea1bf02ec29f4deb9e720d946dd4dd58ba210749f14dc581d20b72374c67f0dd25aea6d3c7250d761d92689cd131b4e44b43d697529b4f369c689cdd51a263714c338249049a361cb218dd09a2708dc11d8235047237ac6c596431a2537566ea8dc321be08fc1208d112c863772c33cdc31b8a092c6875865ac86318c387481185ae204416e5753aea637546c5824f1a255d4eba98d8904aa3442ba9c24904963422896d12d2ea6095c1268d88aea737741248d94ad4736446ec82371b95369e6d29753203e002ca8f4da5807e55b42c8904c9b47369c6d296a3055a368a3afc6df0ebd612629c875908a960d62a985092211608e77b818f1c596086286857e898b0e6426257f18a1243fa759c72905c138be7178eb303aa32d2be5c34f0fa61f64ba4d0d5220e6182ab0d7491b1209146ee4e6f846e08ec73742d985b25582bdac0fb1f7d5eaea4f8130af275e0cbc98eeb046e38c2bc9c25104763882bc1cefd1c46091476d479181be0c1c3c8834caee3035c19d926ca56713ac7f591269dbf0ce4959426584ce099476f57598b6a064c6075725aa121c32b8fc5c31ff24a5427d570db03631fc6d581d51b255c1e38d91eaadeb09e427d56ef8a1e0f92768ced119aa0754730538188664e0434256bf8b9607bc7dd53858e4a1c9c87b9384ad632084ab68e34ad4736946e256939efe5a4c7a7569d828a051c109569385663b22467cdaf119e36b27a5c6391e955a2672582391c8154beb21952eacaf42fc4be417582ea0a42b2ac5092c0e1b4c3865641ad2615b2b15c47b2e55589627395eb22cd584eb1986af2c0f170c2e09108abdb02cc94b55eb8b821c52adac2391ae156ce2d581792a7555ae87c86fd2a6954be81e85cf1915546e01f815ea26744cc32c55038f921f4aa65c4a92f55532614b94eea94718e4a518f72a8ff51fc8ed439787aa0e5aa5ac5330946149492d903107a610a2a4cc1a903062502a47c4a309d2137cb3195cd007a0faaa15d02d2855522e25384a32619519e0d1815ea817173c38953fd894612a406453ed807a598a9e9c5b5030e17642fb53cd876601ba9e1c6a126b112962ee84a4a57b128c254982aa53b0ee494e44a5894e12942df92bca777137ca9753af8aae10a29d5c5530851316662c80a719414e860548c2e9d534e847548c9903b632aa754c1e503ba3aa29d0ccb51d660764784537bac4a3be29b2d0332c8644227dac2f321812efe2e3950897732ee41dc8bbe95cb11ec23f8ae49d47128ca8d4c579d46) (ReplayFast.packedGroup 6 0x4592cdcd1dd1ff966de8ee8130b36b0a4c373946084670b543628232a44b0a8c91259b380765162147c85b051d66c6021842ab35f1b8c153504b8142668c82559ad89d614d43ae47c5819e1f129fcd19d27f166ae8ce8066b35317bc96459a7826e040acd2c0e50191341638792650dbe1c9468259a380a60282cd0c4e30e19667e0918138800740b4001599d87661262749c5d70bb63a4ab41c3b3073141960a38ff31ec900be0ea802e809318740ee8048805f00bc83253d387c201ba8c6c1d123451ece2e7946080d7012c035416987c205a2321c6430f6520a6b4196fa8f3f0f4c81941698d424632000c5b50bb24f4c41388290f4a1e7c0b48001181d665ea30950c84ff09fc27d4ae588ea2b92666d9971999666e34e93588fc700c43f1837eaa4f0744a93518d8bba06948c6599983a21962ccbc0a9189163fe32997b931fd61d61d98496a59b61d4074930b0e564e649664761868219cc3b058098b666022ccac71b0e462ab2cb2c2070d5d5ce6b9c8f8ca7cb3e14cb28ccc95cf4f94573846f15e92a160df98ae94d329a455783051509664e4ca8061128d66460378c49331f24c40308926b31b2a24a808a8aab6f1b2414a95b6acbb26dcb2e89aab3172a3c53a90bf15b1662603089aaa103420429f59818d9e3e4acafc933126e0df449858e1931e3dfc85f833d12f92c662a596d694c7520c4c149ff94c624bc4ff830932b927fecaf89fe94c7298c187995c94c7268c18a898294bb297458c98e115fd1ea62d787a894bb6604531863914b92c0e31d86411605661ea48841d0cb941e62c89078b30b18bc3975983b036347203bc3f5203201dcc6f59818c76190457e597f89764112cbed633324965ee0a68ce8a057074481558018b226002cbcc14d1b0924963768924990332044eb86411371320631d863d137531e663a8c812e1a09141608c78ad935b2431d863d15895b2656e864115851fc64cb87f1133140ae0f0932f2c6640aaa8bc64119bd4ee60df93b9042d438618b96c8a0bb178c82e47498e92198495490e109b61ff4430920ea6073fcc98147f188ba1fc2900c4892402545a223c44709f54e7e1949345013e4e7acbbc685088a0842cbac77306d565ce31c899682eb1bb40ba57ab8ace5eaacb8c15303f565be77682431c6565b661280a319dd65ae1008ba4ad17193cb455969a53607eacb3cd97048a374acb2c40b1f21658e0b898a8a6074c0c16e596180c2255acafc061128930061838c0091e3116c4784d0388f6340ac25c54b309564a6179896a8d5b1d9c3565789830a5e22c8dc4e7325157d639695f4a71b027c9c64d3585c634d21c0c5b3070160be292982e9abf13b46af533984064ce2c7cc37732355d6639498f8805300a4bac562589f2589247fc1ed11fd16f600885bca2c714b48b146658cd6199433884330b5519b6bde866c8f8b0c443e245df8b1a177ac04c18d30111ab6c5286aca2db1d9c8b640b58e5202d225ac5cf0969135618a84d4af435e84672595d93260c1c49f595ba10e62a2900c4f50dce4802cacc0f307ee44e2cabc33d232939267f68e48b2ab0d0433c5953a0a65242ca8d1dd2f59653e4918b12b29b1bac43146678cce0714c72566b8ac61bb4b35594b888613eaca4d3a703e947d61f891f4b237164c2d2991ab19744543b2538586ee0de4c654679a70a19e2ca3c385084d131626184c482e703640b9828eb28b0a8c8ca4fcb9fe63f2c2d552e38ed21b7c28693dd25c5650e6f78d8d048a371a8ddcb0523762baa8dcc2bd22092a0e1858a82962f11d4b8046338c662c5c29391b9221d5bfe28486d32dfd58de0de9636a3eb11648fa5941a5ce25f2b8bc553162e501cb8b593f867a5684bde90f6ac8f15c474184732c8e2612589d0f72d7529865898a6112d541be251906eb27b1b7c431593b8612205ac9cc7f92b615eb607783352f5964deb0086c90e1964d68408feab267444c87b546d8ce251b2bd6d7ad24d964c6251900f0aa647b67f991ecb25f45543968ff3224e59aaa20c6e30a120a8ca20592d894658cc823592b80860f9ac94c4f922ce067c3864e8f889e10ca0c5c18b1d1d63a631c98e8b24f05140a38210b24b411432a5923853a0d2a886c30f22196486a859714b23f0afc160828cb23b1b8436e950a94d30c341848a68b23751841bc92ed0865646636495a8b22f1844857591589ce644e27c870cb223184428790aeb21f0a8c33e590d8bce3fdac85c483239d642604f8450a61303bc19a9308a6334c6427d505d8e22417438a5907a0264354a3f5351a6a22712a75d4eb0fad501e3289406ac6f58dca8a47eb874211643f559058a9e640e241919ab2031f2415a58ff8b920f9ac7ec06503555d467e4822e825f0d04097936308666252097c34110c6027c27c812e8ec70d0410c47618ec61d8427c9750b1f70d0410b58f9867203bc17058f79b3236e40c68bf8b1eb0a5c4bf58f3852e25ea85bd0b72be143de341843321ed3d7e88a92649e7f0c0cb0e4e8d9e7e3a341348f5e84cf3bbc78082671cf95de614b9502a12f0c2c84b50838b863fe4bbc480fa10614f440758f188c226b2c77c50f0e1963b60b89114b1d71f541a458e988e61a4ac73c29506a549ce3fe91f4a37749cc4da44358d2620d441b87f9216a46ec21a58e587f218ca8eac6c923a9638e8839710b1c3))))) (q (q (q (ReplayFast.packedGroup 6 0x4a7c456855126a21584171982128fe4644afd8433127e26c44e38bff1beb264ccae80df2bfd2ffe1d088a108ae0b8c07482fd12da18ec85694e72dca586c14a829712ae0c0c4c092cb232a13b411282c50a7e0fd420c841724ba37d45ff50ad81221f4c3ea87f924aa42d4856953ea8ff1da49a8929f115a0b8ca3f89bd2def264ccae975eacef1b24b7b547f8ed24a7c45693510ee20bf49a3c96d05fa196431d8dbaa53f22b43b8876913b1466e07485510ac2120c1f9919b084a44cc1ba85a33405426e2419820915b59dc17e93510ee20b8c84d88aca15b1444856509b826a4b9c84d90cb12b1426e09a909b25ce432c94f8977266252cc41a808d34114a7e865850d2bf629441819346a137432cca048adacee4d444569a0f0fcf0bf407482e3253e0c3c3f389290e3624d4330846b266220d441b87f921aa42d43a0909b21594cc6330846b28c91f9e17180e905fa4a7c18783030e361f9c4944b198c722c623f3c0e90a1a15442b082e32662215442b87f70fb6539cb728295124e465496582c509da1f9c29f893307de11dcbcf5331add6585c99889370d9224cc89280fb2bf54a7e38d834f21261f4c3ea86612026435485a929f126a1c6ca3f8515215a258a94fc34f0faa42d438d90930cbe4a7c49485612dd6585c99886c9124621a449b886d126664c41d5990aa53f0d3c3e990d523b6136c3ea90b520261c6c849865f022e51fc04685152eea42b494f96d6b41f0bf49a8877105c6686cd07893b2ec35d841a7865f0fa61f5480990d5216a476ca3f84db0a2a045cb6b808d2eea32044b45a1bb40a683e187893ab40b24ecb2f87d32c3625a2b2fd01321aa476c26d81170122270a84dc4d72cbd22b6b3b82e30ee24d44ca0850d25ce64ec45695fb340a2946973834f341e25d2456d2e705fa03a42a8856105c615ec07d8a51061e22b445589eb340619643bc89f694a34b9c38d8561069e424c3e987d50cbe435485a98a523b6136c52885150a961e644fb88ab34052946856909b0e6e1b3c528593ba5ce64ecd02c30f125564ee973871b212619844bb59198a2a42b2b3bd3513232681428682e3327644dc09a95fb05c6686c184967706125d7c4ba5a1bb42a0c0cd0cc09f279d64ee89b993ab42f165c2cc872eb277685c18496770e3664ec4bb5a17ad0225bac8cd9193409612e49a984b1265684e4c4984b130d64669a887710a1a0b8cc8c9a132bf6685cbf583092ebe24cad0bc92d061e0b8cd0ada11130d684e1719a12b2334d443b8855105c603ecd099a1506125fac1a787d5216a4d247a18933126e640cc8c9124b42b24b438d830f069e1f4c3ea901321aa42d4a3f85150e6e426c367898ab4271c6ccfb8309102f5fac40b8934b4230d3cd07c6390faa42d458c5a05a6a21dc4d0792e73409683e9a88771131e5fac49d5a0d88d6471ad05c3371d6568262359730b40f07441805a05a26e25f2d01c3f32336109483c962d226617248f68621340313a48e753518ee20b8c4eb876913b65bd407482fd33fe04d4865897f0db60a5c186834b0fa652cc86a809f26a167fe4b599fb1376196464089d708ee3e22cfdc93d13ae15442b082e3309a5d844e2865f09060fccc85990509d2411489956f593b6264417196f5026a67ec43287db06120d2c14e829733fb25548df897eb3f745fc918897eadeb443449e427b84f65bd23bcc4770c7a1de2cfcc0e30e520ce4447890322c64f3a42cc991127a21644e259f7925a263cc268988a4030e2490059dfa6624574b0d596b9e2232b40548c26a3af152c4da4c5b8152316a675d96b035531662a8813523ae15fa620cc59014602a46754ae798822b9a55ac58d156909fe13e827eac271394b0950dbaeae449c86d438187022b0255ac5970cb50e06cef846d08b62ad2015c02b070167d6bab8f5eb3e7138c27a93dcb3e3117c23a8ac89ec3093c7b059cb8d0610cc0a399cab3df378c9088d8a95d32ba45778afd08b22c22cf6d76309f563be36f98eeabef02e41154f81a17e263a621d5f72f652b9e7c38c4307723e02570cae115cd67ae037953d0a1e00f41f14cef99de32aacf4c03b209956562ab9594b3cf1424368870c81d70344075587d81c661f2747c37706f23a3acf2c2032ea933be67780a51e094bc600892f0b3c7002c115443f887e0202cf0c613277d676eced8102a593309465580a91e091d6e226875b07564b22cefcab908b22b22cd4d14b335167760288454b34366842f757578b8e5d5acd5c0393355676e08580e3027167667838eef032a3092cebce25184a064c7834c7b98f62ff2b3fc4f92cfd20a61dc8828b3ab100424f4ce78766127a63dcc7b0146339a813c04d204d674e01d951e8f53011c3d459d18a12143c81850518a524142913c529244d49de2959276b39f143c03753738b8a40527c1c55722a92b8e23e8ae298834dcc7c183bb18814fd603a87e2a6e70ed41db8c449c6f11c423a8a429a57355c71b82391a55355e11b824f1aad3f360a48fcc8beb17642da85f526e64fd2ce6cea30da95af625196bcb38b1714ce259cb840a19e2ce4ca61136965b6cb68caab38f1bfc27d59c58d0610cc0a3820525a9670e368908c8f67050c3d957c98b321794be459c18c2e1272cdfc5992f9166f66fb870eb377143ccdd80430a1e5cdc01d99baafdb159cbf659bbaa3e) (q (ReplayFast.packedGroup 6 0x586c3e990d50e86136c3cc97612cbd4cc63409396a55301340289002a143622c753509b81c6426c00b97eea137038cbf792f1000e005402599b8a0bf1c641704c7fa446109241ac46b2141176e1e4905e886b649c9dc802281c303848588771133e1da441a81352162038417184350bb62ffe17e8ac79306268c84d89a08bb710d48588771106a15ec070895d0cb25b249a844358bb60bf48588835026a154421a80e105c6260c4d189a1125e1f34a4192a90476212cad499028bb742c43b8883501ee04d42bd855101c2176c41b48358ed242c40708771133e03848588ac717fe20d417182fd1306268c4d089972692212c86a923119d520d607090b112ba2b1c3b88835158602244ae96c90cb231fa41ac0e121622ffc2a887710ac253bcc1089a31342115c2ba984710692ffe85880e10ee2267c3b48bff158e42c407089a101c242c44d180e121620bf417189832137426c497523b853229da5ffd0b10ee20384563865912ba5b246dd4ac7a16203843b88769158e267c17e850d2bf61544c10845723220b8c5ff91371342268c54a8983132a26644b883a10cc21b6cbbe851d24752ffe17e9254958f42c40708771133e42c43b880e10ed21544c1084570a1a57ec2b089a3134220d64ae863b060203a417188350e8120de5ff895c906b27cc6dd47418e3618ec9d49465106a20dc3fc90d5216a1d04b6b84d70a2215242188ac697ff268c4d0892f13324cc43308bfea4ab268c45189a313061c8c92a54efa1620c0284dd483132e212c58c4ceb930645fc4b844358ed210d2532c771133d10d621a80e10ee242c44cf443594ca10d407181350aa2041485894ef2ee60a9c07082fd0ee21c1c67586592d7e426c0d597a1041a36f44d193a98cc22662675c33505fa257407181350aa20414b8793cf2752027c049843323ba00fc67588dca9df299421a81350e0e42c407083012b8607bc4d195e529de5d92af2d7a1054e06ac10490bb1b65570e5328435026a1c1cae1976501ae3ff410788dcab8742c45328435026a1c1c07185510ac2166c18082a72752570c0a88135102e237410797a0ab8707d40d5950383fa07fc9e752a991464aa2a0ccb8b163e02a45954f4d9e9a374412d8d86a74314dc83b4435886a0bf453290b10e0e03849d0857b1346228ca0c81ef32d60d0ca77c277054653baa0cc9a311465064151894732d64d4413b8e1f207a109c9755419868665aa9d0c43505fa2994858870701c250640f793a10546268c4518db304ee53be70f8946a9b303e4c9654c997f236e40c98d84a83303848588a650e0e10d417e93a105465062a0ec9df283a28baa0cd7a111ba0834c7b8946a7430d0c3748db2886b0384858895d14ca1dc437e8551086a15ec07b80fb224a4e8432c85db1346506415193b7134259844cd86cf1c615066a0992a8a743299485887710dfa038437b84350af6257428685510ef20c044d193a10546504c954919b132d4e864ae856126a25b2431d8427320610a45078acd147a3fb429983f70122412ccbd53519e4a4e8465a44358aa260849a886350cb2661c241843513454d464ae93511b75505e2a5826ea82724bc18b8970a6a318ec4d052ebb2e62682954c92f1192266292ac92f132a266492a809109b6382292ac983125e037c49789951332198497550bb93060c4c4b84a6594ca36ba374c6e9282e29e2532cc2329b202a46544435934224bc22b82e3133626642a48661012210d24f9c4a332f91ba653286e89147260c18a892e913f212c26b9938909b081c9b64817a6c66252374d41913e51b9637483372d3a5aecb1b86e5280e57d4a0385ab02a6578a3ccc63b2c36205c3cc4825ab86476a40bc5151099176e2b083f3320644cc3109a01208912ce184871b102d0ad6d0997eb309506b64de89332fd6261a070c551035a04d49a887693042115c28680e3115a0b8c25981d105fa42ecafd848d020a02fc89b889f114626044d889c713260a5c1d08721043a0c14a81834b0a2a147407087d30faa1f0c3e487f90f7a42d413582b50862097439c85db282618743658824a17712cc17e8769035a4a7c456935105c642ec4de89cf132618e489b89810d9e0c14a6450bb89660bf42a881ad026a4d443b4982108ae4a7c45682e3226e42ec3648981137a264c14b8639060a53ba85dd49b06f626044de8993052e18e4921830531d512ce3b88551035a04d49a8876930424a7c4569255091a4aa44e7896d13621b3c071961710aa202485d84b2a55306b409a850d0ee24d44456929f0ed24954afd8433068a0c0417192a912da18ec09a90cb13020a5ca778303114244d2954c4a301c615442b0900f324a392409a834506026084364949b082e3a8c1648ba512d9495632c8135137a25b431c97c4a4871fcc85a95e4a2bb539c8ae961697ff5e3c41a41ada53e22b42a893510ee20b8c3b48bff0af603dc07d947f127e06b44c9995d01be0d3caff94a70fae271c046883b32065dd47ef86350cbe26c423e8692835b1da445288a10a1a15449a887710ac20b8c17e919b12da271c85694e72dca586c14a829712ae0c0c4c092cb232a1b8c2768225058a14fc1fb83f5248649744878713264206b2856c09108d61f4c3ea90ad2026495485a84d932324aa2a3fc2e3137a51fca9fc2fd2ded51fe4de86590ef225b25ffc50d0ed2) (ReplayFast.packedGroup 6 0x201c3fc87ef2c7647d22a3c5830866115c36f89cd135e24f444d89bb138a151c1be85012f1a4934c2291d88fe304d4407469599761a5479c47e7840607d23bac7f70359134e31c8968835b42c40d642b5a2ae5d420d6c1ad09a60384286976d077e0b8c3f382b513b62764a9f89db0cb21d044b642b589a61f9c15a87748fcf0384286976d077e0b8c4cf8bff106d0ad6070850d0aa2160407d8d2f08ae5db41df82e3056a56f43f8830f0fce1fecbf59a148ff7152c4d6898f0872520c4e5884b2daa44923f3c30f01c21434bb683bf05c60bf445687e714a11fc649d8b190c725a044298857125620ec3ed86e30d2e43f41a942b581c21434bb683bf05c61fec18787f133ee0ad4b0647fbb09624ea3bac0e10a1a15442c080f72eda2684b7a82fd33fd134e0708d2f09161434bb687fb1346276c4e3893f0eea134426947fb81c234bc2458551228a143422b976d10b221844ca892f1332478c21b87fb11461fcc17e88e312b921860708d2f091615448a282e30eea2184187888d05fa298c18784d1086e2612446c95f086e258a430c0e10a1a15448a2976d0ac20b8c49892e7087224ac49b86e330be41bccc78c3490b324f44d089af138a0c3c04891c707421e1ca8085592c3e617c4aa44398a9610e2420c54b2f02103241bc95d0cb25b24ad247f185fa0384286976d0fe268123fed03330ba184c0d580db27e61bcc82447e9989a2f8c2058c528eeb022465d47418112545a34ac40b1e4106b607083bf0d2a26d47ec84570a9a143417187412eda265c4de893325ce0c3c4ba81ad228a122cc2f89a51366252c0488061275106b61df80e1132e26f497389750a1a5db40d687e713711d061df89ba8d2b12ac28683bf01c20b8c4dd8f892eda265c4de89330d9e0c3c259d4ed21b906b6bb681ad132d10e61be85010d9e463c25744378742478ca8087fd09b621848ed43bfa16212cc4d084b301c234bc241899908ae3f6c4ca912f0a1a5db42a78437125e1b7c92687e90742220444190a51306037cc6d90bf12e22024bb3965527ba0a8c4cd9227128e14041bd8061077d10de49789990122267c4d18661086e1ffc3cd843911460bf441b44b3908212cc36f80e10a9e1434697848308665db422b82e30e82216434a877501be0c1c84b95ff12ee223440496550f1226fa3bac6df0866262443e924d0fa60d4c1a7829506061cf234ac6df01c2153c286858101f634bc24184332eda115c7ed82e3126221a449a892d07421c843c48937201e44943648775069e1a54b0087d30cbe14543e4975505720cf410e892a8eeb21a43ba47898a921b3c7a1960110ae0c0c3ed98e70e791d0642087f709670384286976d1a5e120c17187412dea12cc3c489c714c744344c44789b09a37d2259c93f096624b23a0c0e10a1a5db469784830d0e3f6c17182fd14c61fc44e3893f12da42b41a9961b2dca0a5414b830312ae26043a0816d2596089416297412c4a1e2436a4a6381c2153c2c080f72eda67ec4ed4841908203847ed82e31a5e143489786df08ae120cbb68899112e26b44e1893b012249343e987870ab2254c3fb898f01be0c1cc6d834d0e4a1c9c14a941e93e356e44bb484190820384171976f1a5e143489784570906275c4ec893b13861c6c187809123d6471c4be87d310961b8c1a6961b052a25a438882fd0d92263c87792750a2249cc3cb48ad93ae27649a88968908303847ed912f1359202619e86788fef038485247f185c61f9cc9d478981c215847ec93b50a0a03dc07d8ea3082e51d23bac3030cf11ba64f886e88e831b8c38a8289232a417234ac34f0fa61f5c3fc883b08621a5428885f1326d03863b488410f1215443ba80e105c6265c4d187710a1a29944d08b191096215442990d50fee20ec3a087f10a96427c404877510821e244cb855101c225745818413233640023a0c2e30f121dd44d18841132e26845328b19109643543b8874110130bf46759137158d1d063ba87891082265c4cd82e31632215440486cf229a265423b855112ba2c0ca56874090831da45318c7f0aa21434070909f115a043c3c4877514ca2104034921924aa01447ff4a63915a1e243ba82e31342268c4cd85490d9e42444258a6310831dd43c48a65115a043c3b882fd108220da456c7890eea0384456892e96071e243ba895d0cb22c0a8cdd4ad07de197c034921933b93e262a491d698ff422407d9190960715ec3bc48ad8aa204d48c8909a8f131da43c448358a0a427c41a484185fa466a41ad2a900d11e263b888ad0aa20b8ca758b030f12276441a9821132624fccae80df069e57fc3ea89c7216a120c9a489bc906b0b8c4568b030f121dc4a7589d90aa203842bd947f132624fccae80df2bfe529c4e3808d07e64a347ef8c7e8f1322b43b882fd106a53ac4ec8789268d20d6581877129d622b42bd8f8928fe1e267c482fd16061dc4a75850d115a038402f82e3233625b449f89c70c7611ac0488835215a4ea43c4878d29ce0c2c85a8841052a2604b0b86970dc647527c4c771115a2762581d29f160604d42a880e121364644a7588ad132626f47b9913710ae26043ed976896071544456877129d604d4070909b23220ecc17e93013042115c32c8b031f1153ae45689daa8cb3be4c398ca887f706fc1fd53b9965607545ae53a9a9d60d3a9a8c30f0e36))) (q (ReplayFast.packedGroup 6 0x484ca68982f054a43441b6955d2cfa1bdc38487072aee1b1cc1b81fb280e486400398b2a4330324a1984bf3051484e882933f0455287623a8a1ca3c7678c9bc47c58e461b6c3e251e1a17e249a765cecb1ea5476e9ca8f14a3af0bb4cc051d5847e3bb28d3c53b0a56109224cc3a7075612628cdd6d30142412c009980ca31f30d4b9f8e329bd310740fd40f381e600646f44e13a62e384a8a6c2a105f144c689895d0a26f4ae4898d4af007e07c217cc31d05f206f49665123819e0c5c97f9130a22339341218f48a1fb18e4a0b50ed910a29aa0e2d64503ee07ec0e181c502a216ac42d8174a16f42fc4c050ad9b0e08e46c4506f924a584282ec6210d09287623f8a1c9beb0c746fa500184a234226f5d51111f9199ea8586671bd51faebf194690fd53ffe23d96a09fcb11a45654fd98e0e387a7d1d3c11ba5205e19488169ee706a437c8e349e4f1a247934f6b8dc2469a747cfc9046137d617c836a9bd7054c2d54de9838620426afcd5f08ce63c26afc9c308f2269a447d03332d121360b88201319517d6447884d2f75061e0c385f480ef0fdc03b4001830e00026abc605337923e627588f898ff55a41cb4c4d815637a2574ce8f271d2b865708ae897ff09246ab4bc98ece6792581c0d92cb5199e3968666958f1b74cf34ab7833266ca559c6dd33852a062798d5e94f716a4c7c4a658b2e5c5a531c563325d29460e893c68c67163c31949f18036656248ac33d2ad52406378984091fb4e1488848f989be5c92477c4f1256522ee5df9812906702ac41948b5a99664d2456c2f13245228e05594da911b0b948764185830a4bda430d25d0e25216604f843324d5214e39692aa908b4cbcaaf81e08fef0c3c3fb4837b30a14fa407d0d52fad20262348abe900f38ccc418dea9003622471947ff8ff65b5a3fec20f0d611fee425974910a91fde3e988452026435428a851329011fd627f87748fcf353478d84ad1e6d1e6e27f8ab68f13129c87b47758a8a42da3b7c5090e19148640485470865147e53d8a8123ea29f226cd4c510251046b888fe52e2211d440a87f324f9103e23d847515650efe19f91fa869351e447141ad8ce60cacb4e876f0ce64b4419592a10cf214a4b0940e18c424822055d0b1077e0b8c055834901c2103c4cb899f132a26844cd92eb0eea3e243678983229a1c8498a40e181c20efc69780ab0692126428681ad28d61544b3780fb0dbe128cb2a9475224a448c8f0837520661b4400683010cee4994baa8f5f0a720eac3f38454881f0efc26c8f89081e06b436f80e1069214349588d2f01561264a35855108ae147c208863919be2f247d191e1080655e47b98521109510461df8f8901c206b44d689cb0a020df436784af100e1fd4208896905fa263c85f897d0a8f1a0cacb451f89b203841df81ad05c6222c852878889b3103c07083bf1a5e02ac1a48499035a0b8c8c486831322565c06f909712fd103e0d686df01c20d2428683bf256202aca35976d127a657c49d92ad12650d262a881ad2cde03ec17180e1077e34bc22b80ab2b7a0d2428689a10a8e136489286df28ea0f4c38a8561078a5af406586c92caa10cc28f854b0fee18e43cd88fd081d1fde17180e1077e06b42868d2f08ae1544b3780ab2b7a0d244d086df0a8e136407d9475078a0f4c38a91252caa10cc480840e8a3f06b436f82e301c20efc69784570aa259bc05595bd069214344d0854709b203eca3a83c507a61c548929655086623e420744d98dbe3e244cb899f1332266c9758091249a1b3c425879b0e76136428f871925211e6e048924d07e2212c90987190e75151e070850d2eda24bc1a4c55101c256f40d6966f01f634bc28683490f3651d41e983c5035a1b7c070850d0e2a0a542a8966f01f64494364965501560efc17187f70a8e10cc444840e8a8f151c36f850d0e2a10cc8c4840f11de134448a47f7835a1b7c070850d0e2a0a542a8966f01f644943649655086602acbb682e30fee151c45d840e8fef15440d6966f01f6449436f80e10a1a1c541df965508665db445a840e8f371e6c1a4855101c256f421983bf0a1a06b4055946b05c646243c4960f0fdf18e479c4789936a22243c489868f370d242a880e12b7a10cc28681ad2eda0b8c8c48937125a21a43c44547a9d25372207c6df21f219e49328f5f305a63b42f743498aa20384ade81ad1a5e115c36f82e3081e271492687d3214a26441838349213a0a744bf97f312a9103e070850d2eda24f2055c551035a59bc07d80e11a5e115c286976d0dbe0efc2b08583228a10cc055840f0b0626844cb892f1f121b7c4ca899913364934367837d0a0258ba055c1ad0b0610cc0708551228a59bc07d850d2eda1b7c1df85610156103e251965528ea44948918f6b0da2001c006800b107a43ac38a87fd305902ae0708551228a06b42c18d2f08ae1434bb683bf0a8e103c3f780ab0fee26fc8f184d101221ffc4c5879b210a592c4bc47f781561b3c1be914d1002201c3fa81ad0b06038469784570dbe4934208896305fa262485f89f0815703842a89145035a160c69784570dbe269c2688091249a26143c382fd0156257a3f7c3bf01c21434bb68d2f08ae06b42c18551228a103c21986df05c626cc444924d2f1a1f4c38a82952f5e0d22207c9311266657c49a89370a021b3c8a6840f1002) (q (ReplayFast.packedGroup 6 0x71419282ff246a0da450e8323127624fc49994bd102a42d458c886f05da24b21b4c54501ba0c9449d847f297a205485a82ff31920374145950706460c9449f871b10d221b43718749125a486417690e70a121ce436486350e2612fc0fb81fb18c60da4103996c8e930c8c2ab82ff051606f4c6c94d303ee44c4b3e863529e25be20e2c1c510e2274a2cdc31b1b890e465718aef08e22bf21b4c55706d2158c1c883750b3603d4a3b4391a01e5ef437183150da2526c2618391018a37aa1b4d00f0a121b8c21983150b321b44a4d84c30e260e44062861911fa05b481f80a1037e084a18ad7bd2b65071643880dd05fe0a2c1b49507038a2634a94831531a5071606e832305fe21c4145997513a22254bde83690e361b8c07481bd31b24d5442994d310de4e6489b967d044608942d596c502da53c481f96dd24ba06a48c081c504224e9c01186c9097a60cc31a808d23ee270422b87492e6243ea1b4c36910e321c4486873f117a289c57992c513212bce2a189ba944f037419282ff05160e3c72390f113ad243643882ff162e276a45ec0dd05fe0a2c18d90ed117921c606e923505fe0a2c191950732ea0e3c43848bdb2ea21ba438c6e30a8a4ecca5e8815216a21c438d92c510de263c4c386390e661b24367898b0aaa1424a4d87132042010490d9871219d21c64de89d910de5acc4c9486f81d206f4429939903ee44c40f881530ca50db603e8ea285f34b1449d40dda162460c06e897f01ba25ec06e923506da151417c897d0ee637d449592c512dd0be617c924c86db037491a898081bb03744e9918301ba48d41b6877313aa24e46fa91cb13190db606e923506da21bc49c871b05fe21c418e935504363f3c8a389b713a2448c28a884b0c725b6a438ca27297643f454f486f927221c417f91da86db03741b4d23513a903768c1836901ba24f21b4c2f901ba0bfc145836906da1dcccba8e47060604cc86b892d09fa47821b6d18306d20be42a280dd125a63347c0436981ba48d417f828b06d2391c099893e86d30be406e923505fe24fc2b381332e96038c1b485550a1264b4909899313b226f4176821d1e950da64c988f32e56273a1adc6391219037606e836d246a043c7b840dd86da48d417f828b01ba0d6c72340dd86da48d417f828b01ba0d6ca49886e81bb151417f828b0aae0e3c89e836901ba14ec1818fcf236643a48098813101a15c422b847f084a2c541c28af286db48d417f828b01d243b46fa831d26161dcc294871911e60db44ed88bd13750db60de90ed01d21514a5e9701102a26f44ec90b50c721ce439986c9247e1b3c69a8fbd139d0d6e1b6835aa46b0bfc58b5219926e3d0c49651e1a29a358a8edc0e92a4a5b128c1c2ff05165dfa7b8cf7112fd46062cc86050dc25e128a6c22d2e4e1b0c388512b9c6a441441051198c0a5bca872d5571ad14366c6e8714a1a302cc27d4d838496360a079c0f31fe603c401182db04524c0a85bcab30da664820e2d9710389203e407884a9fc73f8c27b83ad10853f8e7f184550a7666da7d5c48f328d37d61458df49ee3276c4c891cb12793dae2878f6a962f0a2ca3e4aaf80de54f48b9955a95570e4c213418f9cce3dc40c78c5086bb1ca407882dc86533bb41578eb88627150c2a089b485170bfc189987f0652453414a82a105160d744c8893d2c3e276c4bf83150db649449ad912a86bb4364189428b86260a2c86c835d05fe4534496877321a10d7685882a1229a0d741b6c871216e0e3c18a886e86bb42c4150914d06b721c41c7835c85170c4c3b9818105fe45341ad836d051624b21b6c77306da0c0c85882a121b221bc438c98d13aa52ec4bd486f8a8a0d7439080df21ca42da1aec545132625bc58b898686b7193cb2797c086274534152831306b65d2c4aa894521622544438886f11e65cacc13894e86b70c4c194d14d054a255415082a5128647844a24313865242c44e9835b06525d2c09990b105420bfc8a68295132225fc4dd88f326b6150c1ae89db0db645fc189921886530d6cba582ff229a460419490b113a2038c0998567216254a48ed89b726920d74425918313a90ca68c0835b2e9645348588aab153e11dc31c81331f562abcbc3832934322a8a7d5c32d0ed64464927931128d64d647d5518185420bfc8a6918112de0bb4c1d51db854225f4858897524aa0bb431c85550a1264b4784518186b6476c1509180a4334dc442f9129899e44a28c0c329026645349b1822b05fe0bb48c051db81c65d2c099914d131e261c8ed8993286e4d144c451db85fe04cc1aec0e30ed648d4084435b854245341ae836706b625fc4c8893d0622476a1adc35b06ce42c417f914d05424864868896ea4330a8490c91db1e1e0bb449683171325486636f939b2622197c6b1892d131a044496b8988a1a30bb4787435d854245341ae897d1f02275a58dd2131ac5289e5138aab29762c6a7c0cf8112750d76858914d06ba434419590f0a1a342c48a690d121e3274c4c8893d22b2276a868c2ff21e10d76868830306ba476a868c2ff229a486485882a5054243441b6876b0e1249ac2aa9109242640f4987524d92f64934495526ba4aa23cc9358939131a52ec4ea526ba8725cac85f8936a4ab23cc4bc897b2e5625ba926c98122b225ba90cc2ff227a039429e853b0a62040c8a682a10aae) (ReplayFast.packedGroup 6 0x1cce39987ef04ce25ac2a282fb12ba0b8c90b89692c620a7414b8941237e2562349c2a310c10cb61519666864f1514be7426786b625b43f7896b0a8a0cb44ae832704ce1b243498815216a43bc4ad915b064e1fbc4b5854504ce1b24196895d0d26205485a90ef12b65eec76f83390dbe4d4c940816104021bf437c94988d271fbc2a297112de2585497e896112be258cb38896884cf1fbc4b389651f82206441d881f0fb613fc4b5832d12ba0c9c07186df13d6256413382e912b60ce490b928112d2197c23f869331d21cc44b092dd1059099e3f7896b0a8a0cb44ae8327250a0d4c1818305052a256cb5d97bb0402099a4f5c7ef12ce25947e08815216a25ac193915b1e86256a4b3c87310ea1fbc4b58545065a257419380e30aaa1424a4d910f00820bcc062977112ba1fbc4ac9177052e58c44b4432d86b625b41938133064a445c19684f901a24f3c2fa933912b608ac6d148a9852e2a0a40dd70312c50c9e40d83270e661fbc4948959304a0c2c14b90951506256c8c58968914f0bcc97d481b8e660c9c4ae83211252256c4ac90bf12d50c9e3998327103664a44ae481b864225ac176895a864f1ccc40d832712b9206e1a287330fde15a440d89650aaa1424542896b114e060415181391bda44b4ba98d8b11521d9c25e99ef1bc60ecccea838291531fbc2b4834502721ccc36f856512ce22a44af847b1bc9259e1a287ef0ad2259c52b81391bc9259e15187ef0e6615544b585450a12488483a86170d921b449348967102a42d439b8719327d259e3f7971125fa297a453c7ef0a8a1b7c2b28941053a0d4cb1887d9220e5c44b789615297a115c4538c0112ce22a452a95ef14bd259e5298a592b9d22a6844838510ea21ccb0148a7914e22a44f7960513d9206e3f783450ad204e44b5983d26cd1cce1ad896c8943206caf8438f8aaa2124810435b8e660e3c1ad84a112ca15543f7896b0a8a4b144ad82fb27451cce4ae838f061e1fbc3fb84a112ca1cfc2b489eb0e661b244b5944125ce2562399c95d071e0c3c3f78fb512d5134e3fb830f06990e3e4b3892886b7259c494896b0fde1cfc526895d06b61b241c787ef0a8a4b1438d895b12c20bec23a97112e0220544ac90b514b6134c399435b8fde1cfc526838f094225942aa8509221e03ec542895d0a8a4b144ad896108ea5c044ac82a114b619641ad8968949b1fbc4b3856926bd259e4b38b1b12ba3aac4ac4967963625743f780d72e8e0cec4b1974508d202347938a4d12b64b2c4b34a4d8fde035c19d9745011a2c6cba3896308d23c9c4ae830914992c6e2508f7112c9298e09980e3268a10ccc134861924653c44304a4f865e249486644a1894225743f7948712d50d4627f85410ade207c3ed83512c3929368df89ebafaa25021a8d1e506a1259e4a0829d32520d4a250c4ab068a12844b389590fde13fc2a092e5125225ac4f58a4d102643544ac86db05f6483c32f939f12c61984a448968949b3f043f749eb92b643a452687ef0a824b144f580e3268a293c234972b12d5259e89d832512521fbc2a092c68fdf259c3f7984e8fe3154405593a28fdf259c3f88b1b0fde25acbf5895b1e6a25a4c2689630a1a0c3c38d85512246298c789863532093e56340990a9e2702ac074885307e625a443988750aa215847ca847d12be0e94b3c86811e26568c89c4f958aa244cc7ca4a6387e603a44398875021e157419797cd263a60944ac895f09ee0e7c27490e10f2a1b6c531851909ba403c2808964a24725a44b5865912c211dc31c8c4d85e631323f7c9670fe22c6c79a896b224615ec4b4984d12c6120c32c87ef12c1448e4b387f1163625acbf5855101564e8c4ad4f358a1a0c3c2a88771225e47a4245914508ae3cd4c2e894112c645bc8de4f35861e043cc12896112c6576c4af4b1b92ce2c6c4948f3512cd43f69b18859279d1fc63f8896c963704d449447f192ce1da44b3855112d602ac891895b21fa24a43f881351636256287ec9672246256c87e895d12d60bcc05583071efe42fc19e8958a24743f44ae896712d60bcc05590852fb22564494830b066e3dfa87ed0b112cd3f667ec918ea1f70c1c0678297212943c639182e523bd43a68bf885d216a3d0c4b5482585e60d3c3e9901321aa2092872c1330be9419e18d82a110a6497496147918a8a0ba43c842b98a2a144c15c50018a8a53fa7e7d20b20cd3e060e499509ee321d443998269e9f1544c294f4b826a3cd62a880ab270d3c9e3e987d90ff2441ca024eaba5ce25aa723cd970dfa36226fac8852e2226d26f5c3c907b213ea2dcc5b9030905f60be95929a6b5ca479d4d279a4e3c8c796868b1e5d349e693868f0d1a3cd2693cf271e490e067ff8380990751445b94bffa002344258bc1d91a7a12b47564b1587ea10a2579c2451b112bbe0f28f3895cb076475547f58d9e1fd2571c1dd1d7103862b289f32c6614f40708654950b3fb4bcd4a279b2e38340f18c82921b5bac4be48fd8a4e58a245eca8529a121c60058021016e0a3a437d98912a11d2630295208c1f1814b7043919aaa2ffc12582351a4d0da66b88f4f21c90c8e30781b121924b0217fd3a703f50a2e28990e0838b2b941c840dd8516071406e82ff026e541a0e2c0dd064a0c8c0e2893c864703741b4828b05fe0c8ccba4369838a0374192893901ba)))) (q (q (ReplayFast.packedGroup 6 0x105447a82531a3923d6470954c91d70bec1ba841501ba623c4758ee704763cda475c36311c210546ed48e186ea1054470836506c23dd406e82fb01f6360412982391f6e20bc7ad48e181ba237e640826691af624469f48d392fa18f431d8a7c918b127c0e293e68bb71424a3b85db2ca122fe5d7824f168122e69ae8c66915f32e40f18f369143148c2988104913b2d7c8214375882a0dd244dcb6916d614fa449c53f277613acaf5950891170d84b2c4881910e220422f846915f9221e235847708fe2bd2440cb0908ea2bda43bc8bb20fd21b6a638c9e90d33a1c78d929d1e591f0600d97b50b4f471442c456fa66a38c2267c0392cd1133691584268943003cbee801b80360cfe3e08880864f0a54846401b90da0c9c449889b10d2227417e8893003603ec19f4327864e006c44980fb05fa0cfe4438266864f006c44980fb01f20c9c9178876864f224c44d82e310da21f414b8263060a128200dc89b00360c9c19f830311424b9c43b888b10d107d60fa8266867f0c9c436889b11260b8c0a18149067e1334267871b1f6a22fc86344cf864e228219fc54505c6050c0a281490ade207c3ed834d052a0a7469496890d921be486081a911890c9e00d886d1136151444982e311c20c9c2d38721108e22bc19f84a1052a0a5c46944a1869a12843e984cf099a1f0c7e28876915f050c0a488b90a121d9c81095b72d11169e00d85a7115e22ae07489648b4f051c0a4975910f90c9e18188f5064e62144574327860a6214c2a88aa8037226c44982e311c221b42d381430b2a0524193801b0daa34a414a88df11d60c0c18588f530aa235a47ac147029203a475948eba1c60d3447587d90ece441c6fa890891bf050c0a488f511be228247ac14702920c0c187891711ea211c074905e8037006c181830f11422384485c7670dbe4a8200dc149028621b444d832711260b8c46f88a1003621f246fc7f721860d3445fc6c9052a34a200dc7290aca15540748ea301d21ca4470886d0b46006c082888528da0ffa449c89b10da2384449889d10d221f40a381430292256c49088a10ece0cfc6b18876913b050c0a4832710f9224e4368893113a517438c96450606051c0a18921117e242c13382f123be237a485d0ed1216150c23a970111bf0cbc46f492185e6248244ec89d114125ae19d829292cf03ec6f849218ff61514b6b863503f124662a28799099e4a12470c91910fa226c43680e912ca259c490896b052a0a5cc4c832f11c125ae17989698a8a58c24b3c7c110da15a407489650eee226c4b382f30a8a58c444b496791360bcc436814302920a5414b8e6f0d92430c469886892cb051c0a49a0a9233226c48c886d12b60ba42a2961d112d256e182830911420cfc43b491990da050c0a4886911360c9e3c8829505d20c9c364823b04a2390c69480fb1b0d24260a1814911f7365c6e982451c21234e0a2814910ee035cbf248a5843a5aa219fc6eb028a052419f80d705252276394945c91330f141d84895826a59ba449c3352c892246172910c9117035c3719648910f051c0a197989107246447d487f81f6201a43cce550dfa323a436c8930156201a1c8c3911a55201e0a381432aba4cbc13347c18f82201c1ac80dd028e05144369057042521b606e8267028e050c5d2480781ba099c0a3814319311f0606e82670b46051c0a18595190a19543b980dd04ce051c0a18c908b53534c13345a58aa202ac09a93608b43003c0a392ee8b274edc4ae4485a7ba43da219c2fd04cd0de620589b486ef1a5448489b486eb037413388072cb1005e61783b91e35003e44e837510da005c4418433001e007444a8377114a0c3c3fb961b04ce57cc44597111026543c33a808d27090dde219800f002e007444a854506ea21b409c83790b4a16a41bb85930ece053ca36866516ae221c39495972de221fc43c929310250dd653d800e803b1544bbb400f801e005c44c8433113a00741ba993d11490dd6441889508fe52f440990d5086652a4ba38878803b10cc2d085a50aa204d4b91966f308e1cba007c0171106226400785a10b2621b444e801d1116194c23b8639189a227444c888310da007444586390b26168432988950272300470697d310fd00764ad8895180243b443f400f801e02ac44a889904ce007423f889125b6205485a96eb1139003e2d085930caa164c007896680435d1c09c401d802e0dd400785a10b261954a3b949b206e257c2d085930caa099c219856306f202ac18095330e521f04164877711a63b5a00bc0dd001e008400e8593002e12144b2945705f6259e81b895e92cb0374133800f0b2640dc5d2448581ba16842c9865b090a19524b1c0ab246d201e1b2880692c35354133495f83c2099a4aecea903ef07dc133495b88660dd41bc97da92b30d0c3bb86e91be125067108e31048e3492494c2f52d0121d636785fc90e70c4c2b8486186861fbe3748db2890b10cc242867531491cce29d852b091a10920fcc1f9190a099a1adc6df16250ae6182821d069a1f4c3ec87c9220e0ae42b742678e660d6c133895d12d625b44ad876b0fde256485f821d125204cc88b95f71ba51fbe439887506b625b43f792bb0eda2594b15895e84cf1ccc1338345060120b6046835308d23c9a40dc0f920a51cce1ad896d0e6624a436f87290fde25ac2a2924b1035) (q (ReplayFast.packedGroup 6 0x7ec13346518ca2099a0a9c15304cd1936326826682af055c13341f183e2099a32ac1d10ca9070e0e18266a05740ac8678266a1d342c44e850df81ba5bb413350db865619e2866c2eb1e1d4306a898212a16f2ffc81050ad90b23c6a854d5cb04cd420614b914722c141c6085803932d941be178909ca0cf0cbca9c48038a921b3c187871b100541967948d4904b638aa82fce210e2516962d286e899b7336c11f8d3d03b2319a66dcca703b23a92637c94500c22612635cbe319a6325c94e8cda98cb31ac6328bd1253a31ba82bd057297d2c5e9958b17297d415e3f381e525b12c5e58b92d8a04b29ec80f88d880071e94001502386ca5c3269bc0dd04ce22e469b500d84021aca1c7c6e310b60a42007c00f071d1a4e0078692949f003c5275007801e419a7c0c00f1f010c8e00783229feb003cca84315801e0c52079c00f01e53fce00790b69fdb003ca884fe3801e3f8a333c00f0ccd026e007809a902f003c40b4fe9801e41ba7e6c00f2c212136007884c835b003c0d646e5801e1b927e5c00f240110d600784349f8b003ccfa4fb7801e66a27bac00f21b51d6e007875a9ee3003cc764f5f801e4eb27adc00f20c90a3e007828e9e6b003cbf64f1b801e66e2789c00f336d3b5e0078f5e9d57003c8f64ea9801e65524f8c00f13e13a1e0078fca9cab003cbd64e4b801e6472721c00f280d38c6007975c9c43003c8934e11801e5dc2477c00f11dd3836007926c9beb003c8754679801e19e248ac00f1229240600789009bcb003ca85476d801e1db26e9c00f3065362e00792d49b13003c95f4d81801e43e26b1c00f23b934ae00790229a23003c8b64d0f801e4a9a684c00f2ed5327e007978c991f003c9024c85801e5c52641c00f2a9d313600791388847003c211466d801e19b261fc00f2ac52ffe00794de90b7003c42d4629801e18a25d9c00f24b91cf6007873c81e3003c0784bb1801e41c21f6c00f07d92ebe00791348cef003c33b4849801e212241ec00f10792e9e007914a9737003c88a4b87801e40325b6c00f20492da60078fe896cb003c7f94843801e210a5abc00f1fe916ae00785aa8047003c0114b45a2fe42a4a824b418b2a589a1aec00f06b9063e0c78b410322064c61f4b41a2ea392a584cf2d1e0e079465948af915e38c232cc58d0b1e196257ec00f21d616342c786732a2619660e7801102fd13ce474859285fb2c2457e82fd2bee34a405f80fb2ac10bf657e84f909e613b427382fd01d219642ab986b0e252c2657e84f909ce2c243888b1b81561dda584cafd09f213cc27684e716121c4c2df8b1b05fa03a4940992502024d5a58dc00f09ce13e457e871309e613b400d95f71a52444c08080f9208a497414c4b0995fa459c007862109f2139c00d874d0e2616fc2ee91a30b560bf4afb86c695fb38d4410912b1f721cac4af916715fa2c249849078961313e4273944c95fb208416580072659257e0fd895e837b06f413342cb95fa0b2c4af4afd85965a1c8954299b17a0a6414e89708597003c00d912b104238d405b8fb90e5603242aa8abb09e603a475184e7274a167c2cc859109ee13b4829929b0cb654ac0f882cb010203cc8af8489009a1a641f54ad78766186255dc00f09e613b402980f1200e008a484c2f705e228f245dc00f0aaa58cc2518357003602aca3b92a312121ddca1088bb05fa4fa4b93901f21be034c393874f222a421c7e64071801e1554251965100e23fa245dc8bb0ca92ae655d8ab91592118c56b4af782720412484d6890da24044a3b92a30aaa006c57b82fd2e4e407c37180d30e2a2424541992c9213003c2519407263e14bc4844af792da099a57ac7772d110d6e00d835a95072ecc5b9824f168929f600784fb2fda047c7f34a7b94f629f4127981e94fb377412d8d8891b329f446c90ac94fb343c68882371a1129ee5ff8d1e94cb171c54b495b92b62eca52fc7771cdd296e52d8b65176209145cd4a5b94b661ec5b64a5b846e09445d34a59977e65fcb6f4a5786ae02ac3bb8e6f2dbe1bfc25d992d149b2ecc5b982371759256e5b98251179d0d6673282511f5d0d5e06e835706ca2934885862706b2099cbcc91a312b5293652680dd04ce295c1ab83652f31295e06e907906ae0d941ba855705f66054b5f84b514ab36fc4b2c9653125294e9b190cb045e5d62526c35701ba41e41ba862723de1dac31380dd0aae0becaaf872f20161c4c27584f105b127be5c3919316710d5e00780dd20f20dd4133801b06ae47bcb6f85090c42188c3138a65193127ae29f91550aca1a121abc2fb13de0d5c1b780fb2e110d5e1ba80dd0aae27bc83c826706ae326431889eb020927be06e83750b9619543118625172e2e642ab853f01ee37024f6c00f23ba3efa4f5d56d1cdd25b6b1989f30caa189c641496584a662ea4add86904252486a659080922f0d8c153490997323a8a475c563093622045e248e1801e610ca85430184ce0c0499748df801e167c00d96df29be23d2436c00f2c5a19542d186211ebd01fe03f913c86eb037446f8374895b238475b886d095a34f2470c1dd25b1105620a8ea5047234f220ad89103ba08e4653437591c2105470682fb01ba0dd47f6841504ce0d8c47585cf26524c9c417800911ea073c9bd8ee70472235a47ac59f28ee1b52475c36311c210546ed88eb11c2) (ReplayFast.packedGroup 6 0x1424c964317864224ec18b889513b10be61a480dd064224ec18f854705f117d6b5e919c8a8f0d2418b89d90a8e0d2406e899f13ae0c8449d80e3063e0c5c4ec83050e963f0c4e14349864224ec18b89d9112e038c1a480ab0bea267c099911706ea139c27c85570ed6452475488170e9614e49ee88da8beb0c5c4ec834901562744190893b01c6275c3a589c32c2a207c3ed968f053a0a5c4a991bf12f90d26190893b062e27641a08349133e0c8449d80e313ae0c7c18b89d90bea04d44e884111372155c3b6898f0e521b7c7eb91ff1f9203548388c8e8edb0c7c190893b026a27444cf876d060a0be23b6c4111372151418f9601250a1b2427f8503139612fc4d645f58692267c18f832112760c5c4ec97a90bea162c4be898f333232041828f7a86930c7c190893b062e276409983490b17038c89e431f864224ec18b89d905c6162c4eb82ef05ea263c4cf831f21c9162e18b89d901ba267c172854792c2263a26cc31712c22762259cfc10d9e56aa1a4d99919021dac7c8432186920c848744349933e0c5c4ec832113a20d241839189131d0d264eb82f301560c5c4ec876923126382190c31713b20c844cf86df13ae1514600834886430c5c4ec89d70a8a225c190876b131e42fc4be96750eda151c32f89ad1fa6270c26c880c8693263c394924b2e06270a18bc9d705a2267cca089d7104a1524168899f062e24ec18782f30d9e12ca192c0bf05e6200a18bc325062e263c07183350692034406b858b086606f4408458b85a2267c1a480d712fa24a44eb4349862e263c19a91ff011a027c4e184691e4e0d242c582d124a1162e18b898f066a038c4be858b086645840de923e8b170b444cf830d20dd0d26168899f13725c4440990d5069225f4186925f13ad0d2618b898f066a47fc04f89c3011a26e4168899f2e22204c3fc95b1073e47d44d6850f0dc661e4927882c862f0c5c192cf4b13a10c5e168899f05ca43c417cc82d12f90b464eb90e901ba1c6c1a4855705f20c9449d888505a24cf418b80bf12fa162c412432585f6155c9d842d186920be417d80e90aae43a42a2871b01ba2214a4287fb138660bc17b91551bc21ce4168981a85f343a42a280dd131e0bbc17c897d22fe217485a9091112e1b3ca5d89cb14c624ea17cc98f21d2151419282f8869343a41a4897d104a13fc06e8c810e364ecc17b92ce869326e406e8349168a263a1a4d0e90a8a4ecc6e990e9276638944dc80e901ba225c53193451396270c1a492da9c4b43a42a281331ba75c0449d48259c4a274487489d70e36267c05582f31e9624ec18788251efe0cbc4c780df0f9a520c26a87d310961f2c1a682bb047606cc39a863512b9209671289d11396225c3718dd3224a1bf492a8825000e004c06c817720ce407c14748259c4a274487489cb133e275c7a5893b0156209292ac8970aa202ac008800916d9374e71289d121d2267c4eb89cb1e9624ec05592550022209618788972fd620944c780911ba6270a92ace2513a243a44e580c7133e225c3718f4b12760c3c4eb8bff10b6400c1d689c3200f02444124e259c4a272a193d0c30fee0c3c3648327069938964eb85450aaa494406e832505ee24ec962898f01d20bec2848a850dc60c6c44b88531c4a254c80386d10d25389606e814d1c4949464eb85450e7e15a44cf877705e620b449d8139258a0c3c6f8832f131d20b64cf80d7237e0cecba389532e8a270c14e882ca49f0bc485450c1a032410a0e8c1d1218113ce0e884f2a49b0744b82465983a2196257ec1d115f9491e0e899c8a0b3074482c4b4183a26002436c1d110d923860e88b4084cf2384133459383a2164a180c1d1060121de0e8887692db07444b643fb87f6099a45ec8bd04cd21160e8884485ff0bfc13340e183a20382542c1d1150948deb63826681e703cc1334ff39fe6099a91ad35504cd199e3338266a26344c41335137a26e099a6f4cde904cd037606e8266911f223c1334ab583a22ad2915c1d12c591b96372826693e707444f950a183a2428221ac43504cd310e0e88c4282bb07440ae407783a201da52ec1d114b941e60e890789eb707447ad4e4983a2392290cd68b04cd484ec638266a41f578c133520bb292099a725ce4b04cd390e7218266a40b0744c925201a612099a530c1d114c147bec648266a36307448d851ed83a25b8a0acc1d102b147960e8943ea3c30744c3342d983a20b628eec1d12f65442e0e8910aa267074489951db83a2557a474c1d111d1472e0e8986a9bcb379413351bd83a25932817c1d1205d12d60e884b4a3670744c02507f83a241fa418c1d11061468eaec8266a3270744b68510183a24402535ca6b04cd3d960e88f64a30757cc1335181aa2a099a8bad71d04cd45be0e89326a2db07448f75161ad8a099a8afd6c104cd456eae88266a2975464133513bacfa099a0f9c1f304cd44e6ac58266a26b0744ab8512783a2533a891d30504cd44569238266a1f350f413350ed83a24eda875c1d12671433e0e893289f7707447dd501b83a2406a80cc1d1203120be0e8882e82c307440b046498c92099a0f7c1ef04cd05460a88266a06f074481b41ed83da099a0f5c1eb04cd07a60f482668383070413341bf837e099a0e3c1c704cd056e0e8815a8c8f191c133464f8c9e099a32dc1d10cb5073e0e881ce83f7))) (q (q (ReplayFast.packedGroup 6 0xd141549a0707461b8c06f830700360b8c4ea8dd30f9a520c26a8295053a086c11d884b0f96254484895c90e6a0aec0b9861328be1f1c28889b70c6a06cc5b480cb10b6460c7d581131fa25abc4e089ab0f2e135c04684652531045e3528b1a822309dc10a40e18076502c81b40c1818203840888433022e104c1718979139a0c5c4e7830f0fee430c48c88ad0d920be4778894e862f1b8cae790850ece197c18b883f2e0626fa088c433022e104c7e08815103e42d43ed851d06b604444c0897f23162432088c11708663f0440f87db0a3a0d6c40a90b502225bac17c95ef12ae184c31b8ef08223276cae786eb2e06197c08889c486b73f044098413061e1d1ca43950f0cbe25fc45b8954822f02ac4e48433074602ac17189d30d9e15241ad830f212242ac425885720261d1c3ed865f115a254426d88b7022d0d6e055843313a60e8c1ad86652b9e1bacb8189d10cbe338c4e0435b81562752070c0c101560d6c07084af0a360c3c332d5ef13a9146e06080ab06b6038425789d32bde275421985550a122a1428d85150cca641c3e9466581560b8c1a6851d052a5b344a8451b81560d6c4e980e1095e57bc4ea871b05c6146c36487372156212c42b84db20261d1c3ed81170cbe147404695d312a1146e05589d313aa1c6c284834505c6146ca20873912a2215c3ed851c8a3718d4219855520422a1407d8c792e1a078c15f8d8c895f0d6c1d1c413066702ac4bd40e186b6104c055897b0156043c1a28139086615542848a8501d202ac070877712da289a070c4330aaa2a1419980e12cb10d6e1ad8555095e276c209897f068a006c1d183170a361f648838e83135e488437595cf1b02653a28dc4a30aca03a42aa841312fe573c7f586eb003614744aa8d810d2512be171830f0fee0d3a1adc50908260b8c2198555150a12bc36490c306b62604371851b0cca548c39a89bd110a606c15f82c1328a255c0a6829d1c8d199620982e30d92430c4c0885510ae441c3ed95f10a0626c4308851d12ae18de15191928a3b0b8cb72451b868a02ac18b87772c2e457442a8295053a441c38a89571d06185c4d8435b895e1b4c368835a895f14242aa8433150a03a4209834505c6408407d84af0a3618dc28e8565074627ccb2c451d897e03a42a28345003602ac4c089b10a3a51042118957260e0c5a31bc545061e1ffa28ec545068a02ac1718981138e26c4a2093db12ae207c14e91688a37142481080fb0aaa10cc54286352cb112be284902101f6526c2aa8433150a128c5a680e908665964218d0450b92196a1d1c55501d210cc3b395ef0a39030617186650cd603041d182f91322261c31c8473297a205485a92432cee53721d1c0c10cd619944c7832785c626444c3898b0c7212ca060c66b0cca104c171840112de0be443d89910a8a0c9c4c5948709fe3f0442384b326ce1b3c4c98813102a146c38c871f0e3a18dc06087f90bf65684257865f0d0626249b494a1074610c2193c66b13221514332841312de1f14209896f068a19ac4c886e30cca02ac1718777064e264a3e2c50909460be42ab801b0aca0cf43cc95a10cbe36043419647221e12fc6af89891026410c4c283a10ff257e23ccc7270e4a1bac00d900f21ee3f3433c831502f2245438385ef098613dc06294e08ccb19ac3328413068a02ac171896f1326264426990c3290e0a74364898b28822512335c0ab13191996c2a896f08270d14171826306160a5c20984330cd61e6487d87c521c6262c3b3801b0dbe43cc392883d0e4e14a405585092caa49a45cd8665054e05c47db9213074e0eac24b86b48f8b43ec2098433131e1e64067829705c60c2c89085152c391e663cc80ab217e274a3ccc0ab082610cc4c6466b882610cc14b80ab05c619ac3e284d325ce2ab2335c41308660a5c067830b212a264a28ec50900361594880926522ee19ac424441388260c2c83787d32026592c04687d9220e0b8c84b85150fee14743cc96e9101a271ca5889b08f33104c18582e3212e1454b0e83208a3b104c18582e3212e1454b0e8f7b0641104e1a2851d0826681c067830b01560b8c3cc918b13a1147620980cf061602ac171879925ce274483790970fa61f5428e90130fe6592c0468091161a479ca588b011ade2bc27bdc3451f852c76284884920412bfe66e856f048e0914692441381563f5c4e883451ef62c748809a0701d20c2c171906f212e1f4c3ea85150a3a404cd0687f30826592c5858aff011a1a0cbdb4fd7868a3dec0558b1d1f874404a5b4e259c4a0d0c10c4f7b8db60a5ca724e25842a0afc10c45cd8b9a5bf4a848dea9ba70c1c8534ce3af1e11acb52414f829e14e4a364c81803607b4b468de4968b15248484a6391ea073a4ecd0190855275e06384a317fe3c6c02b8f34939703ec91849c381f6031442c8ffc921f031c48749b98b5e17640c685f6935b33cc0518cb0933f172c32a497d8b9e1bf437c81af007640da4a9c5cb20b124ee0098e11045524a675b8f3703ba32e23f3cea51dce077465344ad895a1f9a44bce212d7922561028f12905b184c35848258bde16aa40bcef31dee20a4611476d8b660ed42eb96848a8f330c639824719c513666a98eed048e3cf21a4c1bf01050be64eb82f90aa215542ab89d113960c5c4c788f32e550c5e1a484d885f30c5c17c89d0863f) (ReplayFast.packedGroup 6 0xfbe05580dd13a63e241f744af8a1207b4219801b0aaa04a425784bf0682128c2b380e3208a64b426480fb02424084b28954300123a8c1ff8675042a421c3688de48993426cbd044bf81c6159c00d8baf042e04c410880fb09ce17a400744af8946159c06e80e30aaa411400d81ed0156027c04c809317fe0ffc082952d1d46667c08f86530a12128c81086bd08c71934cad8de4862f14d4b6982e082530c5c04b81ef01ba10cc09484630a96143c2b380e308c2118ca9596df015612bc19d80d72e8e5ed424d9064895f038ca958635015608b41f783410e96126c25793e7054e1b7c99b858f2b4663fc27b80650f825d12257c341003603ecbda812f09ee133a230c5550a0e64b2094c31702521184231c0ab13a511868c2863501ba152c230988507dd118606e863503da10cc2a58461011a0cec23186732b421c946404463815626742a580ab05c627044c689c913aa1b3c18496d7113e42aa230c0e306b646a41f7c0ab05c627540a796d710964354a54897a829f02ac4ce4129a30a191c0718433062e07b400d80ab01ba141c3c08129029e004400c80831c220fbc4ce81ed06b6025c05598f313a610cc05595310a961e0428384ab076618d417184610d92210439d837b10a2422c3df80bf01f60984908818100ce5e82230c54b0aaa18d4171910906f65f84206435b8ce663ea0a7c55501c6159c00d8f1b07fe3c4c07d8ea30682550c88741298ace038c2aa8507325a128c822809f0132024c1ff835a812f025c0a78129062d0d6e2b380e30036128c3c08d2b1d46358c35e8f6b1bc90c5e05589b68253053c18b80c10252115c05580dd0c9e274423e846b08c20d6cb3c8a1488c3642423c44518036141c4878385211247dc07d840f818a42b20a7c097029e11fc19083fb8c9e0be2190c4691365053e04b812908ae053c7ee809f08a211ec4d2414f862e0304094814f097e59e450e414f812e0c5c060864f1265025e23a80dd015611dc4e883fb08be025c0a798850641025e06e80ab08ee274422f83170c6a0b8c04b8b0b06422c342a596d71096215c86a87db295229fc8df851d1491025e1fd8317018204a422b8635003602ac1718ffb24fe0e948c280970a6628a4515854b2dae212c86a8e4b0a1e1844c8b97c72f8652a401e885b13f10fee05588e4862f02ac06e83fb062e11d4a31431787f603740558129062e115c00d847515b2184422f8ac91ff649fc1d29185012e14cc5058433151e392c287814f322e5f1cbe18adb007a216ca5d8a7487f703740558129062e193c22b863500360b8c5628ac10a8a103c2348abf1ff649fc8c2809d012e0fbc503843309662a244da96951a56132490e4317862e359c1fd84132cf211fc561441388ca3f921fdc9d1158259e4232434f974e5aea094c34f025219d406e84130d02115c00d846107e6390c2ab842508c65a7c06084af07f6041407184bf88fe11ec50b43fb8aae0fcc020926f018a3fb41fd9575089d12be06e81290cea006c3408e430aae129c1a78b1b01ee03ec8aa86c50d7a1362231c4a70aae006c0558fdf070e02747f68b6922aa1b0423192f515ed118e05997c688c319d49f180ab1636115c7f881c4882704a433a80ab11e6037422b812901560d3c33a82e308662c6c340865f0c6a006c1f98e430aae10942098ad915b62a3c54a84611416563ca5d874514ea217485a87351e861b245688ac7097e51047f74461a5ea359a209c3f30cea2c6c20992f5013e113c1d692232ba9104e060865f0c6a02ac1718a29140228aca9883090e8a217485a87390e6a3d0c28a86c914465df45598ac7097e27e41518fee862f11d423b89d082530d3c32f863501ba04a4219831708ea202423482e308ea2be457d8a9d0a8a1c6c230431788660d3c09484130cbe18d405582e301ba274434d831708be2b245858aa3161a152ca98846186125fa218bc0ab05c60c5c5808a9f1582665418487451e2a219419d87db31e60d2a209c6210d0e55243424129869e193c05580dd0cbe18d417184af13a210cc2308ab10a8a1ce442590d508d22b2c552812916210d3e00d86830ce60d3c3a6841321ee4f8c2578462898302ac4f180c1147112be23f846b08f302ac4e0446588fe11ac5644463894e159431a855708c61424368910f10364422231c0ab13a2118458380ab13a20b8c259446188d22c3a209c0ab0ca222021a7c6730d0602ac1a786510b8e16fcc778ae0869f19cc341801b015603742908d0f1d520d3c20984611522595c56e44618156662c2338acd151642fc5384413941628242338a0c869f0374341867300363aa405580c1069e0e8e23f835b88d60c821a7c9d108d228821a2c0ab157203041a289d1142e1184510434581560d14190846314290d1623c846714250c860558a1f01822b2218bc0ab1436030456042bb81561ddc729411385824782060c413022603044bf40cb84a6660a060c0c105520d14d0381130196037c18382e3290a318419089c530aa460c4ed94551375044e06580c101be0c1c17187210a8a1302065c0ab01960e8c37180c101be0c1c15482e313a64434aff94a7069e27544e0808d0faa0cf434190b529f656847a187991391032e06080ab05c6032c08989d3057627544018dd304721f3215dd8550745044e05589c881970e8cc2a80c10156274c39085090aaa)) (q (ReplayFast.packedGroup 6 0x5524a9587350e3a2c6c342872f175a2eac21e90428e3b02ac38e4735815612bc38fcb1b0e3b1a0c24d44af9c8212bc7ae45118dd20d0c7ce8e5b048a3d4a26ac5dd0bc6084a08ec43309aa19ac21980eb03da07bc06e952b2ada40449e894c314ca1444901811c8a2354ac808956d27a2299428882310032530c45094cb16361b8c904868314f609cc384904b042119ae07580dd0ccb02ac09c4511867a09c458d97090b8e2a5c28488ba89ab54ac11644cf8dd20c4e7ce8e5b04b635d208ecb1b023734846cb40eb82360474075952b086648c411640eb823a046c0f780dd099e1a9c3548433299648c4b93822b220a08b400c936301d61b0c104809f06260a9cb8444cf8236025c70086a50d0e047408d8433012e07bc9189727045644149b180eb04123644288825b1a7631b40c38d788253133c7318e3b048e34c208ec129023a027c049938b0236159c04b81ed03de006c06e84d5066a03bc75982e121962c6c29486230e5619343548c4d31525a8c26dc171054d135606e81ef012e046c094811d013e024c9c5856709b62c6c32386a909aa2efc37e954320864f9a288ccd71f4a061c74c44cf899e3d541218d7a89ab025c0f784d489b7046c0f78097023a027c0558341310a1b7c24d94f909a913266e582451bfd0fbeb448e6f2a86410a094c01b01ba07bc04b811b023a0fbc3268647013e024c9c581ed0156392c094850f092e3802094c4c9246204a4918801b1d52159c153861311f21c34aa190431ca5132600d833501de0b8486581290e562d94cb182a687df027c055937e862706ac00d80ab092e63f42878163879a3cd208ec11b0ace07b40f780dd245a52cc0718ffd279e139c27c8341023a058c153861306261c34323954301ba0a9c309809703da07bc1f7869d0e3a08521f7c6870d6a082c332431381ba046c916816303de07b42b380e31ffa4f3c1a0811d054e1a6c10a819d2f41058e06e81ef03da159c08d922d01c63ff49e78341023a025c0b186a92d45058e08d80dd03de07b42b3922d01c63ff49e78341023a13e4273809702531c54353861305323dba08ec4ed01562c6c08e8a5f2d12171c0809046823b54ac27c84ed09ce0a9c9ee904727c6155410a96df3235046e2b3809703da07bc00d80ab01ba058c08e952b023603dc8d4812901f6127c24d91c508c202543a596df163634a415386172e6a1c3427c986d1c424ba42e4802300ca4922094c26b01f60c4c1a08128862746a415384c9042104a658d8e651afa090c7ab411b813e024c9c581ef012e058c08e80ab093609ac08d811f024604a42b381ed01ba10cc07f80fb06260fbc5df853e86271f04055809f0936024ca9585670c6a14d438c8623208e1cbc2e485c7008a0c4c10994f726650c4e04f820d033a0a9c288959684d703ec9f3411d823a058c04b81ef01f64f9c3549688823b193432381630ace025c0f681ef00360374189826b06820cd4090811d024603ec15391c51c96184c38f85392a86020c335819d02de008c02284db09c61c3435484be8cd709ac189812301ba0a9c3098687012e07b40f7866a8e3f037415386130d0e025c0f681ef0e3a19ae33582148e3b0374153801b02e206746f292790a371bf4aea426b8626193432381630ace07b400d80dd04d6038c07f82a70a361c740b8819d1bca129c93c853f0dfa0ffc03e95d48e3b084c10898a9094e527a28dc31301ba07b40b1864d054e184c00d8e4b0866191c3438129012e07bc28d82130cd71a6c34e86659f4e336473281871d35146ec429543054e0a540ce851b041a1a6cc8d97448a376214aa1871901f609ac2b3863500360b8c10b808d023e1f0402284db09c60e7c81088731026205440f87f9216a1f6cb5583530a35136e44b98790a1e5732189c1ed067609ac06b864d0c8e058c0948567012e18d400d80ab01ba10cc07180ff01f65d1404c809307fe0c4c64082130b32129c373816d0a7e1c645cd95430a22450c26d86378a1e125a288c08d0ace0b8c384902104fe21cc1cf8813102a207c3fc90b50fb65aac288851d0a372b348e48ac48a23291cad88a4a89b71ad4385914286270834cda416383da006c28881630676035c139821306261934a3084a70d8a03fc26d43138156058c19d81ed0a2209cc10982113336046c049809f0c42025c0f7952b2a924f8c34285c70866532cab680ff29ee135a0b1c5110252025c0f680dd0866058a135c6753185058eb6982950436159c17197270456441411695f701fe002c2cf952b0d8a1b0c9a198852f8e19d404f929b2e8a0854263830302c60c4c2b88813103e1f0c3ed826b069a29bc53c8a7714e610e453645118ace07b40f780dd0a2210ccb93822b220a08b407180ff0026002c2cc859f2a561b149a18675013e1d2ca58821500d205fc0d881172e111446219833b01ae24942b3809703de006c05594cb01c603fcba290452e8e024c1ff853f0d8a16ac6f285c709360d6a26dc2130422046cbd544d79cca3ebc12d8d7c895f096c6b0435b9c563ca41288ef4825304a4257835b0156027c24b95cd012e597478b44d59bfe38ac1228ee2899f091412d8d5a87df14fc44d8ba1048a2f0a1adc0e32352038c21984af0252025c0f681ef0c6a02ac1f783410e960d6cc7d813104224f3c24b80d52bee50ec07d88c50993067425fc9ad1855) (ReplayFast.packedGroup 6 0x17ae00d84d50bde13ec72195f724f1135627484a70bde390a230c07101ba193c0758b1b0aae006c3288649174e02ac23085350a6e1d9408283410271118603880dd0c9e03ac58d86e50aae1c2437e801b0ca219245d3856508c213dc2f6805b1c862e6c0ce92790eca0b0c10490990a7e414c824841907cd118603880dd0c9e03ac38486fd003619443248b1b174e159427d95f72226390c0b8891684cf4f9cb9387c281d701c432486510c9e07b40f7801b01d6107420f841904ce1184264970909aa166425386c50bd627ac161c2c3268119ae1078e2e8bd709cc290827132ed135603880eb083e107432881ef0c9e099c23084c9098e006c72186810bca02accdf850f0939132635f8c8a88c3106420f841d095e55fc5df8c8b0d7a14fc07b8e52857706ac230426780e203ac20c841f083a194432781ef01ba099c257957f177e322c35d86bd0eba14fc07b82ba84cf01c40758419083e10740f681ef01ba099c2cc84a70d8a1afc361875d2e12133c2648213042e0c4c02a9635033a011426a8a050a7d135606e84332845132626d856728f5099e03880eb0832107c20e865103da07bc00d8e4319165c242679179045a135410982c3058a17ac9dd870c81d701c43248651012e07b40f7801b27c239945e28d7d04b6090c7d78f57152e46bc35f88971c8645e42f385ed042501c604b81ef003601c432684c901d61a6ca30869d0d7e099c26b426b84b63e7a133c07101d61a7434d826a81d7099c26481ed099e03ac2199104899f09cc138821286b7096c68c40eb89920d6c362807101d60374a5b84cf09b70af41a144cf83de13241ad86bf00e2136c35480dd0d8a52dc0758433099d136e03884c906b61b14a5b86bf01d6025c0f780dd08661f021adc267099201c432681ed003603746f291793152320426d4267899201c4326801b06b619ac54b86bf04ce14246f294611c961a943c087ad2e4e15540bc950d2eb51e0603884c90cd6099c354801b0c9a392c35f94611bca2a5c04b81ef057a460464085ed1f7208bc05c96bd117e2daa335c4c900e2025c0f787810d521a6c3e180b70cd608c47dc82bd190119ae1ad81ed00e21e0434d81ef012e1aa43e184c901ba513c219866a8f871f0c6988e6304a639123e1c7c31af609446b247c3849e096c7b647c18dd20d0c7cb8d7304b6395a335d42f003602dc01c866b00451e061ad84c900e2025c0f681ef00365c244ad8359016e00e434e942f004610ccab6866b8d8a129c882904300fa085c140821486b71324038809703de0d6c35386a504ce0d661ac8f6e84cf193400d8a970d7e1424133435b899201c4326809703de006c0d8866b0d521a6c725835b177e2a5c35f86fb1bca1e043d69727203e51dc0bc800b2a1a474a3c0c0710036379426482bd23023204b85805b02f63ee411783eb01725944291958486b707bc1ad466b899201c4326801b1c961c543878509152d13260f7807109921aa43c0866b1ca51e66cb78d528f2f1ba4ae34111854e044410b478181f601c426486a70d3a1a1c0f681ef0f0200e4a179173030201a46dc8c771b0a512c6de478181f613240f788cf00e21aa4353869d0c9a191c0f7801b0f2e2e9c3ae87811ee206aa3cbc0fb086601c435486a70d0e03ac0f787970f3209dc7998e331976061c745479983de01c435395bf0d521a74075809701ba320456394c90e891e5e06e88608f031aa400d982d1be91d2e5d38f710eb91cd65b282e089931cd404b84c90cd634641218dca8e6b07bc04b8e2a899303ec04b8e0101f6047608e809703de1bf4b51426b812e03ec700411d83de025c094811d01f6364208ec1ef012e1322038c071012e037408e8b1b1e550476038809703de38ac04b811d00e209ac38e81ef099304a407d84c88e3b1bf4381946a88c3387c3a2426b80e2047404b81ef04d65a8a038d52b023a07bc03897b90c461894230873501f2295c2b2904314b2296a230c0710e020374383811d01d607bc0558327827223ea038c0710e3a0474075809703da07bc06e83270e961184219878101f214242aa80ab11d664b23c0c797095e530c381926505461e023cbc555094603ec07b952d2afe411a3c0c3430dd21554ae28bb729b11d2e06e81ef03da025c075811d0e3a01c4193952b2dbe1d1e25785f581f623ea193c0ab16361b7cb5d85f504264cdca7c816d093e172492983268beb2c6c2b2833d0bea1bf438483272042155407c831e864f1d1c060814f05f225c419390bf13411d1e055892d126e24f4b9589388beb1b7c2b2952b0e6a040407c831f2dbe5cd438940718e3a5524a95811d03da07bc06e8071042e08543a3873508c22c6c3a98565067a05fc02d80590be91d1e13b82a688c354ac52687350e1e5d5c08080f9177e411a038c71d023a03ac0f780dd08c201c23a2c4c10e8a030451e8a372e5628ba3a2c9e713c25cac4ee473b88660d0a038c0ab093e54ac09c8071054e1cd2038d4c32a56568458d8735095e1c0c379952b00362284a6195a1163612bcb6f93d10f0201c239ad6891a521bec45d96de88c302ac24f80f90156126c2b1846129fa66acb9d471f83de037458d84330a2112be44184ae8e3b19ac9f185c7023a07bc05580dd08661cd438e871f11051c7631095492a561c7458d86850e5e158c21e8b5920851cd69f185c70c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118605389ac883f316c679438392820e0c6a082451aa10e0e12195b486b346bc35f80bb22f204aa13ece331aa6096c79e426b9e9a51bc68f41ed83da5c82113ce331e7a091477641ef89be2efc38641ed96e209145e6419f815604ee4cd89a113065cac4ce411db046064c71140eb815604e453d4097a996296a038cddd15e6370a017c6c32ad9000e0388227023a1074075802f0072000c064809708664af420c86490ca207b400d98350da2390c09d95431732410a09dd2bd0072006c2b2819f2b2e3aa4a17928900463dac97840978dfa60d2001c0eb01f2089c01792bd00e2047420c841f0c9e037400980b300062c6c3848fe1079a47f2001c0eb018a089c01792bd000601c408e84190c9219440f7801b01ba025c5d3819f0eba565c3928b9b054e5b7c0ce99a0812f02dc07d84330e8e550c5ad9042805f000c075809703de037409d802f086603ec13595bf070509ae07580f901f610cc001811d044e01c432781ef003603741539105035605c4721826b22262c6c288991b1ffa0824bda426b894e1bf435e8b5b09a900be0018071023a107411381ef0036037401782a7035660d40b886d11c8500be017800300e2047420e86490ca2193c00d80ab1c4260d428486d11c8605e42f797370756127209dc0eb03de000c07d94c8805f000c08e822701d601c432486510c9e07bc00d80dd005e067c58d82a704d6387c10585e904e609f49c08e4302761c0c3a3426b844e037401780eb054e01c408e841d012e1184c1a84b904d609f401780ab00e2193c08e841d00060d6434085e7310e1272230c0dd08660fbe07d8383a4621d121acc22701ba03ac15380710c9e1944324811d033e2c6c001809703da006c72186850cd62b1c1089747065e1d12135c0dd00e2193c328864901d604740cf8b1b0006107420081ef003638843868bbf03721a142f399bf09f612ac5b98383177906e62b195e8833f106400d856521ee19fc5cd84a7208504ee253856308821b7427d402f800607bcadf81ab041617a4106801b00e2390c253811d044e1944017801b0aca19e45cd86fd09aa0b0cc99402f81ba03ac038864f015610cc07d93cf12b1000e038811d083a089c07586490ca2193c0f681ef00360374383826b1c421c043859835033e000ccdf84a50d0a503c3358441042213ec13c91b90be9000e00d8071044e047406e864f0e0e194432480eb04d638840cf87010e1607b410a821300060a8c30b91b90e3e03ec04f89068007047407581ed000650bc1f08c9c8007006c0f78071044e047438386510c9238840cf841d080207b4719918f186a2f7c0dc802f19a6338464b813b00061e720dccecf1db239dc835813a805f01d401787850f061e848168c0f0b0e06e20cfc6510c9e178c0cf8e430c322a042538b9907950c565d68b73048a2f3a135c01b1a1e14848828ba70e021c2c88984a0823b03ac07d80971c0203ac07d811d01d602dc11380710c921944327809703da07bc00d80dd0866155c07d80f929961eb4ab691052e8616643628273099e48c48aa93810d0a1c1c2b287090546241482991090e89089e07580710c9e025c0f780dd086603ec13596a30f5a089a135c0710c9e10cc0758649012e07bc06e841904d62c6c18a82271cdd0c5658d8bbf0f5a0fba135c071083209ac07580f901f6155c21986490ca207b40f7801b0aca2e9c1ac8461177e1bec26a872517361d3c3a696df042e084c18a80c5175e015406d908688c30374038864f03de194432480eb0866155c135841906b2006c5d3856501f203ec05f8097044e64cc8898a5b0e26390c26a84e309ce17bc3a78fe902e20a64ab0435981f2006c2908679220a39bc2b28d050eb2224a135c0eb00e203e421986490ca207b40f7801b04d62efc3d686f10df20d6420c83ef0aca148475484d50e4a2e6c31496df0bc2178cb5e934b04290fbe52683ee86b3025c07580fb086609ac3d681ef2d4509ae038864f086603ac04b81ef01ba5e4c113c0f901f6532cab686c5044e2c6c4ad84d506b1089ea65856509aa37fc6ec82511b2103ae03886490ca2193c04b81ef01ba03ac58d8565044e1c1c37c8d290f8610cca65846100362e9c392874f062a08b2113c01b00e2194432480dd0c9e03ac58d8ba70aca025c0f78227086609ac5df86fb11765b7c54b86bd27ce118623084d484d7155c58d85651a521f0c38994cb0832139c135874f067a0b0c29f426b9a52532c2b2826b0d8a14fc230c0e501ee4092135c01b1fd208b2113c01b00e2194432480dd0c9e03ac58d8ba7012e07b40f786fd0e12130c230833d044e107c20c85b104261e2413545b184e605e48898e4284d70cf42b2801b04261d3487b867f0d0664cc29f822504ea13ec07197950575089e06e80710c9e03ac23082a316360cf437e84c30e12006c3288649174e1594200809703da07bc094827304ea133c108890521ee129c112822709f61d14225885907660e1c135446181ba01c432780eb0dfa006c3288b1b0aca025c0f784610e9a43dcc9984a70586419426ac41f223d09ae1358c8d1c36397c7318e5d00ea16c43f1426b923609ac6bb446180e2037432780eb0dfa130c384801b0ca2192458d8ba70aca025c0f681ef01561b942308213042a1d3c1a082bb09aa17ac35d81290886634235dc55705865d0c8aa80192335) (q (ReplayFast.packedGroup 6 0x32e2506cb7916be075459642a181ba2d04b6f85550eb618842e38ab505f60dd464582a106c261b49f492df0462002c1cc42a18aaa0becc0a93e9054a0d5415096389417168c32d478999523bbc0ef8e228edb3c140ef8e2a880b10143b640718f1201c2504c27328591bb637696b70bdd22ce38584fb04ea57da0cac1951165281e4f9855c940b5e4471a495992b236c24f9c9f306c627d63b9835693e7037481181f892073efc27b80e30aae0fcc8e7874d12050fb69b1809b07d927ae7b189e383ba3312476cfc711da358a4dfc6270ca926b68138066934b00fc0814191820644f401c8b68806f00dc0c8876c931f189c4bec5cb0cb525b60ed8cc692b72d0411749599b42076463b4941a0c6056c0059068926f3eec2c88fb892373c3c5778cba8b27164c2ae4919a99613ea22dc45b2341202e2ce8b6485370c3c8a387d305351ab60ba92c302a616aa331c103237a1ffa32bc7670dbe154428691e9193e1c5231fc6270cad186e31c861b0c7e202c33144dda8da14e43b386710d5a1134cf984dc906b1da4932454d8a9a20d23b6c68d0ed903863e280e0871f5ef41c749158036417a266c5570999131628484c491eb163c47a490d8672294a483c1471f0121c600c88709203180ccdd48c5ae5a15722cec59d118923ce0a3852090ef21dc001407780ee0372467c7c523c9230e06e9122915b1b14456484fa49a07a23cacba503e91e1e8b680028eb741fc001455da65e07c2112c32f2c8a2d9416d8853044a16aa2accb69021114660a486bf0b55145e00d884e89bb1d6c7af44598dde240221bc37d08b10e861d08437118624f21d0c3a10ab210dcc2f897e87430c3c21b87710aa244bc06783a109fa132c2be848b137654044e243a1819e137421b87710aa2451400e89af0742271226ec4dd0a32145c87044dd8aba1b6c26e87948ab310dc4aa87710aa24514037843722f626ba21bc7710aa2451446785590f0e0c3c21b801d11e6617c973897691e701bc8bd894c8f0f15442868771228a230c973892b30ba663c0378c348ab315448f484570ee24514467850d003a1c6c89780ab120e0c3c47989b3011a471c8f5878712ea1564c2e894a920f230c897893291e71c6c18789b3012233ec8f58cff05d225d4197898691d705b446298a91bca054c0fc48e596ca423c2d548df8a5262e2467c8c301561dc400e850d119e0bcc97389f530ba6642467c30f200e269a006c009001a002c7e748c58b321634cb148bf8392008a45dc95d226a4cba45bc30f331d22b616a9984913f32a467680a51de9226e2a691e8894b012c2d044619b6e322467241fb82a207ea20fc41f185612945f3441f88c2107a41ed1fd02151ffe63b8db103be36123e1c5bf0cb51c7e03d81470b42216cc4d460f999a3e2a2a0d1db03d5105607882de85c3433c8b78831303a00ec20a9807261a0b840c08d4d107a2d04343861308021502170d807261a4c8420a82e11062607486782390c1e06047738ee1107a2d043438613080220a4772460fb00e4c848b7803b184115066a58bf11052351a20ac4150f86433c8b7800923f218d41708295040220c40cd871f0ffe00ec2e781430d92183c0b681cb0b560d3c368863501560bec44d87770d62115c17180ab113e0a5c4d089a3133615044ce489f81560b8c4bc898112f625fc2a0c541292a4b6a44dc635110b1abc17c47ff8ffe681a20ac63505c2433c20a90cf0d7e607444147c3a2de00248fc883100760b8414a81af052a1be452842e1906206048b7803b303a0b843e181a30dfa22147998c350bee3c82442c7c31062065c37e8e8a910751dc98645f78ae61eac3e885d90b660ee494e95670bed21ee6178869811221a2420cd471a72500c6a5481b96422c7c29f4817971e2e4429f480389ca5ad23e1c7c31dfe0d946d747ffa2de0024c0e90cf0b9e0bec53147c3a2de0b849bd8831030200ecc0e80ab1dfe1ffc3bb86870c26205c3e18ef88fff173c867981d11ea681c15f883102862e9c426897c8f870b84c0e8ef308161f0a170c7ff100603fc25a86bd303a02ac867883d0b9e132440d9a0710820b8419a8138908320c48b7803b219e607441e87ff100603fc25a86bd01562efc5a085cf0992206c4418613108225f443d4883a88a135243dc6130d6a219610395d4908310043438181303a065c40b481b8ee60d845284803b03a45bc00480070b9e206c401483db33241e4a6696de9037155c46f865a90071ffc86781048fff20c43ff82a501d2681a3ffc0f71b5d1f2e11c8dac8f87433c6338831196a1f2c35f8ca7047232a40d1819719661f0c64947cb896a155498647c5834260623e1d14f303a2f54a018cae85730b9415c445988b23e8221ec43d2fa11f062ff85aa8f431e84128823717511e865b7823b16c51e2671a8d2901f61e843c487a11c6a34a407d8d948f4338d469480fb04a208dc6e847898476361a3c0c6d319091d665a38b51046e2d3a3a3cfa31bbd1c7e38f8ef91dce08e46a6471f8e3e1d1c11c8d4f0d12352a3a3cef70d123bea38fcee90d123b92372d5dd1be91aee06b95f68b63396c2d88f988d030a9c387466b936a2c1422c8aea80db0ecc036462981ae0cc414945f597361d922f5c19d07cd17a679083b51e5516c674b818719a1161e64380a519d1130e4da847508be2c12252c0a517a9) (ReplayFast.packedGroup 6 0x5b0a3dec2f105ee48ec48447aba03220da185c30d061627a231ec3810c791da619a93988e9711d4057878b10325c4239ec2c1340d195e91782a68c7b01bccc98c2a8c1b399c70a818d1825182e28485b78e1a66bc387454d92420b6228fc2950532035cc4644999c36077464642b582620ad435d44858f561f443d387e107725bec31e89b8872346f42db42618286173c33c416985ee2a4a08cc3911aa9045608a8119167609545b04119847e08f459b40cf8aa205a4055895f0ed214342be81690232006c06786df0156173c1308715090a20d476b85390a7a1c9439386d52a5e065c7db8499085612f495c448582321da42e781690156672c4ae42618232173c3b48169003602ac13086051dae67144ae42618232173c3b4801b02d202aca97883103ee1664ce28ed682d305a43b4850d019e4f2ca35416984c205a43b4850d0dbe4f7400d982d0cf105a63b4850d019e006c08c8485015615340b481f128d63f6c13087010c4e1b7c9ee856533961d2c41a958d0356409c8fe4261815615340b481f10ed2143436f801b0e2a1cf41018261040a3f14302806f0c19098600d873d0a1a1b7c3b487151906147a0b4c7690a1a182c36f8119003602ac130871502d21c943938bb32c8656320b4c01b0c16098439e850d0dbe1da438a857d106a05a410795d48c17033c29492e31069098608c829502961da428686df27ba033c2be86570da251aca97841d05460984a66434b9e063094783929d1cf90986c4080bf023242c4364801b0ed2462433c830313ee09843de87d50696182a4fbc60b0b070bcc2c1486d8f762af41768a868f770bcc1728a9a8caf1da42868119229e153436f93dd0036033ca3596df0c92166476b9381041e18363b495d48c1726844978971217e260a2c1c2e5132112163b499ad0a1a006c25386df090915363b4850d0dbe4f74067886c83bf2cac5c181df16b9147e1028834823349048ec801b019e1da436f850d0156159408c851f0346181430682a31b163b5c2c18bb32312129c889822b1166004c1d88205279615322c1c62d0c4207e22a6d46b03f1147e0558769019e476408c851f305a490228fd7551fde4dcc4af425f935e01844aa4119819e4764305860300361da46c58ed7040a14347ed946b01562572067d189019d04565ce8b6704862cf2067c7691a5e006c64f91d90d92195c14a850d0aa2566c858976d225e160c36f80ab296e19ccc2a9005305a1c94393972706061abc9ee865b2dbe1d2c7db854d073e06acac6814b03d602fc10a808d022a046406782610f76404cba7892c819f097c067851f05e6663228fcaa72a022a8212fca0313f9046610e825f0f76404c08c8edd05da0b945074115a96e1c64c2a896f144209843dd87bf20261fe4428851f143e14542a5811513ed288617682e514ed287e33992b71a22327c8e84a1d8d9e2d1250dc5d923e5285629b902716d1284e18197b492fb18b435745b78156669a261c4a3136a130c0448b30880b1014251925b0b6e60742998525000652d491b81e901ba40f405580430ba2050c29b84a7095213ac26f86d50e261c3483a81970eee5b4c064810502721e86c998341042516de20280430946496c29b84a901924ae2202c75b080a00ec2db916f0f8a25922dbc75b0766129c254852512fa522c00181e916ee456c1188601105e1e842db840b27e92816041802292fb149429b875b0215101626f84e907d2101430b902e92cb2dfc59c8253172920be5938b33048e2cba3d0cb43178e091c5d1460197762cfc1238b9e880b050c26f84e907d20f942e285250a6e1d6c085800303d2180406e80ab080a129c24d860328b619dc3bb8b968c031a84300945a8eb712a42519546880b101429984e90a4a137c215952721da00ec54c459b96ee2cac0ec8b82880b14dc29985250856000c95c803f0a6e4ff495c41418282189c06e840506ea0bec47f8b410cb6476c2e585c92362166c1b0835506c61d6ccc2826b00120064080900b274a03223adc14701ba567c1528afc8b37050420282fb01ba189c32d91b10b9640645a088ff06ea5e0c52d8d290f42410c07d948d3309101620281410c4e03745a099990cb6172c2e39975140a20820d6c4a301ba47740d69984880b101406e8e1901ba10141b387fe880b0504313897d01b9075604489ba828303740a0875b03aa1574867958d080a336a0a0c14103aa15743ad80dd219e563420281031d923aec6a2836704723b020a0c14103aa15743ad80dd219e56342028cdb1955101606e882f0b3605820a0c1d501ba15743ad90cf020656340ec983b1e1e0d7c6e2882f2aa900c635486a50d3605040188eaf1d62101475a4141806207647828f0b080a3c1a09ec13d027e0504739475b81ba075445d81d501ba4cac2ae91b324b62c5c4da80890b2703742c982a519520934150c25318d1075606e82fb168207542e596bf05c243b481b800b054a08c410dc96531263bac11c8efc83ab037410d856f03aa0a843ad825b1a791d6e06e8a151a450a8606e80fb2f31086e06e8a0d16821d6c15080f914b1075606e81d516820bec2b7821b19ba55b41188d250016094c50990a08437037410d8aff142f03ecbd14a1584a63a9c509c3612f31075606e8b4105f6075450982a1123e096c65c4a139656283408080f92ada411466e875b048a))) (q (ReplayFast.packedGroup 6 0x2ec5d280fb01fe0bec08994651a6e2a1c8d888f3049e2d7c3d5458786fe056401980fb27d21bf4400437f82b200cc1bf9a070f0e2e921bfc15900660d84bc98ba501f605641609877340d0566019815906fe0dd22a3c54704a608e477545479aa208ec6a0437f86c2607417080fb06fe131e9bd8929095b094cc5a437f85f603fc4ec4159b03a0b840199a0701d203ec07f84c7006a0afc16082c902b220bc1bf856530b214fc16482c105c2006c0e48cb93266080434197d108021714c0e854718ca12b41238cbe8a8f006c0558586895b31946608247197a3254a018bd686ff02ac3bb854682b3681c01980fb05c203fcc0e84c7006a0b041bf81591e3e3bac6a8840b04723bf43e28c33095a3a2494e81bb1e6112b60ff80a319e90566d0380fb01fe00cc170981d098e00d41bf82c1057e02ac2c48159040212b4c2c81970eee29422c4da0701f603fc01982e1303a131c01a837f05820afc05582e30b1240bc0d191950b5a297492396c911a60a5ca2945adb40e00cc07d82e101fe60742638035205e068c4b282c901d202ac213915533811626d03803301f60b8407f981d098e00d4164837f03920b0400d80ab0932161e01d81390adf47147fa44adb40e0b0415f981d05c202ac8178499040261643bb84d889331264123884117e112667708e791842500c772437fb40e00cc07d82e101fe6074263803505820c6679b8d4d048e3b9a01ad81d05c2052c494831906fe235c01a98b704a63be43e2810f185e06ec434437fb03a531c1708929095a07743ee8d3d0fbe091c12987a51d4a4dec3e2810f183239c41bf902f12823ac4131816a86ff1f1460c981d298e06040d185f71d610c661708929303a12b465a8c67195e29841238253194e4dec3e2810f17aa324c94e8cb30377068c817410f84e6065c4a040338156043cd03803301d203ec07f899f0b96254ca9382e121da60743968625007606040dd821b03460c648228601102e2e4c40d89ef0bae00aa18cc5650eee2e620ddda0701d202ac15e98590eee2e5c5cc9204821f0d841ab4033b33210040559a07055203a407d80ff09321c7441a856f14de472c90285ad0b9200cc1c182c5057a13548aa8e2723ee419448f8c871c5a349470b8e290b0e094c03a83b506fe3a9c05487df0fca301c81687cf10564ffc0878e3303761ddc2c4873f0bf20c640c08263122d247e12d891e906b681c07480ff09321e1e07d82c107051d8616084ae8e3b681c0558565141a1ddc160957e8933666454385c70f0e48143138a0c83c7337c68380a318a5075e76881d703c6126201aced51c3a00d469f8761237a3b1c38e824d10691d8676a80351a7e03ec6d5471db03a3b343e2871d183900d6c0e8ecd04a6091c7628ebd0f8a307438e902f12823b4c1318273006a39d43ef85d9031a1e94a0a471d8302068c0cb8ed30bee39d2290c01b0156038c04f812b21fa1274ad3849a83af323466a81d719410c06170895c84c35a9c94b402b877216ccbc5802a839b29cc06786f30dfa42945458261219e0c04422895f21d6002400c81cd22da1d8409c907284c3148454586fd019e29cc548855d032e098438e94b70ce614a410a999f02111c762908a91151629cc547871c95231c0437e8a7300362a240e081bf0d7a2a4c4af85c72dbe19e4ce58b9b17fe07f45484a9395121af438086fd0036173c0cb930d33962e6c5ff8a91875e3eda547c6fd019e29cc00d855d0b9e3aa409c4a8b8dfa29cc00d853d01ca49945448d812a8e157238ec109227a14a438e8a8912b9148637e964314e6006c15385210b8e257a372c5c7174e15948b691dd066e1b923aed9cb0eb92a2637e875f040a499244ecb5d11392a1e2999509177e5a6253bc1ff2f4129d60cb964294e703ec37e8dc094e3216c1494a6fa7722dda47fc6270006196c47f82c10b9603fc080826a94db172c18a4a638c461cba52fc01b0da21b4c44b83af0b5508f611e8e59048238e211ec257047a3d4252dca5b181a30441208c0894b7296c61d8257186d296e11e8245188d295e52b824d04763b7252cc8ad0a7d295e76d82411ddd294e3b68cb0949b610c2d54a4b9fda5474011486f8e520ce489f8abb279d097e0558af481ef159c06b86e306761dccba28099246202ac010892507625af414881ff051a5ed43b3878f0d0e000c2198795207a4c8407b9993144e55f4637872304be211c43740f781ee292c61182531865292e5f78bf50ef62fca07bcbd917a2094c5f040bd8ece1dcc3c780ab283203dc05e80d7027222da07bcb21171a02a459640bd8ee61e3c05e88b72e8e0cec07b48b797f2664c060998e81ef02f43b9878f1496000cd0390cb17f236cccc988b7144d02f63b9878f003602ac09c802101ee667c07d80ff1496000c8769045340e02f470880450b9210c420d9053189a0b1473d4a4b8dc6292c148820d20921c143584a4b8e0e1c24af086b0948f040c5b685510271290e01d992a9483154487a4803a6d6200c8a0829294571d9cbaa4a27b2c226c2510d58d1b89287e0718e1094070cdcaa849fd948611d452049eb89ca138c8cc49e98cea027c22949b9ab1a40e24b6d06d02312486c3e810a869f0cdc0748853069d24267c88f8d1f0a3a54a018c48906f0bc40b44835906a20dc76281e5193520de0ec896c906b27ac76047e18926) (q (ReplayFast.packedGroup 6 0xd421986bb025e159c222849d26b2155c9bb853f00fa105c4f68039310d04be87e80ab0eee1b7c3b28433040e000c2669163208604bc09486fd27cd04be05e8a4302a200ec6158299122e31bc7a08f6905663b0a01ac6df0eca159c00d9a07040e5d648368713054e04bc1f68449088a3a8c01a412f803602ac0978baf006a1484032849c806b681c4869079099a67e4080803503ad04ee0078127024a034408f84f709ce02ac3bb86df0036115c1338765027622041a88557340e081c437890d20f2133209dc457003602f4055890307da071409d939286a3000c22b8125023e006c05588810aae1334214807d1ac5099e22b80ab0eee14e43a69101089a000c828888082770194cf5400f81561ddc36f886301561ddc3d5800f0276067c209846513a1003e05587770f56681c00180e30dbe159c00d80bd0946155428496bd06825ed48109477001e1bf436987650a722e6c1d585ed1ed64e443768429110240cc133400f8a12179c007413b81561ddc09d89d30f5602ac17189c9131a3d0c42b87db2dca25441a991bf31e504ee05587770f560b8c1a8854505c60be423f963102760a5c3f2972b129e46fc4bc47e592de46fc4a2435185f227344c8835128a60c1414e99fc8f5710cc019913e862f14dc18b472781565bac7a184331401121661e93fb181507760ff8fc882eb05d42d5410f84c660743e2810f0e4e1eac0ee94c71ce23ac460c818d09091eae649989d196632bc5ea8485808e12148da4727b03a21ec65a4633994e32e41238c66850f2df414383828bf324a43f382473169153670282471b99151ea018df889b70b04427424389b6151c7ac82431afd151e12d82451ab9136e7348d33048e38f224ac427293e1ac2065c0cb1c150a2ea0d89dc850f0b0480c854c85030b8c84e41bbae0214541454117840e225205ec6f90179026e04d8f1a817b1c1c08b80bd043603ec6d74117850e02ac08b81bb0eee1bd48d541bb817a444c143811709b6180c30b801b1f9a0a6208bc1bb017a1e1c0f480030036151c2b29113022e1d6c01f815f0e0a1bd424a8bb30c0a1c9c31998e5233a57b406441178a8e06ec05e8787000602ac3b398512062045c140849e822f02ac08b85f88a8f02f4143878701561ddc309815f007e151a3c3cd2901f601c226dc4db01f617042e280bd0e0e01c226dc5c10b8a02f43838d28837702f426d81bb05c2175a38ec6a520a91a7e07485571d55136e38384da850f02f41b1828706c60d9406e80bd05c247b452a44db817a0a1e37c9792817b1be405e80dd06c60bec38e8287109e0f2e80c8251a99622bc1e5956d0d8a410c44e825117010f2e40d8e2304a63492143c0bd0e3a0d94bfc80dc8507267406089388503155c9894117884e0712075c5c320b502f60758433299602f438387050aca1be408b8281263e0a0c14383cb14f602dc7ea95a08797006c2e28b9b2b410af602b83cb08860ec2143c28301d610cc05e87670e0e1be405582c3220a29ec8f181050c2e155c15e4283817a03ac2198117050608b436287ab06821992141c0bd0aca03ac21994cb022e0a0438287070dea006c05582830e4a1d3c641953b00424122141c0bd022e5682140c0b92bee0a0c7ea9208822f03ac2198003017a1bd4382856501561d543a68281022e04e2140c70701d602f43aa874d05020a1c37c8a7a850f10cca6580030aca441408087950fba081c100838f00725e82140c0bd0e9a1d54075843329961c1c37a85650df20a0405b910501f604046d2803f208640fc0648b8729360fdc90d428181d602f43a68755000610cc37a87050df261440ad8281050e112e2ab966d08550a1e05e87050dea1d9c075843300061d543a6828101560a1c15ec49f038a36da143cc63017a1c1437a80eb0866000c3aa874d0df261440ad8565022e213ca6580ab0c2e478c0af800700120af41e582872786084209dc0ab053a04ea15ed6ef074a028420f42818aca045c332415b8f0e40f208bd4cb01c61aec27d812b2e8a03fc225949f07963fe421340eb817a1c1cd0382c1057a61648c687e50f2902f608b80ab017a0b0421987770c12184c0ad8794817b03ac05587770d3e205c41584db0502085430886ab340e045c05e81f4905703ac08b879501d602ac3bb869f042617fc30982172c6a184435580bd98c602f2075c81701561ddc309861101d601bc07d88b68f9b0b8c14e898313461f3449740eb902e213c37c870701d5206e12d88b8902f038c40b82c1103602ac37a87070d761c142b394cb263e13ec3bb86ab0c2618441d897470532027c44f481b8036001c49d4817822e1e5437a87050ace02ac40b843329961aec3bb931f09f6184c308815f23c6001cba383b0902f1c1c08b87e5a3da131a3efce2311aa350a3eed00903e91f3e4408db6888f1a142b184470a7d0a0e14195f68f571d9490498388f0f185c81844c785c2131a38ec3630d4a0d5a315d1571d1d18062259744892b1be414a85d70b8a1a7c80a85dd0df202ac0a180dd28861ddc3a691130b5619dc31584950eb6410a24ac003015661448189497092a2b842fcc29511ce094c11d8d5a8baf47b410d45ad807e519c3b780c88b0f09c4a08411388860f3424b403382b200cc2c3858906c200cc0ac858702261626d0382c11749044e2c3837f02b200cc1ba83650d7e) (ReplayFast.packedGroup 6 0x3ec07f91a90132024c046833b01ae1bdc3b384330006159c00d80bd0156044c4ab81631c22003410686b108ae14744ea8f27138d044e0718917245e03ec07f84330e121bf4887891723520264049808d0676035c37b80030ace006c05e80ab022614743e987d90ff2441c0b18e11001a09cc0ff8179041a0e0c358815708ae516c27d9049073e486443989b72b6211e2006c29329c2532c11884fb0b3e1b141d8853f07fe123c0064163922e46a43b38567017a002c25491c52a7a09cc7ec9263207a4134267956f0d461252089c95112aa521c4a740f78866003c01a801b015603dc0d081e9032e054408987670dfa0a04046809f10b2077415c81d702c6274a0ebc00f0d46084c1818035052a1d9c05e828d03ad0ae6062985083bb003c07b8035034207a40cb8281000602f435887fd03b90a3617184570d46084c181834d0fa61f6479390d5220e2714c3089c685030854351841e83bb03dc0a9800f0036518435c8675006a065c08986fd0e121d9c0a881a1030210cc14a80bd21fa03fc07d910f03ba26844ed897f21e226420eec4330d0e058c0ee82b9134507760f4800305c60774234828128a630cc60c8c15185e30b448989110d9a187450d4281815232d465987a919250776171916b2979044e151803481ef00d415180350dfa1c2405e800f0dee044c07b80030f2a06fc191843301c6006c0ee828c81ef02f40018795037e0c8c00d82811f9203dcb29428188660a02191c01b01f6540c4eb9363305606aa0eec3830ace1aec95a96d304565d1427d859903ba027ca4e81aa851b06ac02281ff1e250a061158382822700d437e87090dee003c0018795037e10cc00d80bd040a07f435881ab01ee08ac08980390705058e055814f06664b9c4ea412589d2129c412411380061e540df801b215a03ec1c140f78026002c254816300d101f60d581131e6900d600780bd01c600d406b86e300fa681c0018125067646a4146829103fe07d49908ab701ed0496d038003024904eecf88ac0824b142487f86d10dc65bfc06b80e30ace006c917833b2352249404c946101f60494358407d806a1b8c06b807d01c6159c05e843321960cc4c8f80ff01f604ec753403580fa00d414080ab05c626744d089a30e360ce44d185550a12268438d80ab133a0b8c15c8433150a0c8c23d8503259e1dd431a86c90b125e4a191c0ab133a0b8c4ca832310aa441ca5e971108ae11444cb43238a8a5a6cb6b86c90c824f5a15cc9710db642ec675898321ae217c10e9128850301f407180ab006a003c05e828113aa276c4c08323139e0d442198993057248e48a84351815627544ed801b340e5a3c20887d9137a441c2119615138d0c8e05589d505c6514a140c0e3003602ac171832313a625fc1868281218a43c487187d90a2626444e691070ae211a423a89c5084626ea191c0ab06464b9c4bd43238e360c8c42590d521a60d42191c2e32d362874364832325ce25e2191c71b05c61424c28871309f21b5c50990c680fb02ac01a800f003602f4171807d05320c8c14b98f312fe2604a4389790a1215543e383512d361b24389985109f2270a1a8c8550ff6441c1849615297a25bc4bb845727190c8e05582e31342268c38d899d06460ce63fa899a8647268c4d089710db602ac4ce871b0532006c171850906461d0c42e90b52d361b2438993a530a213e402089c28647155428484a301c6159c00d8303217610cc5428baf035243240d887c701f605c40349477163a0e141ea84310d6101f619d807c84cf5c444dd41d783ae268a111c5090aaa5bfc905904c83af260c39189a1340e000c0cf899b08ae3d0c40786b0825325544a7894b0872255a03ec6e301ae038c0078567003602f414682911f7e5ed4ba2805501fe04a4219991f04460b1409d879514de14fc03e8023237e05d4a3b804514ca46ac0374175a0a610c209dd85b0dc6647c25a90ff09be131c00d904521da172c0ba412982521b8c06b82912e8a07fcd03812f800607d2094da0701ae1b8c14897b5051a003c55b8129207a51dc99080f7a35603da094c6e301ae0a4455b878e824b5af4a3b8443113100d63b3800f806a02ac3bb8567003602f40718125340e000c09780ff0252115c00784e709da13dc09082670a7e04ec8aa842707ee3c4c1c38fd28277115c44081c515d20f8c01e90b8825304ec0558777006a04bc07d8125340e038c05e83412e8a1aec0eb83410dbe218c001801b01561bf419181f5025206fc24d849d1e260e1ca7a43238036054c0cb81e90f41075e27383411f921b7c4318003003602ac38981d702a207a46b182112d5e066424d841e83af07d49f381a9037e0704100849d1b4e0c8a09dc0ab0eee00d41df812f01f603fc0929a0701c61b7c05e8299122e0d04ba284e701aa1aec38983411f921b7c4318003015610d409d92d31b4e14e4a9788db09364f9a09dd43b042207a43ef412f81561ddc01a8341279d0496219833900664db201ac00f024e047c0558777003602f401a85392202000c092812f093a127c1f693770082525a097c12701a2047c00d80ab025e4dac09d83ed0936530c1c280c882770104a61412f800614e400d80ab07aa525c24d83ed0072530a092c00f0276047c6db40358276003c093812501a2035c08f84f709da139c05587770dbe159c00d80bd0eca)))) (q (q (ReplayFast.packedGroup 6 0x80411b86e882531b443698bff038e16aa07bc43300e24414bf8931a81a702d40ab94c3017a00dc094843301a6058c001800d01561bdc37e82a3058609ac082855704b61ba43b387650d06220424d80f684b7345412d8dee84d7003405e83430eaa08de3b388dd05f1058e05a8433025202d40018d93006e02f40ab8c7501a6058c1159727045a0b0cc28800b0b22041448e85572e320de46c74163854600da069c01b0352058c53d902503fa23dc35f972701a61ab20abc0b5025d04a646c86fd04d5043e37e8dbe816b681cbcc82c12f4636146d686fd046e36ba01bc01b006e159408780fb02521ca405a84a302ae0a1c00180e902025e6482281750dca526a143d659086502d6094800d021e03ec01b80bd086646f4b2c863504465324b8d8917016a60aa111c2e30982088c25989e1018228da094c03702520a0e3b382f882af40f4b21949a8253043cd038003001a03ec01b801b017a02ac34388dd0d0604a46c097b1074636da094c00d02521d14094800d063104a60878037340e000c00680fb017a237434183a2821f00dc00680bd015604a481e810f02ae681c001828328ee0be4143868307460c6618c80ab05c624bcb7287d50fb242d488383231f821c9c5144323944a52f451143198182067a15dc401051b009c81a4287827223720abc0370ece00dc19b812930b2055c4a9800282af00dc19b98590d0604a481e800d017a0a1c0ab834507ce60642194287886600dc055833730b21a0c094903d0066112c24d4157886600cc6db410f825240f401b800d0156088c14384330e520b84876810f0582086c48b8fc32bce00cc0ab844b0c76126c4408dfc850f00dc3b39a07000600342608129207a055ca3b89270e8a030422b8473084e28d2141c767006d04a601b87670251088e4f380c11479058e46c8a7b029702ec9e84129829604a400181f5037e483c01b800d017a088cb8d88d914f640940ab97270016237419e8201071d055e4f280c11475052e0948003241e00dc00680bd01561bf448b86f70e121d9c09c985105f21594a61826b2bce532c13a827309f60e8c3a28905230e0aea094c037340e03a47e18033020a59642ab9998806f00340558163340e04a401b81570272052a0abc03702c604a4d0382e1021e0b0410d414b91b20b04bcc403782c604a4d0380e901561ddc05e810101f646f4b2c97990d521a6c16482c100e21d64b518bbf10ee05d42008db91b5e36146da80371b7904a60b19a070dfa04a407d91bd2f320b04bd14129922e1bf40b180ab0eee04a40878ba50d36055a094c1630dfa1c24810814b340e245c19780bd05c60b04111826b207a43b4c0c844b14ee200c0948948844702ac0068138829702ac006813902c6245c37e80bd32f243b4c0c91bd029629dcc7b41638156003405e813902c640f411189170dee0a0ca64806f007a019cc0b8177284e2d2c6f54223a07a5c6c14141638156003409c8777017a0a3437e86ef1b5e0a0c21980032e360a7414381e90446058c4d0899b100a260a146c0ab001a04e4146850f00de22da146c0bd051a0a5487f8298851b003405581391b5e10cc0558777293602f400682830272245c37b828d03d206fca6499ab00de228413590af299609d49ff95bb09f65e54230428d81561ddc00681390d0e0a3218bd19d01410a360018dbb1b4236d43bd8c76850f08e43e64283924e03044a34281a9962962087d0ed017a131c2fc810f122d090ebd28dbe83cf266c4d08aed1305077648c829283af0b8c06096e5124d058e055828281ef37fc1ad8d90806b2684007c0c1127900360718035001e02f40069a0701ee245c32b86fd0dee03ec089814b0d3643b40abc4cf0705052e5d2810f0bf1044e8ab82c103fe18a207bc03505460034d038335001e038c01a8567017a1bf408980ff01f603dc8ff8fc909da052c0b182c90582055c3518219032e0a1c1214157a71a1ac4337815682c708440cb8ba482af0cd42b3801b05920b04c60890724f22aac743414b866a47fc276856700361aa434d938d042e086416482c1318205c493c864b1d0d03de08980fb01fe00d437e87090dee0034d038335001e038c2b380bd013e026408f80f70b3a0c5c27d83b102961e541c186a90d360b1410981750bd5052e05e87c5303a065c1f386a3042503de089811f0126027c01a87090dfa03ec07f910f0dee003c0c0800d340e038c2b3801b017a0b2416081ff040e15bc0a586a901ee13a4c60853f082e0c641c187c509323a246198f310bee3c7a0a5da0705920b0493c820703fe072c0d9809f052a159c00d82e30d6218d40ab864b1c6204947b583830296079c3db87b5220e1f541a9814f0f363ffc2ad41578d6202acc60948f13de130a089c0350dfa1bdc007800d340e0cd40718567003602f488e984729662ebc87e84ed09ee044c0ab869b02c60b2416081ff24f217bc71888ff3181058ed0383350426065cbcc41578d6213341039802822713dc37e86f7017a1aa435180f70426065c3ca40f780360b2416081cb03fe49e42f785ab02aa174c1c98397035500360718035001e02ac07b8917245e00840898947001e00d407b80ab01c6245c917802102261c2437e80fb01fe443c8d4809901260cec06b86f70866000c2b3801b017a058c708800d041a1ac422b819e82271c240718917245e) (q (ReplayFast.packedGroup 6 0x34055919711023caa221c00d09b110d619d843488730034aea4435801a1b8c386860922ca681c00180d701c6159c00d8131086a0a4c106817703fe027ca2d9142886b035c00686e30e1a1844071813122ca681c0018567299622cc12d82bd0d65108e13884ae8827035cbda8271001a1b8c3868a1707db00fca3343cb92be1e54006900c87473c14c6a8f0a872f1b8c3494393839e550c80c907c82ab05543b880ab1c310de635f961886cb1b8cad741558ee214348588155205e20c42db41558ee2143472483630c260d941bc85cb0d6e122c35781550e1a13e4c088197119e60743f0912f2162006c055895d040e081402e8843072602fc1cb996d05e20bdc5668ac50fd62af21cbd96d05e20bdc5694393a162006c0558a4686f31dc428686131c920d94386981d225e006c0558fbb206e3884005980f06ea189c58b89b5011218ca1bac97d12b90d96724912f015623dc867916f0b9e196c004895d1482073a1b1c61321b2173c33e435b8206669408443518d7e54ecb93433d8a1a436219ccf7704b235a2191c821001a5c2218dc00d0946142430590832935088e28493f8829b00346cb814d04450c6629486bd2a5d0b56006879683730034450810527a21494be481b92f2d0b4e0068800858703ec3a3429f801a3702143c2bd09f50a0e5668ac515b222c455e426b8ebe14a436f96551b161dba12dc60109f505760d0815c848f637c80c424383ca2f520edceaf03b63c1211dcf0d1e6e076c75b41cb9d5e0764658410782de041a0e3c0dd001a256400680dd02e61ffc0a081ad8aae04249d180e70a8105ce6dd8db103ca31da0b1d25b232240c2083d42f035d034e352869b2b2638c205acf0115ca32b2018c0dd006a0504069800d303a44d48768181020e41e401880b5257100c606e800d2656164c01898aa820f00d406e9527001644d40068231045e0c6c51080dd2a4e00ec876871d053d034e86786bf261a6074a66403581ba003401a855d12be189c3b9916c806b281c01a814101ba003406982d51eca1b14ab685bc81a7034c06e8035016a05042ab800d016e041c1b3882081a7037401a80b501a605042ab800d021204cc0ef94470216455426a9325233a03240508039083d034e01a8141140e60d406e80b50c4e05042a984a3001a106c20e94470a7e0b5436281ad2265032eb65910a816b14f429885370a560b4c8ee4071a022042201bc7291ec900d64af800d801a03741b180b506ae032c4f98035006e02dc160901f079500de00680cb06c60d94038800d05f600d400680cb13e60d8c05a835706ea03742ab9019150e10ac59484bd006e034a065c00d01ba0d8c05a835706ca032a069c0dd05f64302065c2e12ff2136c12140bd85c2086c26d84c6816b1dcc00640378ed65c4a01ac00d06c627d4006836306ca0374b2c82e114aa136cc0d80ca801b00340558139016a00d405e8037340e0b840748a5509b6034a065c0cb312d052e01d9526806f02f401b97fb006a343201bc0371b7d03c60a58a96806f02f401a80b5006e003405586fb0dde10cc0b1877701e25c9c1a186e91a2a375c11c8dc681e322840a9950902a2006c3c7902716d24f4499080f082c702d401a8037298610cc0a980bd02c6655c35f993e82c75c9c078cd0d0f9636ba05ec6fd016a03c401b815102a6000c0d08035017a36ec0b983b302c64e246dc4173817a36e405a803703422fe42d780b5006e065c6cc8037030215cc2ec940082c713141cd40f1816a00dc0d08197006a02f4d03981d05c203a406984db0396058c07885cb234a196a0b1c1631a36342c5f694031a2d058e2a68163048e36742a38c0282c72fec6cd94031b9103c66e78d1d048e382a069c1050aae600a01ac0b5006e02f4b5f803f006a136c98d97f9086644143d6802f0a12410201ac0b50eb65afc01b800d003602f401a88d101a629cc0d780f10aca058c37d86ef204e0be446e87551b021a0c10893250141058e3b380f1806a034c05a8037001a02f405587770dde433c2198a7311a25afc4308687035e433c01f8181003605cc438828f019201cc25e91fd076603c42c288271b7650ac6d040f19b52380c63e877b1be5034e01b80b50332034c10497a081a700dc0b8816f02da02d401a88d10b9e00fc006801b01a603c45cd87ee81e3006c05a803f006a173c468803702de05c4069803702da066400686ef1b665e848f886e881a703c439a4035816a00dc01a819914ee00dc05a80352d7e5fe40a981c7006e02d40cb800d003605b40b880d30476058c37499331736631211dc03702da00341418342838f02d4b5f97f90865058e6e38def0476375a01ac0b5006e00340558163340e607401a87771de2526c8ce932d048646740558777016a5afcbfc9a0703920afc3ad8037001a1bdc38481a1038e0864416823781ee02820e3c2072f4100d605a96bf02c65fe4d0382bf006e00343b39859040e00d40d097a0806b071c17c863b0069071e6e78e0b0476376a0b1c037016a054cb5f80d305f2003400d80bd0ece071c0b1946124f21cac43041c7854640a20b1c0b503d2084c006873a81ef158cca540d3803602f4055868711ba64cc3bb40b5806e02d406980f70dfa0a8c21991052f45055e0df8bfe81ef02f401b80b501a600340d8803901ee10cc00181f525861eb40d4826b277a) (ReplayFast.packedGroup 6 0x4020a6c09703d2111a095c097037e07a4095833b02ee0534c284177803603ec063840e8257006c04b81c10aaa03740b585092c0e388405e81fd040a080c0df84a303d20034712812b211a2acc2d585e102ee405c541953682ef02f404b81e901ba006c14780c704bd04ae04b81e901ba00343808587054609e418a831a823703ec22340f9801a046c80f8e52817b03e405e809700060374006812b321e056407181c523521c2ccb24159812e0374232412b81f202f4343809703d2000c06e800d2d9e1abc9a68205040e0804c8a974502271ba42d840f9817a025c0f48003001a29cc07c86af0d6e044c095814dae4e111a095c6f30402081404b80dd015604ac14980d708c104ae0068703244a1bcc22b8201040e29cc04b81e901ba02ac05d91af23521d1470f81390371044e04b8003001a03e49a681f481f31c0405ec0970382044c05e860901f22a5c04b81e9001a0b0c1ac40bd822602f404b81e90006006c00686af0d6e081c100866f08ae060c0d48ff3012e07a406e874501c64f3c09891a901f6139c21e4113817a025c0df81e90006037400681130d5e1adc1008457030606a422497090cda0fba089c0bd012e07040f4800301ba006c00686130c221824710871122ce4234089842d03fe0f2c0bb974508ae1d141ac8c9d314d044e04b81e9089102f604b8003001a081435786b30406184c9e98438812f02f404b80fb202e0b84006810194e61d1a04bc0bd05c200343cc80970e7902f604b8113340d025e08080bd05f6025c31881410aae0d840828a7323b60024b6c9019001a2e6414088fa820302f417d91db012e18c40a0855706c204145398355001a006c33c91b100125b6447d4097817a050400d800d06ae192c86d8097017a0bec8ed80092db2189c45695430f0d025e05e814106ae0bec2ab8627001a4b4404b8bbf17320e4a04bc0bd05f6476c00496d90282155c313800d012e2e6416c40f9803600345598509149902f600682fb203203e4080870f017a0944bc9410185f60d8415288e92cb103e6170888b05c204ac9f4810101f104ae17082fb2032003480b972723621afc05d8d3711e66614ce68b81049e2d7a07cc2e105f6406400693e9165203ec07c889306de18bc1959542817b47b405e411382b218d400682d30e1e04ac15f843305920b1c160801b03de1d841bf89bf33320c54080900f022607b4153915509aa3fc499983452a064e744764113801a0b4c387812b08661b8c1518113029907be0f785c92936192c169812b001a0b2416382c111fe0c9c3868a6d09d614fcc6099110cea12bc35a80fb2c1610fcbd0432785a604ac15f800d05920b1c16080ab09be138427393bb318219d435a843f02620c9a0f7c62705a610cc16082c924f20b1c00d800d0cb6388438681ef09c21354c5042d388660b0416492790036056431385bf0f82442a0acc12b05a610ca095c433058211e409581a30bad04ae006846505820b2493c843308a2645421982c7057e0034095813132ca056223cc46508660034817870f07fa0a9c272811288cb02ac230c139053d114600d800d0c4e172c876899f33c26044225d4611c424e5c2d54449801a39bcb8482c12209111e0068798887b00348a69688886b0034209c0fb1b810ff600685b686b30034b448a972e110c662aa800d03ea1b7cb2a80dd003600340558ea9061b04e46e041f581ba05ae00d800d158e14242aa8433061a0c64116834330fa159c1fe82a702d607a40fe81bf038206ac84f8d6306b261448e28a5f004505ae2aa850900060034905816b14e6644c1ac416b8aaa1424001920b003661448e2885927061bcc2b385550006006c09081f52d7a065c0b5821487fb0c3418c84330686159cc3e800d158e08b42aa85090006006c38a870f241a13e437086d3112e21240e0920b0f2a54bc08383592706471409183fd00450d6600d89c2863310cc2aa8509001a2b1c18c430d88661554284800d158e0c3418cc6e3244a1c54386952f005210cc00680ab14e604e46cb98152e790c360068f1508660c3418c82f8861b0c341ac8981061225ba1acc971061b0c3485d89a2861b02ac1718a69052e0c344b489da85ab0034b9382d50dd2259a18cc00d158e000c00d87810006003435786b7086615542848ac70946006c386860b30a213c407c8feb11de1cbc0a9900f1d461f7421e416b89de0c62014c029038a681c001870101ae1b8c071856700360034357816b0aaa5af418cc5e7109105ae3808003001a1abc37180e3246246a406b8123041a081c1499139152d00a60e287010dc600a4d03800302d60c6481e85cf2c86220c47a95090b320a7c37180d701c6003407f8447057b0be40c3cf331e721a2479d416b8006035c071896b01ae09dc09881ff0f2900a614a80d704c61afc13894cb0c5609cc1ac901f0016547c005953d01fe159c27d80e3001a0b8c0198003057a0ecc8cb990d030e00a474e8fb11f6616e47334029805239b470a8e6b0c1a1a243d44029832600a43ce87a30f4a1f440b585851d3e1a2475042bd8ace096c0c39993144e31bc3918309218e396c74b8f990db216d4bc4418797c6315460b8c1318a2314c3448186838b035c37180e30ace0034055870d0826681c0018435067604c422194cb11664c7c15e80eb084e112430c81c50b8a135a224c003084e))) (q (q (ReplayFast.packedGroup 6 0x34c167800314ca5b7c35e903881a7000c8678097017238640018031038e0d7c8a940b98006025c867855d0c4e171c32d81df288e201c2ab80b8817b000c70c40b98c4e45b42e380b907260cac6fa40bb8006433c2ae862722da171c32d8097097a12ec70c80030d5200c403b84248173189c8b687670725025e00190cf0aba189c2e3865b0aae45b470c86a903be511c40387670dde0e4c0e480b9012e38c205cc00301d21bf43c4855d0b321af435f822505b651240fe8f730f7a33ba058c00314a502ae00d85aa812f025c5ff96de812f05ec069408b89d6049203ac69d14ce125a024ce3713fa11ec52240478006379a019c367038d00b6309902f004f000c4af4025800616f2007c0031235003601c8222800b047424240038202000c06e800500060374170800301ba003404b9135017a3cf2002c097054a43b2001c435001a03fc0018f39023602ac07d803301fe04040978003004e40f4a8f8883005a009435f800f027a003475c8d530d2a3c847458eed00ea40741b9804701620012013c003001e0034045802d004e3ae434a80b9203900b60018049001e003460f8bf70fd200b481a408b8092003461a8151025e173c0d1800f001a009c75c80750172022c2008319073902e6006800f1d72000c3c1902d02b102ae07d803301fe04040978003001e00340cb903d054e220c131827304ee1ae40558ca519be31cc6688cc30c3a0acc05882210f7206da055c0fb006603fc080812f032e547c012903d0006003c0068eb91e721a5481a40338066681c08080f9020a03ec07c812b025e1bc42e2800300660124007800d01562a5c0789727203e02eca3b86ff0aaa61c400580b91bee066c90d8291333e053c5bd8b35164a0aec5e5414f8aaa003c00d8b1d042904be0068f3c8257003479e8033001a0414990983f2e4d04160068d5304723bb207dc105053e03ec05ec00d017a354a082c00d1b821b2400680fb0256041413984d8820b03ec07f810100061b24024800f001a041460f8bf717c6314c016903508021fa4a79925a820b03fc0808003001e00340828181207a3ae465d812f1e71041609580ff04c6003c00681051d72000c006814f0f4e1ebc0acccbb27de3ce20a7c04702c904ae07f8101054e06040d18197063203ec0018049001e00340a78c1f17ee2f8c629802d025640d492d87e8829f003c0068eb9001a32ec07d8105008e000c006802700ea053c200812b01163ec43c285d92819053e00186c9001a496c1bb412b880240d2082c00d1d1503fed0380338866040401996bf012d00ce019800d1aa500ce219803305c20402019c14f01d210cc05f8443058a00340078b9702b2159c64c85cb0256002c08280ff208a196c26a8401006643b4c0e80490c261c3c0cb8c6b186a02a4795410581d20414865855712b505660068dc105f619920a7c0970865053692b98be825f1a5414640498092046e0068cba8203003c0068c99025d0126024800f001a3264024800f025d0126024803b2a3e04ac06e8c63339e0ff2024c00f001a3ae40cc8181007604ac0018c63001a01247998e8b1e72176430e81010b5e046c321412baa4e025a024c687033200347458c631e66176403a81810156000c79c81870b5e01243478cf71e5611149ac849d08020ecc1ea87e31e41046e200840727e23caa080c00d0ef63c8207cc00d1dfd03060d099e8817b094c77f4097801e003479c8ae3197500a65d3875c801f025c0de8101018200a4b93800f017a034408d8435012e07a407c411b812e07a408d40bd812e07a4bda84468053040400780bd012e000c00680d72e8a081ca9a802905790306060809703d2003413e9105044d0306006809703d2003c4e5827c801f025c0f4800d001e104c13e400f801e053c0a6812b020202f4364800d02b21d7c060800d125a24fc1848f1482b31514060800d05c61c6439b885510ae441c3ed82f90ad624c4bf981d6829f04ac06080ab1271053609580c102020034055814d13f22804182821d1ea64e6cb938158829b025c06e81010256003c0a781e9029a27ec16a8159812e07a406e800d06264414288414d812e053c06081e9001a4e6c0a680bf01f6659c2a290ef10a21efc12e892a829f0304496400f8256003c080800d12fe26441828f14801f02f417c8101001e035cba28207029d003e007812a829f00340809535012e000c01481868263035c7df412b812e037405e815905f204ac0a740298dc6040404b80dd01c6035c09881ff237e0a44385802882b305dc04b80dd033e05640b58970833f1554080800d0dbe5d54b2a99ca829f025c06e814e82d7025c06e816b0dc6040407180d7139604c4c28814d03fe1c041a84177812e0374055899d020202f404b80dd02ee0be44c189a11336151423f819f24f6268a0cfc01b001a09ac6c0975482ef12ac05e809701ba0be4095c47f033d040604b80dd020204ac0f3814e825702f4181812b05f20b8c0bb833312fe1514b0e4177860604040d9817701560b8c4e9898d13923d0c10e9901109505de14b830305c6438c1818101052e02f417c82e3114a262a095c101017a025c0f48003001a10d4095817706b2170410282bc82ef025c0f4843504e2111a095c00d08465c22080c12b040a0034acb80970382037428486df24ca1c9411684a1012e07a4006814d01f6) (ReplayFast.packedGroup 6 0x143c06783810b2901d600d8c9f0a1e138c3b386df019e17dc326864f2af61a743238df517363edc29c820900e917de3b3934c8bdb0bb451745958a121d9c2ca85ed0e0629940fc96b91edd17b601887670b2a143c28495cd03f23e847d7886d09d60df43678ac48b2b143c3b380cf1946184c385840689d700c454682ed15a50dd672583751c41122e2aa810a875706f4245439180620a6218ec3ab1f290a96174961c848f00c415341d98b2a282a0e3c031128d06ce00d801100124c9416d40dd8a76042a01ac5290a7a0422019c5fd04b249c2018c03501ba00c41c880328283076475a41378832406407d403182820c7401881b3026e13aa0a0c1c7054a05020e3c1c7026e00ca11ac423016a093411a90cf1eb1000e00182468747000c1d145eb80062b9a2ebc0032b2906b600181ac8ba7000c9f2437980060de20edc00303b505ce001817286eb000c1ba4071800601c21adc00306b50436001810c8b83000c49045bd800624222dcc0033159045600181148b6b000c52d41df8006077a2d7c0030ed9167600187688697000c1a5459b8006166a2c9c00312d9162e001860e8b13000c5c24559800615622b8c003148115be00190388ad7000c501434f80060d3a0c8c0030321157600187fe83f7000c0fd455b800620f22a6c0031175151e00189a48a43000c475451d8006237a20ac00308291446001980a89e7000c33144f180064cba275c0032d211396001973889b7000c82b44d98006480226bc0031179133600194d083c3000c0f0435d80060d72165c0030595131e00192f8898b000c9b744c38006676a260c00310f112ee0018a4e86d3000c1b444b5800623f2257c00310890bfe00182fe895b000cb5844a18006475a24fc00322551266001955081e7000c0794495800648d2245c00322611216001913688f3000c6f444658006223a230c00310a5114600192c88893000c677444780066762221c00333ad10fe001996c887b000c63d443980063a4a21ac00331bd10ce0018e8c83ef000c0fb442d800635c2211c0033145104e00191ee881f000c815440780063d121fec00327450fbe00188108797000c89643938006344a1bfc00311890dde001888c86e3000cb49436f80063b7a0e9c00303a50dae0018da286cf000cc184361800660ba1afc0032f7d0d6600197c086af000c6474355800645d21a8c0032b190d1600192b88667000c89d432b80063942193c0032c8907ce00181f28637000ca234319800644f218ac00311850c4e00190f885f7000c66542eb800648fa171c00327310b86001933a85bf000c5d842dd800641ca16dc00316d90b660018b5685af000c41142d580063df2169c0031f090b460018f028593000c6f142c7800633e2162c0031e150b0e0018e4c8583000c5c142bf80063c0215ec0031ef10aee0018f488567000c6f042a1800635b214fc00316a50a460018b548213000c084410b8006042a081c003020507c600181f0851f000c16e428d80060b6a145c0031db90a060018f8684ef000c622426b80063c1a12fc0031cf909760018f0484ab000c748425380063322128c00317b5093e0018e4e8497000c6d8424380062ff211fc003195508ee0018c248473000c62e422d80060b7a112c00305ad088e0018be88443000c77741f980063e2a0f4c0031f1907960018f6683af000c62441b980063e4a0dbc0031bd905860018f7e8283000c1b5413383ca04cc653823f0482319c8678cb8826707940b089371972096463340bba3aa354a05ac0032aa900ce00180dd006203a405a891b0066071c0d998a3026603f40a090cf0006628c52b979d017505067dd8591237a00fc7dc80b7019253c45424133800603a4c0e810b1372155c2aa932120ae26d4044813304960934638413380060a8405d40b5800603740a09135257100c600180dd03ae07e401a84f3054a07a4099814f036606e40188221016a1dac0db41b983f206e2110c00301ba050489a85bd23b500d600180dd006a38620fcc2f705d62ab20fac0032d59075e0eb81f50006037401a981d00660bdc0dc8141006244d4aca86a9043641e444141b9800606e407c40358066037401a8119004d07d600190df03af000c0eb80dd219a26420ebc1c7026624f44c881f50ee64564168407f800601fc8ed41b98372075c81b916f0b2246c411d956d095a07e210ec003133e41543118625170a166c29f41f98006278c76041f58ed6276a0f4c00303d1066e0cd901a83df090c61741ed9e4a000c78281e5196107a60e3837083cf000c58441d7837245bc0e2c00314ae02ea0dcc0030012002c01f895d039e167c11895548233000c08c80771c6906de8ca955883670d7c0e3419f800603bc19a82dc82f70fdcac84177a83a28cc145416b800615720b2c3ab266105660018958829f000c787412f81ce5aba095c003025644446b5412b825634b411f8e38825709546ac4059875e13ec02c85ee824b000c0928e450496393a092c00304aa3d8208ec0030b15046e001928f257104160018c910c4e1f0c0018e190c9d0406001867303f252dc0808bc9000608643a78f0e8203000c0fc81fd121503fe33986b281f7000c4ae40f980063c22078c6e309f5034e2e085188177000c78640b9931e44bc82a40778006171c867855d288e077c313865b012e02ec05c8a6500ee)) (q (ReplayFast.packedGroup 6 0x125c08d915f244e441493c41978062184c0348197034260742de82f705e226820f9c03100d2065c0d0802b0cde19a430985cf0f66146435e81f30602607410285bd0ade20da0f9c0fb03f600ac034801b054601d40de8207037e08140f9809781c63c4a034c02b0cde184c00d867d00d2025c7f982290b9e0cf41054229835208043ca420b805619bc00d867d0c2601a404b8ff306c6143cce880fb0d6e19d410081af092e582c08d40978cfa184c04b8301119e08040d74097947e1e52034c031003600ac33786690cfa184c03a869d2eae3dd469784591b12146438a86bd0da201a404b865b023267442eb406989ce006c0b2815103d6082c0d780312c1601a42618013043f14741b4420b82a2082c106816f02da16a442181f282cb06a403ec20102d500ae309801b0d5e00acbab807d02aa0dd4a52407d8056006c30986af241a19f4bab8d5700fa15542848ac71fe62a14225862702d501f630986af0d6a00ac33e97571aae23e486c88f709c2059403e4161837a147203ec613242619f4357801b2dbe1af4532807d0d6a01d40b0815103d6125c0838069082a1e3c0f9809f2ba907ce01886e9068607ca0b2c1650cb505860d8924527d101f6bab850f21b100ae30986af0d6a0a8c0b0802b0e06006c271939709be1384284850d0a1e01f46f2821f0a5249e4293921304524414081826125da125a130c031027108a601886130d5e1ad40b0802b0e06006c271939709be1384284850d00fa379410f852924f219340de81b5045205ac2d681390205087e018801b0c261abc35a81610056138c9cb84df09c21424286807d0c9a087c07481b50399087e30986af0d6a0a8c0b0802b0a1e142403a84df09c2143438184e3272e01f4909801b1bca125c10f803102d6065c0a88213042a0d6c0918342843f00c40f584c32c1644140d5927903fe59ca03ec07d02cb155c20c864b02ea06cc2a68f5b1885058600d86dd0dc2392c718807d83ea263c05e402b8546184c35a86af00ea006c38693dd0056159c071976d02c2484c32388f9036a5c9caa181652dbe166403e821f0a7e0b34130809f08aa13dc1d68ffd01fa471401181510f31098635a92130d5e191c10f82cd2eda006c35786b524260b842b3868702d606840cb815124b608542d38d63024609841d98c051b3e383c6fd98091c0d0b860f581fd03565e5479a98fd092d0b3604981bf1fcd087e293821f03660ffa10fc52701c6159c21d84fb0242042203ec6130e1a1abc9ee802b2eda05843238075003606d4aa182a32e4e23e490986b5043e06fc0f5807d013e08640ce95d482d305a42ca407daeda038c2b38497010214fc16698fd00fa0862166c3812a05087e109819703e106d619a81bd101613620b0c0310c261abc04b816102eb00c42ab84c282c3184c357865b0c4e07d2015c02b036a00c430986af0e1a025c0aa93dd054601d447c816101d2087c5a0865b2dbe23d43138555150a28340ba421f806213f20b0c0310dd20d0c41b8160836b00c401586130d5e4f7438682a30d6a01d447c8165152e06d4003800b02a2036c0f881bd0dd20d0c0958039035607cc2b0801d092641220dac0310c261abc386802b02ca5b7c2cc93dd152e23e4323921305461ad403a801b2cc606d40cb816f02d606f40fe81bf0dd2008c0f985610aa200749a141f38062481a0dac031054601d400d81b52db2084cc3e82d9068506d601882a30c26006c0d581b50a461544813813905c24a2427d83cd00d106d60da90270a6207ca0dac0310c8e2da40f981b5003a644409c97ee836b5e540da41f3806215840e6c139021106d69a1947082cb184c357864724264f7400d8555158e16ac2258165075e05c427b84ef074e4d0c09e81ab23fa427c2ed413d8aaa006c9d396d916d2008c1b682148057184c35793dd0e1a060403a801b0d0e14a429a852f0a7a1af431196df0b561cbc22584ab0baa01640b2817105520e9c2ad81ab274e2a14b6c9213230208540f982cd209601cc09e802b186230646168c15184230a430f972f06e616cc10f91f2805707340da87b10efe00ac742903b1e5d00ae01585731d010736758802b1d5901d601886df0ece01d41a686130e1a1c54a5b81cd06a10e0607e8798869b00c41a69855054d0d3600d807524d219cc68441e98d3a03ea0f2c0e905b104ee018813b08ea20220dcc03105320a9c0f240758062137403a80cf03720d341788595242e07a21a6c0cf0ece1b7c8818380837317dc26e8075019e17e432f89d305e6137403a850f0a121d9c36f80cf09422634af7921531e60c0c0f2834d0e061f4c0dc87f90d9e46ea2fcc5f709ba01d428785090ece033c4668595131a274c250c4a10cd6125c0fc44a189424a2cb2e82d28bef00c426e807509c61d9c067946d0ce214e43948a2b08aa667c0db859585e6582226ed885006201d428785090ece033ca5b853d0e52137427ec13906310e06018838089bb00c40b48381827206da0b4c2f305ca05a455441e9827229aa0b4c03110da0bcc1728033154101d63b390a500e903fe018899c80eb00c4067850900ea05a427e80ff0c6a2684018899d00625a542598a8c820300c44ca40ff8062143c3b38687020203e4ce888cf05a6075ccc981810c2607a427288290c822af203ac76700ea0e0432780fe870300c400d807509ba) (ReplayFast.packedGroup 6 0x24c39f8777004204040f8c2f3036d024e4d781f102020e840498226843f00843f881f182021eec1258021820207c41148021061e0cbc10f82be804308a40f8824f135e09544d585450042269c498866108ce23048ab40218062008212ac135126108a61148100849f04040f281f102020be40498229935e089e9738972843f040417989ae841726ac2349747134d07c608081f1026a26ac0fb898506125f2c4d741f78f7604020f8c931130a224408041e587420be20e8ce43244d024e3718075003626ac4d7871b05e6074449885670662035c8ab88471352128c2aa85092d7a5d1c96580990126096c8519049076217844a48bff2302110c418985083a300c44d782f30e3626ac86184d3108e1b2414e89a9288225220b4c32f0655058612b8e2a82731dc401541138076009a069c0e92ae501f6015956d04e2167c03e81d10d36009a03ed56d0b32164413a80b7054600ac38486fd0e0e1b8c3b8801b009202ec0aa807d00462ffc01c80411c3e5b0c06981690bd6252203ec0310036001c8ce8a1f274a0e647e58c3f00fa04e414840bb80561aa4013407d80fa0b9417980ba822313049f440018502093c0008254817728c45538aad313e2a8203ec031027624142f68a3c80d306f40f840498c9e009a015c02b009201a4876800e80d302f4024c0310056006c034807d0c9e392c323864d009204442878f750e1a0a9c05d8f4f02261e6438b936b02d60584149818f83fe57520b0c03106760c32089c6bf0a3209ccccb40bb805601f4323801b0222392c024850f0e1a193448096430a3202ec0a74111809201f4326801b00d200ac08981110d3a51846978ac70c9e006c32686470cde146434e867502c24efc0f280310b1605a431e416182d606f41038205031e47ec0be4111822200ac00d806900fa193c72580490226193435a8161158e05ac0de81bf03ee063c10f8496831f00c415381b9031e082a10fc031004206dca64820b82d2034a0fbc0312a121584286801d067a08a421f82a72fee387c2c18946822300c4015801b00fa193c725804902261934a8486b502c21afc563904f277e590c004800b03ee0cf4114811083ef125c01881030042130c153821e82c301f4326801b02260124725864f0056379436a85550a124d9438a8161056e11941d581d78016407c3cc41618062006ca3b82a702f217bc1d78bff02ab06fc0b54113809201f4326801b0056044ca3081551bc9044e01880750056006c034807d0c9e392c024870d0a1a1dbc340870f0c9a1a1c491811304fa4efc1a8927904e6133c32f86750d3a11440b484eb01a60a0c3678c568227248cabb822704e209cc8c7895701a616c40b4830918de075a024c07d0c9a193c00d86110bfe379402485090da240848db93a4809300c403e86a71a5e006c2ff8de50d32184432780690056012438082a71246044ccf0951b099e082a089c22704e6463c0698169029d034e0188a39147a28d451b8a2f020211b4b954049805601a403e864f0c221a9c69785ff0c9a034c8b3811302c207ac024416186fe05ac005951b085a0ce41268d82822700c400d80e9097606f416c81b9053205acb73833881a701f40158a6501a605841d540d3803601f42ff8de50d4e34bc308864f00d200ac06996430093101cc53804881a729941bc8279209d01f6015807d03ee07040de81130bfe1c04069802702be546c13cc00b06d1065e81e8026822701a40fb88650d5d01f601581970226143403e4113832e1abc33a811300560b8413c83018062009c81e813906b10b8638780e305c2081c24282798c6e01f20cbc113003600ac30886090bfe1a840fb81c1037a06fc71085ab094e065c114827901c6027c24b83452a36009a13cc02b03ee06fc00d8609038238842ff85ab094e044c35081bd032e08a41308301004d08a62b0850d2eda007482541978062129c2ff8611005601d411485610a1a5db400e84910e220a9c0cb97f7043209e48a18007233a519c1c14229805601d4114803105c20a9c09c81972f460c062a3815e85c300c407191a9054d08a60f980e32352127c8f1951b04170d4493c41f3806204e41c941978062161cb1f417d80620c32089c6b303ee081c20f8069805601a403786110a1e01f4ce9802680fb00c42db40698c8e006c725802b00fa1a9c08987150a1201a2089c03100fa1a74353864d0036392c327802b022637940aa96df0e06155463f8c8b22e605f41534155806245944f58680822701f401586a7158e1934060801b1c9601bc28781130e1901f632686470036392c015807d0d325184563806901820554386800d04f90556563811394ca66ac3cc40698e1e2994ce9806880fb1ad4308802b00dd01a600d8f75233e4fa2015c1550c26006c015866f00ea01a4151869d1a5e065c6f28ac700fa06840ce801b02d6081c10281bd037e044c0718f132e8a00e4afb8798822700c4343811280fb07cc03e81aa83e7065c327869d0cea496c1f381f3041603fc17984508417496c01883e7041626a44ca94871361082e01885eb05e6266c4cb8437133107ce4e689bb138a10dc4d741978d3a19a405e85cb303a44d42eb865a82ab009c018802b00d20a8c0d081970a1a5db40aa80fb037a081c4fb843e832f01a430986b7003600ac33482a30cea07cc0cb815328c23884386850f33a2))))) (q (q (q (ReplayFast.packedGroup 6 0x121c010423d847a0b541618245057512ee0e0816a83d307a410a44a1817a263c0074195b3322002002c005032a608c616448f81d208b2203c0e3020600e416e434db10e0082188c30506220d321f4cf2f07723c7205cc0b901f10e3e0fe884c82bf15940af4017802e3cb21aac2db04b62ffa163c1430aae151c2ac42c5a0aa07d2149cf1707723c8a128c50920ee2ffa11cc2a92ad9088e11c8251014a088a11cc0a7015208e2129cc2b058e029c051825283cf14d4297853d2409073e1f48020831b11f412e415f8e5203a426a4037829e079c01b845102be05cc21f818d02d6172c0ac801b12a60bec9158b9b07fe63120c6c62700f6081c0e78203052505ce22b88a2806f10fc22880fb029e05cc2bd818d05f6080c21f80fb040e01ec01b98c483cf10fc22882c501f6079c0b9814f040e01ec2bd82fb006e080cc62418d81f6063421f41e7887e0b1407d818d829e07fc12f823b08a21aac03e818d03cd0b16ccc84510d52053a0afc41d0d4e1aa40af4293b0b20bea121c48f0041057e24784e5004104c63a682fa817312ec16240478486011c1dc82c880fb114435480f90d0e097c11d87a904d501be05c81ea805f309c65680a319e1007601385c708b1003603e801d02be0a4c081803933560d84006806f0aaa488409883fd209a00bc37797928527101c0af810300fa00e400d9865004e189cbab8e2116b60d8425042738cee11520e6c5250211057e03e81030072007412383610dc60034098c9ad0a62073203ec15f048e101c03e97a1040604c203ec15f2f420e3c03e97a1006a006c081840700f629dc6d982472bce1b8c27981bd02ee09cc53885471fb109ce6d28fd880fb01f4278835f09e606f203ed7a1020601f427e91bd06a901f603e815f2f42101c123807b03fe1b8ccd1829280fb057cbd08035003a040c8828da5080e09cc10398c500fa0bec7ec81771be1144e3b282930859142e35482fa89fb080c0b5415f82be13c6bd0838f8406101a0f9d8c505f5057e6d797a10036040c203807b071e2ffc0f983910a8e590c0af96e70dc655121c7c00700aa0e3c1c841f3880e36bc00e8391026207cc2ae81bc880f0dfc2a3816a813b006cbd08fed09361f3a00ec96309fa009c00e8551020600e404e850b09e2101c22c450b883a1ccc03744f1a46601ba04ec57f0a1601ba00ec96309fa05ac0738f4b013a144c278816b2f420284103801d29561162289c2032f4113c627e80270b7e05ac4b180e914ee387c08185912ada171c7a580cf02ee650a04ec55109fa009c003809d080f171c2e484f0813b258c27e853701d214f47a580e702d61584bd082031b66027410380270c4e006c710904b0eca142c2038bf88a23070471044fd8206151cb21904d0a8e15442e884f1a9220d6a275c6f9064513862b282fa89bf00dc17d44dd8dbe0bea267c6a50b7e18fa261c4e710b638fa260c25d04d60ed416844bb8d1209aa255c3e70bd600820b1c65d02c5128600689ac893f06f407d44978946654a22cc0272a9605aa031c06300410afe18482be88670bec0a743a5874a00821d8c1190c9d095631d82548603142c01041ddae9a00820c5c20702d501ae013806b207a546c08d406b81f6009c8c1912f22be081c9099219207a046ca4b9643007e3694296949b00d64134bb1858d060203ec10181ff013211641d8818b048e1c2437b81dc831706241448943031610cc77e873112a910162ab84a30a6614dc202934f063215ec95744919976232c0528cf6890b1ac4236c20701f500c6018883688cf00c451644658062170222cc0310a3d112e01896ce888700c42d242fd80620bf221bc031217510b601886e8884300c4a094177806205da20ac03119d5101e01889fe87ff00c4ccf43af806251021d0c03128410e660188a78872700c45674381806226621bcc03115a90db6018899a86d300c4566436380622b121a6c03113bd0d0e0188a3c867b00c44cb4339806225c218dc03113450c36018898285f700c43bb42e180622b7a16cc031141d0b5e0188a10854b00c4497428380620d0a08cc1190a5614dc298853d054e60740b580e923b90466c0e82a705ae0a9427886a505f6107405884210ece22b408c84c10dfa0a0c8ed8011264a0e1401083bb0ab616d2141c2d7054e1724322801b054a13c43b388ad0232130402087090dfa388435281df06361a6c5b2805905060a9445684c10082006c45f42d7b03a02f215bccf7014a3caa153d81d004d0a9618d802703be414a14cc50f25290a0e0598f6b05720e6a082c6a502090a062518405206109e60b985110ab909d601889a084b706fc07d425585ea03e20e6c0310a46159c0e6424f87ce0082114c1ff02d5089e2bd8c50843f0fcc105d27f004107de07d816b0203172c3294021804201d417c8021020225841058984820304040fb82970042033c4d58101135e151417a963084170084105821f310226aa10fc10103ee0c1410f82e52c39087e08081f70a2a144cbbc420b820207dc182821f041626ac50c85450549087e010821f019e26aa10fc101115207de0fb89728417033c01041f783ee008601089b083ef082c06781f71261082e06789af0dd604044d58c01130a573c32f89612e0620fc4d341f7877e1a1c105994d093a038c16b81f704b9024e103967b04b9008610f8031135e) (q (ReplayFast.packedGroup 6 0x14141cd4059808216342f78059074e2ffc1cd426b884e004400c83f72756145a0cbc197084d09061358f3104823b921dac3a70ab2073a1b5d32d09f50cde19b806a86cb2584035434980725ffa17fc33509290b560de806a8523027c17f424d895214cc29b83490045092e35385e315ad08261028794834717441cd40a597a602945f24173820619740acc04106b5029e05383ba821f0e9c01040f385ee0bc41b4407985f2073c23e8ce705a901be03c83b50a922fe4079806f1b7636643438dc10d561ea46dc407980de0a441da406f80f236f4079810f17f201bc82a815880df003403c82f916962d3408788dd00de370412583b52f42139437a8ce720ee0b1a037c2f900f2043c00683b508ae37040b9824d00de23740d186f90412538a126c0791b7a03cc0ac8bf8841309346d7415982b21524104435d80d6160c189c2ed04e90a463548dc0849700340798dc10e0a1c240d742099b4236649708c7680f303cc087800d076a5e8400d82090b961a7482c815103d637041078db306ba0a44287820f0d3a4164310844500f20c4c12591710d0a179c0e742918d3a375203cc36b00d601e414882ad169101e6222836500f200643034079a9961a7411880230d8a01e426a93e286cb532c009805700a608ac1b2958086bb5e8434e85cb20b205443108445003666741d985610aea0b1c2028e2120ed092e3a6875106ba4e84147420988da5e82079d7a1001a043c2d881ff0b9605640a8824b1b425e8402a801b041205c40b68db301e617da305c1ff01f518260c38884821f5e840b581ff001a36140d38dc10496095c0874607a6c60282301c4e709ee0f8a300c021049e06ac283925a8bff143c1f145f9b0420bea24cc303055a126403545f7855a01aa2eac3a9204e00821a1c2e505da0d0a2bfc551060215fa247c48f055e01aa2ddd02700d916c653b80fa8a93060400645239a4e1ac417c436b86d6147e112806a8493148c12444d385461d22259c55b05f1113e9e683a52a7a019c2278533204d037629380dc83b3050c0a381d90f29077624981dc861b40f4a3a964327490bfe1f9858685730f3427d429d8a9248f2113d12f05f10796030847d044e30aa0c6d02709f601b41e4407585f2156c2da406b8572261c2ab830d03ca16ec4b7898d031a0be403a899113260a7449680e3290e262c8d491bf00d6147c01842b99322063417c82b900ea264a15cc1e5131a0c34259892d2e22205485a84110a8616ec4b7887d0e36211c17990dd13165b5c36485550a1218d415c82ff143d12ce259829d93261c6c186830f03ca26342dd896f108e0bcc7da898b09a61b2414e83af128912ce18681e50b7625bc0c685b083cb063418681e5019e264a0c6c9910966033c2ea830d05e617e44c389930bee1c6cc26898921260fcc241865f089a06341d245f9861a264cd0885f7861a0c3c2eacf4b125912ce18682f30d0e16ec4b78433061a0bcc06785d5131a03e42a28f3f0965175631c8987061a0bcc37580cf131a1514b0e963106060a5414e8945207e17540ba45ed8206038c13045d5819e26342b2887d017e4d9c4c584a305be03145ff826102f63f5491444b3819e26342a286eb0aca0c3443e86870c6a12cc25185090aaa58cc99b890f2c624bf414a829d102a251485a903f2d562da416d92590ba912ce31a80cf131a12cc4c545eb8d0e10ca2eac02310b6554a2e0c67505f100c601880368b7b149429b810a8b7716ec17989908b7726342dd82f9052e58c42a289908b77264403a92e7132516de03a82f88b6b12242d9c3a507c516c6c2a82f88b5b358c01183a924cd169e2a195d68b4b128c12845958a1e0e940104593813e46a20c2c5bb03090a16142980c8b170fdc1664587874a113a195c2a3065501ae327806a89df13bcc8645738a6228522b7c59501fd125e2b08496822f051c08b449d8b260c8a17ec2fd004d0ca6194814e84bf384c12f445bad2e0ce20f3c52903cd05ee2ab817a869f22ac1a743eb8a86116a1aec32706b9007e00f887087670ecc24e439587660e521cdc3b3073500861f5802087c70f8c01043e587ca00821c5c38b00411226244802087a70f4c01043d587aa00821c2c38500410e1e1c3802087af0f5c01043cd879a00821e4c3c900410f1e1e38020878b0f14010455d8c2a00822adc6110041019603280208ab3181c0104389871200821c6c38d004115363018020879f0f3c01043dd87ba00821edc3db00410f861f0802087a30f4401043df87be00821ecc3d90041141e283802087530ea401043a7874e0082287c50f004114be07182dc8a571b9c38f451f80962aba28ac1430ccd0e3e0a2838e85eb0bd401b44fd837a08b216ac2d5189d13ce29c853b01020a3a278c4e92b0d139630b80208927124c010448d8c6a009a1f3c48d0041029e0538bdd014a2faa053c0a70152317a1ddccfd199e028c62543b781b20b6a150c1c101f50926298810a824b04941db8d3104920a821dbc1251ac90b2ebc982cb2631055e0ab82da8397072c12e43b597f236dc0548c7685270f9c01083b7076a0a4c61543b5876a0eec61443b787ce0edc0104487af4e0a0a1abc03903fa013c2b780b706ad0fa61f48c30876f3c8c61683b71e3107be0f7803685cf1074b3142d59f4e0ee47d042c385ce00da0edc1db1e490aee7ed8020848b) (ReplayFast.packedGroup 6 0x52603586a905ca112209dc16b007e000c059852e8103002400180d501ae02cc040811f0b42101c01f8a77004e003431381ab034e112cbdc40818012020400180d7016613e427b84ed09ce038c2b3812d01fa14fc119813b028e053caea8eed1e2a00e41558f3500d612840e1413b81c604b407e81471e960024040800301aa13e427b84ed09ce159c09d80392ffe3cd40df8149004e133cccc84310d52180a0a4c0390006035403384f909ce06840d290cf0e2504ee20f987509361aa43558027039e00fcc0e82cd1e69002600180d7016613e427b84ed09ce038c2b38557001205247a5811d023e06746b18041007e00e409d95d4833b05ec119812e8013000c27c84f709da139c0048371023a047c0a780772baa3bb478a803905563cd40e4806a80ef098c28f4009800613e427b84ed09ce038c2b38009025a04d443f807700823cd40bd812f0c5e162c08c82fb0e9a1d8c0658027237a17441c740cb8b92195203bc0e3001204b409a85570006035c27c84f709da139c2b381c502f604bc94391f70c5e1aa428583b302be1d342c5876300ee032c32a8713039e067432c41c581c60024096887f026a155c00180d709f213dc27684e71ac600fc01c813b804e159c20f86a90832135428583b30e9a04ec0e78e3f0ec5059e1568c40827710941d981d08267050c47087948013000c08f811c80075d147df80fd001202e401c804b2a7a04cc0d0816b004e07142d086a9016e027c09d864f0762000c212413b817200e4ba2953d237e5d1405c804b026600e4a9e81a102d6168405b80090dfa071411e8687033a08a40c097ff2e1e089409d825f048217642c288270f4a059c1bb826900d60a2c17882fe844b02e4ba28133038a012c7df80392a7a068400480270d521a1c0ce82292ffe038c0588001050e0d720e2c2f92e8a02e401c953d02660684114804b2ffe0024b8780e30ace05ac03d85a1095202dc28786f709f60f34103822506ba0e8a099c229038a04ca114d7450172012c01c97ff09ca54f20e2d745017200e4a9e8199045104ceba2809f04ca116c16096e701725d1401c953d00120bac3548313063a173c099823501f104ce144813303890c4e7df80b92e8a00e4160800904ca0bac35480fb00965ffc121808101c603f42b3875b0a7e18bc1ef831309f6050c71042eb81725d1401c82eb00110c4e13280b92e8a00e4160804b2ffe00241e682eb890a1a6cb6c821284cb116c16096e701725d1401c804b2ffe0024b8780e305f260ac00c84a90626143c17584f5074a0894035871305f64c346d3820705124f141b382650696024c788434b88d611fc53f42eb82860baa189c039079a0f7c0a1801909520bae26e8f3485835d1405c8039035254f2146c6ef062502e616080b900125c3cba2828d031607cc17d872906b90a3622d96e701c65c3c00480b905824c941ae8225844a0a3426f82fe858302e47df80e305ca01ac16082f1050d0b067df80b905ca01ac071827505ee0a1e00d80fd0b5206f41d5872b0a420baa115c5670a1e16a40de85350e56118c07d420d8ab612242ca41d189ca073a0c2c2fb0a1e3f8205cc45b00125c3cba280e3058211442b3809f03a2061437b870909f608341d983c501710836992801b0d52065407d8027030207fc01f96e714e2091a05cc451093602e4200820d0695074638286f5263e0a1a0c2c451088e065424d80b908661d3410384d501f502e622882f9030a02e436f850a832b1aa4305807c830b00dc00d849b0766143c21998c530f21c941e283a703a1002607197451f7e03f42c68009001600fc0c2822b0b0600ac0ca81bc8b071634118c03f02d508ae2b38597029e08ac2c1853f0462167cbbd4597affa053c2c1c4e100d5098e2cb8eca830b163401c803f00165d14071818502d508ae03594cb0b0506161b88567004e02f4328814f040e06f40ff867900d613843d688ad0456532c13184d50aa606122c6d7450b6201ac1b885e30b1a08922f1c1bd001e44d405e45b1829e3c541b882ab1dda163605b885886e305240a3832700d60dc42c68597855a0aac75f458d8292051c193806b1d960dc22c1cbab05562ed22acccd11cb63e6c9ba8f988aa732ec0548c3489c33c541558eec897321fc42c449785fe01aa22dc0e3018a031c00d8e0c863b054c01343138dee5e4a172c2e506250bf600d84a317fe094403186f7035d05ce25c858d032e160c1d884b70b2e0bf448a82f9070a031c2a981731e96033c07a84970e32138482781a108a2134c20f845b063a02342ac831b05e6276a2acc6db23d6382449a44e1832e160c1d880cf0972154c0b980f5092e685c2b085970b1a195425b801b09c21b84251855917fd12fe813841e85fb065c2c183b10dc2165c2c686550972031c2a98599003617845d98707209e12fc0b980cf200603d424b9a1705fa216c270c1c302d512fe0cb858307621b8425184b7018e166400d859717660e1427085bb263e106c2d8803504c2047c25f45b19d4603d46db4583897260d20c2cfaf1d36313c7d681851cc912e625e91f70036154c212852d17fe128c37084b90ab3409c28bc5a5083d065e2cc858d032e1b542a99277084e12f40854197884e145c2cc81970036165c5d94517804e60740cb81510b2e163414c8915034211b607d8523080b081c20f43bb8602))) (q (ReplayFast.packedGroup 6 0x40c04f826083cb000c13041dd805e11e20ebc10d005e11e467341c584c20422086c1730b921074b418395021a15ecb4185510082456c0179683072a141402081d72041069e2f981e482b305640814173805e009a0abc3f1091a103204ec0270b921162041c481008734d417c402f8086002481e921b02ae00bc00493f70286010c2e8891d24b65a0c81e82810106027209ecb6914090276097813d03ba027403182de827b4f8ca958215042e05bc0b68b69045e0c54823408382ae00bc00493f70286010c2e8891d24b604bcb41903d038a04b40b98b6905b6008c0f480830a7204f49f881a6827b141c20f8199027a1a6c24841e9897209820b9c16f02e607a40eec85904c1071616f806300dd069e354826102c706ccaea41578012055c021921b2079055e0ab802f0086174448e800924b65a0c283903d0502058c00485d100862474b41877103b905ce1d4806302de18020b1c56127ee050c9f1904716d203d40b781071f7a0854379907682af002492d85d100865a0c2b08507123a40f40a184cd05be040c0b1858100c61e7cbd0805505f904be00980c505b500be097800924b6174402196830a0e247481e814301f6055c00880130752069c17c8173038a5e8420f8b030f3e15ec0c382012cfe033c3b78717037a081401741c58ac2002492d85d100865a0c28382810286144483b41738022004c0b941a78aba00842498173834e01bc13081b30b59055e07d800924b61744021891d0286055a097c00924b617440219683123a40f40a1806306a9002681e80430ba2050c097800902060d14071817300c60144026826107360714801417382e608f420e841e847b00241a280e3020609840b98103068a14ec9d781978af65752017c443005d05ce004834501c60924081812f0ba2010c81e82810286015413083bb20ee05cc1cd90210de21bcc0d7417387ce49dc05cc6491c41002609785d10086467425b80b90012107400982dd00de050c2b980fb02861442004c12f017246741c2800905f211f46db40b981ea04bc8ce8385096e002400885d1008624741408143025a02e409a8d6308b6048c0b98417076614fc1d69665032e13ea0b9c12f233a12dc25e85d1207a0a040a1817307ea388425f4173a75e192420f81a50182245205cc00905f204bc8ce838508fa04b407a84b7097a1744021891d207a0a040a18261017215f40b9823d04b60894120425b825e1744140814307ea3884120d077083d08f60a181a501824aa411283f5122908969d782630a7d02e6130812d01ea04bc8ce84b700120be42e88043123a40f41408143083a105c2bd853f017206949548187032f1b0411240b9828603ec31795d520ee1b045d381bd3309002609780b9233a00241c240b9a25e05d2004c5d100860e6c32780fb225e04bc0098009094a02e40d982608173193c07d84a500dd002625b864f01f6460c0978013008617440a1800905ba5e842888572801312dc07d912f00221744021891d0502050c07a80b900a20134096826109f600240ad83f51c41056e27d853f059e1d5c04040b9a25e1744021891d0502050c20f8417025a098421f8d6301720b3c1ae412f8ba2010c48e814305b6056c1cd8bff025e193c12d412f8086174448e814305b6056c1cd84b717fe0b1c0cb97ff04d607ac097864905f206cc13085610afa11f4228817313e20d720d9c11f04bd065e0a180430ba2247416d815b07362ffc20e825a830b0d0417d415b858e010c2e8891d02860b6c5b48281070a5d8c0cb815b07ce105c1e283d504c2061412f95d482b7010c2e8891d02860b6c1c29763032e08f432482410366056a131c6c11c85056e02185d1123a050c16d82c7070a5d8c20f825f0142056c2ca425f824602e2120c385207a17441408143034a0f641e480c1048104b62b3812c8483388486c83a109f508f602185d1123a050c16d83852ec640f414093af0a5a0fd411e83c91c420f6427d423d89ca11b20cbc3852dce1744021891d207a050c32782430aba03ec35b8523275e065c828862d0a5a388436382990dfa08042e681ae846b41dcaea4197832e10a41fa80aa8467122417c42318a3a01aa114c59d00d508967f585e50b5507462a685aa839317cc0308c3904ee0abc60d41c5882638820e1c713078e13ea0d3c5ed021506761e084cb078504b62b0826081031b04cc240778ae60b72001c00309ee01dc7a5809500d605240d3808106de10d4ac182fa8103069c0718149025a03f4040814700ee000c06b80b309ee13b42b382331f0640246b1803f056a164422c819d004d069e04a806b0102051c00184f909ee13b427381a703923cd20d3c149007257520a4c09f00ed025603b809f0006035c09882a9220a0252098c077000613dc27680e3025a03f409d80811e9613e427381470ace009c01f8f3515d23f8c80486a3026104ee040814700ee000c06a84f7013e04ec0a495d5033b1a6c3548452829300e4bff848915d104ee00180770102027c0a38f4b20aa64f417d80bd2baa06fc01c8d62812b13840a7408180ee000c00d80950462358a03bc0810012000c05984f909ee13b427380e30ace006c0b5803f1e6a01dc09d811f05b904ee0b580fb0b9662bc8234077810205ac07d803f0036002400180d709f213dc27684e70ace04ec08f8a7d09e644140a48077029d) (q (ReplayFast.packedGroup 6 0x1f40279585028a020a06ac0bb03ae01640c08299013a00bc25d81451c42035402785ab02fe129c27d815510b5035627b84e90319027605d806d00b200bc0b88e1e8107445405981c080fb00bc254911502d501b604e80bb03ae00bc25d801b00da128c253839b03a101b601780590176075c04e806d01d6463c37c94290976006c710816b037e01f41cd985104a2107a03ec0bb03ae027406a801b005e12ec075805900fa01b48c7854d0ab60e1417d8083040103ae05d81d700b20274036802f0976006c710829903020f6c9ef84a30b762dd43838b9880db00bc0b58181017607fc20f804f00da0f6a06ac09d0176075c14c8059030200bc25d93c9073a5a0c251854d0ab603540a28e210b561b4408f870715022e64075411f828a060401794350386055426140d5813a02ec0eb839d279201640179429231e1bd437c801b30a2055428b409d80b202ec017803d008205dc8c78fd909d501f602c80bb03ae00bc25d807d004e05ac0de809d070e04e4329409d81aa027444d839481ab14340c0912f30de2b5c38386f90b3212b203ec50d017600bc25d81d700b2060400d8e21019e158406a9683073605ac897986f094606fc56b86f90bbe130c6b1885b224a01f483b932c81ab0f1c286802f097602ec0eb80590302006c71085610a9a16ac25384fb07b6033c0b581bf037a3cd4261885b050610b473f407d843208540df81bd10b60a0a02cc0bb02560164021c6b50085016601784bb0176075c0ac80d52d3a084c0df812b0a460164045811f230201ac10c81ab0c9e01f410b850f0a120e5203ec04129fa247409781fd094a01f210bc02f09763884035824920ee070401e824080b33884045856504026314c58805906a106ae17c83a30a4601ac10c969d03ae07f41a181ab007a012c9f6839b05f60f24c8580a083fb14241a181a903561bf402590b68383247416d412b82b203548c0812b01760f6c228806b09ca0d0a095c02f004e047c0ac80d52302084c0df82190176075c095839527be0e6c0e0864f008213d42f082f915ae0d443b2847d065a10b4788412b8176075c0ac80d50432084c0df811f03fa00bc8c0969d0976155410b823d04920d44810810b0a76096c050844d09ee13d42f085190a2604aa12dc05314bd08f62518bff00a6015c0968e2109f5085e16f804b00dd07f627183d7038212dc0a4810283830e541cd91cf000e02820a4c50504c1047e0ac80d5230201ac10c969d005e12ec2b3814901c6040c08f81c1068a02ec0eb810b0aaa0e5428741c1868a02ec0eb802f09160e741ca803d004e11442de8653038206ac1a141c1817611440178027263e0f1c3528de509f61b0c27040d582b202ec01784bb03820554041821703fa128c0eb803d2d06141c1e4801b01a9085e2aa84a301c600bc0aa8567017604740b5801b068a04840918027083e2ffc25b841b00a2056a0e0c159042e020e01784bb03fa00bc0b581470176075c01e93df123a0e6c1ce852301160f641e4864f010615847108573038213ea041c523007a075c0418e2105f615cc2b2874f20a5085e0fe803d0aaa00bc0aa84bb003604bc011801b0176075c10b82259c424aa210bc051009a02ec0eb801b013214c444b42039c4215ca0fec0bb005e05ac0c9c203083d056601780bb02ee064c0ac4177807a05c60b581ff083d05660bb81450176075c017891d02d607fc0ac82db009e107a0acc02f02d607fc01380bb03ae24740aa814503fa05c40b78bff00462da4126839b29fa0564059841b014e04b41e483d9044a13ea0fec02f02d607fc05d9459014d064e0fe816a82ef0c0c0bb80bb005e038c0018345004e05ac08581ff0aaa4fb420f417782ee05e40b889430622064c03541778606051405d81d7005e12ec100817702da01a42164177860605dc5b285a884032e9c2fa41d78b92170c291419392c2064a0e2ca77042d03c62e481e881b30364078418f8ace063c08a81d70dee071427d41d785960c8a08ac4a92da6032408a41c581c60706bb1810a831f159c29282fb0dbe3cd427d80192ec60436117838282131884b9940998aaa071202ec55501c604240d9810a800b04341e983c507aa0f44017823d028e07040df800508f201740ff81730b920b9ca7e81e9042e001c1248099013e047c24d84fb0d520dd204cc0a10912194a02ec02f08f20014086805d05ce009a02ec3d5071a009caea86a908b1001608683850132126c01783d107aa0f4c002823d037e06f41c58201028e0f140c781ab0aaa075c097810b1fda1c5c02e418f821a0e1404c849b005e0f541e98005047a06f41c58201028e0f140ff81fd08aa3f8c29c826103e6370204cc10d070a0e2c1c4823d000a0f4c1e283d5005e1a1c0e081bf037a08040a38555004e04bc3548023031e3edcaea95410132080c0bb8558848306ac1a1807c840308040d582410d3a009a120c06b09361a0c1a1843281ab388479a405da21e2ffc02e80d501b2098412383ca847b00bc0b541938616119a002c02f021a0f4c1ea80051c3d063e0c7816a800b00bc08683d507a60f141e881932862001413f8181048d064e5c78b5d03262c7a10bc1ab001907a625193230b7907767e497de817700bc23c80270b92116401780ba83af14ec0728a4a821b04340ee987503ae00bc01385c90d525a0c01e80412baa) (ReplayFast.packedGroup 6 0x1a9417c40d3851e01aa05cc22d00d50206074806a80ff1a1c17d4057865e01aa029c33500d500c6198806a805315949ea4015802a3884813401980fe006401880bb0036104c014857b0aea0c641ac81030ca204c2014c03100fe0f9c00c93cd0826006c241912f0ac22e5c6e08577005203ec0b58651007606940d097ff00fa041c5d385e520b900a603f83e700324f3401884831b8215dc5cb8413003644bc2b08029004e07ec0d2815300fa182410285e5270100a601881bd00fe00646e08577172e104c00d84190ca2014c040853d0051014e01880bb00fe006400d8413172e06f42ab842b066602042c080f501ca14f40f58e2100a616645cb856120f61e62029c07f07ce120c7a5801900a64f340188b970ac2409c2ab8581082644bc342979509f6036c02b91c081030f9c2b08319068a13542bb803900fa2e9c0404053809646b4bff401980fe44bc17c8f4b09060f9c00c805322f6249c0e3894d309a033c4ab4073848e0e44611806132c2071c4aa92e71285015ea9b827b09aa03d49f4405380fe3d2c24185610aae00c405d857b0aea0c641ac83fd099a14dc3288649008a0d7421e40458142412c00a8e20804b27141748380803301fc7a584830ac2155c01880bb003600642bd857506b213341b086510c92388482597a08033006c00c807f1e96120c2b08031004e05ac32886491c420094aea807b0b4a0c5a012c0310032009c32486511c4201fc28680cf090644bc2b08557017616f402282db065a05bcaa0907708ca45c410c401980fe15842ab80310176050c029857b0aee006408d85bd0ca21924012815105b6388411a4025806202ec00c811b03d6194403f85bd004a014c2bd85771e96120c1f3912f0ac2155c0398ad70496015c2cc85e12a5e459c1bf8247000e09ecad64073806202ec00c811b0c9219440a18e2122c201ac0f5802500fe014c2bd8577225e0be47a5848307ce155cc31870d000e132405081c9068610fa00cc07f00a615ec2bb84830ac200c405d8019292e489c29983f500e617141f6803f0286388438896431bee2ecc28c86d12ec6467406a4073803203ec029807f0af644bc17c8865030d006601f8019209d015e98f8ad6803301fc7a5848300ae004c00c80a100fe065c029405780fe158402980f500621d6c26a818103d61924328803f0af615dc0a183e701760324a4886bd1c86033c88c8bb31c42134c5318a7507de5754128820f00e60fa4acc8c2d1d0a40ec7584053828601fc01880bb06320d64081854716d2194432497a100a6015c8ce8e21200501fe03f801b01720034075806e817305d4077807f04860984096800302420ffc09b83df079a056c5cb803100fe006c069817504c204b4001812107fe04dc1ef83cd09f603ec32880b882b70bec3a9875b09f504deaea8243030904c601c820281df05ac069c01b00fe00c405d80d306b206b400680eb09ca0712075c0630321034e0ba807f0486155c130812d01ea000c09083ff0682081406982fb2baa0f8430440d38832034c1a0850a81a757541ef83cd172e056a03fc557006202ec03f83b307e610ac32880eb04c2038c1a280030246034c01c97ff002a0eb4077850b2cca0cd4009801100d6045c2c997df065103be1f9984904e6129c7c140eb81a600c42ab80bb00fe0ecc1f9842b020600e4bff83ad009611546e086830a15034e0378557006202ec03f83b307e610ac13080e3068a000c09180d30a161d3c3aa97b681a709840718163068901fe03f80310176193c130835880ff00c405d864f0236009c01f915f00d6006c1ac949707ea14b42ab92870006358c091807f05ca10fa03fc64f004e00fc00d93cd2ffe0c7402880ea8063155c018807f01a60c6408580ef023210ac09b8261066a000a077c0ef0062009c2ab80d3021600fc03f800f05f60ecc1f9993d085602640d140ef8062155c069810b063201fc007824305f609841a0800281a700c401380fb0aae034a03fc031004e03ec2ab807f01a714ec07380e93362449a03fc031063215ec007403181de155c00d817701a615ec4b183fd0062039c03f8191095e254ca1740d381de05dc28586df0aca03bc2ab80d302d6077c0af84af00fe4774875802504c21d3c09840d38dbe41e4915801b0b96087482a8fcd1626038c069806b04c213120bbc2c5017903be20e912f04861aa435380bd03ea3ccc0d6959900765ffc1308011009603bc8ed41739e4230d41dc8f3282e3193c09740cba216032c1274141828232da0b3c0b120aa072a077c33501de649c78941598a4a14cc212414586020f92097c173084d04ae213901b03c1047e2f48f3281d7225c8ce40d59c4218145d984e524f2231cce340ab854e109a04ec6a52d9604640b9408b802a00f4112839a8107155c3248b1480fb409cbff405984c236da027c57100d50136615816704a5012605d802f00b201b4024803d02ee387a024c0bb00da01640eb802f0532027402685610aca09b4a13801b009e010c37e82fb00920e740aa90b6809b02ec03681d7005e12ec03e804d0036022a026c0bb005e12ec02681d700363882026c04d00b202ec04e81d7053206040c6404d805e01b402c807d0306027405d81d70532060425d84f709f201342f78247015609ec0b5852b043101f605d809d03ae016401780d50b3205e40b581810532)))) (q (q (ReplayFast.packedGroup 6 0x107a04ec01900da0134041856102b202e42eb404d805a05f405b804d015201b4024802d003209842ab84b50849013605b807f0dbe0154016806d00120064079867f0d0609842ab817506ca12d418c93af084a14dc328802f0082062c14c80cb013a029c0e28499009a310405240cb808201b4017802d0012032ca4e902702ca0a8c1b540f380da006402498cf0ec902de036801902e100b603680f3009200bc016811d1e9602dc05483fb041103ce016806d0032109c1fd8f4b00fe0d0409d85d6805b01b4016802f01e60064004811e81e70064004806d005a010c0a1802f084e1944754817105220b9c2cc806d005a076c00c802f319e067c2eb8239065100b6036802d1e96162c07181752baa00e4079811702d503ce00480190085032e9e683d91359007e00f94c1004502de0f2817481531d5403f406d816e02a408c8009003201b417b84c080db006c00c80a90232002414980b7044e143c1f1805105ee175c0c8806d089102de054822713a6006405480b708f6032c2e0821e819702dc23489c4816f006465880190152046400482930b5e052c21340ab801200642ff40a9801200640558167015205ac2dc82690d1a05041d140a9803202ac0b3847f08fa11ac1168557015200240e482870c4e172406581d723ee633c2eb83f3026e0b1401c80b7030606a402882f9149102ae00c80aa8153002400c810502ce03cc0b585b904d2172c3468cb702ba02a461840f38032155c082816708fa11ac1168009050e189c2e480cb03ae47dcc6785d70c0600e41f984b5026e02dc0098051041e0be413040b78036002400c8023016e03cc12480db0745041600c812b03da009c07d81a103a5035679e814f0e623ce205ec155004502e601c801500cd02761118252805b038c08e814906890026004802d003234ba016c02d0012027400c8f2b08fa154c1ed8dc10bae01b60a48260805b002400c82b719750026016809d017216fc00481b303be092c00c816b042a066c952402d813a015405c80090366166c01640558ac2159403f402d817202742df800903ce06cc12586350aae00b42f88019037e05ec0718055043e11f40b340558142012c02a8213058600dc18182ef05b20da423591c731ad002605c85bf0aae0064041801b1c4201b40b58009234e47dc0ac98cf084a175c18c91550a5a1c1406a841f0292412a036c1050032155c05e8425080a01b2082c0190aae02f4212837b017218d404e85f100be0f6c23e819d0fda20e4348865f009102f604e80b90b7e006c00c80831c4214cc296853907ee0fcc25a80dd017a1c1406ac0391c4201f400a83cf17fe67b205ec019083e064c103814903e615e482540b9803204bc016801901f604dc9d7409d805a02740c68019056a04141fd91f704ee07d2016c0b9003205c405c80bd01aa00b205ec081017a04cc007418d8032003c0b84105820a0fea099d135068902e605c85dd03d604cc0d2847d003207bc2b183f30cf60e9498e815b031a020419981a283df04cc0f580b904fe177400c808301b502e60f581330032012421380b902d507ae09982d483b7006401781eb084d04ce0d28133036611f400c8427070a4f7c0e9c01903de107c0548207196a1a2c65b4133826603ec2df8219045a166c2c482aa834b00640d28b8d17160bec0e981db0286171410c822d05550bee0d2801903da06ce2df82868357014c00141a585f602e403441498246000a05cc1ab0aae06940408019028607ac004803f084a0564c6791f70a5a034c05c8c63016e107c0118285036641dc0a496e685f70064213802f05aa1e5217cc30107c50bae1d481ce85cf1a1c82e417182e20be2065c6870195059e3438166813b027417c418f8d0e063a171c68719cd0b763439424859f1a1ccce406b893e01aa09cc13905f1083610682f882671a1c09942cb8d0e126a0f9c68703e50b1e34385f8858b0d5c03542c189fa01aa15ac3b105f101e63438078832b065417c422b85f208ac03542af8b6a0be200ec68700390aa6154848683cf1a1c0f342ad855215ba155c69f00d50a9e343845883ef1a1c0fb428f86ea0be208cc11905f105a60b4806a85170eac035406980d201aa015c02b05f106d603581b505f104063438100805b00b417c419f833e01aa082c10505f10a261cb806a850f1a1c4df428393d20be2140c68709dd09fe2b5806a84f70d3c035427785521502139c8e500d509b629082f884d71a1c18f42698d0e254a132c4d900d5098e343999884bf468c035425ba15201aa128d84700d5092e34390588493131c0354243ae0601aa120c49500d508f617c851500d508d6230806a845b1a1c9154225855210da10ec2a9082908663439078842f0aa445a420f9caa01aa102c6873259080e343840e8403429403541ff87fa01aa0fec3ef00d5078634394f883bf1a1c88541d78d0e44ca0e8c687208d072634390548387248c03541c1b10a0be20dfc687239506f61af806a835b1a1cbdc41ab94d601aa0d2d15b00d5068e626806a832f452c035418d864e01aa0c3d58305f10616343933682ff1a1c95141798d0e54aa0bbc6871fed058e2d4806a82bf4fac035415b85c601aa0a8d15700d504de154901882631cb4035412d8e5601aa08dc72900d5041e32382f881df1aac17c40eb8d520be2074c61305f1036e343868481ab) (q (ReplayFast.packedGroup 6 0x2401581c700c202ac19e8475027209d419f80bd0e7e02442b3803710ea01cc615836d01ae1b8c05d98750946155428496bd28e6526c07b966b075a10ec06380c5025204f2018c00908ea0c82015c02b017a0244018801b006646fc08282e5089236dc09182bd06120892019c009005600c4055847508f611a405289b2806300240558091003e11d423d846913660e94141402b806200cc036802b01d6044a015c033006200ac119806d008a0374bff80510096061a022c009006200cc03680eb004e4fc40158233219e526c02240338066045c0fd40338122038c074802b046600c42b380bb00660174293801b2ffe004400980a680bb042c01c8045a33a5ffa019c01b09461554284949b213e01f436986ef051d00c60158233012200dc05d809d00de00c401980450aaa51cc0908002806302ac00d8091017a0a54151805d00622734b1e810480bb526c02e851a808b00ac1198091006e027405d80e90ace06c40d7803309461424a4d805d0da2421c21f82e5047900ce0558091017a46fc0048031139a26ecc7a8033044100c697380b68057041c01b8009012200ac06b80d109f213dc083813930ea143c07480e1080e0484001811120da0464c07402b8012024409c9875020e143c05e80ab0ace00dc031806507aa0f3408e802b023e000c062830300620bc402297cb03a9047e36e9477023e45bc37796df1001047ea3b86e300da03ac37b842309b60db414b89788057002436e86e3006e0764011822f005604448b781a1043500ae992949b0dde00aa08ec4fb2d7a12a406485bc820f002409c98750a1e03a405d811d020e13a425484a30b7a60ac0e7411d803602ec28780e9012213dc06881cf00ca358c203812100060374166411981d6009a083c119020e0a8208cc009012204e4c3a801b01d2143c0c085670232054c71084fb079a00ac08282e5032a10fa08cc027022f03ac015403180120c0c05e80ab01220cf413a836d08ea13fcb95900100621b6c19c4045801200dc02f82f10e965f2c4dd4037808a00dc17b827481c3143cc0e80e1039d027600480ab0a0611ec09c80bd0e7e024404e833d04ea15b4409881521aa21d41b681170d9261441d7800306720c0c92f4117801242d413a833d0156027400d809126fa439c08240bd817a16dc18d40bd8122070405e89da820b06d40a98068817b002404880bd038226f205ec0ab082202f2079c00306a102f61798083815611d40a7825d017603ac168808301f102ae0488139015607044ea40ab827202ac4bd89d325ce03fa055c0090272274c04885b713aa1c6c4db80ff017a270440e80ab237e03cc0b18529051503ce07f82ad057d02f604880d701c602ac93040b98aaa038c001810a81570cec04840a78b82292a04ec0090a8a150c1b14091801204e413085b7012203fc152831b067a0cfc2a184752e224b140dd8815067242d42a481c704ea1c6c04e864105ee5aaa04ec05705aa096c096826c812300242db813904c202744ea8939136e0c3c4e9871b33be024422f847113820296052803e8123002409c89d3136e2754187871b33be36dc05d80a7056602ac4e0809109a25c1c02b897a815700240db80eb05920a7c09c854912a203a44db85630466011c1be811313925ffc284949b0dde409a053c13905e6274a04ec139014e032c40980ab0b6e09842a4809d017a09e405c40cb801252f413340b9a02602e44e380912dd2592c181832b130102e6bfa865f017102f600485b7015604e41308549013a029c6db98750a1e12cc499893f127a150cb888813102a435485a94a912560a8c0b4962121fd02ae004813904c2029c6db85b70466140c9ec8813102a42d42e08279017a02ac49940bd801202f405c8543137902f62a487c90172255c4ed88a713020a8c0b482f321ce037c3908791060e570205cc54922fa06eca8782d5011a065cac48215128625fc0b782df016f521c4bc40ab8a8604e41308549014e36dc11993d9102a42d440990d50a0610bc2db886710d624fc49e8927295203a449582a302da05a417990e706125f9cb2084390d96186a053c0090b6e11d423d8469137a24cc4dd84b30a1e26cc18787f7055e586c052c5c1009102764a689272972255a045c0570481020e205823e80eb05348fa406d801212840fa405b80124bca026c2f7006d01161788036807f143c03a402d848e062200fc009039602c49fb81ec80334f3403383a907c5005602d942d039d002603680090032022c0178293002a022c026801900da00bc2eb803f084e19440ac808301550056045802d009a0064036802f0bae00fc2138651319e153c0ac91a722aa47dc0ed81430106158400482bb0602093c3018e21002a011404e80c117fe066400f96e704220aa4160408b803201b402680830ac205ac0a380a5014e012401e818b025e19441dd8e210ae60d1404583c9016e02f412690d0816f029c045838500da0134052803d003205ac09786510776051c0418e210ae646741a2408b809a006405380a5007a01b409786510106022cbff40a7814a01b400c804d0106109c0ac85d70ca200e405380abaffe004c0558505019102ae02685610029029e0538019009a153c21283f30a76056405b80ab019e0a02053c01900da05ac16a80b700120b941d140a580da002400c80a500920a4a052c0190316) (ReplayFast.packedGroup 6 0xee067815309560bb40e3831b054a0a2413783388067049425d8074804302e400f85c9027602ba00fc0f900423ea2002c07f001e128ca4d800530a1006601e807f001e022402a80cf0aa20064251949b30a2007c09c800581ea04a400280f91f5200bc010c2571cc1007e0a280bb07aa013200cc08900aa007c081800f0112015400f8f4b019e1bdc38487070aa215ec0208019009a093c010810f005e012427483830066029c10b8080803302242bd800f00aa00f403f86f70e121c1c2a8801b00ce006401d83830216013c80882ed015603e200cc9ad003200245e0406780ca018c16d4041801e01049e682a303420e0cb69807d0016044c055822e8083033c0a981c706360e0415282a3084202da00fcf4b007a033c37b87090e0e1544992919d0142020c2bd801f0692107a00fc0f5233a0104bb180c9023a12a409580e700ce007c22481a105da01a2073c04d0092093a020c0410072093a041d3251e964674050855106b600e421e82ed03fd004e092808300250356092801281130224007814f01833cf412b8e328113003c06a85cb01822e640a78f3d172e01bc03c82591aa501ee0d093cc80f303d407e80d08087056c11882711f71003e38186f3001e049437e87010b8e027402180bb1732171c03a80ab2dbe542400d88f50aaa031c06880e701ea15cc2d297a0801f009c37e800f005e1bf4380914f00f2220c35e87030c1251d4be488f502e61bf438086090e06073c1d28033151203ea03cd48b229e173c37e87010de61c0c04496430526182403d807901f505260a5815880f318240a4844100f105263168149076a672c019407b8ac234bcbb795d501f601ec222904a82d3171c03a416797722c8a0b2c2571e51058ebf5802a815f1724057809d04150576c9e801682b3050405d83a50699055e1d2814081e30d0404ac0e3012a042a054c1411b6d0006054800080ab01540004009801203c20aac18f0001054e0d38000829b0024b41414b80120b8c00041498002002416e414580020024167414180020024165413d8b4e000209dc009072904e6163800080f3002403c8000803b0004004801c826f000400482a6826700240fb8000825f17ac000410180020024080412b85020002094c001001209aa092c00904c6000208fc77900010466ab38000822f2c640004111800200241024107ac3a0002082c0010012080a077d159000103aea6e800081d3000400481e081c3528c00040dba86e0002068c00100120742065d84d000102f61de80008173002492d40b79192000205ac009035a0002058c00100120612057c17f000102ae00481790001029e0bb8000814b3e3c000409d80020024a04409783920002048d11b000102260048716810718ec000407f8c72000203ac00920c20002039c009136d018600489b480bb00244444051801225d2025c45d000101162378000807f11cc000403d88ee000201bc47f000100ce06d80008063002419e402d801226f2015c009137500960048932802f01fc00040158d2e0002009c2f701f10046004800104c60952003c0010012001c0088013019e001a009c887327a0982003c0070002002423b847f136d001e000800908ee0cf4000800908ee26f400080090aa211f41808011026a158400d846b08ee26cc49989bb2fd6001c4a5829b12ea013c00480010dc6020423e83a5060215442b08457002605142ca85c300821c5c0f4854d2e3e070c139885a802700e422740078002002423e847708d626cc1d2845709ca16541f18065000e4b9c4ba400780121b8c15190ff0e2e001c1db85da80230004004847708fe11f422b857f136d001e00491c2800b002432082f7086203e2000c02b000a4f3428780910ace0004119803f007a019c00986e3089d0006048802b000a00549e680ab0062001c033800b007604440008247093900062de803b0966143c2b380d70dc613ec1d383cd024a28240b580b1120a0b541a18000800f006c0028091000e004402580970676004e00d8011000e0244002804b012e004c0158015279a12cc2878247093a674c3898285016900569e6850f0ace000c01c8067302e004c028919d061a5af437182850722091c1468f472aca06e2002c009005602ac002847b2de2207c3c68015137625548bd8061015e30ac04480bb01d603bc614840b002d0056002802b017a1cfc039800901560014019802b0122038c00a894b2352023403a8593129900562a28d0300c2023411d82e902a100160048033005602f40558091041a00c4065881f0fb60014444894b1376615c17a897501ae0cec05c89b5045613fc18495fc800b00cc055820d0062032c40f87db102a1fcc40987f90966143c01580bd0122038c2a18005138a255400a81cf073e577c0469857235225fa00ac37b207a055a002c0ab0a8600cc09c820d0062032c40a87f310264354259850f005602f420894a9002a0dec81e800502ae00844bb84f7073e009200ac033017a02ac10680310196204c86a94a9082212cc287802b039e13dc1cf8015004b006c055820d0062032c40987f90122038c8d4833b011a56c40418025045500560e783a7002a00b44a14033801202f4055809101c60cf413a97110e36204c40a87f921aa1fcc019850f096608341c088e311e2197c02481cf09ee0e7caef808d2e8a46a410e80528067))) (q (q (ReplayFast.packedGroup 6 0x4412283e107ba003401883a5047e32ec595806f002e1c1c0148ca902420d1c6564031801e00d400883d307c20e94018803b1a02102c01981e28077027c0064035801e00441e983e1074a023405180310fd200ce08480b480630034008824502b90036272800d00220914130402b801e004e092811880230014009893d001e00f404f993d18b2005c0fc82e500220022011c683002d0066794816104b9004e007803d0026006408f801d805e008c6584019800e003c009803d0abe158c0928097005e09745c48f1719623abc1b98085010e1024201813f003235241a880dd002a00ac06f82b1003a1df4046808f0f26161c859837d019a030a015c0dd06a2352412e80811d46009699082591e510076003855f01be588c158959c8033003c01e80131716172c6db856300f10056007803d1d5e09742478ee28027003c01e8e2b04ba00740b24011824a00c2002c00f007a001c17988a3001e004c002803d04b90016003800f00fe004c07c8457002a027400285f101c209ec0974005800e003c002807f002603e400a80750c4a027400c814108aa02340a5850f08ae00440a4804100be1b24056928301d50056007807f002603e42df85c70296143c002804080270bcc003400984ca027c29c815105aa014c24b822903b9001e007800704ea0024390854b00fe0bb439c98e310a9002e2e580b0800f001c004c013019e03fa003c00b024a0d94007800b0c6a15a401f8007004a00ac004947706f24b6c40c883b006600d42f88014806b163c00382e1002e51dc287800521b100ce2b4801702d2040413e4009801e00ac00581250c6a15a401f8081000e0dec05d800906f24b6c40a80af0fe60fac1c94009824a02ec2e480090aaa005c5e280d0805700940058125010200ac24580468057003c2b48025000e51dc1bc927106fa17f400b825905a5009600781ab0ad200fc012814100b100960d5856904c2003c005800703560b5c2b48081004a04941d282d52e22204c80981ff006a06f4055801704b60c0c02183992e9e02340194025801e15a40039711102a17ec05f84b101320de2005c00b0402004e003831a8017003c2b48081002e002c08f8012801715a400b86df0015008e00794d71e490086015800e8033052c0ab401382360b5419b80d28017090c0a04007801e004c0058007026a0a94a41884b04ea0b9408b4007801e004c00380ff0a860084962927b07020a94ba383388017003c009803d00160db400c80ff01de4b6c152881301c64354917821c8033003c2a8800b06da09d401186cf0031002e19f84a3004a00ec07f85610a0a1974011814500160b7a01dc02502060314063833f002603bc01082a50702035c076809a804b0ce401d800f0026087442e90b502060314063833f10b242b426b950504e90086007854307e20292009c275001e008403f854b00260ce4012826f0549009601082511e960122009c05700260b5412d808b02b604b40384021810209d4010833900260092010c0211e9600ee152804d04e90086130800f0e7e005c040805304ea0124010809f02be0b5401d404d801e152c03f826e8093003c13a80ff01b60e02023c02f027617240134031823e003a016d47701ea0442011c551099a006c081896300de0034072803900c6008a015c03d0151003e007802a804b0b5402b82350265003e01882f3001e011c0088365025d003e0238031000e033c007802d05e61c6c18791df1066015c028400f801e04d40124047808e00c4174800f004a04d403980070a8a041c181830506120254028802d0a525d1c90f83bf0282024a023c031180201cc06781630059003e0188011001e0174039850d239a42f405d8049009a018416f94910df21bbc17992a9008e0baa024c049004a003c03980cf005a1544018801102c6097a026c031001e01cc067802d00920c940124049801e3d2c039400f8ad200c402480251802003c00b81f0801f003c01840498ad200dc6db814102ba07c401840418e261c3c36f801680773f240fe403382125d5c03a4021824a1d0200fc26500a603ca007c01106c9002e1d680d8800b022437b80050022003c0058709293600bc2aa810480170224384801f0112002c1b08055020600ec0198021057100ee044800500220bcc00f800b0e0e015401d810301760104023834c808346742a884cd06c213dc7a58237087900ee1b0814b028205241d284fb0206008601c9762803f001417980110112001c005857b002e1c24383801b001e0a540a5814102920d4c1d2805f04c21f5c3c580ad011a0efc1238065034205542c8813680170014179800704b9001600580ff001e022438387090dee015400d8037006201fc06a802109461554a4d9851018e02ec00f85d5000a0b7a010c0890016005c018807f01aa00dc1b6972b06c9007e02d814d0ba2007a00cc50100fe0df414e872103fd002e018808900aa1bdc3848019001647341b082450066013405d80208067409c1a481028043006400591cd048a0224383855103fe0bb4023400b8032003c04480551e9600f42a5807f0e121c1c2a8801b0af6001401085b3001601ec255816700760b9409883f9010214fa005c00f0112015403f803d0af6007c05580190aa200140108f4b0a961bdc3848707003600cc2c7803b279a0a8c020800b00720432020c11500f9) (ReplayFast.packedGroup 4 0x3c40987f90092012c020814b1b6e098401e803f003e1554078400180063d2c0018001007200ec02680cf007d000e00180010041000e0028001000600ac0a08b8d04ba3cac5c5801700121d3c005816b002a00bc2e580791a9251dc012400b8002000c313809702d20062004c0010006050479580170dbe03a40058018800b0004001802b028200740134003806e010c002400180220034122800102ba01b2000c011048a00340008013327a142a000c0110176003400180010012013a000c011048a00341d2801700021b7c287802308aa13c425a81210051008e07180110246049c0e680f68007003404f83a5001a000c06e8455002209140118012800f4204003400f827a003a027c5d3001d01360658006809702f400740498122003a023c37d001d01162a1800e8087012c0074041808a003a002c005161500fe00289da807b00144e6403b800a271201cc005127900d6002897e806700144e94031861e001a009c00f001a027c00880bb074a1a540a7810902d20404060400d80220914006801702f9003600780130022091413083610022003412281490ac60e94130810300721b7c2878029135a4a2415190ff0062050c0a385a302d21e52018c00d0dbe00441228149074a098408180390a1e00a4059807680130b94004400d800e)) (q (ReplayFast.packedGroup 2 0xf425182df075a001c06c803480130024000c003000a00e4067803f009a00ec00880bb000215ec005803d008e3c82005c003000a00e4067803f009a00ec008857b017614342a88561005a01ac172804e8013000c2a89821017600040238db4800b3d2c001c0330002052c008803b008a000440688150fe6) (ReplayFast.packedGroup 0 0x2b00061584002801b00721434067803f009a00c401d80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42184 : (runProg 6 (evenMask 217) (s42184,get4 s42184 0) p42184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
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
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h64 h70 h76 h78 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s42184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1187 87),Z5263,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1943,(R Z6776 u16 16),Z1943,Z1943⟩,⟨Z2660,(R (R Z7387 u16 16) u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4082 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,(R Z5691 u126 126),Z1397,Z1397⟩,⟨Z2076,(R (R Z6930 u16 16) u70 70),Z2076,Z2076⟩,⟨(R u87 Z2832 87),(R (R Z7505 u24 24) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z716 78),Z4574,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5831,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2244 43),(R Z7157 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3093 124),(R (R Z7652 u24 24) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z989,(R (R Z5001 u12 12) u76 76),Z989,Z989⟩,⟨Z1755,(R (R Z6456 u24 24) u88 88),Z1755,Z1755⟩,⟨Z2484,(R Z7289 u64 64),Z2484,Z2484⟩,⟨Z3328,Z7776,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1280,Z5294,Z1280,Z1280⟩,⟨Z1986,(R (R Z6818 u24 24) u88 88),Z1986,Z1986⟩,⟨(R u113 Z2708 113),(R (R Z7423 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4118 u12 12) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u124 Z1446 124),(R Z5730 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6965 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z7565 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z756,Z4718,Z756,Z756⟩,⟨Z1602,(R (R Z5984 u24 24) u88 88),Z1602,Z1602⟩,⟨(R u45 Z2312 45),(R (R Z7187 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3115 45),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1029,(R (R (R Z5019 u12 12) u76 76) u126 126),Z1029,Z1029⟩,⟨(R u43 Z1789 43),Z6510,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R Z7822 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1314 26),Z5382,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2028,Z6849,Z2028,Z2028⟩,⟨Z2754,(R Z7443 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u26 Z479 26),(R Z4248 u126 126),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1497,Z5763,Z1497,Z1497⟩,⟨Z2203,(R Z6988 u70 70),Z2203,Z2203⟩,⟨(R u113 Z2930 113),Z7588,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4937 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1618 87),Z6212,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),(R (R Z7227 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3232 u64 64),Z7691,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z1072 87),(R (R Z5037 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1860,Z6658,Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3884,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1333 26),Z5495,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2054,(R Z6897 u70 70),Z2054,Z2054⟩,⟨Z2795,Z7475,Z2795,Z2795⟩⟩,⟨⟨(R u45 Z638 45),Z4510,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1518,Z5789,Z1518,Z1518⟩,⟨(R u107 Z2227 107),(R (R Z7035 u64 64) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7636 u24 24) u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4958 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1663,Z6306,Z1663,Z1663⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7247 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3261,Z7735,Z3261,Z3261⟩⟩,⟨⟨Z1113,Z5202,Z1113,Z1113⟩,⟨Z1882,(R Z6729 u70 70),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z7362 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1191 87),Z5270,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1961,Z6782,Z1961,Z1961⟩,⟨(R u124 Z2665 124),(R Z7392 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4090 u12 12) u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1407,Z5709,Z1407,Z1407⟩,⟨Z2081,(R Z6937 u70 70),Z2081,Z2081⟩,⟨Z2841,(R (R Z7510 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4636,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1576,Z5843,Z1576,Z1576⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7173 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3097 124),(R (R Z7656 u24 24) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z997,(R (R Z5005 u12 12) u76 76),Z997,Z997⟩,⟨Z1771,(R (R Z6469 u24 24) u88 88),Z1771,Z1771⟩,⟨(R u49 Z2495 49),(R Z7297 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3393,Z7783,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1299,(R Z5305 u126 126),Z1299,Z1299⟩,⟨(R Z1993 u70 70),(R (R Z6822 u24 24) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2718 113),(R (R Z7427 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4196,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1466,(R Z5741 u126 126),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6972 u24 24) u70 70) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2880,(R (R Z7569 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z772,(R (R Z4922 u12 12) u76 76),Z772,Z772⟩,⟨(R u87 Z1606 87),(R Z6044 u70 70),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2316 109),Z7192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3147 109),(R (R Z7676 u24 24) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z5023 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u107 Z1819 107),Z6528,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),(R Z7327 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3501,Z7838,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1318 26),Z5398,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2038,(R Z6855 u64 64),Z2038,Z2038⟩,⟨Z2770,Z7451,Z2770,Z2770⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4336,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1501,Z5769,Z1501,Z1501⟩,⟨(R u43 Z2210 43),(R Z7003 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z7604 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4943 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6244 u16 16),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u45 Z2335 45),(R (R Z7232 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z7697,Z3237,Z3237⟩⟩,⟨⟨(R u87 Z1082 87),(R (R Z5042 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1867,(R Z6698 u64 64),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R Z7346 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4054 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1371,Z5658,Z1371,Z1371⟩,⟨(R u8 Z2058 8),(R Z6908 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2817 87),Z7484,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4524,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,Z5798,Z1523,Z1523⟩,⟨(R u107 Z2232 107),(R (R Z7070 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),(R (R Z7640 u24 24) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4962 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1672 u88 88),Z6326,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨Z2435,(R Z7256 u64 64),Z2435,Z2435⟩,⟨(R u124 Z3296 124),Z7742,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1126,Z5207,Z1126,Z1126⟩,⟨Z1887,Z6739,Z1887,Z1887⟩,⟨(R u113 Z2614 113),(R Z7366 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5276,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1966,Z6791,Z1966,Z1966⟩,⟨(R u124 Z2671 124),(R (R Z7397 u16 16) u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4100 u12 12) u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1411,Z5713,Z1411,Z1411⟩,⟨Z2089,(R (R Z6945 u64 64) u70 70),Z2089,Z2089⟩,⟨(R Z2861 u64 64),Z7533,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4649,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1584,Z5849,Z1584,Z1584⟩,⟨(R u45 Z2299 45),(R Z7178 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3101 124),(R (R Z7661 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z1004,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1004,Z1004⟩,⟨Z1775,(R (R Z6476 u24 24) u88 88),Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R Z7301 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R Z7793 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1305 u90 90),(R Z5371 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2017,(R (R Z6826 u24 24) u88 88),Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R (R Z7432 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4212,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1475,Z5749,Z1475,Z1475⟩,⟨Z2177,(R (R (R Z6976 u24 24) u70 70) u88 88),Z2177,Z2177⟩,⟨(R Z2889 u88 88),(R (R Z7573 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z776,(R (R Z4928 u12 12) u76 76),Z776,Z776⟩,⟨Z1610,(R Z6078 u70 70),Z1610,Z1610⟩,⟨(R u109 Z2321 109),Z7196,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3176,(R (R Z7680 u24 24) u88 88),Z3176,Z3176⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5028 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z6562,Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R (R (R Z7334 u16 16) u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,(R Z7845 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1322 26),Z5448,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2046,(R Z6877 u64 64),Z2046,Z2046⟩,⟨Z2779,Z7457,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z4356,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1507,Z5774,Z1507,Z1507⟩,⟨(R u43 Z2216 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2975 124),Z7619,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z921,(R (R Z4947 u12 12) u76 76),Z921,Z921⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6256 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7236 u24 24) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3242,Z7710,Z3242,Z3242⟩⟩,⟨⟨Z1095,(R (R Z5047 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1874,(R Z6714 u70 70),Z1874,Z1874⟩,⟨(R u113 Z2558 113),(R Z7351 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4060 u12 12) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1387,Z5665,Z1387,Z1387⟩,⟨(R u8 Z2062 8),(R Z6915 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2821,(R (R Z7489 u24 24) u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u109 Z663 109),Z4540,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u26 Z1530 26),Z5810,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2236 107),(R (R Z7110 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3080 124),(R (R Z7644 u24 24) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4992 u12 12) u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1677 u88 88),(R Z6346 u64 64),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7264 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 Z3307 124),(R Z7762 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5247,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u45 Z1892 45),(R (R Z6752 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,(R (R Z7376 u16 16) u64 64),Z2628,Z2628⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5283 u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1972,(R (R Z6806 u24 24) u88 88),Z1972,Z1972⟩,⟨Z2677,Z7414,Z2677,Z2677⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4108 u12 12) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1415 26),Z5721,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R Z2098 u72 72),(R (R (R Z6959 u24 24) u70 70) u88 88),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2867,Z7555,Z2867,Z2867⟩⟩,⟨⟨Z750,Z4696,Z750,Z750⟩,⟨(R Z1598 u23 23),(R Z5864 u126 126),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2308 45),(R Z7182 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3105,(R (R Z7668 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z1018,(R (R Z5014 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1780,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z7811 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1310 26),Z5377,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2022,Z6834,Z2022,Z2022⟩,⟨Z2748,Z7436,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),Z4230,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1489,Z5756,Z1489,Z1489⟩,⟨Z2197,(R (R (R Z6980 u24 24) u70 70) u88 88),Z2197,Z2197⟩,⟨Z2893,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z4932 u12 12) u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1614,(R (R Z6186 u24 24) u88 88),Z1614,Z1614⟩,⟨(R u109 Z2325 109),(R (R Z7203 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1065 u23 23),(R (R Z5032 u12 12) u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1853,Z6630,Z1853,Z1853⟩,⟨(R u49 Z2529 49),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1326 26),Z5474,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2050,(R Z6888 u70 70),Z2050,Z2050⟩,⟨(R Z2784 u126 126),Z7466,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4472,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1514,(R Z5781 u126 126),Z1514,Z1514⟩,⟨(R u43 Z2223 43),(R (R Z7026 u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),(R Z7631 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4954 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1655,(R (R Z6290 u16 16) u64 64),Z1655,Z1655⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7240,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3252,Z7728,Z3252,Z3252⟩⟩,⟨⟨Z1103,(R (R Z5053 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1878,(R Z6721 u70 70),Z1878,Z1878⟩,⟨(R u49 Z2579 49),(R Z7356 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4076 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1392,Z5671,Z1392,Z1392⟩,⟨Z2066,(R (R Z6921 u16 16) u70 70),Z2066,Z2066⟩,⟨(R u87 Z2828 87),(R (R Z7501 u24 24) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z703 78),Z4558,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1547,(R Z5821 u126 126),Z1547,Z1547⟩,⟨(R u107 Z2240 107),Z7139,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3089 124),(R (R Z7648 u24 24) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4996 u12 12) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6404 u24 24) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2480,Z7278,Z2480,Z2480⟩,⟨Z3317,Z7770,Z3317,Z3317⟩⟩,⟨⟨(R Z1146 u70 70),Z5253,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1930 109),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2652 u60 60),(R Z7381 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1188 87),(R Z5266 u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1950,(R Z6777 u16 16),Z1950,Z1950⟩,⟨(R u124 Z2662 124),(R Z7388 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4084 u12 12) u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1398,(R Z5696 u126 126),Z1398,Z1398⟩,⟨Z2077,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2077,Z2077⟩,⟨(R u87 Z2833 87),(R (R Z7506 u24 24) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4576,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1572,Z5834,Z1572,Z1572⟩,⟨(R u43 Z2247 43),Z7159,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3094 124),(R (R Z7653 u24 24) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z991,(R (R Z5002 u12 12) u76 76),Z991,Z991⟩,⟨Z1756,(R (R Z6458 u24 24) u88 88),Z1756,Z1756⟩,⟨Z2485,(R Z7292 u64 64),Z2485,Z2485⟩,⟨Z3372,Z7777,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1292,Z5298,Z1292,Z1292⟩,⟨Z1990,(R (R Z6819 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u113 Z2712 113),(R (R Z7424 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4119 u12 12) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u124 Z1448 124),Z5733,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6967 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2874,(R Z7566 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z758,Z4720,Z758,Z758⟩,⟨(R u87 Z1603 87),Z6006,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2313 109),Z7189,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3121 45),(R (R Z7673 u24 24) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1030,(R (R Z5020 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u43 Z1801 43),Z6518,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2517 113),(R Z7321 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z7829 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1315 26),Z5385,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2029,Z6850,Z2029,Z2029⟩,⟨Z2757,Z7444,Z2757,Z2757⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4252,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1498,Z5764,Z1498,Z1498⟩,⟨Z2204,(R (R Z6991 u64 64) u70 70),Z2204,Z2204⟩,⟨(R u113 Z2934 113),Z7591,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4940 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1621,Z6218,Z1621,Z1621⟩,⟨(R u45 Z2331 45),(R (R Z7228 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),Z7693,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1076,(R (R Z5038 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1863,Z6666,Z1863,Z1863⟩,⟨(R u113 Z2551 113),(R Z7343 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩⟩,⟨⟨⟨Z177,Z3885,Z177,Z177⟩,⟨Z1360,Z5499,Z1360,Z1360⟩,⟨Z2055,(R Z6902 u70 70),Z2055,Z2055⟩,⟨(R Z2810 u23 23),Z7477,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4512,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1519,Z5791,Z1519,Z1519⟩,⟨(R u107 Z2228 107),(R (R Z7036 u64 64) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7637 u24 24) u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z936,(R (R Z4959 u12 12) u76 76),Z936,Z936⟩,⟨Z1664,Z6308,Z1664,Z1664⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7248,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3262,Z7737,Z3262,Z3262⟩⟩,⟨⟨Z1114,Z5203,Z1114,Z1114⟩,⟨Z1884,(R (R Z6730 u64 64) u70 70),Z1884,Z1884⟩,⟨(R u113 Z2605 113),(R Z7363 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1192 87),Z5272,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1962,Z6783,Z1962,Z1962⟩,⟨(R u124 Z2668 124),(R Z7393 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4092 u12 12) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1408,Z5710,Z1408,Z1408⟩,⟨Z2083,(R Z6939 u70 70),Z2083,Z2083⟩,⟨Z2843,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4642 u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1578,(R Z5845 u126 126),Z1578,Z1578⟩,⟨(R u107 Z2273 107),(R Z7174 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3098 124),(R (R Z7657 u24 24) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z998,(R (R Z5006 u12 12) u76 76),Z998,Z998⟩,⟨Z1772,(R (R Z6470 u24 24) u88 88),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z7298 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3395,(R Z7786 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1301 u90 90),Z5306,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z1994 u70 70),(R (R Z6823 u24 24) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2719 113),(R (R Z7428 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4206,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1467,Z5743,Z1467,Z1467⟩,⟨Z2155,(R (R (R Z6973 u24 24) u70 70) u88 88),Z2155,Z2155⟩,⟨Z2883,(R (R Z7570 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z773,(R (R Z4925 u12 12) u76 76),Z773,Z773⟩,⟨(R u87 Z1607 87),(R (R (R Z6054 u24 24) u70 70) u88 88),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2317 109),Z7193,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3150 109),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5024 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1827 107),(R Z6530 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z7328 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,(R Z7839 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1319 26),(R Z5401 u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2041,Z6857,Z2041,Z2041⟩,⟨Z2772,(R Z7452 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z512,Z4340,Z512,Z512⟩,⟨Z1503,Z5770,Z1503,Z1503⟩,⟨(R u43 Z2212 43),(R Z7005 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2953 26),(R Z7611 u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z883,(R (R Z4944 u12 12) u76 76),Z883,Z883⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R (R Z6246 u16 16) u24 24) u88 88),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z7233 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3238,Z7701,Z3238,Z3238⟩⟩,⟨⟨(R u87 Z1083 87),(R (R Z5043 u12 12) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1869,(R Z6700 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R Z7347 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4055 u12 12) u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1381,Z5662,Z1381,Z1381⟩,⟨(R u8 Z2059 8),(R Z6910 u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2818,(R Z7485 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u109 Z657 109),Z4530,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1524 26),Z5802,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2233 107),Z7101,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),(R (R Z7641 u24 24) u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z960,(R (R (R Z4964 u12 12) u76 76) u126 126),Z960,Z960⟩,⟨(R Z1673 u88 88),Z6328,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R Z2456 u64 64),Z7257,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3297 124),Z7744,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z1128,Z5210,Z1128,Z1128⟩,⟨Z1888,Z6740,Z1888,Z1888⟩,⟨(R u113 Z2616 113),(R Z7368 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5278,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1967,(R Z6792 u64 64),Z1967,Z1967⟩,⟨(R u124 Z2672 124),(R (R Z7399 u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4102 u12 12) u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1412,(R Z5715 u126 126),Z1412,Z1412⟩,⟨Z2092,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2092,Z2092⟩,⟨(R (R Z2864 u24 24) u64 64),Z7534,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4651,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1585,(R Z5858 u126 126),Z1585,Z1585⟩,⟨(R u45 Z2300 45),(R Z7179 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3102 124),(R (R Z7663 u24 24) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1005,(R (R Z5011 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1776,(R (R Z6482 u24 24) u88 88),Z1776,Z1776⟩,⟨(R u113 Z2509 113),(R Z7303 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R Z7796 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1306,Z5372,Z1306,Z1306⟩,⟨Z2018,(R (R Z6827 u24 24) u88 88),Z2018,Z2018⟩,⟨Z2731,(R (R (R Z7433 u24 24) u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1477,Z5753,Z1477,Z1477⟩,⟨Z2178,(R (R (R Z6977 u24 24) u70 70) u88 88),Z2178,Z2178⟩,⟨(R Z2890 u88 88),(R (R Z7574 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4929 u12 12) u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1611,(R Z6094 u70 70),Z1611,Z1611⟩,⟨(R u109 Z2322 109),Z7198,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7681 u24 24) u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1042,(R (R Z5029 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1837,(R Z6568 u64 64),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3525,(R Z7847 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1323 26),Z5455,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2047,(R Z6880 u64 64),Z2047,Z2047⟩,⟨(R Z2781 u126 126),Z7459,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4364 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1509,(R Z5777 u126 126),Z1509,Z1509⟩,⟨(R u43 Z2218 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2986 124),Z7623,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z922,(R (R Z4948 u12 12) u76 76),Z922,Z922⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6258 u16 16),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2360 109),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3244,(R Z7711 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z1100,(R (R (R Z5049 u12 12) u76 76) u126 126),Z1100,Z1100⟩,⟨Z1875,(R Z6718 u70 70),Z1875,Z1875⟩,⟨Z2574,(R (R Z7352 u16 16) u64 64),Z2574,Z2574⟩,Z3614⟩⟩,⟨⟨⟨Z194,(R (R Z4062 u12 12) u76 76),Z194,Z194⟩,⟨Z1388,Z5666,Z1388,Z1388⟩,⟨Z2063,(R (R Z6916 u64 64) u70 70),Z2063,Z2063⟩,⟨(R u87 Z2822 87),Z7490,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4548 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1532 26),Z5813,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2237 107),(R (R Z7112 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3082 124),(R (R Z7645 u24 24) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z970,(R (R Z4993 u12 12) u76 76),Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6348 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7266,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3308 124),Z7764,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z1143 u88 88),Z5248,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1918 109),Z6757,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,(R Z7378 u16 16),Z2647,Z2647⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,Z5287,Z1254,Z1254⟩,⟨Z1975,Z6813,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z7417,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,(R (R (R Z4114 u12 12) u76 76) u126 126),Z344,Z344⟩,⟨Z1418,(R Z5723 u126 126),Z1418,Z1418⟩,⟨(R Z2099 u72 72),(R Z6961 u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2868,(R Z7556 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z752,(R Z4704 u126 126),Z752,Z752⟩,⟨Z1599,Z5865,Z1599,Z1599⟩,⟨(R u45 Z2309 45),(R Z7183 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3108 45),(R (R Z7669 u24 24) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1019,(R (R Z5015 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1781,Z6494,Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R Z7309 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,(R Z7816 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1311 26),Z5378,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2023,Z6837,Z2023,Z2023⟩,⟨Z2749,Z7438,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z449 65),Z4238,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5757,Z1490,Z1490⟩,⟨Z2200,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),Z2200,Z2200⟩,⟨(R u113 Z2921 113),Z7579,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4933 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1615 87),Z6190,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2326 109),Z7209,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z1068 u23 23),(R (R (R Z5034 u12 12) u76 76) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1856,Z6646,Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1327 26),Z5477,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2051,(R (R (R Z6889 u24 24) u70 70) u88 88),Z2051,Z2051⟩,⟨(R Z2785 u126 126),(R Z7467 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z559 u76 76),Z4476,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1515,Z5782,Z1515,Z1515⟩,⟨(R u43 Z2224 43),(R (R Z7030 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R (R Z7633 u24 24) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4955 u12 12) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1657,(R (R Z6292 u16 16) u64 64),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7242,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3255,(R Z7729 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z1104,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1104,Z1104⟩,⟨Z1879,(R Z6722 u70 70),Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R Z7358 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4077 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,(R Z5678 u126 126),Z1393,Z1393⟩,⟨(R u8 Z2067 8),(R (R Z6923 u16 16) u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2829 87),(R (R Z7502 u24 24) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u78 Z709 78),Z4560,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u78 Z1548 78),Z5822,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2241 107),(R Z7144 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3090 124),(R (R Z7649 u24 24) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4997 u12 12) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,(R Z6448 u64 64),Z1731,Z1731⟩,⟨Z2481,Z7281,Z2481,Z2481⟩,⟨Z3318,Z7772,Z3318,Z3318⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5257,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z1931 109),(R Z6768 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2653 u60 60),(R (R Z7382 u16 16) u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1189 87),Z5267,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1956,(R (R Z6778 u16 16) u64 64),Z1956,Z1956⟩,⟨(R u124 Z2663 124),(R Z7390 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4086 u12 12) u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1399,Z5701,Z1399,Z1399⟩,⟨Z2078,(R Z6933 u70 70),Z2078,Z2078⟩,⟨Z2834,(R (R Z7507 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4584 u126 126),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1573,Z5838,Z1573,Z1573⟩,⟨(R u107 Z2269 107),(R Z7162 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3095 124),(R (R Z7654 u24 24) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z992,(R (R Z5003 u12 12) u76 76),Z992,Z992⟩,⟨Z1768,(R (R Z6460 u24 24) u88 88),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,(R Z7781 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨Z1293,(R Z5301 u126 126),Z1293,Z1293⟩,⟨(R Z1991 u70 70),(R (R Z6820 u24 24) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2713 113),(R (R Z7425 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4120 u12 12) u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u124 Z1457 124),Z5734,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6970 u64 64) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2877,(R (R Z7567 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z761,(R Z4732 u126 126),Z761,Z761⟩,⟨Z1604,(R Z6028 u64 64),Z1604,Z1604⟩,⟨(R u109 Z2314 109),(R (R Z7190 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),(R (R Z7674 u24 24) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1031,(R (R Z5021 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u107 Z1815 107),Z6520,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z7323 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7835,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3861,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u26 Z1316 26),Z5392,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2032,Z6851,Z2032,Z2032⟩,⟨Z2763,Z7447,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z492 78),Z4310,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1499,(R Z5766 u126 126),Z1499,Z1499⟩,⟨Z2205,(R Z6992 u70 70),Z2205,Z2205⟩,⟨(R u113 Z2937 113),Z7593,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4941 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,(R Z6232 u64 64),Z1625,Z1625⟩,⟨(R u45 Z2332 45),(R (R Z7229 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),Z7695,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1077,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1077,Z1077⟩,⟨Z1864,(R Z6672 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R Z7344 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3574⟩⟩,⟨⟨⟨Z183,Z3886,Z183,Z183⟩,⟨Z1362,Z5653,Z1362,Z1362⟩,⟨(R u8 Z2056 8),(R Z6903 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2815,(R Z7478 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4516,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1520 26),Z5792,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2229 107),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),(R (R Z7638 u24 24) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4960 u12 12) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1667,Z6310,Z1667,Z1667⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7251,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3263,Z7739,Z3263,Z3263⟩⟩,⟨⟨Z1115,Z5204,Z1115,Z1115⟩,⟨Z1885,Z6735,Z1885,Z1885⟩,⟨(R u113 Z2612 113),(R Z7364 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1193 87),Z5273,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1964,Z6784,Z1964,Z1964⟩,⟨(R u124 Z2669 124),(R (R Z7394 u16 16) u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z300,(R (R Z4094 u12 12) u76 76),Z300,Z300⟩,⟨Z1409,Z5711,Z1409,Z1409⟩,⟨Z2086,(R Z6940 u70 70),Z2086,Z2086⟩,⟨Z2846,Z7522,Z2846,Z2846⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4644 u126 126),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1579,Z5846,Z1579,Z1579⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3099 124),(R (R Z7658 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z999,(R (R Z5007 u12 12) u76 76),Z999,Z999⟩,⟨Z1773,(R (R Z6472 u24 24) u88 88),Z1773,Z1773⟩,⟨(R u113 Z2506 113),(R Z7299 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3399,(R Z7790 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1302 u90 90),Z5353,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z1995 u70 70),(R (R Z6824 u24 24) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2720 113),(R (R Z7429 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4208,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1468,(R Z5745 u126 126),Z1468,Z1468⟩,⟨Z2175,(R (R (R Z6974 u24 24) u70 70) u88 88),Z2175,Z2175⟩,⟨Z2887,(R (R Z7571 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨Z774,(R (R Z4926 u12 12) u76 76),Z774,Z774⟩,⟨Z1608,(R (R (R Z6056 u24 24) u70 70) u88 88),Z1608,Z1608⟩,⟨(R u109 Z2319 109),Z7194,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3151 109),(R (R Z7678 u24 24) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1039,(R (R Z5025 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u107 Z1828 107),(R Z6532 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R (R (R Z7332 u16 16) u24 24) u88 88),Z2522,Z2522⟩,⟨Z3517,(R Z7841 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1320 26),Z5443,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2043,(R Z6868 u64 64),Z2043,Z2043⟩,⟨Z2773,Z7453,Z2773,Z2773⟩⟩,⟨⟨(R u43 Z525 43),Z4344,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1505,(R Z5772 u126 126),Z1505,Z1505⟩,⟨(R u43 Z2213 43),(R (R Z7008 u64 64) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2964 26),Z7614,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4945 u12 12) u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z6248 u16 16) u24 24) u88 88),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z7234 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3239,Z7703,Z3239,Z3239⟩⟩,⟨⟨(R u87 Z1084 87),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1870,(R Z6710 u64 64),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R Z7348 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4056 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1382,Z5663,Z1382,Z1382⟩,⟨Z2060,(R Z6911 u70 70),Z2060,Z2060⟩,⟨Z2819,(R Z7487 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z659 109),Z4536,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1526 26),Z5806,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2234 107),(R (R Z7108 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4965 u12 12) u76 76),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1675 u88 88),Z6342,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R Z2457 u16 16),Z7259,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3298,Z7757,Z3298,Z3298⟩⟩,⟨⟨Z1130,Z5213,Z1130,Z1130⟩,⟨Z1889,(R Z6748 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R (R Z7369 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5280,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1969,(R (R Z6794 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2673,(R Z7410 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z341,(R (R Z4104 u12 12) u76 76),Z341,Z341⟩,⟨Z1413,Z5716,Z1413,Z1413⟩,⟨Z2096,(R Z6948 u70 70),Z2096,Z2096⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7538 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4658,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1588,Z5859,Z1588,Z1588⟩,⟨(R u45 Z2301 45),(R Z7180 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3103 124),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1009,(R (R Z5012 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1778,(R (R Z6486 u24 24) u88 88),Z1778,Z1778⟩,⟨(R u113 Z2510 113),(R Z7305 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,Z7804,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1308 26),Z5374,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2020,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2020,Z2020⟩,⟨Z2734,Z7434,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z437 65),Z4222,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1487,Z5754,Z1487,Z1487⟩,⟨Z2195,(R (R (R Z6978 u24 24) u70 70) u88 88),Z2195,Z2195⟩,⟨(R Z2891 u88 88),(R (R Z7575 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4930 u12 12) u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u87 Z1612 87),(R (R Z6100 u64 64) u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2323 109),Z7200,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R (R Z7682 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z5030 u12 12) u76 76),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1849,(R Z6626 u64 64),Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R Z7848 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1324 26),Z5456,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2048,(R Z6882 u64 64),Z2048,Z2048⟩,⟨(R Z2782 u126 126),(R Z7460 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4368,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1510,Z5778,Z1510,Z1510⟩,⟨(R u43 Z2221 43),(R Z7023 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7628,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z925,(R (R (R Z4950 u12 12) u76 76) u126 126),Z925,Z925⟩,⟨Z1652,(R Z6260 u16 16),Z1652,Z1652⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7238,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3246,Z7721,Z3246,Z3246⟩⟩,⟨⟨Z1101,(R (R Z5050 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1876,(R (R (R Z6719 u24 24) u70 70) u88 88),Z1876,Z1876⟩,⟨Z2575,(R Z7353 u16 16),Z2575,Z2575⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4064 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1389,Z5667,Z1389,Z1389⟩,⟨(R u8 Z2064 8),(R (R Z6917 u16 16) u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2823 87),Z7497,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z698 78),Z4550,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1534,Z5818,Z1534,Z1534⟩,⟨(R u107 Z2238 107),(R (R Z7116 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3083 124),(R (R Z7646 u24 24) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z971,(R (R Z4994 u12 12) u76 76),Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6356 u24 24) u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2478,(R Z7271 u64 64),Z2478,Z2478⟩,⟨(R u124 Z3309 124),(R Z7765 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5249,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z1924 109),Z6760,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2650 u60 60),(R Z7379 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1255 26),Z5288,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1981,Z6814,Z1981,Z1981⟩,⟨(R u49 Z2688 49),Z7419,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1424 26),Z5725,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R Z2100 u72 72),(R Z6962 u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2869,(R Z7560 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z753,Z4708,Z753,Z753⟩,⟨(R u87 Z1600 87),(R Z5868 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2310 45),(R Z7184 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3111 45),(R (R Z7670 u24 24) u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1023,(R (R Z5016 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1782,Z6498,Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z7318 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7817 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1312 26),(R Z5380 u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2025,Z6843,Z2025,Z2025⟩,⟨Z2750,Z7440,Z2750,Z2750⟩⟩,⟨⟨Z455,Z4240,Z455,Z455⟩,⟨Z1493,(R Z5759 u126 126),Z1493,Z1493⟩,⟨Z2201,(R Z6985 u70 70),Z2201,Z2201⟩,⟨(R u113 Z2924 113),Z7584,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1616 87),Z6198,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2327 109),(R (R Z7215 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3184 u64 64),(R (R (R Z7687 u24 24) u64 64) u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u87 Z1070 87),(R (R Z5035 u12 12) u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1858,(R Z6652 u64 64),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨(R u26 Z1330 26),Z5483,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2052,(R Z6892 u70 70),Z2052,Z2052⟩,⟨(R Z2786 u126 126),Z7468,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z618,Z4484,Z618,Z618⟩,⟨Z1516,(R Z5784 u126 126),Z1516,Z1516⟩,⟨(R u43 Z2225 43),(R Z7032 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7634 u24 24) u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z932,(R (R Z4956 u12 12) u76 76),Z932,Z932⟩,⟨Z1658,(R (R Z6302 u24 24) u88 88),Z1658,Z1658⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7244,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3258,(R Z7732 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1105,Z5197,Z1105,Z1105⟩,⟨Z1880,(R Z6723 u70 70),Z1880,Z1880⟩,⟨(R u113 Z2602 113),(R Z7360 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4078 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R Z5685 u126 126),Z1394,Z1394⟩,⟨(R u8 Z2068 8),(R (R Z6927 u16 16) u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2830,(R (R Z7503 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z710 78),Z4562,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u78 Z1553 78),Z5828,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2242,Z7146,Z2242,Z2242⟩,⟨(R u124 Z3091 124),(R (R Z7650 u24 24) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z982,(R (R Z4998 u12 12) u76 76),Z982,Z982⟩,⟨Z1742,(R (R Z6452 u24 24) u88 88),Z1742,Z1742⟩,⟨Z2482,(R Z7282 u64 64),Z2482,Z2482⟩,⟨Z3321,Z7774,Z3321,Z3321⟩⟩,⟨⟨(R u87 Z1185 87),Z5258,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1936 109),(R Z6770 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2654 u60 60),(R Z7384 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1190 87),Z5269,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1959,(R (R Z6781 u24 24) u88 88),Z1959,Z1959⟩,⟨Z2664,(R (R Z7391 u16 16) u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z260 8),(R (R Z4088 u12 12) u76 76),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1400,Z5708,Z1400,Z1400⟩,⟨Z2080,(R (R (R Z6934 u24 24) u70 70) u88 88),Z2080,Z2080⟩,⟨Z2840,(R (R Z7508 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z720 78),Z4588,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1575,Z5839,Z1575,Z1575⟩,⟨(R u107 Z2270 107),(R Z7169 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3096 124),(R (R Z7655 u24 24) u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z993,(R (R Z5004 u12 12) u76 76),Z993,Z993⟩,⟨Z1770,(R (R Z6466 u24 24) u88 88),Z1770,Z1770⟩,⟨(R u49 Z2491 49),(R Z7296 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3392,Z7782,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1296,Z5303,Z1296,Z1296⟩,⟨(R Z1992 u70 70),(R (R Z6821 u24 24) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2714 113),(R (R Z7426 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4194,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5736 u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6971 u24 24) u70 70) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,(R (R Z7568 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z767,(R (R Z4921 u12 12) u76 76),Z767,Z767⟩,⟨Z1605,(R Z6034 u70 70),Z1605,Z1605⟩,⟨(R u109 Z2315 109),Z7191,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),(R (R Z7675 u24 24) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5022 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u107 Z1818 107),Z6526,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z7324 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R Z7836 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1317 26),(R Z5395 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2034,Z6854,Z2034,Z2034⟩,⟨Z2764,Z7449,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z503 78),Z4324,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1500,Z5768,Z1500,Z1500⟩,⟨Z2206,(R Z6997 u70 70),Z2206,Z2206⟩,⟨Z2942,Z7601,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4942 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1626,(R Z6236 u16 16),Z1626,Z1626⟩,⟨(R u45 Z2334 45),(R (R Z7231 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3236 u64 64),(R Z7696 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1078,(R (R Z5041 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1866,Z6694,Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z7345 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4053 u12 12) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1365,Z5657,Z1365,Z1365⟩,⟨Z2057,(R (R (R Z6905 u24 24) u70 70) u88 88),Z2057,Z2057⟩,⟨Z2816,(R Z7482 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4520,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,Z5797,Z1521,Z1521⟩,⟨(R u107 Z2230 107),(R Z7059 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),(R (R Z7639 u24 24) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4961 u12 12) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1670,Z6314,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7255,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3295 124),(R Z7740 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z5206 u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1886,(R (R Z6736 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u113 Z2613 113),(R Z7365 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1194 87),(R Z5275 u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1965,Z6786,Z1965,Z1965⟩,⟨Z2670,(R (R Z7396 u16 16) u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4096 u12 12) u76 76),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1410,Z5712,Z1410,Z1410⟩,⟨Z2087,(R Z6942 u70 70),Z2087,Z2087⟩,⟨Z2852,Z7527,Z2852,Z2852⟩⟩,⟨⟨Z724,Z4648,Z724,Z724⟩,⟨Z1582,(R Z5848 u126 126),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7177 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3100 124),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z1003,(R (R Z5008 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1774,(R (R Z6474 u24 24) u88 88),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z7300 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,Z7792,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1304 u90 90),Z5363,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1996,(R (R Z6825 u24 24) u88 88),Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R (R Z7430 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4210,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1471,Z5746,Z1471,Z1471⟩,⟨Z2176,(R (R (R Z6975 u24 24) u70 70) u88 88),Z2176,Z2176⟩,⟨(R Z2888 u88 88),(R (R Z7572 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z775,(R (R Z4927 u12 12) u76 76),Z775,Z775⟩,⟨(R u87 Z1609 87),(R Z6058 u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2320 109),Z7195,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3153 u126 126),(R (R Z7679 u24 24) u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z5027 u12 12) u76 76) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u107 Z1830 107),Z6548,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),(R (R (R Z7333 u16 16) u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3519,(R Z7842 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1321 26),Z5447,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2044,(R Z6873 u64 64),Z2044,Z2044⟩,⟨Z2776,Z7455,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z531 43),Z4352,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,Z5773,Z1506,Z1506⟩,⟨(R u43 Z2214 43),(R Z7010 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2965 26),(R Z7617 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z906,(R (R Z4946 u12 12) u76 76),Z906,Z906⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6252 u16 16),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3241,(R Z7704 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z1093,(R (R Z5046 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1873,(R Z6712 u64 64),Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z7349 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3606⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4058 u12 12) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1383,Z5664,Z1383,Z1383⟩,⟨Z2061,(R Z6912 u70 70),Z2061,Z2061⟩,⟨(R u87 Z2820 87),(R Z7488 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4538,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1528,Z5807,Z1528,Z1528⟩,⟨(R u107 Z2235 107),(R (R Z7109 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3079 124),(R (R Z7643 u24 24) u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4991 u12 12) u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1676 u88 88),Z6344,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7263,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3299,(R Z7758 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z1139,Z5214,Z1139,Z1139⟩,⟨Z1890,Z6751,Z1890,Z1890⟩,⟨Z2626,(R Z7375 u16 16),Z2626,Z2626⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5281,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1970,(R Z6805 u64 64),Z1970,Z1970⟩,⟨(R u124 Z2674 124),(R (R Z7411 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4106 u12 12) u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1414 26),Z5719,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2097 u72 72),(R (R Z6958 u64 64) u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7545 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4690,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1591,(R Z5862 u126 126),Z1591,Z1591⟩,⟨(R u45 Z2307 45),(R Z7181 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3104 124),(R (R Z7667 u24 24) u88 88),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1017,(R (R Z5013 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1779,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,Z7806,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1309 26),Z5376,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2021,Z6830,Z2021,Z2021⟩,⟨Z2745,Z7435,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z440 65),Z4224,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1488,Z5755,Z1488,Z1488⟩,⟨Z2196,(R (R (R Z6979 u24 24) u70 70) u88 88),Z2196,Z2196⟩,⟨(R Z2892 u88 88),(R (R Z7576 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4931 u12 12) u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1613 87),Z6174,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2324 109),(R Z7201 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R (R Z7683 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z5031 u12 12) u76 76),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1850,(R Z6628 u64 64),Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3533,(R Z7851 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1325 26),Z5473,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2049,(R Z6883 u64 64),Z2049,Z2049⟩,⟨Z2783,Z7462,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z557 107),Z4470,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1513,Z5779,Z1513,Z1513⟩,⟨(R u43 Z2222 43),(R Z7025 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R Z7629 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z928,(R (R Z4951 u12 12) u76 76),Z928,Z928⟩,⟨Z1654,(R (R Z6289 u16 16) u64 64),Z1654,Z1654⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7239,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3250,(R Z7722 u64 64),Z3250,Z3250⟩⟩,⟨⟨Z1102,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1102,Z1102⟩,⟨Z1877,(R Z6720 u70 70),Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z7354 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4074 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1391,(R Z5670 u126 126),Z1391,Z1391⟩,⟨(R u8 Z2065 8),(R (R (R (R Z6920 u16 16) u24 24) u70 70) u88 88),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2827,(R Z7500 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z700 78),Z4552,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u26 Z1537 26),Z5819,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u107 Z2239 107),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3085 124),(R (R Z7647 u24 24) u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4995 u12 12) u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6402 u24 24) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,Z7272,Z2479,Z2479⟩,⟨(R Z3314 u126 126),(R Z7768 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5250,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1925 109),(R Z6763 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,(R Z7380 u16 16),Z2651,Z2651⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1258 26),Z5293,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1983,(R Z6817 u64 64),Z1983,Z1983⟩,⟨(R u49 Z2694 49),(R Z7422 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4117 u12 12) u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1444,Z5727,Z1444,Z1444⟩,⟨(R Z2101 u72 72),(R Z6964 u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2871,(R Z7563 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z755,(R Z4716 u126 126),Z755,Z755⟩,⟨Z1601,(R (R Z5982 u24 24) u88 88),Z1601,Z1601⟩,⟨(R u45 Z2311 45),(R Z7186 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3113 45),(R (R Z7671 u24 24) u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1024,(R (R Z5017 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1784,Z6506,Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7821,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1313 26),Z5381,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2026,(R Z6847 u64 64),Z2026,Z2026⟩,⟨Z2751,Z7442,Z2751,Z2751⟩⟩,⟨⟨Z459,(R Z4246 u126 126),Z459,Z459⟩,⟨Z1494,Z5761,Z1494,Z1494⟩,⟨Z2202,(R Z6987 u70 70),Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R Z7587 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4936 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1617,Z6206,Z1617,Z1617⟩,⟨(R u109 Z2328 109),Z7223,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z7688,Z3211,Z3211⟩⟩,⟨⟨(R u87 Z1071 87),(R (R Z5036 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1859,Z6654,Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u26 Z1331 26),Z5484,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u8 Z2053 8),(R Z6893 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2787,Z7474,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z634 45),(R Z4506 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1517,(R Z5788 u126 126),Z1517,Z1517⟩,⟨(R u107 Z2226 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7635 u24 24) u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4957 u12 12) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1661,(R (R Z6304 u24 24) u88 88),Z1661,Z1661⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7246,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3260,Z7733,Z3260,Z3260⟩⟩,⟨⟨Z1112,Z5198,Z1112,Z1112⟩,⟨Z1881,(R Z6724 u70 70),Z1881,Z1881⟩,⟨(R u113 Z2603 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4080 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1395,Z5688,Z1395,Z1395⟩,⟨(R u8 Z2069 8),(R (R Z6928 u16 16) u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2831 87),(R (R Z7504 u24 24) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z713 78),Z4572,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u78 Z1559 78),(R Z5830 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2243 43),(R Z7151 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3092 124),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z986,(R (R (R Z5000 u12 12) u76 76) u126 126),Z986,Z986⟩,⟨Z1754,(R (R Z6454 u24 24) u88 88),Z1754,Z1754⟩,⟨Z2483,Z7288,Z2483,Z2483⟩,⟨Z3322,(R Z7775 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u87 Z1186 87),Z5259,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1939,(R Z6775 u16 16),Z1939,Z1939⟩,⟨(R u124 Z2659 124),(R Z7386 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42184 ok42184)
