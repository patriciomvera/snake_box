import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s41840 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 206716105818216) (lf 1044916484390223892) (lf 90117)) (node (lf 105563922088080) (lf 13087637548) (lf 105563922088080) (lf 105563922088080)) (node (lf 102816351084699) (lf 6862999537914772619308) (lf 102816351084699) (lf 102816351084699)) (node (lf 8117540287063797563540) (lf 81369430982676) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 1062957274937262148) (lf 79791760605864921497911300)) (node (lf 11342766217) (lf 1144030866671910996) (lf 11342766217) (lf 11342766217)) (node (lf 1441187619047702576) (lf 138550545711156) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 761933) (lf 950356289807319082) (lf 761933) (lf 761933))) (node (node (lf 113810124972175) (lf 3359035) (lf 1062946276330930224) (lf 113810124972175)) (node (lf 4228259883) (lf 8265069165716397735952) (lf 4228259883) (lf 4228259883)) (node (lf 12101532530700077023240) (lf 8265096213702441074752) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638241477) (lf 1099009165123027054) (lf 15638241477) (lf 15638241477))) (node (node (lf 5704687637) (lf 3309933) (lf 5704687637) (lf 5704687637)) (node (lf 33538661834789) (lf 113260301500446) (lf 33538661834789) (lf 33538661834789)) (node (lf 61028331806735) (lf 1062972116733624328) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598572) (lf 855771899526365196) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 1597587) (lf 17114816747) (lf 1062939682751217700) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 1144013272338382900) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107771) (lf 109962706092076) (lf 8389107771) (lf 8389107771)) (node (lf 2023635) (lf 122606956314666) (lf 2023635) (lf 2023635))) (node (node (lf 2885787659) (lf 3424537) (lf 7674611236765148987428) (lf 2885787659)) (node (lf 7181131819) (lf 6198817656675055681552) (lf 7181131819) (lf 7181131819)) (node (lf 565315) (lf 112162400469046) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1071972721200316458) (lf 2089183) (lf 2089183))) (node (node (lf 26939175837705) (lf 3293509) (lf 1098982770468175932) (lf 26939175837705)) (node (lf 7449600039) (lf 7600815249972386922526) (lf 7449600039) (lf 7449600039)) (node (lf 8560262138234951729288) (lf 9298113886230101524552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 765699906710355976) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159251) (lf 3219847) (lf 12282159251) (lf 12282159251)) (node (lf 99517816152213) (lf 8264952085320225423400) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092016033906830) (lf 950356287794053132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654017630414) (lf 8560081960708442816524) (lf 139654017630414) (lf 139654017630414)))) (node (node (node (lf 13221568645) (lf 16980484317) (lf 1044928582776586282) (lf 13221568645)) (node (lf 1368103) (lf 1008908582051905594) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 9297978767246163886132) (lf 4362592311) (lf 4362592311)) (node (lf 1007711) (lf 129756533358700) (lf 1007711) (lf 1007711))) (node (node (lf 5167489035) (lf 3178789) (lf 8707745998485074772004) (lf 5167489035)) (node (lf 24741897609229) (lf 92368640737296) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377215173) (lf 7822284280641524072506) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 1062972119417978928) (lf 942187) (lf 942187))) (node (node (lf 114909770817679) (lf 3211601) (lf 114909770817679) (lf 114909770817679)) (node (lf 106114751766697) (lf 7527082316872943042590) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928551710733) (lf 138552290541646) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542600) (lf 7674593206973476683784) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080595987) (lf 878301992559493136) (lf 2080595987) (lf 2080595987)) (node (lf 12282388647) (lf 8264979106917989695528) (lf 12282388647) (lf 12282388647)) (node (lf 123709085573325) (lf 1098994316951322636) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566565) (lf 747675607495917582) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 11208302727) (lf 17114603713) (lf 1098976176351641650) (lf 11208302727)) (node (lf 57727112241189) (lf 927851487487967304) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 7527172400960118521908) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 1044957720103157796) (lf 1728715) (lf 1728715))) (node (node (lf 918813498284261508) (lf 3244337) (lf 7674638261661448142890) (lf 918813498284261508)) (node (lf 97318390292621) (lf 8264979093723850162192) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512007) (lf 123157785346106) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 950367286265937982) (lf 1990851) (lf 1990851))) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 92487031301390908245950482) (lf 8264979101420431556638) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 950340894362599432) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 8560226073697495678984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10551960965571011592206) (lf 13087522846) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12886393012) (lf 9371864816135868874792) (lf 12886393012) (lf 12886393012)) (node (lf 679955) (lf 1004407180038225934) (lf 679955) (lf 679955)) (node (lf 1135041812513980596) (lf 1098966279941685268) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1138821) (lf 2056315) (lf 8560226080294565445652) (lf 1138821)) (node (lf 123158188531856) (lf 819754092724666420) (lf 123158188531856) (lf 123158188531856)) (node (lf 1126004372998078618) (lf 8264952087519248678956) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 680007) (lf 950373880517230612) (lf 680007) (lf 680007))) (node (node (lf 92918464454789) (lf 3227913) (lf 1071971071261786192) (lf 92918464454789)) (node (lf 97318121808009) (lf 1135030264486920288) (lf 97318121808009) (lf 97318121808009)) (node (lf 175926223011888) (lf 7822257256844736544822) (lf 175926223011888) (lf 175926223011888)) (node (lf 16980386013) (lf 116009885728810) (lf 16980386013) (lf 16980386013))) (node (node (lf 7600770206283894702214) (lf 3277117) (lf 9002866888664269963312) (lf 7600770206283894702214)) (node (lf 3288653839) (lf 123154966773776) (lf 3288653839) (lf 3288653839)) (node (lf 119311039013061) (lf 123158187999296) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 6493884492663606050824) (lf 15906676901) (lf 15906676901))) (node (node (lf 116558232961156) (lf 3178869) (lf 116558232961156) (lf 116558232961156)) (node (lf 64324987412517) (lf 9298113863140357341214) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929432590) (lf 1004380791624548364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413527748780) (lf 6272631652368769122316) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1409359877) (lf 2072701) (lf 801732003874881574) (lf 1409359877)) (node (lf 99517413531813) (lf 900827140072210486) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575917) (lf 116559775957036) (lf 4362575917) (lf 4362575917)) (node (lf 1826967) (lf 97867272970290) (lf 1826967) (lf 1826967))) (node (node (lf 10403029131) (lf 3375389) (lf 7231916400593078714404) (lf 10403029131)) (node (lf 129204227498123) (lf 8264852992934283558928) (lf 129204227498123) (lf 129204227498123)) (node (lf 1663171) (lf 8265096208204882935862) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 950357389721616432) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035389073414974177288) (lf 3457353) (lf 1044949469739221052) (lf 10035389073414974177288)) (node (lf 1450033) (lf 9371702681051725103134) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 138551887888456) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 882793497022201864) (lf 16040911047) (lf 16040911047))) (node (node (lf 819742003734659206) (lf 3441021) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16443154597) (lf 6863008542915004121128) (lf 16443154597) (lf 16443154597)) (node (lf 44535523155985) (lf 122604942229516) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986896947) (lf 7674701295563557027852) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 11074183301) (lf 14093884496544902398014) (lf 801737501433020464) (lf 11074183301)) (node (lf 100616656707719) (lf 13087752250) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523358271) (lf 7527109350565335220276) (lf 8523358271) (lf 8523358271)) (node (lf 1007691) (lf 130856850292846) (lf 1007691) (lf 1007691))) (node (node (lf 42334217707533) (lf 3309861) (lf 765703200144965670) (lf 42334217707533)) (node (lf 59926403964941) (lf 94567664025616) (lf 59926403964941) (lf 59926403964941)) (node (lf 125907840311429) (lf 7822320309438543102010) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 1098994319501459506) (lf 1892581) (lf 1892581))) (node (node (lf 114908697043081) (lf 3391829) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446778294416) (lf 9297969747952281223198) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 59928820162573) (lf 138552693194836) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 7674638242969750470664) (lf 1925227) (lf 1925227))) (node (node (lf 12550660251) (lf 918841536031588368) (lf 12550660251) (lf 12550660251)) (node (lf 12819292311) (lf 7379562412976084877352) (lf 12819292311) (lf 12819292311)) (node (lf 123709085573265) (lf 122606285078542) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564533) (lf 855761998687207438) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13355835527) (lf 139654889996480) (lf 127554087092284) (lf 13355835527)) (node (lf 26940786647049) (lf 927853686511222860) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200686117023) (lf 112162266251316) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 1071979317867429924) (lf 1663131) (lf 1663131))) (node (node (lf 918828891648401540) (lf 3277107) (lf 855777391849996330) (lf 918828891648401540)) (node (lf 130303739125901) (lf 7379562399781945344016) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486430125394151096454) (lf 139650460008506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 950373883738456132) (lf 7315726437) (lf 7315726437))) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (node (lf 133602945179827) (lf 7600923336363444011038) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306960662733) (lf 1004393985495842824) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590572) (lf 720654015100207116) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88521357615247) (lf 1144021518340046878) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 9371873823335123632168) (lf 1531963) (lf 1531963)) (node (lf 1728659) (lf 1062965520066510862) (lf 1728659) (lf 1728659)) (node (lf 1135041811574325428) (lf 747678906030800916) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1138823) (lf 8523833451) (lf 765702107344224292) (lf 1138823)) (node (lf 417827) (lf 918841538447507508) (lf 417827) (lf 417827)) (node (lf 35738222026805) (lf 8264961094718503436332) (lf 35738222026805) (lf 35738222026805)) (node (lf 974871) (lf 1071972719723921428) (lf 974871) (lf 974871))) (node (node (lf 756683911430455428) (lf 3375377) (lf 1099008062188847212) (lf 756683911430455428)) (node (lf 128104447385737) (lf 16912449571) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691323553) (lf 9371783759039157452854) (lf 106115691323553) (lf 106115691323553)) (node (lf 1135030266232471756) (lf 950367284923760682) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 927828394254614662) (lf 3440961) (lf 9003074054247129382960) (lf 927828394254614662)) (node (lf 7449485327) (lf 139647641436176) (lf 7449485327) (lf 7449485327)) (node (lf 119310502109321) (lf 9372081002112122585152) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 720654014831771656) (lf 1892455) (lf 1892455))) (node (node (lf 116560313360516) (lf 3375481) (lf 116560313360516) (lf 116560313360516)) (node (lf 64325524299797) (lf 9371954882630858309662) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967695) (lf 116009215295500) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 6494001588452941152268) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 2483134469) (lf 14020088513050675347516) (lf 936839992696242214) (lf 2483134469)) (node (lf 125906229469349) (lf 1008913531129298998) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107765) (lf 138550008840236) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002143725928598) (lf 104464342736958) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 11476787339) (lf 3490077) (lf 801730897652367396) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 6641584550441164013584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734143692805) (lf 123157516910646) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101304993) (lf 122607358148656) (lf 15101304993) (lf 15101304993))) (node (node (lf 79724190736521) (lf 3440973) (lf 1071986461069115452) (lf 79724190736521)) (node (lf 4362477609) (lf 7527046288075924013086) (lf 4362477609) (lf 4362477609)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 153933104447496) (lf 3359103) (lf 153933104447496) (lf 153933104447496)) (node (lf 1499191) (lf 8264961092519480180776) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 1004410478438940684) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 747685508603494414) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1105927) (lf 17114816751) (lf 936845490254381104) (lf 1105927)) (node (lf 819747502366670982) (lf 954870336271843392) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705591) (lf 9371783757939645825076) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 1004396186398179364) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743115) (lf 3309863) (lf 8560081975002093977638) (lf 95117487743115)) (node (lf 33538393350157) (lf 98965710602256) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412634141899923931268) (lf 9298077849736501100602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 116011630624828) (lf 1876131) (lf 1876131))) (node (node (lf 97317584773257) (lf 3359063) (lf 97317584773257) (lf 97317584773257)) (node (lf 105564995911824) (lf 7822239229252087496734) (lf 105564995911824) (lf 105564995911824)) (node (lf 100344827885064449117683724) (lf 139653010145376) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 882780298319200264) (lf 16846266603) (lf 16846266603))) (node (node (lf 4093812749) (lf 878294296917508126) (lf 4093812749) (lf 4093812749)) (node (lf 105015642841255) (lf 9371810772940340330536) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085524113) (lf 1004393985898496014) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664576213) (lf 738678309751390228) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1122313) (lf 3162371) (lf 882809991307231294) (lf 1122313)) (node (lf 10920688686960707141640) (lf 1135019269370642508) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 140200551833759) (lf 9371873829932193398836) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 1004400584578973734) (lf 6510321749) (lf 6510321749))) (node (node (lf 2080514063) (lf 3391797) (lf 1062942977796046890) (lf 2080514063)) (node (lf 130303739076749) (lf 105562780467216) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 9298059838636526469184) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1098994320709419076) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013756563) (lf 3260771) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 9298023791147809767454) (lf 133603213631667) (lf 133603213631667)) (node (lf 130305886822541) (lf 1004399483054063624) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 720657313635139596) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 8191210140627843104918) (lf 1008898686447255592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576115755) (lf 9371900844932887904296) (lf 34638576115755) (lf 34638576115755)) (node (lf 12544200348022960848916) (lf 1098994317085540366) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523800631) (lf 792714902304587796) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204363) (lf 16980599027) (lf 855774099891798052) (lf 1204363)) (node (lf 1466531) (lf 12080930868) (lf 1466531) (lf 1466531)) (node (lf 4094124085) (lf 8264979109117012951084) (lf 4094124085) (lf 4094124085)) (node (lf 1777863) (lf 116009618112550) (lf 1777863) (lf 1777863))) (node (node (lf 900812294115631238) (lf 3522833) (lf 7674593222366639472676) (lf 900812294115631238)) (node (lf 8560081976655523119240) (lf 17046683683) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1581233) (lf 105565330604086) (lf 1581233) (lf 1581233)) (node (lf 1040479) (lf 1044951123436044330) (lf 1040479) (lf 1040479))) (node (node (lf 44531361898509) (lf 3178821) (lf 882809985133166652) (lf 44531361898509)) (node (lf 4228210703) (lf 6862945487022662680606) (lf 4228210703) (lf 4228210703)) (node (lf 128107132035209) (lf 9371864833728054919240) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 720657313366704136) (lf 7047274535) (lf 7047274535))) (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 11363716799950764670996) (lf 94569274638376) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8781650092566125297862) (lf 950350790235832332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 8707628891700623392780) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 4630814725) (lf 16980599029) (lf 93469226270762) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 13087719478) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356244535) (lf 7379517383576880857140) (lf 35738356244535) (lf 35738356244535)) (node (lf 123159866671304) (lf 116012436684880) (lf 123159866671304) (lf 123159866671304))) (node (node (lf 7453250302387237781643) (lf 3440927) (lf 936838887815741476) (lf 7453250302387237781643)) (node (lf 33538393350187) (lf 7527028265980833103888) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681115943859833552900) (lf 139650191573046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 1004417077924724784) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 88520417992841) (lf 3408207) (lf 88520417992841) (lf 88520417992841)) (node (lf 26941055115281) (lf 6715425577628246376478) (lf 26941055115281) (lf 26941055115281)) (node (lf 8634004080183119200394) (lf 139651667968076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047028777) (lf 8560027915313891016712) (lf 7047028777) (lf 7047028777))) (node (node (lf 253979) (lf 3473791) (lf 253979) (lf 253979)) (node (lf 11437512780695877238806) (lf 7379535391378320605224) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12396576851988690042896) (lf 1062965519932293132) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 855771899660582926) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 17114718399) (lf 1098975076840013872) (lf 2617368583)) (node (lf 1035927981061849222) (lf 1135014321366990912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309023) (lf 8265006135112823734324) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 122606552842276) (lf 1810587) (lf 1810587))) (node (node (lf 112709673787525) (lf 3244331) (lf 8781505954281794551846) (lf 112709673787525)) (node (lf 59927477723173) (lf 8264961079325340647440) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302198343) (lf 9371873833230728282170) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 129757338239036) (lf 1892515) (lf 1892515))) (node (node (lf 6493974569610265067656) (lf 3391835) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 32439284424723) (lf 9371765731446508404766) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912724082885) (lf 116009886015530) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1098953083654209544) (lf 16040943819) (lf 16040943819))) (node (node (lf 1279072875734843404) (lf 1008913529518686238) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 12953510057) (lf 109962437656616) (lf 12953510057) (lf 12953510057)) (node (lf 1008921229322158224) (lf 1004399483456716814) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104664461493) (lf 801728704534691860) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2751602697) (lf 3252619) (lf 1071961175657136190) (lf 2751602697)) (node (lf 128104447402149) (lf 14228414548) (lf 128104447402149) (lf 128104447402149)) (node (lf 1144019871287656606) (lf 9371900851529957670964) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820749) (lf 950367284655325222) (lf 6241820749) (lf 6241820749))) (node (node (lf 87420906365067) (lf 3359031) (lf 855780690384879664) (lf 87420906365067)) (node (lf 1062946280693907596) (lf 7822320286348798918672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 57729796874249) (lf 9371864829330008408128) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1099005866588143720) (lf 7852564517) (lf 7852564517))) (node (node (lf 172037) (lf 3309929) (lf 172037) (lf 172037)) (node (lf 8929043885775664726162) (lf 7600977379558972555294) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 950367282642059272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 747685508469276684) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 106113677910161) (lf 1134999473396146216) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015911276715) (lf 138549740404776) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311307415701) (lf 950352989795991572) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 9002812830075578630164) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 155655) (lf 25233899636) (lf 1062930883168141332) (lf 155655)) (node (lf 123156108132496) (lf 1144008874291871788) (lf 123156108132496) (lf 123156108132496)) (node (lf 138001260109995) (lf 7379508371979579588652) (lf 138001260109995) (lf 138001260109995)) (node (lf 9003002018649834406036) (lf 116008409333780) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 92918464454791) (lf 3547567) (lf 1098986071956291652) (lf 92918464454791)) (node (lf 15637749927) (lf 15033172003) (lf 15637749927) (lf 15637749927)) (node (lf 175926223028284) (lf 139650057355316) (lf 175926223028284) (lf 175926223028284)) (node (lf 1024093) (lf 1004399485335765034) (lf 1024093) (lf 1024093))) (node (node (lf 113810124955787) (lf 3391803) (lf 1071953475719888944) (lf 113810124955787)) (node (lf 3288686607) (lf 113259361976336) (lf 3288686607) (lf 3288686607)) (node (lf 128106595147973) (lf 116561118134336) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 5239505895649074839560) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 9298086841542593069086) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465414) (lf 1071972718918615048) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 936836692819181580) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 7158066364012550996100) (lf 17114816699) (lf 1071946882005975076) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1144013269854871604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 112161729380396) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728663) (lf 96767761342512) (lf 1728663) (lf 1728663))) (node (node (lf 1812062219) (lf 3473689) (lf 8560054952304818077732) (lf 1812062219)) (node (lf 90068884532266470469812234) (lf 6641539514444890226704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 581699) (lf 9371864823832450269238) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 1071979318270083114) (lf 1826975) (lf 1826975))) (node (node (lf 44531361882121) (lf 3342661) (lf 936856480001851452) (lf 44531361882121)) (node (lf 7449403407) (lf 8264898036627138740254) (lf 7449403407) (lf 7449403407)) (node (lf 8560262142083443769480) (lf 9371900862525073948744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 792721504474628104) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671546503) (lf 3375485) (lf 10671546503) (lf 10671546503)) (node (lf 134702322573477) (lf 98967321215016) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 1004399483322499084) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 8707655913298387664908) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 10000375941) (lf 1139548161054703836) (lf 1062942981286101034) (lf 10000375941)) (node (lf 3691323431) (lf 1008913531397734458) (lf 3691323431) (lf 3691323431)) (node (lf 35738356211743) (lf 9371765743541136310324) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 129757338665068) (lf 680011) (lf 680011))) (node (node (lf 1140957189) (lf 3195173) (lf 8560226089090658467876) (lf 1140957189)) (node (lf 59926403964965) (lf 9297915697060171284496) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111478853765) (lf 105565599039546) (lf 117111478853765) (lf 117111478853765)) (node (lf 876611) (lf 1071979318672736304) (lf 876611) (lf 876611))) (node (node (lf 114910844559503) (lf 3244369) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 7822230222052832739358) (lf 97318390276241) (lf 97318390276241)) (node (lf 59928820162629) (lf 139651802185806) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542568) (lf 8560036922513145774088) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3959676955) (lf 864780748316999696) (lf 3959676955) (lf 3959676955)) (node (lf 12282388631) (lf 102265856147496) (lf 12282388631) (lf 12282388631)) (node (lf 114912858316945) (lf 1099000914021089292) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566549) (lf 765690006005432334) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13355786375) (lf 16980385985) (lf 104464342564924) (lf 13355786375)) (node (lf 26940786663433) (lf 954873085252239432) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405471) (lf 109963242962996) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056403) (lf 1062965521542905892) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 3162419) (lf 8560081977201117233194) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 102264245534736) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503843527) (lf 9298167921729048674362) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 1044957721847988286) (lf 1990819) (lf 1990819))) (node (node (lf 3422724115) (lf 3408225) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 102265185058846) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130305886871693) (lf 116009215262728) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))) (node (node (lf 10551960982613777399830) (lf 1134996726899245086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12215287976) (lf 8265069178910537269288) (lf 12215287976) (lf 12215287976)) (node (lf 1745107) (lf 950367283044712462) (lf 1745107) (lf 1745107)) (node (lf 1135041812513849524) (lf 6567779561946705330196) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 1204357) (lf 8523849851) (lf 9002947938064399990804) (lf 1204357)) (node (lf 303139) (lf 878301994975412276) (lf 303139) (lf 303139)) (node (lf 1126004372998013082) (lf 98967589650476) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 679959) (lf 1044951121959649300) (lf 679959) (lf 679959))) (node (node (lf 110510650499205) (lf 3293449) (lf 1098992669026058320) (lf 110510650499205)) (node (lf 128104984289445) (lf 1144037459110920227) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575601) (lf 8264979114614571089974) (lf 12953575601) (lf 12953575601)) (node (lf 14832804045) (lf 122606955495466) (lf 14832804045) (lf 14832804045))) (node (node (lf 927820697673220230) (lf 3350935) (lf 8707746005082144538672) (lf 927820697673220230)) (node (lf 7449485351) (lf 9298167898639304491024) (lf 7449485351) (lf 7449485351)) (node (lf 128107132035269) (lf 9371954901322555981888) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 630578718649188360) (lf 16443547845) (lf 16443547845))) (node (node (lf 116560313360530) (lf 3228021) (lf 116560313360530) (lf 116560313360530)) (node (lf 64324987412501) (lf 9371900839435329765406) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644899552838074382) (lf 950340894631034892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 6493992581253686394892) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483101701) (lf 68727732019261) (lf 91270203015206) (lf 2483101701)) (node (lf 95119098552453) (lf 918841538581725238) (lf 95119098552453) (lf 95119098552453)) (node (lf 68723839311917) (lf 9371900847131911159852) (lf 68723839311917) (lf 68723839311917)) (node (lf 2023623) (lf 10738098236) (lf 2023623) (lf 2023623))) (node (node (lf 11476770955) (lf 3391773) (lf 7674638258362913259556) (lf 11476770955)) (node (lf 837764100167843978) (lf 86871082516496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1613893) (lf 116560447045686) (lf 1613893) (lf 1613893)) (node (lf 193520556818524) (lf 1004400585250062384) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 10035389090457605750796) (lf 3539273) (lf 1062963868517138492) (lf 10035389090457605750796)) (node (lf 3288703017) (lf 6641602572536254922782) (lf 3288703017) (lf 3288703017)) (node (lf 5302214667) (lf 139651399532616) (lf 5302214667) (lf 5302214667)) (node (lf 16040911015) (lf 936836692550746120) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675913) (lf 3473789) (lf 1543675913) (lf 1543675913)) (node (lf 16443154581) (lf 7527091329569755938856) (lf 16443154581) (lf 16443154581)) (node (lf 53331750412361) (lf 950363984375562252) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332403) (lf 9002947933666353479692) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 13221666949) (lf 14093884496544365527102) (lf 96767761154096) (lf 13221666949)) (node (lf 127005875314855) (lf 900827140743299136) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956063) (lf 7822257255745224917044) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 134154579869812) (lf 614427) (lf 614427))) (node (node (lf 3020005381) (lf 3326245) (lf 7010528451209908797478) (lf 3020005381)) (node (lf 33538393350181) (lf 9371720687753653223440) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377182341) (lf 109963645616186) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 116011227922492) (lf 1925349) (lf 1925349))) (node (node (lf 97317584773261) (lf 3424597) (lf 97317584773261) (lf 97317584773261)) (node (lf 105564995944616) (lf 9371756724247253647390) (lf 105564995944616) (lf 105564995944616)) (node (lf 59928551661581) (lf 139652204838996) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8560081958509419560968) (lf 7449976939) (lf 7449976939))) (node (node (lf 12550627475) (lf 10939924496) (lf 12550627475) (lf 12550627475)) (node (lf 16577454263) (lf 8265006128515753967656) (lf 16577454263) (lf 16577454263)) (node (lf 123709085556937) (lf 950349690858405902) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 936826793187835918) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11208417415) (lf 139654889996480) (lf 129753110380604) (lf 11208417415)) (node (lf 57727649128485) (lf 954875284275494988) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911309471) (lf 9371864822732938641460) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 950352991003951142) (lf 2056347) (lf 2056347))) (node (node (lf 1171471) (lf 3309875) (lf 882798990016872490) (lf 1171471)) (node (lf 97318390243469) (lf 7527136352371890192400) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1044951125180874820) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 102816485367955) (lf 7822284265248361283614) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510062301325) (lf 950352988990685192) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429720636300764741676) (lf 6493893502061884063756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 105014166282395) (lf 954855485616971816) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638710399027) (lf 8265096200508301541416) (lf 34638710399027) (lf 34638710399027)) (node (lf 1744981) (lf 1062972117136277518) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 6494019607249497178132) (lf 974963) (lf 974963))))) (node (node (node (node (lf 1204359) (lf 8523833403) (lf 792723705108496420) (lf 1204359)) (node (lf 1351843) (lf 954870335466537012) (lf 1351843) (lf 1351843)) (node (lf 35738222026797) (lf 100067101294636) (lf 35738222026797) (lf 35738222026797)) (node (lf 12618104422855913029654) (lf 1098994317488193556) (lf 12618104422855913029654) (lf 12618104422855913029654))) (node (node (lf 900799099506311300) (lf 3408145) (lf 1099009161700474990) (lf 900799099506311300)) (node (lf 11879653513) (lf 16912769148) (lf 11879653513) (lf 11879653513)) (node (lf 12953575601) (lf 7379562420672666271798) (lf 12953575601) (lf 12953575601)) (node (lf 1826911) (lf 1004410480452206634) (lf 1826911) (lf 1826911))) (node (node (lf 1187857) (lf 3506497) (lf 855781789896507442) (lf 1187857)) (node (lf 4228210727) (lf 9372080975723843518480) (lf 4228210727) (lf 4228210727)) (node (lf 128106595131529) (lf 7822338331533634011208) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 6493893499862860808200) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 113813078204559) (lf 122606285062156) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 8560036924712169029644) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 4630618117) (lf 14020088513050675216444) (lf 1071947981517602854) (lf 4630618117)) (node (lf 99517413499013) (lf 12214255651) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 139649520484396) (lf 8389107757) (lf 8389107757)) (node (lf 15101272277) (lf 116011228725310) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624270987) (lf 3522845) (lf 9002812838871671652388) (lf 13624270987)) (node (lf 1053944578863022218) (lf 6715371526736136437776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734412128261) (lf 9298167919530025418806) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 1004407182319927344) (lf 15101272273) (lf 15101272273))) (node (node (lf 88520417992845) (lf 3457357) (lf 1099008059235991612) (lf 88520417992845)) (node (lf 3288670225) (lf 8264916051025648255006) (lf 3288670225) (lf 3288670225)) (node (lf 15772278987) (lf 9298167931624653324364) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841))) (node (node (lf 18790662152) (lf 3383707) (lf 18790662152) (lf 18790662152)) (node (lf 34638307680295) (lf 100066832859176) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535388905489) (lf 1004417075508805644) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 765699907113009166) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1006706695) (lf 17114816703) (lf 1044931881311469616) (lf 1006706695)) (node (lf 1035927981128999074) (lf 1008913531800387648) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4228341791) (lf 7379562419573154644020) (lf 4228341791) (lf 4228341791)) (node (lf 1810643) (lf 950356289404665892) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787531) (lf 3326247) (lf 7010564480006927826982) (lf 112709673787531)) (node (lf 59927477755949) (lf 9297969740255699828752) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670170696942895236) (lf 8265069188806141919290) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 116012436029500) (lf 1925351) (lf 1925351))) (node (node (lf 114909770817673) (lf 3424599) (lf 114909770817673) (lf 114909770817673)) (node (lf 864788446778294416) (lf 8264961087021922041886) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100344827939109294114947084) (lf 9372081019704308629600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 936823494652952584) (lf 15906726091) (lf 15906726091))) (node (node (lf 1279055281267048460) (lf 878301993499017246) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 9076653868811560468630) (lf 7600959370658021179432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008921229322191048) (lf 950352989393338382) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104664576181) (lf 747685509006147604) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1140924423) (lf 3187075) (lf 936853186835775550) (lf 1140924423)) (node (lf 97318121824421) (lf 1144026468625399884) (lf 97318121824421) (lf 97318121824421)) (node (lf 864796144299327646) (lf 8265096207105371308084) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321741) (lf 116009617293350) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789811215) (lf 3424565) (lf 1071950177185005610) (lf 43432789811215)) (node (lf 792728653582860428) (lf 9298023783451228373008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729796874309) (lf 8265060184905422045248) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1062965524495695952) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 9371810767442782191646) (lf 133603213598867) (lf 133603213598867)) (node (lf 130306960629901) (lf 116007604027400) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 666609714691473420) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8191210140627843104910) (lf 1008898681950724136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94905178124558541550665754) (lf 123156577386536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12544308438262509879316) (lf 116009215361044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783987) (lf 7010555462912068419604) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335435) (lf 16980599019) (lf 882795697656070180) (lf 1335435)) (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 102266124582956) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023641) (lf 122606687879206) (lf 2023641) (lf 2023641))) (node (node (lf 900812294115631236) (lf 3358995) (lf 8560036937906308562980) (lf 900812294115631236)) (node (lf 1400875) (lf 17046986878) (lf 1400875) (lf 1400875)) (node (lf 1581217) (lf 9371810780636921724982) (lf 1581217) (lf 1581217)) (node (lf 778271) (lf 1044957720505810986) (lf 778271) (lf 778271))) (node (node (lf 26939175854089) (lf 3195205) (lf 936853181466918972) (lf 26939175854089)) (node (lf 7449600043) (lf 7084306415907579953182) (lf 7449600043) (lf 7449600043)) (node (lf 8560262142083443769540) (lf 8265069196502723313736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 666607515668217864) (lf 7449927751) (lf 7449927751))) (node (node (lf 450583) (lf 3506553) (lf 450583) (lf 450583)) (node (lf 12148170917) (lf 6862999535715749363752) (lf 12148170917) (lf 12148170917)) (node (lf 8191291231262545068174) (lf 1004393985764278284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654017663206) (lf 792710504258076684) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 9463472261) (lf 16980599021) (lf 855777398426681386) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 1135014320695902262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592315) (lf 7527091336166825705524) (lf 4362592315) (lf 4362592315)) (node (lf 761931) (lf 127557510103144) (lf 761931) (lf 761931))) (node (node (lf 1155085) (lf 3473695) (lf 1044925280483246116) (lf 1155085)) (node (lf 26941055131661) (lf 7600815242275805528080) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747322053) (lf 9372080996614564446262) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 1044951123838697520) (lf 876645) (lf 876645))) (node (node (lf 97316511015049) (lf 3440975) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416605713) (lf 6862999530218191224862) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 116562057658446) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 8707601867903835865096) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 221203) (lf 3506559) (lf 221203) (lf 221203)) (node (lf 11437512784544503480342) (lf 7527109343968265453608) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12396644407632502259728) (lf 1062972117002059788) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566579) (lf 936836692953399310) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4765048839) (lf 9408965512754617893054) (lf 97867272781874) (lf 4765048839)) (node (lf 1384489) (lf 1144019869408149568) (lf 1384489) (lf 1384489)) (node (lf 8523341879) (lf 105565196386356) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 950363985986175012) (lf 1827019) (lf 1827019))) (node (node (lf 112711552868493) (lf 3260715) (lf 8560226090190170095654) (lf 112711552868493)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 116560715481146) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 130849266360380) (lf 1990891) (lf 1990891))) (node (node (lf 7674566190327676371080) (lf 3490139) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 63225878470707) (lf 7084387480700872769566) (lf 63225878470707) (lf 63225878470707)) (node (lf 130306155323595) (lf 1004379691844468744) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 7674701293364533772296) (lf 16040943787) (lf 16040943787))) (node (node (lf 10478164998019837231116) (lf 10603487262) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12953493673) (lf 8265060171711282511912) (lf 12953493673) (lf 12953493673)) (node (lf 1008921229187940496) (lf 950357387439915022) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664330421) (lf 87970862825492) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4899086345) (lf 3285391) (lf 1098982773421408318) (lf 4899086345)) (node (lf 11879653543) (lf 14227767363) (lf 11879653543) (lf 11879653543)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 1071972720931880998) (lf 8389369941) (lf 8389369941))) (node (node (lf 113809185431691) (lf 3408183) (lf 882802288551755824) (lf 113809185431691)) (node (lf 1062944631225090188) (lf 109960827043856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12101532530700077023300) (lf 113262583201856) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6778560549) (lf 1071986467847127148) (lf 6778560549) (lf 6778560549))) (node (node (lf 434197) (lf 3342697) (lf 434197) (lf 434197)) (node (lf 8929061900174174208146) (lf 8265060166213724373022) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8707854109071898132620) (lf 950373879711924232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 765699906978791436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 123705863954577) (lf 837764099630121004) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911276699) (lf 139649252048936) (lf 105015911276699) (lf 105015911276699)) (node (lf 134704738771093) (lf 1004396185324437524) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 855765297222090772) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 25233899624) (lf 1098959680723976212) (lf 77978150488493595035746308)) (node (lf 123158188531870) (lf 819754091852234787) (lf 123158188531870) (lf 123158188531870)) (node (lf 855786745484361882) (lf 7527082324569524437036) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9002984002601856041108) (lf 950363984912433172) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 110510650499207) (lf 3178761) (lf 1044949473497514064) (lf 110510650499207)) (node (lf 128104447402121) (lf 15033720928) (lf 128104447402121) (lf 128104447402121)) (node (lf 1441187619047702576) (lf 9372080995515052818484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 950357389318963242) (lf 15101305045) (lf 15101305045))) (node (node (lf 113810124955783) (lf 3178813) (lf 1098975073886765104) (lf 113810124955783)) (node (lf 7449485355) (lf 9298086833846011674640) (lf 7449485355) (lf 7449485355)) (node (lf 110514274869385) (lf 9298113881832055013440) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 720652915320127496) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136283269) (lf 3285391) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299827) (lf 8265096195010743402526) (lf 64325524299827) (lf 64325524299827)) (node (lf 100948774286038799349235726) (lf 1071979315988381704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 1062937482385784844) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 1089541) (lf 16846315707) (lf 1098968479770247204) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575925) (lf 9371864818334892130348) (lf 4362575925) (lf 4362575925)) (node (lf 1827015) (lf 116010289201200) (lf 1827015) (lf 1827015))) (node (node (lf 2885804043) (lf 3490073) (lf 8707628904894762926116) (lf 2885804043)) (node (lf 102815948431499) (lf 6862900443329807499280) (lf 102815948431499) (lf 102815948431499)) (node (lf 1614019) (lf 113261912113206) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1098994318964588586) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398541) (lf 3293511) (lf 1044942872669356092) (lf 44533509398541)) (node (lf 7449600015) (lf 92369580261406) (lf 7449600015) (lf 7449600015)) (node (lf 8560262142083443753096) (lf 123158724870216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 87970057519112) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282224791) (lf 3391869) (lf 12282224791) (lf 12282224791)) (node (lf 134702322573461) (lf 9297969753449839362088) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523156041) (lf 1004400582834143244) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 936825693676208140) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074117765) (lf 2089087) (lf 1071950180540858410) (lf 11074117765)) (node (lf 6912663591) (lf 12482723875) (lf 6912663591) (lf 6912663591)) (node (lf 69823350956087) (lf 7084387492795500675124) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 130852622024787) (lf 1007699) (lf 1007699))) (node (node (lf 3020038157) (lf 3227941) (lf 8707800041680603316260) (lf 3020038157)) (node (lf 33538124898317) (lf 9371702673355143708688) (lf 33538124898317) (lf 33538124898317)) (node (lf 125908377247941) (lf 9298023806540972556346) (lf 125908377247941) (lf 125908377247941)) (node (lf 942147) (lf 1098994319367241776) (lf 942147) (lf 942147))) (node (node (lf 88520417976457) (lf 3293521) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751766673) (lf 8264952079822667284510) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541313192) (lf 7674611221371986198536) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10671579283) (lf 878307490117713936) (lf 10671579283) (lf 10671579283)) (node (lf 16577388723) (lf 9297996775047603634216) (lf 16577388723) (lf 16577388723)) (node (lf 123709085573321) (lf 950340894765252622) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566517) (lf 792711603769704462) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 10134610055) (lf 17047716064) (lf 107762877497404) (lf 10134610055)) (node (lf 57727649128487) (lf 13423370312) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117051) (lf 9298059832039456702516) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728667) (lf 1062972118612672548) (lf 1728667) (lf 1728667))) (node (node (lf 918828891648401546) (lf 3195187) (lf 8707655929791062081578) (lf 918828891648401546)) (node (lf 95119232770189) (lf 9297996761853464100880) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893165191) (lf 9371954898024021098554) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 1071972722542493758) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3422740499) (lf 3440993) (lf 3422740499) (lf 3422740499)) (node (lf 102816619602099) (lf 9297996769550045495326) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306155323589) (lf 122606285029384) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 8781587002582412951560) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10551960982613777399822) (lf 1135014319085289502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12886393000) (lf 113260972589096) (lf 12886393000) (lf 12886393000)) (node (lf 1728707) (lf 1004410478573158414) (lf 1728707) (lf 1728707)) (node (lf 1103514964915290292) (lf 738671706776043540) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1335429) (lf 8389615675) (lf 9003056024455457079316) (lf 1335429)) (node (lf 319523) (lf 837768497676632116) (lf 319523) (lf 319523)) (node (lf 1126002723126591642) (lf 9297969755648862617644) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 974919) (lf 1062965520469164052) (lf 974919) (lf 974919))) (node (node (lf 110512261111941) (lf 3326217) (lf 1071984265401319528) (lf 110512261111941)) (node (lf 11342749833) (lf 1144037459110920259) (lf 11342749833) (lf 11342749833)) (node (lf 12953575585) (lf 102266795671606) (lf 12953575585) (lf 12953575585)) (node (lf 16980353237) (lf 950363986388828202) (lf 16980353237) (lf 16980353237))) (node (node (lf 927828394321764490) (lf 3375425) (lf 8707800048277673082928) (lf 927828394321764490)) (node (lf 4228259855) (lf 9371954874934276915216) (lf 4228259855) (lf 4228259855)) (node (lf 114912455598217) (lf 138551351017536) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 7674476113383164837896) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087049461892) (lf 3277173) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661720085) (lf 123155906297886) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300559) (lf 1004384090159480844) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449960527) (lf 738667308729532428) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 4630585349) (lf 68727329366077) (lf 855775199403425830) (lf 4630585349)) (node (lf 125905692598437) (lf 954870335600754742) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389140541) (lf 123156845821996) (lf 8389140541) (lf 8389140541)) (node (lf 1630359) (lf 14161281084) (lf 1630359) (lf 1630359))) (node (node (lf 13624254603) (lf 3440925) (lf 8560081973902582349860) (lf 13624254603)) (node (lf 1053944578930204834) (lf 9297870661063897497616) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 46734412161093) (lf 9298113876334496874550) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818512) (lf 96762593771568) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 10035389090457605750792) (lf 3375437) (lf 1098992666072973372) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 6715389548831227346974) (lf 4362477613) (lf 4362477613)) (node (lf 13893214411) (lf 113263388508236) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 1044923083607834632) (lf 16577781927) (lf 16577781927))) (node (node (lf 153933104447496) (lf 3506557) (lf 153933104447496) (lf 153933104447496)) (node (lf 134702322458773) (lf 7600878305864728363048) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523123217) (lf 1004407179904008204) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 9003074034455920082956) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221798021) (lf 14093884494345342271550) (lf 855780696961564720) (lf 13221798021)) (node (lf 127004935774343) (lf 918841539252813888) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228341815) (lf 8264979113515059462196) (lf 4228341815) (lf 4228341815)) (node (lf 1007643) (lf 1004393987374891044) (lf 1007643) (lf 1007643))) (node (node (lf 5167751181) (lf 3162407) (lf 792724797909237798) (lf 5167751181)) (node (lf 26941055082509) (lf 7527082309176361648144) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172896167502018) (lf 8265060181606887161914) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 122608297689148) (lf 1990885) (lf 1990885))) (node (node (lf 114909770817677) (lf 3490133) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318323159184) (lf 6863008537417445982238) (lf 97318323159184) (lf 97318323159184)) (node (lf 100344827939109294114947140) (lf 9372081013107238862932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 8707655911099364409352) (lf 7315742763) (lf 7315742763))) (node (node (lf 12550627467) (lf 13087408144) (lf 12550627467) (lf 12550627467)) (node (lf 12282290327) (lf 105564391079976) (lf 12282290327) (lf 12282290327)) (node (lf 114912724066449) (lf 1004392886386851854) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 1062927584633257998) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13356032135) (lf 17047486656) (lf 130852622024764) (lf 13356032135)) (node (lf 57727112224777) (lf 1008918479804039244) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551866551) (lf 7822347327737772490804) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956932425629850) (lf 1004396186532397094) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1140973579) (lf 3326259) (lf 936842186350624810) (lf 1140973579)) (node (lf 130304007577765) (lf 7600923328666862616592) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 8265042170506912530496) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1062965523690389572) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3539297) (lf 12013707411) (lf 12013707411)) (node (lf 133603213615283) (lf 8265006123018195828766) (lf 133603213615283) (lf 133603213615283)) (node (lf 130306155323533) (lf 1004396184519131144) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824868412175078228012) (lf 639588116927201292) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 105014166282383) (lf 954870334661230632) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638710399019) (lf 116559507521576) (lf 34638710399019) (lf 34638710399019)) (node (lf 64327135043605) (lf 1071972719321268238) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040503) (lf 765693304540315668) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1335431) (lf 8255266875) (lf 801730904363253796) (lf 1335431)) (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 4362575931) (lf 9371765739143089799212) (lf 4362575931) (lf 4362575931)) (node (lf 1777875) (lf 116009483894820) (lf 1777875) (lf 1777875))) (node (node (lf 7379454313395251101828) (lf 3440913) (lf 6494001601647080685604) (lf 7379454313395251101828)) (node (lf 15637815465) (lf 16912449603) (lf 15637815465) (lf 15637815465)) (node (lf 12953575585) (lf 7822284278442500816950) (lf 12953575585) (lf 12953575585)) (node (lf 794719) (lf 950373881993625642) (lf 794719) (lf 794719))) (node (node (lf 9346855575561) (lf 3522881) (lf 1062947375842558002) (lf 9346855575561)) (node (lf 2886000655) (lf 6641584558137745408030) (lf 2886000655) (lf 2886000655)) (node (lf 128107668971721) (lf 8265060189303468556360) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986815079) (lf 639585917903945736) (lf 7986815079) (lf 7986815079))) (node (node (lf 188435) (lf 3424633) (lf 188435) (lf 188435)) (node (lf 11363464594523139899412) (lf 139648580960286) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 131405532717199) (lf 950349690724188172) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 6494019602851450667020) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 2483200005) (lf 14020088513050138345532) (lf 792727003643379754) (lf 2483200005)) (node (lf 125906229502117) (lf 12215148598) (lf 125906229502117) (lf 125906229502117)) (node (lf 95509714830349899919687724) (lf 9372080991117006307372) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14564368585) (lf 122608298491966) (lf 14564368585) (lf 14564368585))) (node (node (lf 11476885643) (lf 3359007) (lf 855774093315112996) (lf 11476885643)) (node (lf 1417261) (lf 6862945479326081286160) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 950367285326413872) (lf 15101272225) (lf 15101272225))) (node (node (lf 97316511015053) (lf 3539277) (lf 8560226106682844512324) (lf 97316511015053)) (node (lf 4362477585) (lf 94568603549726) (lf 4362477585) (lf 4362477585)) (node (lf 13893197963) (lf 9371954907919625748556) (lf 13893197963) (lf 13893197963)) (node (lf 7047274569) (lf 738665109706276872) (lf 7047274569) (lf 7047274569))) (node (node (lf 18790645768) (lf 3408255) (lf 18790645768) (lf 18790645768)) (node (lf 11437512784544503578662) (lf 9297978760649094119464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53331750395921) (lf 1044951121422778380) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 792721504877281294) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2617319431) (lf 17114783983) (lf 1062946279820984368) (lf 2617319431)) (node (lf 1035920284480454790) (lf 12886237248) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8523341883) (lf 7527136372163099492404) (lf 8523341883) (lf 8523341883)) (node (lf 1810635) (lf 1004399484933111844) (lf 1810635) (lf 1810635))) (node (node (lf 112711552835723) (lf 3424553) (lf 855775192826740774) (lf 112711552835723)) (node (lf 59926672416781) (lf 9371756716550672252944) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 113262180548666) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 127557509644348) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559497) (lf 3490135) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 139654889193596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 1044909887320457224) (lf 15906726059) (lf 15906726059))) (node (node (lf 1279072873453092876) (lf 918841536971112478) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953510069) (lf 7822320299542938452008) (lf 12953510069) (lf 12953510069)) (node (lf 941365585509941392) (lf 1004396184921784334) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134706483601589) (lf 765699907515662356) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4899020807) (lf 3219847) (lf 1044939577892864062) (lf 4899020807)) (node (lf 11342766245) (lf 13826023502) (lf 11342766245) (lf 11342766245)) (node (lf 1144019871287689398) (lf 116560312827956) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8389402717) (lf 122606687060006) (lf 8389402717) (lf 8389402717))) (node (node (lf 5301739535) (lf 3506485) (lf 1098971775351881770) (lf 5301739535)) (node (lf 1062946280693907620) (lf 9371810759746200797200) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535120437257) (lf 112163071557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1062977069569114216) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3342691) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 8265042151815214858270) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854109071898132676) (lf 950363984107126792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 7674512144379207122956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 8191210140627843072142) (lf 1008913530189774888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94905178124558541550600218) (lf 9298167911833444024360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12544308434414017740820) (lf 950349691261059092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880247) (lf 8707655917696434176020) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597579) (lf 16980598971) (lf 936838893184614436) (lf 1597579)) (node (lf 29140078370853) (lf 1135014320561684532) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094124077) (lf 9371783753541599313964) (lf 4094124077) (lf 4094124077)) (node (lf 1777815) (lf 93469226459178) (lf 1777815) (lf 1777815))) (node (node (lf 1138699) (lf 3375385) (lf 6494019616045590200356) (lf 1138699)) (node (lf 3959791659) (lf 17047249022) (lf 3959791659) (lf 3959791659)) (node (lf 12953460897) (lf 7822320307239519846454) (lf 12953460897) (lf 12953460897)) (node (lf 1843423) (lf 1062965521945559082) (lf 1843423) (lf 1843423))) (node (node (lf 44531361898505) (lf 3227973) (lf 1062953972912341052) (lf 44531361898505)) (node (lf 7449436175) (lf 7379454321087469649950) (lf 7449436175) (lf 7449436175)) (node (lf 7969930299079227113608) (lf 113263120072776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 7674512142180183867400) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691241495) (lf 3539321) (lf 3691241495) (lf 3691241495)) (node (lf 12148170901) (lf 7379508369780556333096) (lf 12148170901) (lf 12148170901)) (node (lf 8781650092566125297806) (lf 950352989259120652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407344877774) (lf 7010555458514021908492) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 10000343173) (lf 16980549869) (lf 882798996190953514) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 1144021519950659638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244511) (lf 8264961099116549947444) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 127558315409512) (lf 1007709) (lf 1007709))) (node (node (lf 1140957195) (lf 3490079) (lf 1062939679261163556) (lf 1140957195)) (node (lf 59926672416811) (lf 7822176171160722800656) (lf 59926672416811) (lf 59926672416811)) (node (lf 125907840344261) (lf 7379562422871689527354) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 1044957720908464176) (lf 942181) (lf 942181))) (node (node (lf 114908697059465) (lf 3457359) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416572945) (lf 7084360459103108497438) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928820162635) (lf 9371900865823608832078) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108608430249) (lf 6494001586253917896712) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 93696104730988573316399126) (lf 7600896320263237877800) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12396644407632368042000) (lf 1071972719187050508) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852679253) (lf 1044923084010487822) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 9597689991) (lf 17114833121) (lf 855781796473192498) (lf 9597689991)) (node (lf 26940786663461) (lf 1144021520621748288) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672799) (lf 9298023803242437673012) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 1004407181514620964) (lf 2056415) (lf 2056415))) (node (node (lf 112711552835717) (lf 3359023) (lf 792726996932493354) (lf 112711552835717)) (node (lf 59927477723149) (lf 9297978747454954586128) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893181639) (lf 9298113878533520130106) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 130856044576828) (lf 1925315) (lf 1925315))) (node (node (lf 7674638247921714299016) (lf 3539291) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92484965266054652776169490) (lf 7600896314765679738910) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724082829) (lf 950337595827666952) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 7674728314962298044424) (lf 16846250155) (lf 16846250155))) (node (node (lf 1279072875734794252) (lf 10940039198) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 105565331554472) (lf 112161460944936) (lf 105565331554472) (lf 105565331554472)) (node (lf 1728595) (lf 116008006680590) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 855771900063236116) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 40134926016521) (lf 3293443) (lf 936856485370658884) (lf 40134926016521)) (node (lf 97318121824393) (lf 14228676692) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356260913) (lf 9298167918430513791028) (lf 35738356260913) (lf 35738356260913)) (node (lf 761941) (lf 1071979318001647654) (lf 761941) (lf 761941))) (node (node (lf 87420906365063) (lf 3424567) (lf 936845484885508144) (lf 87420906365063)) (node (lf 1062946280693858444) (lf 7600977371862391160848) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12101424440460528091144) (lf 9298086860234290741312) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906709733) (lf 1099008065611399276) (lf 15906709733) (lf 15906709733))) (node (node (lf 696341) (lf 3178861) (lf 696341) (lf 696341)) (node (lf 8929061901273685835922) (lf 112160789856286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707854107422429315212) (lf 1004417075240370184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 792721504743063564) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 123708011454623) (lf 1008900880973791267) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911211163) (lf 9372080988917983051816) (lf 105015911211163) (lf 105015911211163)) (node (lf 134704470204565) (lf 950356288330924052) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365750) (lf 882786895388966932) (lf 1144050111280365750) (lf 1144050111280365750)))))) (node (node (node (node (node (lf 1106053) (lf 25233883240) (lf 9002893894868871446548) (lf 1106053)) (node (lf 1008911880453079184) (lf 819754099167117364) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1126004372998078634) (lf 7600869300864496861228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9003002017000365523092) (lf 950367283447365652) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110512261111943) (lf 3211529) (lf 1062963872007028816) (lf 110512261111943)) (node (lf 11879653541) (lf 15033983072) (lf 11879653541) (lf 11879653541)) (node (lf 175926223028272) (lf 7084387493895012302902) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 93464058888234) (lf 15101305037) (lf 15101305037))) (node (node (lf 711647915559436422) (lf 3244349) (lf 7674701315354766327856) (lf 711647915559436422)) (node (lf 4228259879) (lf 116557896908816) (lf 4228259879) (lf 4228259879)) (node (lf 128107132035271) (lf 9371900858127027437632) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 6124949611188743929864) (lf 15906676933) (lf 15906676933))) (node (node (lf 98966046916740) (lf 3482023) (lf 98966046916740) (lf 98966046916740)) (node (lf 29140480991253) (lf 116558836432926) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 1098994316682887176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 1071944681640542220) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 872488965) (lf 16846250171) (lf 792724804620124198) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 878307492667850806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311925) (lf 113261241024556) (lf 68723839311925) (lf 68723839311925)) (node (lf 2023647) (lf 122607358967856) (lf 2023647) (lf 2023647))) (node (node (lf 9597722763) (lf 3522841) (lf 792723698397610020) (lf 9597722763)) (node (lf 129205167038635) (lf 7084261372214724771856) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630403) (lf 9371873831031705026614) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1099000916034355242) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 44533509398537) (lf 3424585) (lf 1062957271447273532) (lf 44533509398537)) (node (lf 11142328850567661928462) (lf 9297915704756752678942) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 855771899257929736) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282159239) (lf 3416479) (lf 12282159239) (lf 12282159239)) (node (lf 12148056213) (lf 9371756729744811786280) (lf 12148056213) (lf 12148056213)) (node (lf 53331750412365) (lf 116007872462860) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 1062926485121630220) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221601413) (lf 14093884496544902529118) (lf 1098971778305130538) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 12483584058) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 7379535397975390371892) (lf 4362592287) (lf 4362592287)) (node (lf 679963) (lf 130856044986478) (lf 679963) (lf 679963))) (node (node (lf 5167521805) (lf 3260709) (lf 8707908128071660404772) (lf 5167521805)) (node (lf 59927477723179) (lf 8264916043329066860560) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111747289221) (lf 9371810782835944980538) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 116010422599730) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316510998665) (lf 3375445) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751733905) (lf 98966650126366) (lf 106114751733905) (lf 106114751733905)) (node (lf 59929625501773) (lf 9298167936022699835476) (lf 59929625501773) (lf 59929625501773)) (node (lf 128108407095464) (lf 792708305234821128) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10671579275) (lf 900827137522073616) (lf 10671579275) (lf 10671579275)) (node (lf 12819292327) (lf 9371783751342576058408) (lf 12819292327) (lf 12819292327)) (node (lf 114912858284177) (lf 116009215311886) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852564565) (lf 7674638246268285353998) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 11208351879) (lf 17047716032) (lf 114359947362364) (lf 11208351879)) (node (lf 57727112241161) (lf 1135017070347386952) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372703) (lf 9371846808334429126708) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056395) (lf 1071972720797663268) (lf 2056395) (lf 2056395))) (node (node (lf 918828891447050372) (lf 3227955) (lf 9002803834970951778346) (lf 918828891447050372)) (node (lf 130303739125925) (lf 9371783738148436525072) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503777927) (lf 138550948364346) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 1071979319612260414) (lf 1876069) (lf 1876069))) (node (node (lf 82814444134824463330082835) (lf 3473761) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617462112403) (lf 9371783745845017919518) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912724033677) (lf 1004392885984198664) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 9002947931467330224136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10551960982613777367054) (lf 1144001175226703902) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12886376616) (lf 9298086847040151207976) (lf 12886376616) (lf 12886376616)) (node (lf 1990867) (lf 1004417075643023374) (lf 1990867) (lf 1990867)) (node (lf 9298262528114529304756) (lf 9002749779680795328532) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1597573) (lf 8523833459) (lf 747687708834709540) (lf 1597573)) (node (lf 352291) (lf 878307492533633076) (lf 352291) (lf 352291)) (node (lf 9224227823600260169882) (lf 9371756731943835041836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 581655) (lf 1062972117538930708) (lf 581655) (lf 581655))) (node (node (lf 110512261177481) (lf 3293453) (lf 1071986464424575084) (lf 110512261177481)) (node (lf 15637749925) (lf 1144037463741677664) (lf 15637749925) (lf 15637749925)) (node (lf 1581247) (lf 9297996782744185028662) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 1004407181917274154) (lf 16980353229) (lf 16980353229))) (node (node (lf 927828394321764486) (lf 3408193) (lf 8707908134668730171440) (lf 927828394321764486)) (node (lf 7449600049) (lf 138548129792016) (lf 7449600049) (lf 7449600049)) (node (lf 128107668906181) (lf 139650862661696) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 8559919828922833928200) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087049461892) (lf 3252619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299813) (lf 9298167906335885885470) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405666967751) (lf 87970326142988) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 8707601870102859120652) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1409392645) (lf 14020088513050675347548) (lf 882796797167697958) (lf 1409392645)) (node (lf 99517145063557) (lf 1008906383028650038) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 2023575) (lf 14966587452) (lf 2023575) (lf 2023575))) (node (node (lf 10403045515) (lf 3473693) (lf 8707655926492527198244) (lf 10403045515)) (node (lf 1053936882281627786) (lf 9371657637358869921808) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 55530505183301) (lf 9371900852629469298742) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961569) (lf 116010288382000) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10035389090457605734408) (lf 3391821) (lf 1062977062656868412) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 6862963501421172195358) (lf 3288702993) (lf 3288702993)) (node (lf 15772262603) (lf 116561923440716) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1071944681372106760) (lf 15503777959) (lf 15503777959))) (node (node (lf 18790662164) (lf 3539325) (lf 18790662164) (lf 18790662164)) (node (lf 1098977826827436180) (lf 7822239234749645635624) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53331750412305) (lf 950367282910494732) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 738678309348737038) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 7231862348606289805445) (lf 115457101795695841518534718) (lf 882802294725836848) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 954868685058244672) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 102266661453876) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 950352990869733412) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017446539126980612) (lf 3211559) (lf 7010555472807673069606) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 8264952072126085890064) (lf 59926672416805) (lf 59926672416805)) (node (lf 7822338331541218279556) (lf 112162668904506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 107757710114876) (lf 1876163) (lf 1876163))) (node (node (lf 114910844559501) (lf 3539285) (lf 114910844559501) (lf 114910844559501)) (node (lf 105564995944592) (lf 7084369466302363254814) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344237589254090412032012) (lf 138553498501216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 7674647250169005228040) (lf 16040960235) (lf 16040960235))) (node (node (lf 837756402512576650) (lf 1135014318145765392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16577388711) (lf 9298023796645367906344) (lf 16577388711) (lf 16577388711)) (node (lf 123709085556881) (lf 950350790370050062) (lf 123709085556881) (lf 123709085556881)) (node (lf 112434676543674628493180980) (lf 1071934784022216718) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 7305658333200028598407) (lf 16913268928) (lf 134151156957244) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 13691805772) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551866527) (lf 113261777895476) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 1004399485067329574) (lf 1810525) (lf 1810525))) (node (node (lf 1140973575) (lf 3375413) (lf 1044928579018129450) (lf 1140973575)) (node (lf 130304007577741) (lf 8265006115321614434320) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 109964048269376) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1062972120760156228) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3162467) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 105563719991326) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306960629957) (lf 950356287525617672) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944442740780) (lf 7674485122781442850828) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 8191075032088930599054) (lf 1008898681950502947) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064487979) (lf 9298113868637915480104) (lf 33539064487979) (lf 33539064487979)) (node (lf 12544308438262509879364) (lf 1071979316391034894) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974903) (lf 8707628896098669903892) (lf 974903) (lf 974903))))) (node (node (node (node (lf 1597575) (lf 17114833147) (lf 90170691387428) (lf 1597575)) (node (lf 1400995) (lf 12080021539) (lf 1400995) (lf 1400995)) (node (lf 68723839311931) (lf 7822257251347178405932) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827033) (lf 122606553661476) (lf 1827033) (lf 1827033))) (node (node (lf 900812293645844612) (lf 3457297) (lf 747687702123823140) (lf 900812293645844612)) (node (lf 15637749897) (lf 16913031292) (lf 15637749897) (lf 15637749897)) (node (lf 12953460897) (lf 8265006136212335362102) (lf 12953460897) (lf 12953460897)) (node (lf 778319) (lf 1004417077522071594) (lf 778319) (lf 778319))) (node (node (lf 26939175854093) (lf 3547567) (lf 1098976173398392882) (lf 26939175854093)) (node (lf 7449436199) (lf 6715371534432717832222) (lf 7449436199) (lf 7449436199)) (node (lf 119311039013001) (lf 112163608428616) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 7674485120582419595272) (lf 7047274567) (lf 7047274567))) (node (node (lf 253975) (lf 3449251) (lf 253975) (lf 253975)) (node (lf 11363716799950764785684) (lf 9372080983420424912926) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 131405532684431) (lf 1004392886252634124) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 765688906493804556) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 4630683653) (lf 14020088509751603462204) (lf 801734202898137130) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 12214362166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 6863008549512073887796) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 116011631378500) (lf 15101272265) (lf 15101272265))) (node (node (lf 13624500363) (lf 3408159) (lf 882795691481989156) (lf 13624500363)) (node (lf 26941055131685) (lf 7084306408210998558736) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 138550679928886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 950373882396278832) (lf 15101206689) (lf 15101206689))) (node (node (lf 114908697059469) (lf 3359055) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416605737) (lf 9371720695450234617886) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772246155) (lf 138552156323916) (lf 15772246155) (lf 15772246155)) (node (lf 7047274537) (lf 7674584199774221926408) (lf 7047274537) (lf 7047274537))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 9371765736944066543656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750363153) (lf 1044957718492545036) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 87970460172302) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4764803079) (lf 17114783935) (lf 1071953479075741744) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 13087801408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705567) (lf 7822284277342989189172) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 116009483075620) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743109) (lf 3162411) (lf 1062940778772791334) (lf 95117487743109)) (node (lf 33538124849165) (lf 6863008529720864587792) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 129756532932668) (lf 1892547) (lf 1892547))) (node (node (lf 114910844690577) (lf 3359067) (lf 114910844690577) (lf 114910844690577)) (node (lf 32439284441139) (lf 9297978755151535980574) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939109294114897932) (lf 122605076635662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 1062924286098374664) (lf 16846282987) (lf 16846282987))) (node (node (lf 1279072875734843412) (lf 1008893184392323102) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 12282405033) (lf 8265042157312772997160) (lf 12282405033) (lf 12282405033)) (node (lf 1008921229322190992) (lf 950356287928270862) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139104664461525) (lf 792721505279934484) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1140924421) (lf 3227907) (lf 1062953976402378814) (lf 1140924421)) (node (lf 92919941079177) (lf 14227767331) (lf 92919941079177) (lf 92919941079177)) (node (lf 1144019871287689374) (lf 9298113875234985246772) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 794717) (lf 1004407181648838694) (lf 794717) (lf 794717))) (node (node (lf 5301854223) (lf 3522869) (lf 9003074050948594499626) (lf 5301854223)) (node (lf 8707655931444491223180) (lf 7527172381168909221904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 9298077853035035983936) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1062977070374420584) (lf 7852564549) (lf 7852564549))) (node (node (lf 172051) (lf 3211625) (lf 172051) (lf 172051)) (node (lf 8929061901273753084066) (lf 109961766567966) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8117504253868195217548) (lf 1004407179635572744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 738678309214519308) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 8191210140077751713934) (lf 13087604776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178115550791936065562) (lf 9371954888128416448552) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134704738771141) (lf 950350790772703252) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 801722101559345172) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1335443) (lf 17114816755) (lf 1044925284241702948) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1144013269854748707) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860077) (lf 105564659515436) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728711) (lf 116009886548010) (lf 1728711) (lf 1728711))) (node (node (lf 1006739467) (lf 3408153) (lf 765702100633337892) (lf 1006739467)) (node (lf 3959775243) (lf 1144052856904466556) (lf 3959775243) (lf 3959775243)) (node (lf 1597507) (lf 109963377180726) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 1062972119015325738) (lf 1827023) (lf 1827023))) (node (node (lf 44533509398543) (lf 3260741) (lf 1071961172301299772) (lf 44533509398543)) (node (lf 4228177935) (lf 7527028273677414498334) (lf 4228177935) (lf 4228177935)) (node (lf 8560226109437932765320) (lf 116561655005256) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 738678308946083848) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 16443154611) (lf 7822230227550390878248) (lf 16443154611) (lf 16443154611)) (node (lf 8781650092566125265038) (lf 1004396184787566604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654017663182) (lf 7674638245168773726220) (lf 139654017663182) (lf 139654017663182)))) (node (node (node (lf 11074084997) (lf 16980549853) (lf 936842191719497770) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 878307492936286266) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956091) (lf 100067638165556) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 129753110380627) (lf 761883) (lf 761883))) (node (node (lf 3020005387) (lf 3522847) (lf 1098968476816998436) (lf 3020005387)) (node (lf 33538124898341) (lf 8264898028930557345808) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713432342661) (lf 7527136375461634375738) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 1062965522348212272) (lf 942183) (lf 942183))) (node (node (lf 97317584773263) (lf 3539279) (lf 97317584773263) (lf 97317584773263)) (node (lf 11215908654132547092496) (lf 7379508364282998194206) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 747672308961034248) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 483355) (lf 112163272884259) (lf 483355) (lf 483355)) (node (lf 12819292339) (lf 7822257249148155150376) (lf 12819292339) (lf 12819292339)) (node (lf 114912858317001) (lf 1071979316256817164) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852679221) (lf 1071944681774759950) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 10134560903) (lf 17114833089) (lf 1044932980823097394) (lf 10134560903)) (node (lf 22542605918217) (lf 918844288233209928) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341855) (lf 9371810779537410097204) (lf 8523341855) (lf 8523341855)) (node (lf 1826971) (lf 1044951123033391140) (lf 1826971) (lf 1826971))) (node (node (lf 774698310208405636) (lf 3211569) (lf 7231916403891613597738) (lf 774698310208405636)) (node (lf 97318390292645) (lf 7084387473004291375120) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503794375) (lf 9371900854828492554298) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 134154579509308) (lf 1925283) (lf 1925283))) (node (node (lf 7674638256168252850316) (lf 3318163) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 92487031319406406334308386) (lf 7822257243650597011486) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130305886871749) (lf 1004380791356112904) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 9002893888271801679880) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302559) (lf 10603749406) (lf 1302559) (lf 1302559)) (node (lf 105565331554472) (lf 9298077839840896450600) (lf 105565331554472) (lf 105565331554472)) (node (lf 696403) (lf 950363984509779982) (lf 696403) (lf 696403)) (node (lf 1135041812513980628) (lf 1062937482922655764) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4899282953) (lf 3326211) (lf 1044942876427747396) (lf 4899282953)) (node (lf 128104984289447) (lf 1135023667417153620) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702576) (lf 9371954894725486215220) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369933) (lf 1098994318696153126) (lf 8389369933) (lf 8389369933))) (node (node (lf 113809185431687) (lf 3506487) (lf 1044931877553012784) (lf 113809185431687)) (node (lf 3288686631) (lf 112159850332176) (lf 3288686631) (lf 3288686631)) (node (lf 12101532526851584983048) (lf 9371873836529263165504) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16443580645) (lf 1099008066416705644) (lf 16443580645) (lf 16443580645))) (node (node (lf 5704687637) (lf 3244397) (lf 5704687637) (lf 5704687637)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 1044957718224109576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 87970325954572) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 123708011454609) (lf 1008900880973979692) (lf 123708011454609) (lf 123708011454609)) (node (lf 138001528610987) (lf 6715425585324827770924) (lf 138001528610987) (lf 138001528610987)) (node (lf 9003002018649834406084) (lf 950357387842568212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913385) (lf 936830091722719252) (lf 7986913385) (lf 7986913385)))))))
set_option maxRecDepth 524288 in
private def p41840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d41328f4f1e821e9c0b192311eca4794471887312fa26243b787cf0a76489a8f2c72b0bf6084c8f252318e961c4c9185233a3c23d9c7a98f63105a1bc41098703047a1d0c1cd87110e423d3c7b282110f4e1d2c54a92318ed248be363897d133e25ba8f2d1e506c148b639985fb241a2e9428f922ca457084c1d3920d047a1c0c7b0851f245548b639c8c64a4570e9c2fd922998c61ce45d152278bd617b426a8f5ca44b01a43185223894a13524c1c2e7130548860368630a43f47847b38f531ec620b4378876ea43b247443c897f0edd486e25084b90f9e247c90cc9851319485e29d80e0a3c347847a9521580ce0952909d1c51e92084c18583091eca3c5c05887a0a423094412980110da60aca8f0c98324060b94386821323c20ea411e51e1a3c23c32901c70d04260ea411c49839e8a47147a491a30606260c0338f1693073d148e28f490426468c18282550e563d92440c8811305474e4cf88cc8bf70dfc8e28f49042617ec8e982b5047208dc38480451ec60b5478651d386fe17ec8e2821323a61c2411c823d05ce002c0248f531e3a0e441c18f671e9e1ec49018378a3a717ec8e9520d84260134387823ca3a748347b3837f238a3d241098f53070a0e447a78f1d009208f4366913b07820efc8e9520d9ec60dfc8e28f4904261c3411e800b004a011402680491e1a3d7478e920d0e9a3d147a983831e9e1ec48ee837907f20f048e9d1d31eb5483e3908742a41b3d8c379854b09421c343b5897f10f2247425c85eb1ea60e0c8db8f4ea38f1b1c44089748bf7471c2fd8f4ea3af25f43b5853b0a9646447ae45fb86fe475c7ad8f53070a3d9c2fd920b891e0f822fdd1d71eb60dfc8e28f491af635f47a983831e3a09d414783c9079601247a0830b06123d9478b81910bf617f4318851f2413129c03485970e5213a2903c77f240b1d443a9866ca4073d147a491a306020f447ad51c7a38e3c740b6804906fe061a8ebd1c51e9209d48e9c3071e81471e8e98f45238e0b948eb520183a23c328ffc3f923b30c1c7ad51c7a38e084c1bf91d9047d47f61688f52a3f71ec43f051d38536471413a91a2a38b47148e951df84e6084c8fc823b0d921b2c8ef51f9800e002412a86d3055d47de3938742a3eb1d5415751e791d23d6a8e0c16306b923a618991c11e8921ee43d88e8a3830c8418f91c0a387479c8e151f3894a013438784d0a3e3216443651ef894a013438784d2a3db0fe43d051e7a3ce3caa8f5c99f11ad47a63aa8782a3cf04fc1a751e58762094a8efc2550aff004415745798afe19542bc51c584260bac7a98f0d23c247147ae870f23be0a1c11e51df9ea60bac78683a723bd223e4af888ea38b0bac78682df1e8a02841768f630e9a083c7a982b50de6152c8e291e51e9e0fbc15188d710e625f43b681d1105a3c741d68f66a3cb0e848ef51e3931e24728e2c2eb1e1a00cc1768f630a961bcc2508f5305be3d148f080a10e9a083c15a8213050e08f4366870d1ece20b43b6897d12fe21cc43c88d7123a0a8c25c83e907de17b47a791c51e39478602491df83a23c728eec7b106f5474e8ed91d2a3ab3c348ea8f1ca3b7012478e91d9808a475e78691d583a23d4a8e9c28723a23d74109823704760dfc1d3839b07521b2c37387091e3a3d3c7b38f531ec6058c2f682110f4e20b43e7898910e6238c1b183e907de0ab47a251d184260134387823aa39f25fc8e6c98f1189472e37a8035044d47263af80b70561471e3868f6707223d4a8e2c16d06f5470e18a8f16a3833c5c7b291bf816246f63ad82ae8f131a1431986b88f0b1e143658788a37722448dcc9b31169043e3808740821b0434008810ea36f1ec41d187e4a36b0e7c1df83e0a36746d48d98aff0b4a2c0a8dacafb1a2e16a468e51b38b6616b46964f5f894200e425c84b51ebe13cc2f68f1c9ebf3d9c2798f5ea36302dc33651af81621d5415951ad8e561d3c3d151ab8fda20148d4c487234f26544cb89108e8f1d1c5bb51a5930e24a28d1cf411e920bfc7a251a18d3a18dc2e886b88e8f1ce459247458e8e1b243a2519f8d3a178c31986309e73099412e8f38a33b1a742e0852d0b3545c634f91708a1f02ac17080de8a07143c2818630a3371d6c3ce4dab9b5636b431851998eba0aba8cbc827104a1b928cad15b03ee464e0e380228a4b1c64123451f8a4a186428f5191894a17f438584d4a31f215c43647578eb21d5c336518d92c6462e4d38948a31319f42f8918783aa46164a59183932e22b28c0c67703aa1aa48bfc8ab22fb269c4b1517b8a52153a8bcc6370b8a13748b791730a4614cc8bbc7210f3545d634f84dd0a5a16fc2cd51738d3a17148b8c4dd0b3d45be26e869d0b8a166a8b6c81d10851e863ad82b28f3f1e84369879ea2d706cc8b4c8b5136622728b3c69b0386204c0f291659092458e45e896b1375458631887fb0dc9457e0df841907e525063af866c880f246c4d08940880b101c3358404a2bb1d343b4515b833e07140fb51598dfe1d028abc411090545563b887770dc9454e20a84291831454634d81b92295453e3b987790dc945360e481f0a297110c8a251498d2a19c4355514783e207140c35145833a078a8a1c6730b6a153a8a0c6730d2a16d4353513f815202b4336513d8dbe1b2c024823ea27705b41bc51398416088a89bc04301c1) (ReplayFast.packedGroup 6 0x10c7af44039182267c46b83dd1ec60f2479b805907d23d2410c820b0e9a0a8c29280a51eb63c5c2458135069d0f7602c8f490432100c1ee840107f63d142928f5aa46708641cf87b106f1149618c83130a4a3c5c0338f408807457402c8f4904320f2479b820b0ea21ed4201881d06f23d4c7a2837f073a0e7c15f8f1d1ece00d437c82271192257c490923307923cdc7b386f90f021e1438386fd1ebf14ec7ae8f5f1ec10f766bd8d7d07ba14ec48e91d51eba3c347a9923f07923cdc01c86fb0942457410588752386089c2f588c9097249064af8920a47f0f2479b82d71ea548f643a8f52a387074478e839d03150f7602c8f4923860b8c1778f5308163d14786848b07ba09ec1a18f41062a3c5c79581ed040121d610c83c91e6e0dfc1c7887506f148ee37e920e87bb074478e839d07b9470e10c8d7b1afa470c3aa82af016e19b44208784a473474c46051c39e8a01647a4840b091648e48e18f40a473122c13d834aa45b039c8eac5630ae619b28aec05906d63d2410c83e107c6122c13d83411eb623a47a0452586263d0413d825080b33d2424c922d07823d041df8f5b22ba086402c8f670a4a477202ccf5322ba3d2491c80591ec20a541f3405987923cdc1e08f41077e3d6c1d891d522ba3d2410c8261242601641bd85258032149291cc4991e91482e0b68f658086061a292c31306423d143d08f6480b31b6c1e48f37041623044cf88cd24723d84130852500b20c4c78b920b1e8948e636a86cd052a1d0a91bc3131e8948b68ae83e0a3ab0f2479b82191e9247547a282bf1ea547567a983c91e6e0b5c16c91d51e1945767a4821907923cdc7a9915d05ae0afc16c8f0d1e8a47567b180ab0eaa48b28aec39f1ece0e7478e8f531e9208648ae91d5246e0df41df83c11eb63d041898f4505c202ac155523787923cdc10586f906fe00d411388c5131e25fc00c800b1e56052c28780df01c23d14177853b1ec620b491ac74d0ed947561ce91d4a4571c8c372522789160d428aec39f1ece0dfc1ce8f1d1ea63d2436686db0dc21e94913825b052a09ec7b08f4124563d8c8ae88290f0248ce1779200a2bb3d241bf839d1e3a3d4c1cf8f670d9a1b843d2922704b60a547b0827b1e8248ac7b183c91e6e082c37c8035044e231c4c2898d0f9e48042f6915ca4570f2479b820b0df200d411388c5131e25fc38c88c7130a263446189a112ee20b43e785eb0bda48ac7ae522d85c20ac2915c73b0ede13ac29d84cca44f3d241b4849907c947f62708022a3db1b543668742a34712842f684b69e933d248d191ed078208648fe82590e563d941828f4507f20c3c7ad521b86063d128fec0671e2e0c0c7a283f9061a3d6a8f6d1a307823d2410c91ed0022006412c86d506f947b610c91ed04b2004c033837d1e2e1b6c18191fca3db1b4c39582b31eca0c147a251a39e9208647a0830923460c2c1838f171eca3d6c05891eca427082c37c838f044145767ae804722b9482e05882b2a3ff1d2c3b451fd85663d128f2c6350c61476e02585fd031d47160368256a323012c8c84475839a072c01143c988ea09d41e491c5234547660b68186a3af26cc4c848e58db61e6a438c871000921ce03382af0da60962357c1cb08110f2610983c907d221cc3ad82b308ea09d47a080b10d5d21d63d88f66879321cc1e48f4f08ea09d47a088750d5d233e384878090eb11d413a8f41238a3d2410980b123fe1e821e4c47504ea3d0443983c90d5d21ce8e28f4908ea09d47a0830b1ec91abe8e28f4906123c5a1e4c47504ea3d041e483b31eb60ec4247885908f217ee0f68f2a87930f2423a828f1ec209d47a08719041a476c12d85fb04260d7c8e0835d0d7a1b043d38f1d00063d9c02483ad048e1c3411f88cd05ce0b944398f6323ae3c321e4c47504ea3d048e28f4923b211d412d82751e820a3c7b088e510ea233c10691c51e92084c6bd8d7d23ca0ec41ec83c9079614949098309061601441ff83fd08d63c5c7b280b10eb6041c08882af0b2a165c172866d0c6205843578204a3cb11d413a8f41238a3d24109830906163c5c7b280b10eb60abc114920aa3c311ec1f051db856a47147a482131ea60b4415c82d31e1a3d147b180ab23e945762f585ed1eba260e252857109a925f631a8602923b15bc2af866c88eb47147a4821308ea0ad448e823b008a47f4786491d88ea47147a487091ec60b4c7a94475a3b611d2471c99f11c5220e0d988799106229a23ad1e11ece3d4c4c18f63105a1bc49158f1d0bf6084c6bd91e508ea1b0436287a71e9e0e6c906823d1eba1c0c2f680371ec21da44bf8879123a12dc39c8b9f0d1a181a23ad1e11ece3d4c4c18f63105a1bc49158f1d0bf6084c23a8f4f0736483411b8f5d0bda00dc90d87cf0a96262c786887905ca25fc8ae8f4488eb260c8f08f671ea63d8c41686f124563c742fd821102c625f443988e306c60d841f483eb07623d6c24792270e061c3c7b08f5d094248c47b2885908e9489e7a985fb24563c740b1821112fa21cc471836307de3d14109823b05ca480290fc6670af525f68f08f671ea6260c7b1882d0de248ac78e85fb12fa26243e785eb0bda3d74252870f09aa14ec90f498384261c244c1823aa3cb48ac78e8f5323c23d9c2fd91c51e923d8c378882d24663d849168a9518622a445fc8a970736)) (q (ReplayFast.packedGroup 6 0x6140c18022a65b1a8c0d281c903ed4cae21887c524854ca622a8848a64f06fc20c817b03ad4c963468842a647031c0ea53218a5a19b298fc7d10dc94c764018391035d4c6e2128482a5a71a5433a880b25a522d645a89b103c619344245319835e30344015317830219f43e59244a62b269c4c95313916225ac4d653118cfa05f40cb9248a59320343e2841b106520069648800a2cb45940f1530f8cae1964204530d8bbe4c2e3e185f28c07178c3ed8602a4bb1a8c92e5309882e120a983c85d08ed4c1634187c325014c0e3f6843f24b54c060f192ffa402121a97ec59102194bee21d8482a4eb19643289274a5f3462c4c952438d2a19d492148fb876e0fcc47d92f7934e240a8ebd1d7076d23e64d988f8a5eb264c40151d7a3ae23e2979d26b132125464d989510c254bc63f987f70dc94bbe3269262a5db49bc24352eb8c9a497a48ac91712294ba64dc893d930e24f2973c17d0f864922972d1430aae192c41681d8a5c701ec0d952e18882120a96fc17d035d4ab634d845d25594b760dc869b0cee1aac4b089b3116a4b6e22c9144a5b3031c7c252d78f8a200a96ac6950fde204c22892d3909249b435551bfa37e102a968c4150872120a4bac355076d0ed637586c712ea242c476830b076a0eec0b28362a2bf0d5c8af52cf8d4611bc8a652cd8bce19b2965c79f1c914b263068500a58f05ec21881d6a58b1c0c11c52bf8d464afa961c1c500454ab640592ad22894b06313862f257f118c8a652bd8cee1aaa1eec5e307b94aee355819712da078c45fc917117d4ae634385cf0d714ade45c83b7256b265c47e52b38cee1aac0d792b192ca4abe4cb88a0a55b458c92f5225a44a078a955c9a7134a20d2954c385136623e41db5259888a496493151e7a3ce26c24c5c98f131549e693c88b4a54f16443ce52a59042207c37252a38086061c00c80e6a543179c40f87b6a53f0c74881529d8d42208c237885aa53704042cd52998bc61a2c30152978bc6180a94ac4bb0bfd4a4e2e1852d0aed4a4648988bd03c94a3e37e8780a51b178c2ff528b92d625a21bac16d06e94a260df841503ad4a1e0eb92859156227a8e1c1b9032e470c0f15283a2d206ba04dc4e10c61026604c800701354a060be92458bbe491293fc365080949f64068417106549ee1b28408a48f1a6492352799366258293bc6a308ce49d60d281f0a48f1aac4b089b3116a26c49235273838e03e40f752498bbe4922938c48324df25a44b58912a4db2584935c9b3136149a68c89080a4cf04540ea5265885a4712931c6990fe21114424526183921a8c8a68409033e06941bc525f8d321fc422e8848a4bb11ac0d2914ca4b7212492cc9b113662434241525789ba148a92ac9a71349494e34d843d0386078a928c9a9129617ca927c9632291252e4cb894aa49b177c2f9918d2291492e4d389b4a49317cc0d789499292269c44f524783c6184442452458be6252c4cb88ad03ad490e41986ab22fb45f44d2523f8c9a20ca45ec96b117922ae4d388aaa47b25a44b5899aa46f110c8a892258906480645a91e7936624328e2c80b1065470e0eb88b5136622a229bc1cd0a6e19b23c4c69d0f11457626c84fc9ec7071c0f842238072088a7afc68b097618027adc53522dd3d2605591bc919b0204466899f11093d16397872d0c613d063ad879a9e2f085439791c49afb1b6c36f817106f535ee02180e6981b266c4c6c96b1149261605580de9243238c46049098dfa1d0a474c6ff0e85235e3aa80ab05d20ac2074c0b50cd90396072800901d115fe395875b0afe0962462c755055921d6393827f0e851e9638587e08bf71c9c13f92148bf3041c03286308a4b231c21a84d5930a2422201c1ed08e50f76342860280b302c415740019e92126400083c11e820efc7ad8f49043201641898f451e3a3d4c47482e12401016600083c11e820efc7ad8f4900b20f74171923687bb086400083c11e820efc8f3405980020f047a083bf1eb6086447483c91e6e086402c800106ca0f0c1df836f07823d047b183dd1eca3c340188f5b06263d14464895f12421bd41e28d7b1afa0a9418f8f17080617ac04e8f5d094a012c2fc92250045100e0008f5300b20d941b78f6523863c321efc25b06a10f761e48f37000201641b7836507ba00c47b28f0c87bb3d4c1e48f3705b21bd4000805906ca082c11180a584b60f9a04ec4a10a9612e2000c3c91e6e0f747b1800105b23d4a000cf5307923cdc0008f0d00620f747b1915d24663d9c37c8219041621d44168227118e26144c681d123863c742f5839d22761e943e7400187ba3d8c1e48f3722ba48cc7b386f900b20fa47a482190416100c1708f531e8a21d4416874d0002089c46088c5133e263c46b897f05461db4292809d014a14ec7ad8f17026a038400385fb020d00061ee8f631e92100c1708f450e9a45749198f671ea620b443a83c91e6e1be402c83e90416000401a82a31e3a236446b839d131e267c4628905044210d412d847b07bd100e1ee8f6322ba48cc7b3821907923cdc2018025007200d47ae8f1d094a0e7489d86cd0f6a3d4c43a882d181a210c347868d09a9100e8ae923d07ba3d8c1e48f3722ba48cc7b386f900b20fa47a4820b044e2314464898f12be241c49084031e8a02ac7a9882d086a11ec795814b06a6143c0728295008e) (q (ReplayFast.packedGroup 6 0x257c26d494592be2512445c95f1115255e4cf895690e3267c43846c792e21b1a4abc96f0d8d25564b986c68c9f2574327495392b6193a492c9570c9d226e4ac864e8c27254c309487f92aa184a26dc92509b5059e44d8166800b21fc002487790ee0012a04c7ed2673204c0e19338a80f1c64123c20d048d50160ce81e38d36078a354c6950d5105be1cf87b102de0f0c1bc52958c6a1a2c94a484d8d3221328a5c69b22954d663469358a5731a7495c4f638d463d8a1bac21906e9016610b8058a42b085490a4f49842e3d228d7c217235d46de38691b6a3bb08648ee51998e56466a7a7c21723311e8610b87a0847f084c11f423d842608f2266c4a50999134e25284d28f6f179c3db41738bd205ca11cc213047108ee109823a846f084c11b4257842a095a12cc21504b10aae10b82aa8d731a7435c4255842a0952129c21504a5094610a82508c0f178c30346018bc61802302c5e30c0914e62548538899f129426744d1894a13422cdc69f0b3513a625384e88567085c15942ad842e0ab2158c21705610abe10b82ae8b3b1a7c2ce45998d3e16622cfc69f0b3d168634f85a090b71a8442d4f3787923cda000c0011e9d0dee10c837a86fb08641be437984320de21bbc21906ed44ee10c913a83eb1a8c0fa41ef8d4607ba8a6c6a3229907c635181f083e71a8c0f952ad8c6e4ab2996c46b26594a863f992a091af085c46b45fb842a17ea8e4c2172391477e16f91dea2b71a8c8ad41f78d4607daa01c4df0c6150060f0864b0b094ffe26e85c70a454ff60cd86a78d2a06cc95886a6a7f7220c8a453f98a5a15ea441c88312d94fde9798802a7eb00ec04853f388e249d29e9c80b0fda4f4a9f8c19b07754d662f187d726b113fe39c84fea7df1a7c26e8630a7d7116c96953dfa5ee22da939c6a324e54af62f68ec491431f3445052ad8d3a1a1c2e586b8a4a31a0c0df842103ad25a63e693ea925306e495648a18bbe1a0c21888a0914b25344d648a19066060492846ab8d2a1aac4b4896512d6265c4cd88a1278517fe34a92bc89ff178c03f93df0c2218340d988a3114a261c4b58929133613fc40384ab0f7217fa9f6c0f901fa008a985c68326154f0e03f873927854fae341843127254fa634a86aaa7cf06e496d53e58fde200a9f1c421101a490a9f0d28703694f7e2f1873927b6201430789991336261c4b58929114a13fc0da84ab02ea18029eec45f22c94f6e03f87390366303440253d98d0e17042ba53d78e161f7a9eac7ed10161a0c21887c527a7269441953d18d36065c0f153cd8cfa05f4944535182fa30a2962c21325894d2e60f934b279a4d4442e8c2ca6a32e6460d841526a14f3e0ba9296a79b307c9e68415278230ca9e6d34b1835206e40d88190dc94f2e2e18574a79319643358842924f265c49345f18bbe05f494491850be14f1e95881b4925722844cb89110905229e45384fd122e24aa459c91711654f1633e817d036a4a1494453c3a73a06ca9e0c69927814c0e34c8813082a4c0a9e0c81326054efe4028991136326cc34c89b11091239e4c788e6a77b48f440253bb915a4abc0da53b9913a492e4d989b122bf204c34c84510fe22122481c7f122be4ca49258902a76f19dc9d9c813037e4eca8afc81308a2457a9dac0c71f054ece22b9246a5371a8c26e85c725354ec63f78804a75f0ccc1219026a653204c34c9328a75b036401153ab8bbe17c29b8c0c703b14d2e9b88c1f26962e6442e88b518654ea62ff929509821e0a9d3c42502f64e969b28488a74705ec33e87cb24914e8633e939f82fa4922980c69b26014e763088804a73722ac48748fd9172265c47e9348a7331ce4610450189b214029cbc93711214c8e3409322a48b19f49225395907a15e29c9c18124894e4632c8842a6ff0e2c1c281d6a6974dfc61648b588961fb434d8197269622d243ec00512be21f29c7c67703724aee34d92baa71b10149c5c1cd237b085c8de53898dfa1b929c3c197035d4e163eb86e4a70707349c0c5310cd94dfe9b88c1f17324d6e223935aa6fb01e40d951458d3611748a252db8d364b6a9b8d37116694dee0638f7c929b25ac4a64899922e22629bcc069021524de4d98936a6ef1c843cc537183924dc41f283e726eb207493d5373867a2b229b8c46b07c94dbe01d80dea3eb085c8fa536d88b64d229b5c17526cd4da647c890ca6cf193431e81d6a6cb06bc9b1d2af12214d862ef81810f9619f42f952958bc64a529afc0c70b5204aa7afc5e31ebd4d7648a8488a4df1a5495e926f26354d4634a92bd12d225ac4899350a6b70cc4976c69525d94d6626085fe89931324027497d8bc61a343ed897ca37f1fe48df929ca6af0cc49aac449090d4d4e12190cea6a30cc4244534f87ca0d941f3534d80e2148a9a5c9b3121a264444e8487100a09bc0d9534984860eea976d2ed25794d1e1988486a68b066c1dc826703654d0e0be81d6a683065c98ac447244b1a6c91252538fda202c224925a934b200c98a89a4a40310f40cb84832402494a948c69b066a03c49488484a67f4954487533d8d0605ec963933ba50a06ba8dfc82308da07248df932ca673115c8b2c69922c94cde0bd87c526314cd60d691838d02031c450918303a94cce34185df02fa1f0c2f992f9a5f2200a92dc69924b54cc6405932aa617177c0be930aa65f) (ReplayFast.packedGroup 6 0x65c0dc817d0cfa528c2f98947129e46e4459926703c155864308b36aabf05ec79c40bd818e02f4aaec4b52ab7248c0025559808a037a439c0b110e5519e2339466aaaf05f4a0f5555a3164c2aaa9c5910bb14e2e1b288232a3e1fe4202938b10b5233e3aa88ceaaa34944aa7d17f0bfd55364ac93e4aa9702ac1575549876e551e47c889caa8b01049115543895219b2aa0c0f703c154fea00923d229154f633886a8aa771f0c60653eb8fe24faaa9cc62f03ed54de3af82aeaa6b1d7c05b82ae92eb25d4204553391fe4ad445e92eb936e4baaa98c1c926e954be384952d808a08faa95c7ed100554a63f69328aa4f1cf439f86e4aa4b1c14a91c74f0dc9548603c86a6aa3f0d94a8ec8230811530607994c10b0d546e3258552aa3303cc094551781e60782a8ac2410771544e0e1845327a152b60e194aca7fb01e49fe55119246232aa87c7970f2a1b92a86c70709a145160dc9144aa1713a431847cd8fc61f340c0950988624012a83c613136d541645491b9126e5326a6481e0aa0703c40f255018dfe4564a7fc6d50fc153f621b914ca9f745fc9f454f9933653de94593e8a9eb1ebc3f054f3814e037aa78d367265553be411885a8c5718ac29154ed89ba1662a75c963284b22ac92a9424a9d319242a954e78372075aa72c5291249538e02384cea9c319a42bd54df808e537638584d2a9b713649b654d98ce216c4256942ea9af03fc01154d580ce0962a69c7392761527ea4f8842900301f439c8800a9a30dc43db54cf8a5a1682a66c70f2445532e842903104c240724b3c93d12cd53263078584a98f169c9b654c589561482a61c44f03865012a60c64b03c152fe26e85d6a97b52e444f54bba5621ab2a5cc0c7290552de0cb81b9292d52d60cd92dea96711c40f854b18cce210aa57c4ab0a9d4be697c85f2a95b115c9e854ab808e1342a54c7b52275529e34c819b0fe221fc4dd8846a8c7518c4dc54a58b064ba44235181a55e4602a51d40d0be552863dc860709565146a2884fca93f199c2be549d8d6e0822a4dc0bb0af952663fc847110b5525e07881e0a92b24cc4575493928e253c93588b3108e19340ea549180ba024aa47c093291b004c0c3409b80ca026aa1fc80b287d522e40d866ca91306bca43c61110055216020803b0af1520e34088ab125e0754a40c64b0a9d51fe02180dea8fb25240da547b8a5e1b92a39c93724d651caa3cd3610f964be2a3bd15528eb14bc2ba43698fea0da43db54738b06192442354718c9a2122a37c08d09861472a36d1b924d64bae9759144a8d71f2c0bf9318a8d326d492a9410a8cf07241b2932d28cb1024202882700b1518e49e8586a8c3202c3f68846a8bf03c422f81e722c62122a2ec1c903ed516e22d8848a8b300640c35457816246f28c0c8b912764602606d445181a4f92a2ac8711181514e26b919ca87f1174a1f925ea8a3183c0d9544f902651363f68848a8971fb43c9884ca79f1ee49e745958eae165429c544989ba166aa23c81710d951160cd81b2a88713642c254418e0a1e028c4c1a7231150fe4dd88bd03cd4e5694a84bb2729461e341817d230e4c2aa1ec45f271d50ee0cb81b903c146368c685eea87319dc9f481b912c246e40f054378c2206b2a1ad2e90b0550ce1208298a86303ac2c3542fa756462ca16c9630d5150ae0cf8022a8531fb44058848a84f11bc4355425a6ce20ca05cc0b9004513be30984ef2755508e3ed8606a8431c2c26847e98a5a16623f1c7e90d9a1f8aa0fc7c30cf650762f9924923164bd630892f4a837192c2c25419833e05caa0bc72b04b14846340817d25be12b4908541590fa2552a09c4f112a14e769578959273a4b7aa08c683101a1084419540f82fa4c2ca06c9490359502e05580e6a7bb1fb440593dca8031f0c9f253a9809a1c3c11f5393a3724dce4b086aca6db14a42c152c7915625ea959d28d252e0614268528180961342932c52d0b3549363b1857aa42325249d5455b8ab619b28ffd2b10bfd47e601e80410c01472e0d380630c61470e3dc81750c09470626f86e4a32b012430251898342008a8c0c6972801459e2f193a8a28f19f49c94f398d2a4aca4d9c69b2385269e33e928093431a8c8ca499f8bbe46224cbc695230126563519146931f1fc49b649878ce249324bdc683258d25ce22b9166866f0cdc9b942238df6088a4b8c68324c925be10b921090e7085c439496b8dd247fa462c21711890276379809c8aff085c2bf495f84c63ce24aec2112381256e10b91f8922f082c8e541e58d360792356c6950d590d86108836086bf08441af436384220d8a1aec21106b90a8e10782a2896b128425a44b7894212da25cc4a1097117d62ef85f48443082c11042278416089a2c2c6970b0917ce2ef85f28bdf177c2f748498d3221220f0c69b03c1079e34d81e690971a6442548478d32211a427c699109d162e34b858a8b131a5c2c445838d2e160a2c3c6970b0d08961058224843f082c10f48f7922e23da4a9c96b12a521fe4b5887e916325ac4584877931e21da444c98f1111246e4d0891a918726844614933930e24ca44bc987112d184e4cb861291ab265c46a4959932e2652479c99711e5226e4d3889a925f269c49748f1934e23c2492c9b31249059e4d98166920326cc48048dd93662372485c90b12f5248e485892289b7)))) (q (q (ReplayFast.packedGroup 6 0x7e433b96031e7217fc0bb87b902ea05e44b18965125e25649578805036622143098e23091e38c49f68e2b03a20c041878d8f1c3a391406b8f48910b01c43998a1f1446044c26b805709e2319c04086351ebe4ffc44286050a4631ac63888710956168c060917aa8cb256495794649ebf18d494a8f5f0f7205d4abe563b841a08441dc562f845a585c1ed83d9187e58bc64096398cea4fa44b091b927cd58d621981d8ac5f217cab78c82ab9b101420481cd055d08b624d822c8c87190c2c25465a8ca4f92116c3db07b230fc43183db190208b41ed8c3d0c661a1443087890b461fbc641880b15a2468495c85c918c631a4ae68c6ea8cb4f3c0d7422d90c60f6c64083db091e08b46278421089a418a116c7ef07b20f6c61e8861091e08b4a32562d8c661a14b1587b1227658b2abec7ef2af95196b1a95f9039258bca3281f2845b21841ed822d2c6958de38287e0ac6b320c5a3819b1016517a116cc3d0c661a1424c848f10c60f6c1ec95f9257e07240d1962f080a102410b82a52c6653d436486cf045a1c2c37f82590046180401e8298ac6718cc3429629a51a58a494b562f8c661a14b175631a50a4942b17d2332c5558b63f0870b0c0158ae94b928d02da58a60258186ac4f195c32c840aac4b1c243c087850db644f434585650fc2181a979c80b10064bcc42356239e8a0962b10c0c70b6604a2b0fd15b2c3e07dc4d0866909ca166ab0fc62d0346166cb0ec5350045586e31a8f5eac33049c0d94f9d9f3a074487c561787b631eaaffc3092065573622d9434ab43010c0238600a86b1e4c26c8529286a213a9f6d5f927d950ce3999432a953102ca548404a7db4fb4656519382b20224656d5f903ea07cc0d1919281070224041802299130114ad04c3d991232b41ed95ff18e60f6461e95cd2aea31f2b0ac80d1065584e053810aa97752ec96f55a98b6e56a2417c82f019253a2b08c82d0aa555ce2d886750d2a1a9c0d7802909e201d427b89510c8617842a7854d0eca55cc4aa560f8e76583648588caac17096414c560988c607242045607839207caaebc61d0c5a1482ae6c3db2bfe32b46448c7307b230f4ae6849b091e217caeb8c7eac0b25943565603a7ca48f691e85feabff0f6caff8c8918e957fe64483db07b257fc61f560189ca03fc2cd55ff833655a2afec19b255e4ad40d983bb286701c4a1955fb8f9619c40bf941cab9f1b6c3f24fd99fb2573c1c38383202d3f667ec905b071a4052afcc1c5033e07c2afbd511096950660e29418abc3118c0f95249833e4afa644d5f7191232b41ed83d9249256c60dc95e0a49332a4ad8819702f64922afbcc892a13065caaf40c388b2353205ec0c30179322665695cd07b60f6424d848f093205ec64487cb0cfa4d8497c918b0fde258c2ff959310be1f8ca848cb2991305ecafb95f91e72064c0cd8b51257e3222afcc17b19521fbc0cd8fdd1fb63f5c0d79319113a0e1447c8307077157de0bd84191fb557d639d80812be7222c4bc55f192c617faaf7c19b2abd4cee0bd867726764c9aaf6c5910bad57ae0cd8f38abd300ec07055e78b4e57962948586995b126c65655e38f724c62af0c17b08b24a0aaeac81d0811574e0cd819716714aa6954889ca49319f492455978f6a0de2a15c1a3285535360be81b9250532b6ae995cd07b605ecacb848f10c2218c3f18cad1a9a1f14a844cad87b205ecae693d52baa32b2abdd57b072d565eae995cd07b60f649b0918b132619f43e5817b10c2218c9f287e32a12565aaefc6370ba2148a9cfc67d03364e7aaeec1b927a1576e03d9444aba757341ed8c7510c621841ed83d92ba6310462195d98fda4ccaae9c86310c2123c1ed87ef2ba6575e0be95d588b63f72ae9d3331909574629c866cab9f3f6c1c08fd0ab9b0f6c0c555cb8f8a203420d9242a50706749419404ab9304442e48106aaff1fbcabf55c79042216aabcc5f32af20e5aae2c767106946be17991af05f957063f787ed197556eeadd95c32b82437416b8f94ab870adc16682cb1f2d570615f82c11f3556eeadd90a71f160b1484e55bbab763e24168909eab7f0adc16782cb21e156f615f82c3220156ee15d82b91f1956e602495b78e1a08faadad5b308be11545a655b388b2113422d8b66ab6332a43e58c3cab5f065cad6d28327a156ae0259222ab5301ec35355a7909a4bcc40255a5a56a26dc8af55a38a2a141c318558b8e4a1c8c31855898ce217ca830d58920c126c64d886a8ab1356241c2958aab431c24178823eab3f065c0cd8c4308d22ce2ac6c19b035d4186837958d20c156763e5867925f1566e25693aaa7ef202c9fb8848ab331fb43f78caeab2f310465d87cb0fda4be2acac803247a1aa2ac9c7ed0fde32d2ac8c959255e201430881ae9e9f10247a78404ab1f0024157558d87024092ac5c38f2029562682d8389202d561e17491f4ab0b010c17e558386820bf2ac0c2a70dc955fe3e1867b25f155f60cd9318aaf723dc4ce5579929a23d2abbc7c3188155d63f79332aae7030443e5571837e3da6341842103b13c467b48f1102423ed2aa2d5450a3555be22e938eaadb05ec0d749b193622582927c07903690646455924e83170644005818aa89f49aca27556b8b6a031c4cb556982fa3ce2ab3c49b183d55960cb81b927b9558ea089255116d528e0048092a4cf) (q (ReplayFast.packedGroup 6 0x3924b3b8e26acf31a7c350879eacef0c0c17f8dc91c3659d63959214ace700c410f56718d3e1a8cb36566f8d3e1a8c180830d1d4637bcb36c0b100ce0442b35ceb31d060c6c761566988aa117c5975667805644e2b32c06d00ce166ab31c75505c60162b2fc6f52cbe473e8e7876aacc31c4c377960f2cbd4a9e3a7872b254d597e0189138acbb0204b2dc92311194e4e07985af27260792b2cc4d90b5616127b4c7b106f134b601d81311ed1347668e8d170b5634b268ec5a70b623472b2bc74f0efd595602f9028aca713142ba548b8d1e522a289c5130e02010426955198b525462918c6e9246151ce26c85ab0f261ab4a398960aca3019c59c564f834a119c0fc81f4937726ec94586a8ac9b19dc20a927127d1592e7cd90a705b64402b24c2ad056602ac17e539980821c0428984d0a1df1d5438482e70f054256172804501cd3cf6006801b01bd3cc679e826b04ca09bc7984f3da12a09b41308f3ca12b425479950e38e1a0ea43f250a3a14643bc85d82b721fd428e87182b90596428a871d0ad057e438a82fd399173140a601e8096a02b4054814826120bd574eb2495d31f2e0b0c7c655d38592574ab24cfa7217a0b048785647ac8e0b1416b90a4ac8f3e6415f8f8eac8b001c0098188815f07a40578106ac87007400780e6ac83005400b92f0ac7f00fcb1ec709047558be5438a650b6229bab12c89912d9451e20c9146ac2f031c09755fd8e1a08e247bc7cb11ed57d67bd82bf1eed574e16d909eab3f011411b557d987a0f8aab9c22d07c5535689f947ea85b22ac0e953bda2fe0762972c8ab285923de9b08181129e23dc1cc52b1853a31328c9c75b0559425613390949c47553c9934c65889a090c8164c61851208da623d13f2b42037a621c1010f3930de384823883b71a0406681da83bb1caca6a41d383a618fc0ee4b418e461ff2503c51b052e1472502c6730d51221623493ec845b22141ed8ad1045a585c2ff8965255e310c0cd81b300f63ce40ba89631156126cb178c3d07b6580c3dc8a071c462814302861d188d281eb0185ff12ca4abc0cd81b300f63ce40ba8963125e22ac59f86351ebe281c5a0868d0b6a30dc5a44a05845a585c62196030f72066c79c81750bfe259495781b3093630f41ed91930c3a4a6450280c503a2031c0908c050682412a502c22d2c2e310cb0187b9187a066c79c81752326187494b86592532067c0d183db093617fc4b292af036601ec71184a512b24ec4399807112c624bc4558885091e12640f98a05247a3e047be812718c2130c958802298c31ee494c8c65186e3182958c0b106023dea91ec0471ed1464e1ed8c3d045a585c24d8c430bfe2594957819b036601ec71196030f723ce40ba89631156311c94b8659091e07c27b4c0a701c1311e95f863518ca311c0df84211ed2048424c904a9c47066c2ff89650cee1a34a32861d0c6a4afc62392d510be319a621c3db07b230fa61cc0ab01c130de06386770f72181425592e4941316dc03d86ad25625112503c19b0c6a3d7ca328b4112ca45024bcc9790e75281610a82130531221624d8885108a0d1c1169617187a0f6c1ec8a05032618440cd95d32b3e07c40fa8a0b140e1964335810101fa4fb42ff8b39011225944ac8803100a1ee43998299141228360248606940b28141ec83db0fde30fa502d62f07b62d1c5028885068e08b4b0b8c3d07b60f6423495f918721874316862f0346217c6218a0d188230dc0448a210532096459c86c929ea4a5c025928c944301240268600941b1874316862f1886068c4428469068e08b4b0b8c3d07b6195c32c868b10b607cc0808a211c3a4fb410c84091419387636b86dd0f3928861ec8b39068e02245048a212bae174a621c88508d208b4b0b8c3d0e66310c32b86590cde216c0f9872102021e7436586df0dba1d049f6946f0b464ef43544c43910a11a442f95f9045a585c61e83db188230dc62186ff09964a32621cc3d001e11a442f834707b6310c0258043251a464c3f094f50202363e36a86db0f3a216a621c85f252e18043f084c30daa1d02620c6d1001a1b8c0c387e1252d30e6502822d2c2e30e4399923d100930ee365879c98730f64442846903e219ac0fa80fd167204043348659257e0d1c1169617187a0f6c5068c37011228245108299026e012411586010c6a217c2e996250af930deafc93ed030e129430387b92c052ce612c87f70e56216a506c213141a11342ff95fd12c928261a38c3d0112131c02384c30ba60582502c885068e08b4b0b962f187a0f6c1ec8a0b140e2ce423485ff1e724fb44b28175000e02244ac8803100a1ee43998a0903e2196433592970c0e186c0268a049413001c30e862f0c0a4a5c0268657140b0a64a0b885a910b08b4b0b962f187a0f6c1ec8885140a28245058a071672310c0fc85ff0fda25844b1896524d624bc4ac92af100620143dc86eb186e18740c98f3902ea4a64302929718761a34620880b25a61eec42384370e264fb4ab984c3187130de0fc92bf265230da510c089053201140b04885845a585c12d88852bd628848ff944498e325942ff4a21822600a43f7819b0d2a580c2ff896112ca49ac4ac88050dd62884309871700ae13c4afa4c6b911a288e485873a94431914a2d48858fde066c1a3822d2c2e58bc34a8c3d07b6096c5a58a251442) (ReplayFast.packedGroup 6 0x238c8e98eb30d3e1a843518bcb08f611e423b83b107d20fe4755835f06ba1afc3d487ab000605940e082471cde59c46ec916501ee0f5c5f44bcb86fe3b0437a8221118e135475986a10d3a1a8c5e88e27092a11e41eb8bca97a33b0475986a10d462f441f48be097a33acc758837f0d421a8c21a81b90cee20ac7139247092a2f4464dc3d708f12f8623b896b892a389a2a3c53d0cbe197421b896b081610241b28be11b461a84351854708b611642208b2907b62dca2a3c6a10d46151c58b8b5908920f6c5a745478d3e1a84351845f194e03dc6ec85471c4d2f8635082e305c22f846ab845f088e2edcac18c9a9aaf2f8435086a3162e2d64ac18449169d2f8635086a308b611642208d57165125ae29e896b17c20b8c17086a11b0236346d28bc7088e560c6634da588be36366c086a10d462d9c58c84492b062d6a6c0c4550d42114c3518b290876355eac18b7297c325ac6d180ab0f423b0c5edc3211cde59c41928dd892d71a7c350896b1d060c6c5dfc79f1d8525ae444837f177e2f6c465888117c20c6c15a86a10d3a355c74d896b105221926abc321064a39b42fd8dd497c30c6c6cf82ef1d3d2f6e10582b50446087c110802b006a1bbc37c86f517b62fc41778db11ab636345f08dc297e336047078eff1dde2f862fe8512977f1a7c350879f177d2f6e77b82ef1b6d2efe34f86a31b7e3a8c18c8def12e704d408648898a7a22244b98e510d3e1a843518bbf068a04343cf8dcd063a39a25dfce511caa59e41828e68975b2eb423b4bbb8d421a8cada4ab38eea1b924d8c0a7021125ce34e86a3040a385a444c53d1b2e0b8472a88892ce237343d183111cd11e8e34f86a10f452226170869f0d4622246e6810d0266385a444ce4d061239523d1c75b2cf9180e34f86a10eb64dda29ec2290a7a0b94b3d860307d21e8c350869f17d21a8c59480f71b1202c4b3887a11b360c2c6df47a3845214f4172860307d259dc31286270d4218a435186170f46115c6d5849508ed1e8e34f86a10d462c843c9879f1b7d1a4e05887a08c0714f4172967704521a7c31286a10d3a1a8c30b860317ee2f8c5918bc1054e1e4c07b8dbf1b121e8c0868721027205046db8d5b0a4636cc27c8bd68c0714f4b3d82e505ce59dc11486930cba197c44484090ca225cc23086030d421a7443449738d421a8c24a8478911336ec6d4865d0d421a8c32883a307f20d946e188431b5a20b45fe8b2708ba2ed2349c6931112356c34f8bbd0d462c644b9814101ee36224b9c6a30d3e2ad408d810d1b11222634f86a302a62ad4b418d8901623a5a349c69f177a196c3288db30af61a4a435c1b90cee075229ec53d10d659dc17c83a9111214f46e18da91b3e08a411a82330cbe1974328861707360e9c2068da51b1a4a5c1f78bbf178a17b43be92231b612226350869d1052126c434486bacee1a8434e82ed1112127443548898cba1944301c3a9108514f6114865f0cba1a7417588890a7a3ac4301839b081a3aac1f78bc08c070bac29e88892cee08a4301839b1d621a7c32f865d081a3aac1f79683177a2ad40a680db1d721a4e2d38bba8c070bac29e96770d3e1a8c6ec85478266043229ed67704521a7cb4389b10a7a1a4c2a38ab30c061fb44b98bad156a053406d81331776379c2d38bbc975b197c32e92d2975704346f34ab38a8e55bc34945478d3e1a845f48ac5029a036c099854717c11a4e34f86a316422a840a680db0266151c58f46038d3e2acc5d6814d01b604cc5d585478b4e379a29ec9b12d0e0bc4b3b8229046a08cc34986a10d3a1a8c328861717ee2c8c55f814d01b604cc5ed8deb1aae379c2a1853d0a8e06e46f292230fda2fc45d8845d280a22dc455889b03aa202c0ba860317e92fc6351869d16461a845fb865f0cba25cc9698bc093635a1c44482292d0226c45f887ed12e52fc60e1869f0d421a745fb8be90b5e2fc45db939312c246e40f2843d07aa2f429c9c6a10d3a1ab45fb4bf18386113c350869d17ee1a7c9c98be8936308a434f865f0cba1a8434e86510c2e26c45fb8be9178e16bc206840b06ca0e841d18437176e4a5c0ce968517e126c617882290cbe197434e865113622f04206836507462ec4421819d287e2fd24d8c2f104520c0434f865f0cba26c430887f103ce46e44b08be7177a2eb4969c36508192f9e2d786ac93631a7c5f38bbd0b5e4b4c5e28675101626c2969c69f177a16bc32e865110861f6c5df8671272619344d84be78d3e197c32e86510c2e10341b283a10746210c94b92d317ce2ed45f785af033a5a16a9e927903cd5a0644482f10452197c32e86a10d3a1a8c3288b2916465a1458c840d08160d941d18437162e210cb4056858d4608a43508b2910261a74591869f164216bc33b86a912c20c041829684ad0f0c0c4445685a4d6212ab41c69f0d462c640798bbcad032c9c3f892d2acfb1cac3d14889acee2224b3e567f861239b25efc69f01ea2f92444cbdf111237ea469c73b1216234a74bc05d0211222615a869d0d460814101847b022605140a680db026635b474b8dd500a600a419f88e11112020427584f523e63a4a5efce8b05e23a7c114869f0cba1a743518651075a080c7538843029a036c4168e9717ea2f9c2d38bdeacfb59ec74182eb1b3d59ee16f82e51b4559de1148d9305ca0bac7108e27060a))) (q (ReplayFast.packedGroup 6 0x2d621d0c3a1081137ae35086a3166e116c59646278eaa085c312862723be1c2439886e49bcf124c35f4de59c5e390c16c8e169bb30abc2064dd58432085c2064dd18156561a6e6c7610dc937267138e2f0596385a1a4c1470691248649083629b8701840484d6584d23592444c8891c4d36fe24391e7109936ee15b8e589b6f00340734db39db23ac41678e589b630114b1e4dab8d9608ea6d2c14b040d366e05582aa9b2f1c0c6c6c045047536266c98e1705ae38ba6c2c3d70695360639382529aff1e9c1b14d719ae2368c6d482cb1b2d35c66b88e5505a239626bbc26b059a2e626b8c2cd05ae3ac26b6c727078e094a6b3c1c327a1357e38182911aaf00fc11d4603850a180a5f8cbd12ce52f8e0408bd1911623225e5c6d30f052efe23d86be977b16045814b738e4e2422444c25b1c2e09741358e1b0c0638f2328c72704ad180e39381c180c2095a001c00304b61a843518bbf0382180c129825111121c9c03086511aad180e5de839b03822efc00186a10d46194432f865d08122dcc73b826506160bfc7718ee70c063a3a5b9c6a10d460c1cad98bbb1cea39c41f58c9091130c3c6b4966e8ca3123c23c41c187aa07045de865f0cba0e6c1e3840917c622220e0cbbd0cba189c350869d0c5219441cd83a907a62dcc0e04bbd977a0f5435f4bbd80062efc5e596790d421a8c5de825d1cfa2f4423c8bf097a32efc0018bcb177a0974b3c8e7d17a22fc61878e76977b000c5df8bcb2cf22ef25e8c32917a12f2e12d8bf104a609443938061179639841378d669797096c135826917952fc612d83d5078e2f840b28e5d04d609a47718bab1aed2efe5df86be911338d40b2c6a10d4605944448bf0977f1a7c3508d5f177e125c9654bbf9abe1a7c3508bbe9ad31cac1294d5f9abe126c7134d5f8d3e1a8c1a2848b092e04346e483251c69356e03382509aaf35dc1378ee297e3059435086a316b6117c6634be997d239bc6b8825f1ca92fa65f4825d04c6359a5f4cd6904d239325f1c69d0d4608125f0c65f0cba49ea5efc72716cd2f6e030825497a312347138e1704b6097413582691c362f2e12982510e4e01846bf4bad80c209425d5c0610e4e0952001c6bf00062eac24a869f0d421e7c5d68e48977b39341858e68975b1a7c3508bfb0f262f925d5c3db0d7d1e8e029808080071afc1ed86bf0006197432f840906ca1a8435187a312e725cc5948459176d25ce22f845b162d1e8e24d8e3480071afc0018bbd0d3e1a8435189731bc22eb45ef8b2116522a843c983451dce3acc3d18baa975b03dc5d649738d3e1a8c08680b1068a1e844b98ee6977b1a845de845f08a62f1a5dec6a10d462ca422a8b1880071afc34f86a10d46000c1a2810d0f3e2ef45e58dd5064a3a8a5e5c31b063237ba5dec6a30d3e04347478de10a7b0c747734003800602ec17c8bbd179614f47474bcb8d3e1a841808307061e39b48d68ea2977b1a7c3508eb31d060c4cb3591ad1cdd2eb634f86a10d3a1a8c5f18b21177a4edc5f4497392e60c3c5ed497392e63aca5d5c3091ced2dce173884310d12d9e12a80170dc92c6e405924692e70c441858de12ce239da444c45308aa2dca2a3c27d00c21cac12a435f8f4e0d7a29ec3050d3e1a8477382ff235a39da0b2c6a10d461124223843b16cd000e001854702ca1a7c35086a30a7a044c08d810d0f3e37ba29ec69f0d421e7c29e47ab80aa091a3d4c7ed28e514f615a80030a8e05941bf88890056087c46188df0a7a0cfa35fc6a10d3a21b229ec69d0d4611ec1028e4882cb151c00183290a7a1a7c35186bf05ea0bcc3d480a702ca04446b6806705fe35a23d4c69f0d421ea48d687ab1baa0bfc6e847ab860659fa3d4cea3060637ba0b2c69f0d46059235fc54700061afc1748dbf1ab61a7c35086a3235a366c1848d8901621ea235fc54700060ca4444853d056a0dfc17e80ab0d7e230c46f96791b0a1eac6f78309061a39f47738973061a3b9c34f86a3067e03c407a8b69092a39224b9c6a10d4611ec5d547ab8d3e1a8c3d4c05d02211afe11086bf0dea3b622a3c00311120ad41bf85470f521eac174897316351afe1058223043e088490980350dde1bd435f4b1b81560dfc1858311061e2c6c5d68d5f1bd600ec37a874b067e088408988cb1102485c3b54bad8d3e1a8c0869671026235a24b9c2e906fe1ea415a869f0d460c2c188830f163625cc0868113067d25ce015821f1196220434f869d1bd61bd43a5833f0ed6044c4b9853b0bad2c6e35086a308f62c6c6e88de117570f1c23c4b1b8d3e1a8c08681332ce2386a4b9c69f0d46044c0938baa8f57000c3d5854692d71bbc389960f04412386389873a8f571a7c351830506160c447368dd500ce029c08847a984160ad447091cd0446087c110802b006a1b9c37786f90dea1afc17483051d2637ec75385710bfa56aa35fcbf11ded151e00183290a7a0bcc18583111b3659c46c440038c4a189c350869d0c52185c2a380030d7e0b846d5849310d91afe00185470d3e1a8c1ae8dad1d1e59e4773831d12e637821aec49303831a843518bad08f1000e34f86a31b46000c74196791d860c746ec80a70222019c18b8e6e82cb04c408640038a8e368c44482b505d23acc001816512d61a843518c9b1635059634e86a308f60814713400386fe3b0437a82211182) (q (ReplayFast.packedGroup 6 0x3d12b50cb412b45508631983dd284220dab4fd1890c615a762708e588aaf084c10b82f28aa3154431d8556ad3749aca265699ad32115c2278cb4ad33339422e8c8a904f08a4ac147538ea61c1c33688270efd5a5e0b6839d06f15a560b684088ea71c1c3a9877ead271c2411e569185e65a3e3aa877ead1b1b4c3bf568b8eaa0acab44c7671865021e27080870a415a1e0cb9318ad0b1b2c36d87e0acd759acb1b5683832e1fb498c568180ba0242b3fc7ef0fda2edab3ec6cb0db61f7aac3c7ef2b0d59ee38682eb1b1959e64da9328acef185c33656718f6252cab37c7050e0e181ab35c6cd0db61dfa4ddc5a70f2626ec42656698f8a55b2b2fc5a7140958f6384823ea4bf117492f561d8fde067498c54d78156038a07dc0fb29ad2f863f6845f17c1573e152840aab9b1d8c17c55c58e1a08f2adec45f08a63392aa6d54d13511c7e38287de8d8f0edc1dd83630e3e1b1a975c8b925d556e645c95b5a55e4df2ad9c4e50b414ce63f6933892f31a7c26e8e5889b7136c4bc55ab901a107cae2559b8ece03242a955878fda32e2ab6d3e912ca54c64ac92af2911547e08081f2a9d328d451c8022a97f1484a5f851ea9cf018404a518d8b6212b48c686a8a9671c343f054738b3a168426e85daa3631a8441191b1081551be03d94a0a8932b0403d8bd8a87f1f0c3e28c74905f4954497867f0ece20baa17c6cb2b9d2bee2d88afaa7b31f2c2f953bd853a0fd28b3c8430c6a459a9c9c7bd28292f865f08848a6ef19cc9f4537180f62c2299cc19726714da60e184171d254d662138483244a243c326925525e54c7620b9200a5e7109c3e28832a5cf001c0048106a5a718dc2e29256a237418c35b911aa59703c422392ff03cd4a8619b833b17314a462439369076d49ee2089200a3a7065c3f6844b23a646b68dc926b235906c6114819b0fde256495a81b127ca0edc0ba87b924db0d541d7525f833606bc941889d0c9a49ac92f5247a3ce20d290bd09b20d5479e31e94e8a3cb0dec1e951d3921a120c4c8889d263946b622590d1a89a19349e850a9a0961adc87e509b8d6e44aa84ad0af1d1e439262ecc5d0f8a1f0c62b4c5d98ba1f2c6824f4b85621b2c11f4f43894e179431840d181a2035c0114eff851e142c0274eefa1f642a416c910a9dcf43ec88285ed1fe13b8e270806e93cb148c28e8701244519e62ef867911351b1e43d86c693c7278c4f280229d9b171ca244ec38c6e171435c4ec18ece2cd22f7c8a50bdd3ae634c926b12a21914a264eb38b921ae430c861d0b3619a40f74eab8cf2566a753c1a302d2008a0d8c19b0fde256495792b5276206c41dd873300e2090414c822907c12d9e10a8b6697bf08545ef496b84d625aa751c2db2cbd3a7e3f692f29d371a049b84e97833655b2749c447252136ce3aa8db29d1f0adcade4e7d8c6a51ba73bc46d2a3d178633b94e682cf17840b344db8946136a73ac0ab2129318601f8c609ce302c41554e6f834a52ca3dac46b2a61088e1058222813b00cc04e47b38f661b6c36a879d0f6a216a736c671285d20de31988369cd30eb4adc4e658c6a4d6221fc813087e5132730c36d2541397634192e68b3f167c2ce84e52c3939662f191e492d316ac26c85828b2b19b405985948a0b018c28284e8914325a432688a09cab0724351881d0d1e19b2726c1c903dd287629496589427393450987c31439394636b86cf0e8539363e587c514fd392653787671401390e25284a927b138f631986852519388625486dd094e1b5c2e48e209c6b129425486870b9e15d2717c4a5094e1b5c36786370ba2146c28e808f0e8538863cd85989c371e6c2d04e17851208ea707c0eb00e205626f3c7931539257e7988de712be426c1348f429bf7115c424861103c537be10d95d305b2591a1fec3fd0cd937aeb2482f494d320743364a6194d2169c2d88a6094d329a42d58a5e9bcf3cc47a590ad04be43426f2c671277a54f26f0c28b1b2d36ee356917f264d36ce17187829b5b0d5c82d4d9381f614d42cd48378d0a1802418c8310c7a20da6c4c44f271d35962ff926d22bd2c6e0dc8b1a983b1aa493c81e497c318f432692ba930723e41dc48899112260c74582cb1ca1260e15c8dba91133ac472a82bf1d05059600188890a7a0f6c5cc816509363722444c165111214f424d898297770e7420449839c2e359471348898a7a0f540b2849b11111afe6d986bf05960b6476046bf9caa0b4c7324627808e1c1c4c1453d8d3a1a8c1028003177e307c0b28e271c5e0d7415c82d31c423744721450f9c5e0b4c721435d9c4e38bc1688d9282cb197c32e850f06ba10dc205816507aa1a843518bbb1bde56cc2298c908a4b001c004811086bb149434f86a306ba3784086813f1c691496287835d1d1e59e429e435d86ba143e5df800306fe19746f3850f2cc61d54b3c82ad2b9a0abc1f48be106da0044004801d0156189c35f8e5d1d9a37847738dad05ae0c8c73b825904a21b2412d87812ce620a429246bf8d7e143c6f38c1d000659e43aa82ad0cba57341b682af0012007431380ab093a3622313c7090c4e0a2c11d450f8d7e12746f380031c5e38d47218c1d1bca0b746c980ab008a0abc28786cb068e08ea60ec0030d421a8c60e8b371bd62f84b344c1d80061a8422f845308b230745f08c149bdf1a8435195b31776) (ReplayFast.packedGroup 6 0x6e443787890c661a142d185d123ce33bc60f84ff179a0d0c2e885a319ea4cf462d822907ba1f74bbc969105f95de62e8868507565bc21eec6850c660f7471e92b302ea12ac383938705fa227c05d9482aeeb4a149c3538d88da39dc1b2938d29dd5256114834305f94f760cb93dc836306e422c81b0a3cf10cc06687672eea5d3ca4a91e6aeeb1a0cbba5777ac360eac94a577588661d9cba79313106949962e19264aee75bac4b054af8a5252babb8c159019a0d0c60f576f8e722fcabb6c6d30f015dae9788630aed31fbcaca5767898e15da8b5c19722d60782bb2c5cd097615da95dc675257515362d8854caec74f7c1fa576180ba008abafc48527360762baec0c7095a267abadc335161d5d5e9cd848288235d5c20854e38ace538a208c1b90822065c2239300aeb3110c0ce9300882306e4b8d841108f60ca422397552eb232dc0d8c1b127a15d6665b8c31085248dababc44703725c6c20883d72eaa065c980575586622fe2ba9c5cf0f115d464ab8988ae9f1a0406681d89b57011405582e51b560ababa6c43d2c9946ee8dd81e4ae971f0c93e57498e6a5052ba3c447271d5d163ee9743898a181a3dbc7d50f6d5d0629685c30af54a863778226866f0cdc9508ac0ae7f1d9c609573d854a103235ec3630d7a089ab9dc8452e595ce606281d8ae6b019c083573187ae0952b94d5a101c15c6626191f92b42288402754db8b4a536a9b4c529292a153a986c67b26194cfe39c8806882311ec2088866959b187c33645f581b60582208c5f519025c8c2fa8acd08224cfc3e1931d18954cfe2fa8acd0822313cb8c867b267d10463c484110bea2b3463485cf189e4da45684acd959a5c8a9c0d18908ea4e02b85c33515a12b3656691e0adcf170435c543f8ba21e22566c4470bea10442368acd18d250fc3dc87891c7a159483b882d20c52b3623687f929de111c2fa841120f61f8ca7f96850f121e742e085c90b225cd456656db898a38f22fac5f52e455b363f186670cae53d426287050ae94d7633a93e8a1170a543a245f58b1e104469b92ad26ba1e243f18d491a5205fc9c3889f10f2462c4ce96bd211617d42798806a6bb168c2e785c1161e34a46a081972dcd163e223858ea6b34d744ce463f8f3a53ba2c7c4270f8a120c4888959290e4d6431f922488231044640858f08224c746274411adb6163c34096cd2e6210423d2c6010f4a4a5a208c425246e06e46718cb3087a104498d972920c55b6e2c7970b0d024cf4673843d2db55cde2a081d8ae6b03c47dc458fae36163ab99c67f106a19242a65703a62607629a0c1b92681541607985292a0a0762a62c4d729895b3622384270f8a5b34b818482a67b06e40cb933cae63111c937572fa41218c22c7cc812e46109491b972d0b1e32dab96c47b10cd5b6e21281b90c664c6c912890f12221844455895910065b6c0eb458fae161e2423687f929de111c3c584250372168c98d9225121a064c3078937233e4db42c78d409d2706e4749572b888e41d2b90c38f203d5c2eb90970b2e315ca648783bf11564dfc82d57278372111c0f1572388f621ba922c7cb24895c6e0dc842d26815c2eb908c752e465c84b858cab08f61f8c3e2971aae473524b90d7210fc65c8ab92c42d246d5c8e3e1842d20dd5c6eb8d8866ae435c843e58c80ae433204922c1b903021094922571f88f65c76352886eae3711b4223907aae33336c63a96bd08215c5e44c894eae2b14a4b805713ae1219b2a01c7fb28055c4617294d6ae1f1fe423694eeae1b1c1c266570b88860674b6651578fb21f4c3724411887a070c2089157244a5c0eb818910addb13742e286372a8a146c38596ed10855bce2438915126913468f996f309a112061968480a35346a4401533f882e10f493e933f09055c2641191b108165c1e3af8538ae0b16a48bd570392b2521a2f7c5ef10615c062d48584adb35b642aa56ff8c660f72b5ed6bd287e3202b7ec60d26d95bee9b28486adf318dc26e85c50a395bde0cb92caa3fb129c8fe56f589e2184ab79c70705e94d360d9873326995bc631995a128415bbe22f90d0aa8b171426e86372a8a4b4ab76c7070dfa146ab75d1b92a255ba64888486adcf01ec07984d9230206cab72c73325a551c63f6844b28e15b8e11582f6a37746ec09556e19e1a1adc78256df8b925802b6ed1890ff25a72b6dc1750f720f72b6cc4ab2daf1ee471e47418dfa1d02b6ac5290cf156ae33f95aaada70cb461656d186622fca0d8c1b111715b3e3fb885aaa93117ca1451d78886065cb6584830fde065c8eb8391070a55240d751d78fde065c9f291d72d0d4b2e19a92caad9b19fc9ac52b78fae1de442150d1a37249ac8685283832e4a0ca028383256d5b2e3f7890d122223e44ac92af076e4f941c581aead93023c29156c78da21b8c3f056c582c216440ac56c3802609240d391dd07a55b0602295c4a9ff1b24a7f56bf8d9e1b843f056bda87e1f2c6a4568d8d925a32b5dc6d70dc21ff47a146d98da21b643a056b98d9e1b5c3a04e1b8dae129c36e84a91c355ade05396b4a3af0e0c8eb56b580ba041ab59d26b1099533602694ccad630e9cb57c049047951c64018991237249aca3893d0ad5b0124b1e56ab814e041ab54c16d06f55a9e3fd87f5229d517e0cb945ead4b1eb43f086c90ff95a8e128825300d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4982becc52f0ec137ee0e1926b2372204c6fd57d78e563d02be1c19d2f855f4e0589734a81303cc2d797d30d5210dc4b0885b237224dc3c59408afab09fc1a857d38b5e1aa40f289609f1b0be4b4982f297ab0b547c64abd957a01ec5ea57d1809208fabe7c7550f015f3673496ad10855f2e38287e6ae8756dcba1823e9f8f12a4252857c9edf3dbc0908fc6af93187c2cd57c781ee3292be2c7570f3556ce29695b2a6b74d6c67757c38fe245920f2c937237203cc0f381e50c1e506abe0c33515b55bf62d396fcae230114b8857bf866604b2209c4130901550e2f29542ad675acc4b057b9af7233babdec57d0af214b42ec57bba26643d415e9104af7316dc57857b78a5a1672bd9c77d10854f6633893d8a96315e42bd85fd29615ebe406917d8cea4d748be8834959b14b456685a0af5b0cec60957ab8b5e3292990c69f26415e962638600ab6b56d44b24b0581ee2c12bd1c0990e8a257abcbd61b252a53060ba95e2a8135024a6057718e7612d448d8976a9f714bc15754c18b5e5302a64c0f3298250263078588a49b02ec92652bb88a64aea9d1c52d0b7e53b2966c6e5232e4b3286dc529218703cca644f619ec2430c12f90daa6935e5c4da486b8cee53ec4354ced89c618c20edc42f03b526ee33989ba8cf3204c33c496792ce1aa24a3c41d183d13be3f7934887bb06c40dc83dd19da251c42e85cf0f121a3c8d08cef1a0605f433e8d0f08be1fb42ef81970d3613ba9bfc17d0be538a605d81d299db33b44364e0f832e4e8a676cced036234240cb955f18b533b61ee81b1128e5e8cbd58c9319da4e34684938f08b23262679c453190d33b60d897b31a11324e3be80db2929314e006801f030d251e0d88cf503620f7462986892342324c6768cef1a06251c6874ced836233d46768c530c66324c1ee8689234233cc70787db1c7a45b438392b29c1f06c43c485c919f606c41ee86330d121a0426c819703721a6c6878c5b0fda05ec9c39319113a227c3dc8951115658ac9bf8e2899e7324c0cb81b1281133b662983dd0d1246840d88cee992b1f6c8b64c9390ba0f724a3c681095a05f49d596ef128d314e629886c98af44fc0734c53af5a065c0dc81b118a6324c62b8cf31a0205f42568eab133e251c4a780bb019a46e443c8c1f03c206b41a18e0e98af065c0d8955f192a315cbd78c54992b06c40cb938f2ad20f5c22c8c94992706c468481970362557c62d97b70372065c2ff8961237207840758965255e258c455938f086e0f74346881703621f6c4218e6119da06b44358071017605641a18c9299db1f6c957868d09d6205c0ba92970c0e59bc0d9861b094a52ac0388a5510b6056ca8785d29927307c0668cf498a75eb40cb81b118a65dc46798ced1a02023c0be8c92aee3065c0d897a498a7065c0d883dd18a633cc676808f2ee231640bd8c92aee3023c0cb897d02ea324e9c386810372227444f91b9115607840ea80eb2ee1314e0cb81b12abe314c6498c5aaee302ecbb84c93832e0f74bdc897c98a7065caaf8c5319264e3abdcc1751e71324e1eb845919255ede0d897b3af664e3abdac41d2e9d5ece2298cc2af631ee4a9557af82fa5362bd6c1b12f465eae68486770d562f32bd4c53f0cf15e9e4559326af47065c0d897a31a125e96ab48d02af47065c0d883dd1a1233bc79c955f02ea25f462d54778d1e1734047929509761f4428f873d28ee549abd0d2970c0e18d48f954099a1e50246615797a5ee0fd29adc5ab19f50b0e1619038a46f496c68cd7970905191e024818e83630f740d892371a32111c9ad81b90c8e56bc0bd8c82a6b7111c0dc86472b5e05d40be97911a9548de1ee885d036306e49ad97472f4232c48eb92372eb231ec2148329036230b2bd0d74703724d6c0cb83d718f6109498a576f81a205628d6c24900dd191e0cb869b0fda112c8d696f513222274323864d2ede2012bc5c0d105f14e363fc938caedf06cca2684f12a0d5d36352886ca9f31fb49df88050c7a53e29dfc7ed277d5cae34780db0efa5d029adcd1926b65cac0dc96f517f55cae0cb8d1900fe06cc44e91b92e4d5bd60cb869b0fda46b42259165132222749e88645100a06ccb7a88b8a6b70f7442e935b1a3213ac3a297472ede5caa9add78b2e9a4d6c5e1572b87ca11b4b95579f87a61cac5b3579d843208541e9579b82b2058407585a30b095e66212931b0fda496cbcbc90f11564d9abc1c2cb12d53466bc183dd0d124684bcb885d1a32474c631579787ba5e0c34491a1088e06e4ad7817502fa5e4468f4d1998ce05ec922842503724e1c691889f0f1222ac2e781d70d023462bc8c7db2dfd5e363dc96feaf0b0f5c0ee5783ae8e5e0cbc88447032e5e3419496d12da6023cbc28c7b1a6205ec212868113655e560dc979382f656babc8c3dd2e8e5e0c22381b92b5e05d40be897d1a895e3e3e894d0af1b06e4980578baf023382bc4c85920e55e1e10c821708095e162e685f4a64b1f6c9925783ae8e3492bc0c41524015c9e0cb9726aeff0d941d7577dac0211d2bbdc45f03c95de638087428a0346942805349833a11649a456918e0e1c1494648fd833a116447e92da89df43449e8889d128e22e427781ac87bb10441ee8d0ca3cf010c0c443dd832e104443783dd257218cc8f343dd832e10441ee91e79cba340a1eec41119ea) (q (ReplayFast.packedGroup 6 0x1ee429f589b82ea4c8ac4cd3291919625e409932908aa26d497b93bcac4b58943544485886e1212c4ac82910dd624e4d197f928221f0c655589190ba32da926d24d106954160dc80c70b525412c47d0db1151623614e9038ac6b0314b1a588b8d1e45b2400d35d12ca249c4ac896324aa22ac33b81d90176031c0628ca118264a64b0d87b9193e20c42db88010ec6209c5d95503888e540ac44c1210911621e22489bab10b5f0424447598eb214e2b74d2af2dd1620e33486590b9a12fcc41587f8cee19a494d8ca530fe4fa2c41c0d90aed62060ea81d724a202ec20e8cb70af61df4609587f839232344b0896324d622ac9449251193232dc42f8cb90cf311543c98813109d14fe45584ab037e49440ea8cb70176527c42f8ca1197214fc33c549f8d1e1df4a4f51fb8b221e7a1d1c70d080a0e8c8fd56af8e1a5ababf3c6ed2fcd42660e4882308de102a7b0d87f2132099c7b0587f843609b47b0587d8fda2132ad3c4490f261fb4ad356cf84a635a4b67587b8d0620340df843926122434487890111560fd416481d8aa37031ca8d8996b0f305f403f947c882710ec20953c7a78e4fa2c3bc7cb25f147268e4875501d20ac2938d2710bfd61d62eb92950bb161ce0ba96fe935706e4bac4935926a24cc45989ab247f48fc0ec5871802a006c085586f8432085c207586d8bce0deac35c41115550cde19b8c1f179a0ce457858698166042ac33c7c50f962e22c32cf7d022a3c8ac31c447088210ec5a658618ff218c2bb6c6c92ed9617eb3e9440a13f1e4c61345038a061d12747d09f2b7e3a3c86e509fa14e42f415e909ea61b0404b2748a58f865044452930cb0bb0394347913eb03f0a2c96255cf804611d4ae752398d1e1df48b647ab80561eac91c9138abc307f4af054638f2603d4a318846adcf1a1cb73574fb03e544e219974ea7bf114ca8993df27794aee0e192baa77b06fc20e93bcb0b7203420f93bca9f3203421081bf07e50ed63c784450fe2200ca7c83b525d96166306858aa5f7105c97d5857885a202c92c58558b825edac29c59510b561461eb8946b09f1fc42229236b09b01b412a5539aa72216aa52c7932949612e0559558b0931a148fc9420a72f035406e8022940b169c502939712c1251ebf687f92cea0f4a490c415128d1aee35d86c11242089ac23d66f0c0e4a5c2b886352955611642c879e9b9b1c9c90a4af98bca179c33086631b992af655e807f00f22be2c21c70109a561062a184f5096960fe28584ccb07b0ad43c1583b8b0216e2b23c61d079a415aaffd0b320c60fac1f890388d7b23648e688e70d79445e15a834aa1670fac1f7903aa1631c0c8fb50579e2e095c03586309ff33fe482b95ff1f7d3fe67fc83110646409a7fccfb506163ec27fbc011001202527f3cf791fae3f4412e8fd29ef33de480b81d11eed3de67f181d11efa09747bc4fe3a096097481543879fc60e1c1c4838f07023fe27f1cfe31fce42fc1c590b09fcf0e0c1c890b29fc73f8c7f283851fcd0e261c38ff7071240121c3c393071a0e1c88b55d3802200240484f89aba6591c16e82c71f11145628a874486c31e9c1b04bd1805a2f440405839a47a34b428e41e781ee06740f3583780ba584ac1ac1c503dd60ce21d8415090951f6a3e8eaaa1b724dc8dc81b921b54da634096ff1c7a05d4255936903a53ace2e48eb2b0631c2ca55582f874a44eac16c0130032042ac12c00930495a2eb4582fcb057609c17e582982d6073ac13d68d121160960588f8cab3b1fb4ace5823837260863f788fc97a32f441114d338d021a0c699581f8c9a20d2c0ec431187d30760dc8c1cb03707e495f9819832606bac0bc1fb234160568a09625ac4a04aab2dd65b0969604eb4982f9046d604601f980f8e0608f20c7c5e90bc6063ac06c5770afa4a9c42d8864b0171ec41bb580981b20582972c67f018e4b94ab856af875a5abac03c053004e045404058058dd21c6427c873aafd30a4c048491b8df6230c48d97e90449600e05882b2b003048479257ffa65e5bfa7c5c05d012600240854bd59f162f52b89c46f0392208c3509712affb0724411929d28ae102abfdcb392ca2068c0fb57198c6a5c623aec75d056149f634188ab24aa4944bc6927caff322a44d1925128225e360ba978cadfb49ac49b87932dfa211ab25c7550ea2102a7c7c3a92b893e2e7c58f8f05960b347d34f8f9f163e8c16b964a9f170b6416d82cf1f352f567c78bd51f160b74b254bd585a62f527c7d0af1f1e0b4485e5025a04a3f442f6901aaa173d14a8557f78fe20eeabfac75d055953960bd89b2a72f1a5c33994e48b0f14a42d480f50b0e4e5c9af57f382d6061abf8c47b07b95fbe21d964caae755cc1f057ed8ff2216a759c1011d6607ec32a86590b3618b40f757eb909a4ba42c54dbf8f26112419a8dbea6e72584935896d122a23e43f6819b088a0eec426830b090d2f9e2d78be726e5436622d824321b15fa60bf84b6afcf13dc25a57e587f21e821e8c3d103b95f8e173963caf735ee468457e1830210bc7b95147837e451a984c43926115f7e3aa8058afbb05f4ad75279a98649e49ae52d981ca4b62a64c17d13652f9e49b91b9299107960f2896117cd5f6e00a801b020d55f6abe83e09d6707ec75954d18fea5342623c5e3188d310600f8c40a86b1694a1a5261af0e) (ReplayFast.packedGroup 6 0x148c38391c086bf059c0598cab02fa19f42af87b915b60d7c64c87c3196e12cc4318cb08967217c65c85a30b6e16d4bd58c9f194214b4a76868f0f1612cc64681c908c6207420588430efa515a259c1bf3102204c22a88a9115a49ac9579437109d0d7e0598cab303202cc655835f278a32321afc47b02ce02cc655817d0abe2b6c1af8cb1041216d4bd58ca1020604142968e550bd237cc6b1803d29d10d7e40e81c90b4605f433e86a30f7228d451c86890f9630fc0da916d113e21e442e918b133a561c9d5880509561ccc2798c9f0c6e1ae428d81ed0c3e137426f840b081219b405b836d22aa5c1a0b3c55f016632ac2598cb102ce548464c80eb0f7260640be867d15b606d444f88a32316225c9d5853f025a12ac05d80c72f5a527c6504167896632c40598cab02ce548464c416795b601ec64f807300e212cc65880b3195605f433e855f01d628dc519835f279a32340b388911126225449b918b255e4eac96f84ab0dee183c0ca96f9017a3294a0d81d486bf01ec64f807300ee01c40be867d146e28cc45488ad126e4abc4a592df2756183c0ca852a82cf2b6c039807b00ee02cc655817d0cfa157c0758a3714660fa445392df113a227c455918b0a7e4eac06386f7096a02f448c81bb02ce238c0eb838506bd229e56d807b193e01cc03b8071096632c40598cab02fa19f42af80eb0f7228dc519860f032a229c49f894f275614ae25586f72df232942c285290a565572453cadb122a14fc06280c70242304c6508489085a48e465b453f95b65f0409544b3816632ac0be855f01d62b6c51b8a332a7a39b44b686f7113212cc650853f01760314609817d1cda12ac3dc949f303114fe094899700ee01ec03981bb037a5572259cadb016632aca9e896d1132258c49788ab0a7e05f4736867d0abe03ac51b8a33018e546c99184b3025604a40e981bb037a01cc169882d10e22414be095fb086902ce2af80eb0f722b6c0598cb127821ab4453896512da326449392af11325f0429c812b018e32829e0c5b70b6a62c2453c5eb146e28cc356896312ca25b449392af113214e465080c7025604a4199807700f601cc5d988a7211f05ec11648a7925e22ac33b951b29724c8c37884b7037606f4aad47538d5a25b444c8963125e258449b80c70a5262acb808a1d025212ac26b8c9f00e218d428e45398f724a5434594a08167178c2af86a30f7228d451c86851c7a5bfc02588a7016632640fe886110c61e2465c8cb7084220b464681c9257e50ac8fd8103194a1e4c84785650ea502ce2f186a3146a28e420a842d084a10a46468cb7187e304c0e4916d103a48e43b9866d016614e48bcc105265d229e3dc8e3d2dfe012c0ba84ab0abe2b6c51a8a39114e074c45488ab315a49ac4878ca502063a9c8bc9885193145e60fe8861257e32e4a948c8c914f2b6c3dc80c719424a5464f807b0abe229c64c81fd0f123c942e08f8a914f2b6c3dc80c719424a5464f807b0f725bfc0ba81b50be74abc48898848abf1ee456d8a35147217ccb7d8e3d2dfe12ac0ba93c1191a0724af08c9922f2156465b842d03a6031c650929530aa327c652807b0b5a136445381b48ab30724b7f8e3d09561a142f186a315b6207433685270ab221748b68cb90ec6157c65097c10d021124b798554a2f34f0464696ff02ea38f425588ad315a4abc65281af036a064c038807b28ba327c23791788ab3178c40e866d0176031c6508559123a52c29e0ce3d2dfe012cc5f8c99082a4f0465c9891082a06fcb7f81751c7a12ac341925127c222b4c56807100f6564465296e5193d62fe51a8a3903fa21844318cad197232dc21b9892b0ab1a142f196db30aa4c848ce8729232d62b64578933115a249cc558ca1252a327c03d85ad22b962ae34080c72e095bee2f98cab2df61a24c0cc7c3196d5bee2f98cab2a4232643dc87c3196e32acb7d817d0cfa2b6c42e86b70d6a32e4ac386992606323440e981928ba10dc91b97c1085236fc8d5848718263294399890f2472462c65096ed31564eaac0cc17d0cfa177c0c9862d035e227444f887912a2462c4ce93ab100a12ac27687330a36327ab7dc17d10ba32e49818c8d039239340f981932f8210dcb7d55218f86218c65b45f395b632c433b85f30d5225949579521195614fc646981908c651740c992deb0332b6c65885f30a7e32340be86770d52259495782093032393229fc17d0cee1aa44b188ab0d2a06fc9e689971932031429f8c12aa4332c456d85f30cee1aa44b292af124e1ee4c568c992a423234c5b98bd19424a54a50cc9f00f652840ba81b4b17b19dc354896311564c9c61f81bf12ca4abc4ac92e5264632dc0ba897d317708b464f98b9a7862ecac5bc68d0d1632dc9728ca0aa4362b464c8cb115b617cc33b846328ba064caaf9521316b30fc1ed8bb2b167064c30e928d252e12ac0ba81ad297201ecc58cca1252a327ac57c68d0cd962b66588adb0be619dc354896d122a2594957892712c622ac23d8209315a32340e481f32f8210dc24358ad8f7206fc20a92891d3605d465092950d1651bc64f58ab895a327ac54cca5314f14a426c94a4b12750a493598928be717cc2db8c9eb14b1e2c42558a388f621b2c50c4331f6d627e652852928c55dee078977ab13b12ac0ba94b88be716d4bd59175194114fe8c585f32756))) (q (ReplayFast.packedGroup 6 0x20cc65b4485b03a32dc23fc7d1103a44ec204435f8d5a2594957835e825702cc65886770d5a258c8c5937f19560234650868b12ca249c56d812b252a11fc64f817500f6181c25584fd0c1e1a9a095c12b01de03b435180b3196219dc356896323164dfc655808d19421a2c2f18961126e2b6c3ed8cb7084232340e4846310ca208c990866d0812329429383a52c3603d4b2c8c9e88ff02cc65886770d5a258c8c5937f195602346508965255e2b6c94a8c9f06bf01ec0da412b81de03b40598cb10cee1ab44b1918b26fe32ac0468ca10d16259495788ab15b628d451c812b191a118c1af817526ce0e84c59912d28ba61d40819178874302cc3ed9243196d0d7e0778cb10d5a258c45580b30cee462c9bf8cab011a32840958c8d0d16495456d961b06be1f6c65b9243106219343b181d9100202ec2fb97bc86bf2b6c0468ca1016632c433b86ad12c6462c9bf8cab2c36327c03d80ed01de118c3458965255e62cc3038f59225a51742638093020a61d2095c67701662b6c0df81d703b205d405d80c52c36304c64f807b27c632dc3be87db104e02647ac40ef81da023465080b3196219dc356896323164dfc6558adb1932082409580ef187d04ae356896d122a25949578963115619dc212817b1b76074c64681af036a04840c994fd08fd03be64c868b01de10b420a8429196e3234609877d192903be10480b320de1f6c43740ed99621ab44b091b915b652dc5aa408d99621ab44b091b915b652dc0598cb10cee1ab44b1918b26fe32ac4558adb011a32340df98bd1d36105464c408d816632c433b956d16aa072404680ed0d460d7c0598cb10cee1ab44b1918b26fe32ac56d8a35147205d40bd8c3f12fa1f7465b882f1826219423788232132102415282a728564bc472c836b23f902360768b5506be2b6c06380b3196219dc356896323164dfc655896d113222ac00380090016130c077812b191a0e84b8c868d196e12140bd8c3f105e304c119804f00e20234b0b83331765121656d80c719621ab44b1892f115619dca8d8f7103a61d8cb9f8209303a08cc2a743a1839228d451c8175265e074c61f8f69303a109465b8c99103a118c204412b8d5a258c45581bf316e4c8c0ba971881df03b40598cb10cee1ab44b1918b26fe32ac261800b0c6a2d541af8adb018e14ec4b68899122a039401d95a1297e1a34c5b8cb7191a03bc2eb8507074203ac09597c1193248cc231930e87431bfc32c86570caa28d451c85a10e420e8423184092c4e1ec4ac043a19932082421697c1090a07ca077c6350a3a137465280f50ea503b65aa835f0a7632c4356896d11322b6c51b8a33193e176c03d9621074200942a880e5306200ec02182b51eba3cdc78e84af02f605dc07680ef28aa089a2a8cb5519621ab44b6889915b6327c03d96172c4214ec2ed80c7016619dc4b1918b26fe32ac7c18209317a3234231830d1f510e8656d80c70a76176c65886ad12da226464f807b2c42585c1d080eb016619dc4b1918b26fe32ac51a8a3901c250ac7c18209317a3234231945c87432b6c64f807b002200240498f0d0156486a1afcadb018e14ec65880b306be2d541d08c9f0bb601ec7d58f670076024c29cc01101c10e8605986770d5a258c8c5937f19562b6c31a83a1196e1a3494b989d25190e8605986770d5a258c8c5937f195618d456d80c70a7624bc4558a35147255c464681c90a72192c8a1959b0aa612ac60987630c0a4a340ba865703a610b4c0e8c99030a118cb1383a1054a3a9c07092bf0a9f127417e4539818e55c464681c90c6a28d451c93231d36544c0ba842d303a304c94b86051932195c25584c308c6102c204917b054a0dac652942b29d20414a2e435f95b632c43568961237252da059cadb0f7202cc5aa819703720d7c29c807b193e153c65886770d5a25844b191b9115624bca8b81e1194a03ac08a917502ce07540ec8ca1195605d431a92970c0a1a342558cb7105a15422a7cadb0a7201ec64f807106be02cc5aa87b90a9e328494a92ad19565484100454f8372031c29f8cab02fa267c0b384ab11525be486d8ca48a7f031c34081b9032e38f4b7f84ab02ea52e499188b7115e62b40f08933194a03ac2a7852722dd14e61af80b316aa065c3dc8adb0a7e32ac29c8ca10abe38f4b7f84ab02ea52e444f81ac8abf14e4650868106be02cc5aa81970d4e32c229ccadb01662d541af853f1956065c3dc855f035a05d4b7f85391962249cb02455f95b602cc5aa81b9032e22748dc94968a7f06e40cb867d02fa06b444e889f255e46e4455918b12ca545c0b3932327561ab465280bb194212ac658852d09671a1c2e0857686bf02cc5aa81b9032e1ee456d835f096632ac0be81ad113a227c8dc88ab03c204640b344b395b61ee40598b5506be168c0dc8197278232c431986852dfe1ae40ba820110c632dc34181ad113a227c8dc88ab03c204640ea435f8372065c03d8123023a327c0f088b71156059c65593c1252a32c4650989b2dfd059e33e817d03a902ce56d855f016632ac0b3835f00e201dc03d807900e6048c5d99819193e168c29f8cb10d1212ca29fc17d146e28cc2da95f10a5719f4455918b03aa4eac0dd81bd0dee5572259c7b9146a28e431b88630d721f2c64c81ed03d2217461f8cb92606323440e916d0812592c1b695270a3e) (q (ReplayFast.packedGroup 6 0x201ca43934c8a7f12ac3dc8cb71962153c61f935d12ca4abc4ac896324aa24bc4558961126e328434180b3075217f429f8bb28bfb328405993c3193e565440394870c1a561c39981b300e24ffc65297130a521614be38b548be7304cb9f84332e651786609973f019a10cc92345598c6a21bc6588cb726ba25949578959193e4f0c5d9822d0a9f1a0c0bd96688a7f030427dc42d045a3262060c6832e661d8cb9f834305fa02eca4081d880eb4d744b2892712c6495445589610d2a1a0c51b8a33037e108440692512ae2504441a817502ee05e406087b90f761f042a085490a961d9494b89250c6a182464f84fb09fa01d4ba4450788c611bc64c8cb9074310b492940ed996232dc0768c3f303a05ec2ff8963115653c2076c0ed0a5a329429886690a4e32c428383a116a9141e6588cb726ba258c45580b3146a28e42838175087e49446468463284d141e6588cb726ba258449b80b32c3621944378c9f08d207e4b2c80eb03e510fe0c2932f285603f40fb43a1832e5f1ca1c40ed81da32c465b83a1016610cc60980db2eca327c9ae8965255e2564c5c842d19320dfc11643a1996232dc9ae8965255e25644b188ab01da0dfc21f936702ea586c1d0443f996232dc9ae8965255e25644b1925501da0dfc34188330f724a541d0cc9f10de4f0cc5a40ed996e30fc0bd981d1962178c34180b301da168c2e185cd0d5a36ec6528c9f12c2258c6468937115625ec2f081b70c962d544b486a30cda208c3c98cb881db30fc0bd981d19621a0c9ae8963115649540e99367249902ce1d08993087e32dc4cd928b0bfe32c48c580ed0b462b6c9858cab0f1217cc07685a30742266c94585ff19621e2421f8cb70d06264c92a88ab01662b6c23d842d04020d7c419854f187d10fe1d0899b251617fc65889932316264493580ed0b4602cc56d8863193212bc655878910ba080465c843f191a15643ed8c3f0abe0d7a257c67d26fd0e8605984af074214fc65880ed0b4602cc56d87890a0e32dc21685f3993221840fe8cb92b0e2d54405945e8abf30fcc0e8425196e15464318c988a7f03b40598adb0cee16dc2da85ff193e32844b1918b26fe32acb0d81752ad90e8605983a1095f32ac33e817d26fe253c43c9488874312bc61f83a1196202cc29f8683196e141e42e85068a7f157c2578c3f074232c429f8c9901da02cc56d8803290e561c42e8cb7106626b44d7898d122a15422afc4af187e0e84658853f01da168c3c48201193202cc56d854f115a22ac957890f290e1546b0c84888a9f202432686850bc603b456d8e9b26ce32840ba97912c3632dc64f880d0b5a323465281c926410e8607680b315b619dc2db85b50bfe327c65089631156462c9bf8cab2782586c9b583a08a7f03b42d180b315b621844318cb9196e1a0c8e289a3135a46e4458894d261632ac3c481fd16aa065c0dc81d902320782257c0ed01662b6c2428c99095e4abc4b285ff19622184283d587100512be0bd80b3291112160bd848503a622b445592af121e06d40938488890b0494091847f89124d8c0da40ed81662b6c04680ed1932121423f8c3f02f60d7c40194892b0e227c42e88ab24aa32dc9b3868310650d7e4c9899b133a22ac4c6891506bd12160768c99011a02cc2168cb710ba32e4ac38803133a2454be0935488ff0234059847f095e264c455925503a605d40be8cab2f221212257c4af011a02cc56d88071006521c399958727424b8c0d781b310ba32ac64f817500e232dc41b961b25a61a0c49a84ab19425c1465244af811a02cc44f8879115649544ce88032b0e2174242ccb70d0648fa23fc0ed19322b6c0638ca1090a17cc23f448595b6031c65080ed19320234059807100f6048464f84890b9624444ac8807290e1ccc9d0851f097632aa23fc08d016606d40d9817502fa183ca438cab1332586c41b91a5193e12ac27e435f82f6074cc4481b482574eec0e940ef885a1222076c08d01da32344308863197232dc22a989281db03bc0468adb016603b45aa92671956065c23f812b06be22dc45c9255255e06b40ba817b187e5e4465b8683238a218465c447f95b602cc9338cab00f6327cb0d886102ea561cb43435f95b602cc9338cab011a04ac45c88bb124e4abc44b8197035a05d40e888372c3604a42558c9f01d603cc27e9453194904aea5b8ada81df2b6c05980ed16aa499c65581b9032e023465080c701de327c03d93350d0a18cc0ba98492de25b82077c0ed16aa03bc56d8ca101660234095835f194a45cc3c5886110c632e474f8cb686bf031c86d88912a3104ae0768b5501de2b6c03c8bb3211e2b6c03c8bb300e2328405992671956023429f80c703724c8c45490db194a17147ad96f909ba39f407085fd1ee903be56d8ca1018e06e40cb80eb03c222dc45d88ab112e4c8c094817b00f262d2076c08d016607f495f819301da4e8465540ed811a218465c81fd257e18744318cb71016068c23181c903e62b6c342958727aa30fc0768ca101de3b0cc4f4103830a5c62077cadb1942031c3c48685146a28e464f85d500f6040c99798492de23c12076c78919722b6c95685c1193e329403d8f8b23f61e4c797408d81662b6c65886770d5a258c455918b24aa4dfc655808d194203b4077812b187e05ec6dd8c8d0392118c1af8c9f252a586c242936708fe) (ReplayFast.packedGroup 6 0xe9cb564905856a241449ac93520860b14835493585ba0b2481c4905af421a343c2484f9032213c45382d111670aec81c48a79efe0ae47bd4893856a1e12427c819206a3df4162904a905f17b40628b0690330ad40724801888e56ba3c8c19b2d951e3648892e08ecb1ed4434475383f64972353d31324a118260cd94648bfb1bec25b85f3aa22088a2f0c067021516c60268a0c8b3b1ecc1bd455f9cde19aca4c45598886353221ec67d02fa10f420a89b28aa350ac318454d89b216b42c4453f8c926162295c7c30fda4fda283cebf09633abc4168ec486d320641b4448188521202051c17d275501d603a80a302ea05f40bd8cab187e178c34687db2f2225f430392971962327c25586170cee17fc4b1892f016612c4646881d039245b4336891d0ec6149c2a68ca08963028c0ba817d195601d40bd8c3f2f2232c405f97ef193110fe05980a302ea01d40be8cab02f630fcbc88cb1017e326434687db252e187421f97ef191910fe967886c8167028c0ba807502fa32ac0bd8c3f2f2202fc0598b55035b08141ee40bf814605d40be8cab00ea05ec61f97911962217c2ff8cb912c249ac05f8be116a902fe051817502fa32ac03a817b187e5e4465885ff12c249ac42f958719721a343ed92970c3a02cc0fc92bf3131028e03a80a31962154403a80a3196202fc42e8cb8817f02fc5aa81970372112cad640bf908a11ec03a80a319621a240598eb3302e329464f958708921e4c91b884d0abe10a44dc83e5182624f464994db1941028e05180bf2e99028e03a81ad191a20740518cab0d1a178c05986a10bfe2594957843f0fb606bc9c3819316aa07242379099236219b4a2e9537020248e4b89443f817e0f821d0c32d091106b605f8c990cee553c94440bf817e323403a885f1972115405f8c8d00ea217c65c88130bfe5a6c4b040bf816617fc4b292af017e606c5aa40bf80ea217ca1e8cb8814747fc638894b0146329496f869f0cee4eac2558075016628d451c819716aa040405f8c9f1d56328434785c30a5a16742cd96010aee15d4394861f01b2034c3bb881b258619b205fc0b3032e2d5408086110326171c8b8987f0f1607dc0f7843703f2326405f8cb908de32340c1d54f279902feb5985fe8147060c0d785ff0cee252c9d580a3005a4f1a051c199032a258c4a595890cee4eac2558c9f07421bdc03a80b3146e28cc0518ca10a5612d42e680bb123215e4438877d017e304a051c5a712c622ac4b089370c1e06540cc94c70b0a028c0d643a180ea02cc32585270a52328434785cd0aee02ecaa78166830719dc4a593ab095656243dc80751d5616ac65086ad12c622ac0c1864b03ae075405d949f182610a464c885f0f5232e20c1c5ab0d5a258c4558961126e19dc4a593ab0962562437b89692cb2060c05181ad032a52ea051c09f0146059a0d6ca3714661e443c693928307014c0cc81ac80eb01d4655817d283e32da060d2e926d901d61d08ca100ea32dc05980c1085a32640ff88610f1250fc65c95870b46172464f880b315103061d08ca1018201d465b80b303061e24a1f85a30b92327c65284d90a5210fc65c95871016529221fc1830d0a1a742f180b310c20f745aa843f036e06fc64684fba59e11bc411862f30a607ca21fc183016621841ee8b55193218cc342943f193e13fc5d983430d0628d451c843f287e50849f68175086e5d5c0eb443f816621841ee8b55193218cc342943f193e13fc5d98ca10f121724652852909b2178cad080892f3624e493e97131919060e0c180b2874301d43198cb701664ae40ff81fb19325c6c5aa40c180ea18cc65b80b3182610cc0608ca12572060e0ff81fb19324d045aa40ed83724c52060ccb7182610cc03a86830a765cfc0668785018222bc4598933135e20d441886492db10306066853b08661a14059951303a606e40ba8b55106e5bfc0fd981730623e1203accb70d0632c403a868b19424d744b188ab24aa030465c80ed18265cfc219974e81db32dc658854f26ba259495789591942195405980ed16aa065ca1c974701d63264be38ecd317503b66588cb701da10dc2378469191a3264210927081db32dc658854f187e4d744b292af12c6495445589610cb2195c34a80b3146a28e40768c8d2ff610241cd886f068a07e4116981b110a2ecc06b8f7881db1a0c0df8421101a55c441a8541124a21bc0fc8e2a81834d744b086590caa202c1d08c99018250f45aa40c1a4d602cc0fc96fd194a04040f781f30c5a10dcc5285a080eb03b46508cb1196e02cc9ae896312ca22ac497925512b24abc03a8c8d0a9e30fc29f8175030610fc283928d0c6a327c9e18bb30ab208a427d868303a64d9c060854b1069156634185e08a0f32dc0ba935d12ca4abc4ac87b9291110fe65b81830a9e30fc0c2817526ba2594957895912c649544978ca1016612aca4185f3017610fc64f91f32a1a4f0c17e8343176510fe65b854f187e4d740ba8965255e02cc51a8a391e724e1c0c9861116aa61fc28381f701f210fa0c1c54f187e060c0c2935d12c249ac65080b3146a28e42d185b10b4e327c652863509ba364c99780852c0203fc28e93ff0a66167c8c884c10f161c84a3086e51cc232e229fccb7196203b46508075191a4d744b292af12b2178c2ac92970c021ee429f85a30b62169c64f8ca509ba)))) (q (q (ReplayFast.packedGroup 6 0x5ce28bfc43b19c92246079889126bd45e633b8dbaa2e75dd40e951438d1a4a328a0c7f910d944ee902928ea25b1bac27b8b54a13f10c42ff817b29d5425e0f696b4a08f049419f4f4f85be2532782c28d1f1d3aaea068eaa9d9b0e9c89b82f2994b045c7824c71a8521f0ca344c279e6a098c84b4a039e9e0abc36d837893f727ec5cc81f90762090c5018c8d205a113450181f9184e31c4b038c1a98e307e460d92c12ff9309e22d8c329407118c60d8469086e2e6412181f91406066c3f783bb11fe23e4945899129a62b2c2ff8c2e94072e6412187f1086e457c4db92b527e127ee5cc819b0fde090c613843708d2118c1dd8a032b4a27ea613cb99042e085410c978713f6329463849bb8d1e4c824d7c7f10e37116c4dd40b3986202cc4d7805b0e36218c60f885d1866306c490881324b11c6e0fd8acb1d6621743f78863183e110438d92b91866427cc3e8c27184630964dc893d29b51c6e0fd885d039220745658eb30d121a7430a861d0cda393429380eb1866427c61384d92fd5016e4d780b31862218c60f805b0e362b24565885d0fde072440e86890d3a30948a681f30c3a188c35c866d186616347668c12984b2b2c21b833520791c6e4318c1b183e4c0c612405b83fa307c9a5885d1592096c61987ef066a066c222912d090e46ac8d4890d0dd623e49358eb91b7e5fdcc3e871b00b6136a81ec19b2259304e222819b25c63ae444e49afa08e304a059cc3110c6411c0598b35032e30c48238c1f0d1226bc61491510c6640f2896c07b2dd206ca823cc31208e309223fc17b084a11fa242c4250909161645488ad126e4abc2c2860f035d434e8e591f90121432e0bd842503ad421e0bd979886d31f4c1b450479862411c84387ed08922cd48688f37132222748658c28a10f421c61850cba70e423ebc68802a08f411c843c863183d411e23d8449210e07ec564834f066a411c0fd8ac90f6a11ac6058425090a1adc8835087a4ba411e9818c1aa08319a42ba503da8ca22e27fbd3730bfd3eae0cd87ef2762504ca224fa9aea21f3a7c5c33530653e0e3b1949a9cfb39f48a04f79818e45048bf81d29eeb11949c54e9f81e250e261ac1d11f0530ae4308c1e984b21746194c21925a154a565cc21255a2b2c60f8c23185630a4342943f1d8603945648c27018e3094618842d1efd309642e8c25186530ae5658c1f2aae30c4344885d1d8646846198c27159230963f68dbe959730844318c310d064ab46118acb10c230cc3f68c250b8a3acc7618789159219546149351018e53b4985878b292530964308c3310c630c43f6933318521e242d192ad1846309c29487ed1016518c84f8ac928c250fc4da955518512b2e7ba956110c64ab40dc8c351d3e21843c28c252d122b2c2e8943f210e30ac0be91870f863f7c2a2926921213a7e61a8863255a21843c28c252d123a7a61ac86310c230d27bac863166a55946184f718862302a7b3c80b1ebb1fc422d94349eb306e4c4793229e6f111c64f4f2f81e616b426c819723024b8a790ca212b6d3c7633e93429e1b4884a854ecd89b2309a753c17d00f63aacb8b96169d3f044c96c49a78372269a73ed17f1d3525064a0840e9cdb1ec4c174e1786aa23c41cb498f8336263a6bfc03d291d35360cd93cd0fe74a1496f43778fe60dda65cc02d2fcd079e22c81e6996317342bd4caba19a3f1418a90dc994b090c22690cb07de4352638c24318e132861e38d68993f06e4bee4c9983364df264ac68308625392646c2531ab6094436b8007195931c622690d2987f16d49fe49958c6a4a3494b84c313292f8622f8a34976707f492e45b1abfa16c411b4adb8cfa532251cc6812a0928d60dc95ae935f1564609491f8e0252aa39bc14f123d0b0e39b89af057a0b1c1618763056a265c832904b050e474248fc56701c91cde4d782bd058e0b0c3b1899720960a1c3b182c3132e24d402289af058e0af482586f30e9a083c15a82371b2e59ec1bf906920de28d47ed839b20b61cdc2758b551232238c14e899a8e6f1e9c0b185ed0de6128415a849914722d5448c891f11c6255c90c899b06c21cdc3e7987b179128e627b83491e4928d615a804515b526be1618763056a40444d784eb146a40f449a9039008a0b4c81a8287147208dc1d38fd4947300dc51c4b55806e468a51ac2c320220ad48e88287146926be1619011146a0a1c16190110ec60ad44d790411b2e24d24d7c2c320220ad44d78af780922b6e1d38236935f26bc79082c320220ad48e8903d09ee00b451a87631faa28e449a424780aa1c6413382469473474481e86f3008a59ec11b904706fe17b48d1891f243240e441687cf0f4e0e6c81b4a378e3213dc39d49af935e28d681a82d3207126be1619011056a00fc3b18289126a051c4d7405f80be0242519c093141b004406f49af9fee037a4cfc14f069d266e0b18d7e926b24d47bf8f7b058e3e124cbd01120420b1c80b49778bda42024b4c96905870b641614969a0860afc835491b923625da4a7c3b107c9253601f8e1692970104a86482f905e241249fc54502462bda482c90520220b5c81c4905858a0b0480b47e78db61f9a417c82f109e24d481c8709050e5ac40e88fd4905f24d448294cd058a252c8328905127e0b147ed82c5105e41ba482c905126a252e41e8892920b241449fc2b5126a) (q (ReplayFast.packedGroup 6 0x14ae4f0801d002e14ac23792cf28ba1ab60fd810a8a5727840e48a690d465aec31b86330d5a1ea495f914d14b2294452e84370a551ea60fd81fd138a29645138a51149601eca9d46ad93c21a8cb5d86b513c21a8cb5d86330c6e07245348a75229a10dc35687a9145a14ac51e47a9839229a4c2b8a608d5b1a5c53f8a3b2b82299c54f85df03361e4c26c83b58c2626dcc3e40bf93c20ed40c180bf149116263f7819b12a102fe05f86a514ea007400b84630b1207e45098a1b0d5a2594957810b265a517450e862f0f5226fc42f8a9c943716bc7c44a138b1207e400e801714361c6c2c481f908c6129400e80170216517430e8a0f14264a341d5860094271294010930f24660e7430243ada51a0eb430049ed97aa2e622c4c0bf08c6581c075858925821a944dfc6dd0dae18fc432458994ea12a42f28e5510be19dc6f385888cdf4afc30e925d08c61294010871b14d6283a05fc7bd08c602fc3dc866f03f24afc30e89ed144a26fa4f6c46303f2581c95f861d13da49740e486d70d9e27241ed874293db1294253851b027a14824e4c6e100420de4aea8a12937f1c6c31a8a0e8cdf02fc3dc87bd14ea12946dd89bf0e3618d494a8605251a05d433789c90d52258c4b2892f12b24abc4f68a29147628ac29480c72c223de24f6d58d138127262d785a7139126fe53a81ab0f7a36ec05f85ff12ca4abc4df8b07296a27024dfc5ff12ca4abc33b8dbb0d4a26fc5378a2d27fa30f44f64a6f8f8652d451d49bf9b7612a42f28e5514e2003c00e80e10bae126c9da40bf8f7a26fc38d8635141e18d423184a5004202fc92e8a6b944a0eac3009233261d02fe31a8463094a07e46dd8a6b0756180433793e912ca25649f280be94d718d4512c4a50c0a4a341ce930e941f12940078021030e5afc30249bf8f7a283c0fc89a51b7626fa508c17b2ad9283e92e89a5137f580c51649a582fa261a1dac9e1076a1ef60c18a48876b1a944d283b510d21c6e3469218876b269435283b510d1127e3c9844910990ed64d28a750952179472a83b5149a294452e965f0fda258c8c59361141e1ed438d8a26876b12a42f28e55134a060c53a849f144a1fb453789bf14d617fc4b0896312ca23e4935918b12b24d8450887b514564f9493184450f7a20441da884c94df1fb4c438a74944b12a42f28e55150229ccb2f896312ca462c9579361144a1ed4a5a8a3c94c32a04aab8a9e8fff1ffc5314a5f8412581a2c4c58914c2259a514d3e5238656324d2d71d0952179472a8a6f104611bc0e486dd0dae26943ce9538943b298ca5a8a28934b29d4b2f8961126e169c35280eb143a57943c5929d0c3618bc9678a65094a129c1048141027214722c4ca7514c257942c484d914bd25c63f689a512e1379671a8de521c149a607b8fbe94d31a7425485e50d1229a28c6c2c320a944d64308a4ca1c3129425485cf0d0e15da850d2c712c540260cb81b92a813ece22092709f6301ecb704f8383925782767c437090536ee00e80171437042c9964a058cee4d0a0c1c18314ea3b3c502885f153a1fb450d85fe940b29d476781bf152e20342108a051b7629ba502c4a52cbe28144b14dbba7c636ec34589ce9b7717fc6dd89629d9f2a1c0c18ecf10c62a5a767c4a5114a29f441b8e3d0ce305d43dc86709bcb036c3c04dbb8d06129425488ab24aa07647c1883494e328aca5a8a6a940b49544558677037e20342109571140a20d42a58ece94372584935867894033ec47d983171f7d27de532873913ed273e53e87c3152d1ffe3e18a668d4f379c7df443da1da438416590a0835716bc4e641838356295c21e81828b5708a414c443d8bfe258c45593cd14fa19dc20a81bf0bfe258c45581d702ea129431a86010c0a1a343dc93e3152d060e0d581831c5e2a1a0c1c1ab14ae060c2d58a870c6e1a9c21e930313c22a743fc8f428d4f353403a45ab94fa16ac43784a5106e38f40ba87b9152e19c635394108b5706ac256c00f0c6a12943468601004212b20c1c1ab14ae12940c185ff0cee258c455928902ea19c42d5863524d116ae2d58b068ce319dc20a85ff12c622ac944817512da245492a86711f162c1a338c1bf094a18d4b0d86050f7250444e78e9b14e1060e0c18a568b5717fc4b689151f1512b6961928c835729d452b900925c606ac34684a514ca2a1c2d586ad12c622ac33b8dbb2512286c0ba942283574024500962f0ba65ae453a8697094a29945438a7d14de13642ef953d0ce25364256918d12c2259489a87ff124e25440d584fc940329f453292e314ae402454381bf082a1a3c53a85ab0bfe37944b680bb122a3f1c3be841314014b8e4379009a012295a96cc4a5001e008441b8e3d25871f6c0c35009ad7229940df8415001e008496c8a7d031219f40be92c30be24f149458a6f09ea13dc4e685cf20114b66252800f004220dc71e83ab030d4b0e34084ad0be14a2e03d93e0a4d31a3430052598f862942452c17d114949360fd9752a48f20dc7348e3ca4871a94102523f81ea5efa859d063216641727c4c5ab138d37be6f78f88a46f4b449b1958ca44306e490dd287270d486640e91a2a3ff1124a2651c1840a10428d1c6a30392550a8c8c79d2e1d265e148981092d325a44cb4f438d4606947a14b1b88be2c6a32ec6630cba18c28c3cb11172a03cc6a15181883a) (ReplayFast.packedGroup 6 0x39ac14a8e99069235ac05286f900564d7c93482251192222c02a9343069e044c04084f924550d269af93430c060a4c5cc9167069236729afc25b26ab4d0c1a586029337266c70f5351827e387a9a6c3e907154d0e8498602814b3a9405285e3107a617a849c4971c3d029605290931d110ffe2f385e307fd4c560be8c74814b3a943018499183e02947449315266b10b4059531589323a941d593131c3e052c10453139bf24c2e7448a3783a23672052c60309323a7437a85e70bc61f9437f870b014a3a4401c8e990c062e6489c829304f6232c6b58e6b121628da974c7190e75180e3018e80a5c717b46fc52698bc60dfc1c9818b1bf145261eb82588c073a2416585e30c063a641358b99187a307c23e8e8d229249a475051498c063a641358e890596178c5cc8c3d183e11f474692e32f06302c1eb8e8922924b962168c30a29335642ee85e3105202cc6148075185a066c8a493fb12c213c42c452e38bd20dfc1c0838f1d0a3a941df8f688c073a2416585e30c0639ac12e8b99187a307c23e8e8d24d24b1e1858ea0a4d32164433886d105202ca201c3090805180e74482cb0cca198c1418b9904d235ac30183c707823a342058e8508fa0e041f58c1f07aa3002921c5e70bca1bf4a91523382860d42915ce95243b055c70f51eb8076187c30a80970122052428d51c389d613dc27c8e9129c63a528e0c053023602028d9c27d175546c6021818ea323051470f44038806374a38fc83d0e3d459e16b8e88a1cb00ec2f285e9014e5d82870c5d523663a5284bc5e30bd20622849c2d9057e3a722dcc6152ced101e25a84070b71250e08e854312853e8e15c8fa69f2b3e8c8498f95058e3e6a849c2dd059243727d1cfa321ca0b14880508d859a0b54731500d856a0d3a803d1f32d5e4a327c4c713005609b427c960f227112460f6813f09220802774c54b1dd13de636486cb0f353c162a48eec9dff029cb9a4eb98b6e345a721c017003a041a49fc4f5127d164e34f861f0b2619b271accef0b662bc2717cc6918c616cc5684e218026006408343ff8dfe1f921fec3ff07f9387601381230101250e5aa84f523c6250cc1d4e1b8fea48aa6f3c335161137960e4951c960b03c45824de194ae0cd44e64dbb8b9a2b222f0c0a7026e16442f0462f8c5e591a6d8c46f2ff922160fc88849adb029cc124d338b6a4b92111c039044532b60589096987f19cc61f45fd807217f260ec63330912d56379984093370544bf444b98df612e2467c2e7119d0e2e1c5899a96071d3c9474acd82625ada54fc6f716a929fe1418d6c94eb19dc6994a1d904a2872208c829082129ce70d80be94e3388405f4a6f807e3c12535c2eb1bc129a61788db094cf02dcb834a659c8602fa369d2150da60162363c60f0d8d298e346916694c31954b844a5d8d125bb205ec4a10179296634694b0947b0a5c77f4a2d8fda3ae2514c68b2e85289e34f8acc944b07348d84a1d8fea5e3a50dc6852de112e601c84b88a9b4ba42a64a13aac6530a142c28517b527de2da981493c306e4b1a49cf904a53423b6c74d0142246492091eb13020a8c210876c93931bb42a5921d0139088e37d95f70445271e24d83e6937f130c25f8690937b1a2cbd248bf8d4619b431181f08fcf1b2c3f348018b4e2c0a3ffc217001200740588cac8f5339c43d447bd8dea599a3d4c1f3038e0aaa356c57b0bb212fc2be46a780ea090c5fc466f970a1f0c5c7443f8cee30720d5d2cf0c5e4a720c1c4630202581a079c44f146902fe07981832e3a02fc0798183037206ac21f8a590c7e3cdc53f463f894a20dc0ba8800887f02fc07981830356129421f863f106e38f40ba87b90cde5874513466f94ea02fc0c187bd0dba1b5c80488bf137a55248c88a5c8c7f2944295c7c3262110fe21f955714f910fe05f842d0d0603cc0c181ab0372129441b8e3d02ea1ee40eb81b1aa6222b20d5c1df2382294a0c1ca75017e06ac0c18a8683571b8407986cf03561f8425287df075620da0d5c0f3152e02fc0d881ab1c5e1f0c93389cc836302fc07984a51c7a003c010818903621ffc531817d24ce3f840ff89c68363129471e89cf0361079636e86cf1bc906c60d58a97001e129471e802103125ae40cb817d281e401c27b900c8357129471e8a7c81e71ef440e80bf14ea14ac079863f10be2a1c52b81b10cee27340d5940903ca1fe4221843e8c7f14ac36e86d70f3202fc0ef8a75003a005c0888de724d103ce295885d01e6218c52b40f38dba1b5c3cc80bf03be29d400e80172fe204244e680f30d4d14ae31f852b10ba2a1a295c6ad0c7e14ac3de80bf03be2a1c54e8a69036e19bcb7a8a648d5b14ac52b466f9c5e080231fc52b017e077c921452b90c62a1c05f8a750307065c07b9438817f060c52480bf150e278400e80170a564974356932c8a5727840e4801d002e14ac4df863f14ad14ae31f8a7513c214ac3d4862f039229a47178e1d253a379c52b81c90dc21b3c231866f0fbe27dc4e4909293ef5ae41ed89f7211926fe08595e08c7f27840e48a690c7e5cb24b8c837075638f231fc9e10a5618bc36e86d708de18fa3d4c193039229a43d4897110461ac48d14971894a2a5c4b88a61147a20dc71e87ef298125c625298572aae25c4b6b8a2c8f5307f40e48a69094a296451387ef1cba294441b94c11c79))) (q (ReplayFast.packedGroup 6 0x16f609d80391c9e084c2f385e50bc653348f793a9241a549c3ba82f88b7704ec740826300aa00e472785e3280e2344445808109d613dc8f78e90827700e472782870275150e27591ee827700e472786650cc6179c2f4813b07360dec1a7c379077e102a09dc0391c9e04ec74482eb1b3a0d3c28cc3a7091707446fc434f8072393c09d8e891d0a0a5c3318665081a0bb474e82eb1b3a1984329920d1d2215f42a58c49082a0fac62a848b1d190a5e01c8e4f07060e146fc96af1d4904ee01c8e4f0276480c01c82871c9d04ee01c8e4f1d4a04ec143803915ee393a09dc0391c9e37e4143813b1d32365c985413b9bf200e4727828723a23a442f6861f0c2a04ec39985211ad63a4427b86610bc6194c55e8e1f0296055c6ce8e950aee1514689413b8072393c01f82890cca198c2f186531f1e3a9405c8df90276253463091d10e120e6c7488e9d10863a2420685ed105a33740c6c41d186104ee01c8e4f017237e4175930a817300fc052c5e30bd20e9c0c6403980720a5c6fc40399c3e0d3c01c829302a2146201cc34f0072374c052821b1d020bcc01d8145061216f47354039806a00e474c86ef069e029410d861f0c2a017409d80b91c3e150c740826b22ce232c48582f3007647aca4884eb140e23849348ea10d6e57b22a1c34f0436029409d82930a33125c1a840b9869e02e4752805d006a178c02094dd09d6266c01c8e990dde0d3c740826b22ce232c2a1890b1cd623841408bd2827704ec09882f281730d3c28c80b90272387a05cc519014a0ad401a80391d321bbc1c98227119249041a785bb01723a4454f84f31d2a054c70f40b9869e029433286610bca17a402085431cd6085403080d1017116ee28c85bb069d146605282b5006a00e474c86ef0726089c1a785191d22180c735854305261c522a1c0391d320d3c02088cb1216029410d85e31d020c246e9871709a613ac2a147178da21c1c87282f68e2b1c546e983091d020c7c9138e8c8e2b0d3c02096808c070d3c02085bd8502370a2a1c6ef04c24ba228cc0a5056a00d401c8e990dde0e4c11388c924820d3c10d8a9f09d6026414982811d0239ac1848dd3292200ec1794039852e00e46fc4297869e00f484b40398b7a0d3c14b80391d2a146404c40398b7a0d3c14b80a50436198430f85a300723a0417982f50a86374c2cd811f24762ef47504543869e00ec2de82972d0100e62d180a5056a0d3c2f185131d2200e437d8e89071a089c46492410b7a150c51b86610ca600ec17780a70aea03822a1c5a31d22198430f86530b3607446ce82ef1d3a15d42a184b509d643822dec5bd1c3e086c052834f02a20bca2ded191069d16ee0a88e1e869f1c5474a8d6b069e374c08e805300561c5c27585bb17c6459a2ddc5bd0e2a16ec74082950c051c5e2dd8e81211616f21a7c5bb1d024d441a747158b763a0484985bd0b763a0414a83510b76487474045bd9d3216f4089834f8b763a041a78e1f092e08222eec1432aa516f66b5802b0b763a04377826d22ce232444588cb1216177474a80a5043616f41a491c305f5177627c85bd8102014c02a8dd31cd609ec90a87110e7516ee6b5802b04d2459c465890b0b7a3a542dd8ea1061639ac1878e8d14fe3a6437784f911c116ee6b585bd1d2a049c015826922ce232c48588c9128a222c6ac85dd12763a6437784f90b761cec04087170e2a06644a889610bfd24ee6b585bd1d2a049c015826922ce232444585e30e4224ec9218215001a39ac02a808109d613d4c218e90927735ac2de8e95024e00ac13491671186237c464924106520d3c05282b50436178c30f86151d3a0bdc5aa8e91067e1c04023847b09a6279406d82091c3d16f66b583290b7a13ac9638e991276374c184922b1cd524ee2de8e1d09d60d3c2c8893b0bb138766b583290b7a4b1c74c8e1d1d4116f66b5802b04d2459c464888b0652029410d91c11ba616f46ce82f70242020402a8e6b254e3a6437e85e1850647da2decd6b04d200ac8b388c9111647046e9834f026e178493495ed1d323a8418585bca4d3029415a92688bc309a401591671192222c8e08dd31196242c37788e11d4217849748e6aa54f029415a821b1b3a0bdc95396611d414b1e052821b0692470c17b493b8282387a1a7c34f127635aa934c53b0ace088c7484bd3acea3a8249dce8117a624ea915c2830e8938761858e6b05061c9c18892151ba524ee015826922ce232c48588c9128a222c3528d590cc217742f186531d2a16ec74c893b09d613d4748870130861334023857b0e821c9c39092c71cd524ee093802b04d2459c464888b238202046e980550b7b39ac1418dcc8b77049c134802b0dde13e48e0873b0b7602042de87130e2e1c5429481990c2624ec2c5434f9ad600ac0528499069e096c14a827b22ce3a6473588c911960154445890b17a63a5427c98051c3a3a741778d9ca387178c27584f71d221594b86434f869e0d428b3c0a5056a44e410f86f90dde0dfc75283ff1d312fc63909242869f0d3c5e9c6b71c3d0d3e1a78d9d014a35ac15a86610c3e194c30a8e950d7207ec09f8dd30b36180c5f88e992bbe13e45e980f716392fc63a283e709d60dfc5f898068c0735ac30f861504da097c74c8e6b0e8a1c9cbbc851c869f194c30a814f02961ae21a4c5e323850296301935504f6) (q (ReplayFast.packedGroup 6 0x3b72107c051027600e410b837f0bca17a4708820f08561c9c705826f1ac200fc03080230162107a215c37f027600e410780511c22096c2468d6104de382c6e6841f86223712107c25b042e179c2f285e307fe37d4166826b04d2382c6b08dcd0e4e144c6e28e07013e045c37d82271192223c067848b0eaa4e22028c13b00720144107841f1b8a10ac10b832901761994330861f0c460c246fb872b0a8616ec15282fd0a3246641d78df30b365f940fb86b7040910ae2f183d5187a35a41848df6883f083c6f9849b041e10ac6fb830700a2083c09d80390652515c05d869305fa38141fc83af10b220f4433420f80a20ffc09d8039042e0ca405d837f041e515c15a82fd17e210ac0e88e731cae11e410f88c111c639cc716849b06fe107c1838eca883f1a4c1f483f903da3b1c4ae83b1083d11e612e8478841f074435e857f00a20ffc09d8039065202ec10745bb8e561e84008914904a9083e15a875b042e0dfc2f385e51cae39cc17e872b17e21b9428c8ed5041e1c1c1d78edf11923b441e09241225a094c1408d728aff04ec01c86bd1ce6150e39591bd0afe0044b984051827600e43ad82170d820e6c1d485bb0d861aec7638edf1c063b5473982650d7a00bc10b875b0d823b542f285e30bd202c4a2b869304660fa4011838b00a201744758d732482222c090912d0102150c76846bb8ca60ea409d8039042e1d6c36086630d8a07447058e1304ca1aeca2b82e704523834421882d17f11b162dd87170d8709d465045bb873604ec01c86650cc6102434986c50d8616ec38bc1d11bed1b0e3618ddc8d8b1d6c10b85e70bca1cac372823523251b0e1848e728d83179c2f287210e061b9235ec3091bb91aee1848dc48b770c1c1848dde899f3b2c0e88e04891738342a58e0687e30b341688e5687a31d3c382883d0f01083e95082270df23be209dc301041e04ec17f830307a207441f843d19d9639cc1e88ddc87ff00c40178df486c71514782420f841e37fc0e88ec6827704ec0e883fe841f083c0e8836287e337dc18283031c2210ac6e242a383da0a8a1b1c3051c220d8c17f8df686c710ac20b420f9c060c141078362854704e4100420f85460fc47658163091600c415d837f1dba16ecb3983031192222c44782bb0142083c2f183c7194210ac14094171aba001c028812110fa020406784a109d614ec2678de28b77096c65045198bce1794a92448d84ee2f6a245c36309160c1418182751dba59d46ee448b86c60a8c1f88e5b078e0c141818e6703ba372a23cc2651cbd0a8e151836385fe39ca151c363057602841bf8e03005e058c15183031b9610ac1828e6688571cacbc2921485471aec35e82a286c7380c15d80a1041e00bc0b1836311d621ec46d82a30d860c0443e805108560f1c765442b84ea09421b1c163005e0aec050820f06fe0d8c4ae86c50d820a8c46c887704ea0ec40288250883f216423c4417860637121ffc3051c210d3e18280388693044c08b809500ba371209dc3051db902e601f828d012100e601c8e4f01720e9c1a480b91d1200e472786650cc6178c6fc83ff027610ac20b839b07521034752882d1d3a0bc43138c170bda3a4209dc3ff069e37e41a480b91d1204ec74080391c9e199433185e3091608a460f82d3083e3a743138e9107360ea42068ea50bda3302245c3ff10520d3c01c8e4f069202e4744813b1d02179c2f18a691d3a0b4c4168c1f1d4a08d43ef43ff82763a0474483ff1d3a0b4c6fc80391c9e02e433286630ca60e6c1d48e85081a3a94421848b082a00e472780b907fe194c33183a910860d3c6fc85e302fa3412245c6f10072393c2f1838b19ba23b42f688810ede3a4429d94cc880711f41f58cc487ff0d3c6fc834901723a2401c8e4f0cca198c2f182f114d2189c748839b07520a34147840d1d4a35ac74c82970bda13dc4908cc8869f37e41a480b91d1200e472786650cc6178c329839b075230f4742840d1d4a29a474e8843105a387c2468e8d07d605f466e43499d12367401c8e4f0a3202e62f485e70cc6199405c834f081902e6744813b1d02179c2f4837b1d0a0ffc746847d07d6100c05c8d6b0072393c022813b1d02178c39d8e99052e09bc1a48bb9187a32f2201c5e90072393c2f1864726250ffe2f385e906f63a2401c8e4f07fe0ec42018d9d078e39ac2dd8049091516ee6ce813b1d0200e472798130e760a3474c8d6b0242009c2dd44039d0a02e46b580391c9e322474e8045076204ec740873b078e3a64735826f0dd20d2402a871911a6501a1ffc5e70bd20dec7428e890072393c2f184030bce17a41bd8e8507fe367405c80391c9e011438b873b851e603a38bcd6b0072393c74c834918c60a5e2f1861f0c2a14842918567299902e674480391c9e322414b8e9d1d1200e472786630bc6194c1468a6f0172483475288431bf23a4441686038bda31da14bc0391c9e0a3414b43ff827600e472780bb07fe35ac01f828d30250ffe05d813b0072393c1ff8e6b04ea180c38ac0491f1a2bda301c48b1d1116f62f185e90c8d0ffe74480bb0bce17a41bd8e850072393c2f183ff08070e148718ea487ff04ec74082630bc60ffc2de8c3d02763a042018e1e8b7b3a6403880391c9e187c30a920d1d22148427b8b9c87ff00e472785e30e0616f414783ff2d623a445cf92e31d49) (ReplayFast.packedGroup 6 0x4bcc4d689a9131a2564a4442a38546087c213817b1fb5100e40b886e854710dc8f087f9083e0694bce82a3043e109c40b882308f6207c33186570d4221bc35a8f4308065aa40c583d31e8a4a94b48827508f9100e21387a50fc65af4201447d8ff210dc410882307a609ecb248deb1d1e10ec60d441f8546087c40b882308f6207c410820504021adc20f94b32d9a59ac245814b06860ab46f7847c8917109cb248deb0915107e23d82050d6a10dc8f082a30ff2087c21388171046208433186570d42107cb7f962b2c523104507928d0032002c0b483d31e8a09ec13a92a505665b6c260870709a2122e747847d8b1e2cd220fc42703161f14201c17b20090ffe31987a487f30ecc81543f18d06202432b88ab24aa075c9e78832843f208c40b821f06c60fc4bca8b6487e306fc10f83f1102e2e4a1f8c823102e5e4c1b1c44708762d9209dd11f060a0c4409d42a388f60f9a10fc2a3043d0d2617995bb18610a8e40b971e843f0a8c8f084710cd606940fb87f9043e208c40b842508f6207c410843b3006338c0fd8ae502f60cd41a483d307ce09ec86e831b10a2440a1a4d6a91fda0c4c1e08fe8854747842388823084a207c15196a902f63fea151c817104611ec212821f23c22084238866b034a07dcc0187f907a60a8c0fd83e704f65d6c87c42a3a1d2338c104817b053a04cc09f8ffb18620bcc13a8714843f11ec3358e6f07c10846480890c82773f24c0190e8819f17a4c36409d86c63ba477940518dea473c48b402f813a04ec01c802f00a2033c2f385e30e3e0eba028c4cf00a20c3c70881d11db9083e2f385e307e1033e2f385e907f20efc1be40598bce178c3ef402f86fe00bc04e83ff019e084410f88cb1102014419480bb0cc2194c17e8059091a083c2be8c230a96122c0e88ed0841f178c380820f0a7615241a48ed303a23822107c6f50bce178c751876f0e9620a43ef86bc80b3123401780cf0652027405d82fd17320dfc1ff8211043e232c4408051027600e42f1820f00b230f460f420f883e0c44708405988f61bd45cc832906fe016423e82a31bda391c1078ee485470ca42f385e30e96100c3b48829105a0a8c6f193d71be10a8e10b85e50bd202c4266805d0046010471b82a31dc1133614c83d710e5016637a85e31dba3b546ee874b080625ac7518ed109d614ec26686cb00b10d26380983e842302742a1420f87ae21cc1518298819f0b3404e813b0072423415a80511cce5f7c107409d819e014409d80390c3e188404e8211056a0d242bf4211813a00bc09d803917320b9c108848d8b763b5a108c13b007200bc04e8b9905ce194c067805106fe198c1cd83a910861aec108836183a23b7a108c1d11dba3b1c76a87a702c608443a581d10de2178c389848d0f8627ac8e388ed1c5a0d8424d894e8d7738447058e031bfe384c10887a7105a12364fc9230813b0f5c246857f045208bc3298051027600e410b86630bca17a435d80b110e6008c02e83a9108630c435e809d0d8216ea04ec57f017619842f18653013a35cca6691ef024236ec2bd46c1905a0c2c73f46bd9dba3bec4168f008d77014413a86bb1cf60c246f646bb86160c446e7457f85a2146616a8ed6891b033c028813b0072187c310842b04ea1cc21f8c83d0fbd0d26384842b0476256c39842919c1a3bf42f68eec819f02ec1f8847900a20a4406781d10915033e02883f10522033c0e8848d1ac10a4605d84790139033e6af82b5052200fc05d865307e2198423c857d005e01440e88e111c1a381c6f986f3080600cc4bf898123c6223c25a84eb06922ae40678139013e3712246c2d101760fc423c805103a23844706848d1c0e1bcc201448d804e04844c0888f0616033c6fb809f04f21c9c90a8dc4813b3b5c7018edd1da20b54379840312fe478c0be809c87e304ec01c842b0e4e01441f88e7306163b721f8c13b00720b9c01782d1051e2e62017c051027600e430f862104b600bc246826307e215fc21582e70e62357c35d85188aff123412e8e57091a09740e88df487e3123412e83f10a8737d40e88e5687e3150c1f8848d04ca01441cd83a90afe074470546bb83a235822bfc0bb08f215fc2ddc1d11c1915fe10681d11c22381c6ff8e130e3a1d2c25086f308061e9c9174543891a099410680510176380c76b8edd1daa0e6c1d4874b0e3a11e47638edf1da21e9c37885ed09422554920809c87e30b4416a8ed705a20ad4246826304b60fc428cd63f1ae512360178df703a239ca201c74b0a961daa107c3111b9500be017820f08061c9c0e88e5704d63b52201c02f04b601445ed8253091a0f1c201448d891a0c3c733448d84d20c3c6c144039cb609a46ba402f8806123428c8d730a320ea409d8039080610ac107825b04de00bc05d8ed71dbe3b541cd8dcd08f23b1c6ee8ed10422058c04f8053094217b44388919013914660e8820e8a2720b477c44798cc2178c32994cd23de142c2bd442b842e179c2f287550e121b92201c20f0e4e100c13781d11da9100e107840303a235ca201c6c904b6014409d8039042e17942f4803f00c208ec01182e70162100c77d83111bd1100e12d813b00721b2401f823b0bca17a410b806100460a944b780b105ce198c329842b1bba0e6c1d483c707aa376c4218df11bbe20b4201442b841e014420fc1d10622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40b226ac37f2d5e59c47ee838320b90e8e2329063209a018483b89c710be11ec1f4822120f60ea4537870d0fc253fc1d196851e4e0cfc3d6879d05ca41d4b628f8104de04845584221905a10d448388e719020e9c1cd8fdd07164172030c85f08ca208c030906304424064173870905e210142058f81073659c483d84d52d6207447ee44d5845608b41c897f31fb90886232906310be088483a86fd067e08b41c784d520f50cfe2328743241e1fdca7742218dde119483189c710be11ec4308499209a09ac2fe870509aa088419f88c32f06237c83c96570a76088c2b7907089ab0dfc1c096370f62417219fc4eb0f7209ac377847b07d208b411088c71186135446f84350d0648a45f9833f07aa16dcbb480748bfb119424c904d04d6218483189c720f60e3c90988c311be17f4275822d08f648a45f9833f07aa282403a45fd938e11ec232906320f60e3c1f48499209a09ac90988c709aa10d446188df10be5e0c3e190790bfa1d3c83887070efe15be2b885651f02411c8394061938e1194719885f10461a8461887850a76279480c80610eaa37441568781251e51047c085690ade1b9c83a907b00621f148399071254213ccafb406188ca279480c885f138e1e1429d903b13de1d3c581878120ea1b24383879d20e201848168261044613cc83983150b223ee2030c46520ea271c411806107821012030d6cf1672096c030822309ee3c9a4f7c46510465c3c83c8317063a40b4b288fb893cb119442f88230e12233c3c0903b0e9e5c3c83c8317060a40b482682732d9d271e42f8465138e41dc4f288cf13ca11944e39077207627ac7c082c520c527ae53483db19112796232901913ca40ec15f906293cb119480c89c720ee37447c082d720c5271e23289c720320b6483149c788ca0b0c15a906305ba3e0402280ab055e1b2ca9683db0475266e12e8265203241d4381874292ff3f541898fd292d7157cb3a81f4903f25ac1918a008f5b207c3d6885a92d7411481983151f7d25767a28bda92b73de4907879f1ef25512472c6d511c9255e20295970815255634797b2929f2c9c22f8bfc928b2c8c22f8bf6927719a40e591db0af9249e56085b517b91af685995ff0d7a0fb481b4919923211542268bb692332ea422d8bc68f770dfc116809886b32c9403a83592c722f021acc07512321084341844f136627cc4f787ef08421a0c22781c3101a067450987bb0f82249c4c8889d1152268c41a94c3116e22e497b92b529f20fd41ac874d288a4ec40bc95710776028402a87198e325052493d1b91acd246693c8074922f05f48c192de82b719a432c80d90b8604042bb804102b5236e29693ca91b307fcba948d38d0606bc216928691a3208c20748cb866a110494848c1882a334a156c2af2a6a0ab40e6866c911f618c447844d08b22d6a447ccf3169d222e1568a25055d2206341942490f738f494096fe90ef249c957945090e711bc6f248718de600cc25a48218162042a3f5c49b0f1117562c885d48eeb1c24176894d0aca0bb48f791d10516148a3b7c6ef04da44e2160c2c1058a395a3b5c00724451da63648bca8e3f13d42a28d168e2f1a3c2bd4715826a584a361c68b264113363448ec289171a2c9fc43f188d207e4a8f421f8fba4a5a105c6670cae594a09dc21f099a150c09d820b10c211a410f84cd084206fc341865718f617fc4b189651156495449392af03ae58540ba93150f720fc4245863503f2318c56885b728dd04ee42986c3043e13342108821104621445a3845302751bc621081bf0d065c0ca0846c5986e405a361c49904151b0631996288d7b57fc82d46bba9e6001cb0945e5800e52322ddc1bf262d163e226911287e30fc4af84191832228122bfc00928b1152678683d28417082c10f84cd0a871a0c96489ad11624c9a105c20b18b513467a283d2899b082c41184cd198504ae03d812a899b087c41184d110c2133467044d19046313a267c45915ad1336404932a891719ac32b81f12bf21874b14447d8e021bfc946421f891611f410f8817104619dc0bd85ff1e72258c0cb88ab264e2d92245c47d043e05ec40b8823099a2184671848b171d133623e821f02f6082c40b8823198a2dc4245c453146911f610588171a1a218440b820b043e353c40b88230cd619dcaf888ab264e33142ff8965255e3a5c6478427893639ba18dc6771c4502560058094860310e4b26421f902e3202105c20b102e32048f0866b084e39bc0d2847103ee208c216847b1042087c1049803027e2084411885102760c0486e831b22050c06180830f21e5087e2138471104610b440b881f0cae11f410f96a907fe122a10fc66b1cde07ec0d284710ff2082c4e383d32e16087a245c7e32d7a448223ec20b10460a8a213c47d084e082c216848b0d064954ba5931d168649c493e8b448917109c216890f090511f62138823041610b44048b3b08fa06e424588b727a1109e411820b084d122e34188ab24aa075c41981750f721f0cb7f8c4a88fb11ec59d82050821109e223843b16750a8e21d8c4e827704ec87c421f84f643e2105c817043e109c15188090906243c92a92f30cfe19ec3e2883112222564428881f10a61f1440386e9084e448488f87e129661d2c389870b216a446410584a1097224644ab87eb25ad0a8e10f8683054605d4404841f8f8a) (q (ReplayFast.packedGroup 6 0x1ff61aa88728b1f01d466d858f0ffa222c0cd85ff12c223e46a5887306aa1fbc46cc441076d222e2ff8961237245445c347fd8b1e1a3c5278a511a0e1ff423790992c061ee48b692390eee1dc49788db11116188ca2e47fd8bfe25848dc93e716d5163e7fb8d02897f336c2c7881d1a5e1a3c90c84bf00ea17fc4b292af03f22c1c64c8799987a2fb225fc4630392102cc3792bf03e622fc3ff942b0a4e14b403a80eb0bfe2594957895912c224dc69d94452762596403887331a3e12fcaeb458f90be163c65792dd1715163e2c7943d16a1163eab78b86875b03140e9437599ba153c625435788b228d2110c0c5085e076209ec45900c1018eb8a94c522f5012e0ff943f0c661a1446c8375009608841ab404b89321a141ba813d11b2218c31985e30d3a012cad0806303b61e145ea8c0b07aa5a8a0edc2fd03b60bca031c6850c66012c8fc81ff2b4250fc1ba874511b2218c4af8cbd00c60bf40edd6912d1d018e3c289ec8097012c0ff943f11b2218ca10806307565b1a031c1ff287e2364a10804b06ea218443181db075a595404b8063233e0eacb5243ad83b607fca1f88d92842012c1ba813d10c2218c1d583ac88371e7c7fc43ad8e8a18cc2f1869d29fe5a9482b841a83b707fca1f88d92842012c342886114e21e242e488630bc61a7428083ad0b1e5a140ed458f83fe50fc46c94210756012a282cd9b17a90eb60ff87890b92218436486cb0f32012c3ee943f11b250841ba857f030e004cae482551ff1012e02583d50759140623393ec875b18cc1d681ff0f12172443088d9287e21ec36486cd06ea1d1443185e30d3a1ff482b895f00ea2f745fd8bf917ca3d9c5ec404b875a18cc34288d903fe50fc43d86c9251a5bfc02583750e8a04f40c3801304aa106e4af8ba2875b07fc3c485c910c21a1446c943f10f61b2431986cd251a5bfc02583752caa025c282919f00261ff41ea962886eb04f41164221a3e60eb20edd4f5044104f60ed81ff10c20dd43e287890b92350ca1f8d2b0b46106c5fd83d9027a4cf45ca441b8e724cfc03f850113310dd69ea81da86af288480395c52f41076e0ff8685287e218c46c88610f12168c2e4837519ce0dfc1ab8d551a5234dc6a08a91152a1a643f684d90836076c5c9441b91b207fc4318d370f1217246a08529287e34a426c88611aaa49747c1807501d61e4c22d97ea83b705ec0cb81b9270e227444f88792d0e24dc4a888ab133a1efc9b68e3f03b648c4402437583fe21843c485c90b462364431943f1aaa34a469b8d410fda204cc5343578c6659acb48887a827b0dfc09e88d92af904f609e841b07d20dfc651837500ea0d5c247858e994704f41f4837f1946602cb7f957c994704f475981f9101a106c6d68ca7194605ec0df86830d2e14a47008953135a4b2209eccc1199233a4275837f1d6602fc0fc925d24923e0c23192bf10c603f40a1813d0c3a33cc3428c410d824fb4a7f9501144209644af829917f533ce0fc925d06fe55f2664c37f03f21e24674925d2af933061bf81f91a564684a1f865924ee55f22f9c6872641164e034861f0cda164cc3444b98be612e265ed5bb05e62e62638c449210d315610c8213070d30a67b9900305923fb25e9d6010a5a30a25e5c5e32b42315a21ec43d17a60afc5e54bd397a642e2624cd5b175a0562614c0070022039a611c6190c361cc260bd0f306223f0a5edc81d08192f4e21e82b921552f2e87682b721f92eae5d58bb7976e2ef615f82cb20692ede80982b920212eae80b8b9fa0720adc8254599894e12a42cc80be973b3a3c5ce8b9f05720b4c8524b9fa15e0b1c84e4b9d9d1e56fc16c909496ab0dac3574b4381560ac259cd58f04752c0e5378f8f0a4a056256dd2a3308d1fce0dc81970fe6059a00dc01b1b6d27964f295bd08aa2e4255ec6972da92ae655c826504c63c3a55ccf0704de3e4a53fcf091f22099c7d04a37946e3ac46d182c51d0528de51b8e8b05a2367a51bc2bb057236a2509cf95142628dc15d8fa2946f284c87882d11f31284e16982d5057a3e5a503c309219128062f198ae93f31b543fd91e493e730246078c01276e2caa4f7c44d196903ce0bd80f293cb56f45b049c78586410a2dbc5b7174d02d605a81ee93371fb4473c813053a11549a4932891bf1a3430348c79e424a3222bc45715b505c60b881ce8fc31d3c8bb47ad801605c49164743832e4cea2fec0190016037a2dbd3b7162915be6fd88a88387070cbb194c289ab1c34a9643a3807e08da1c7c17b22e50e16194812702363dba1c1cbc317f222945f643819852306c619807508a231c2110c57f2fe65742030c46520c611941c090190442018483b89c710be0e0c83d882d186208a4115822d07220e147ee91d920b90e0e110822d08ca0e0480c82211c66217c41186a106fe59c4b428405261e102482e82ad03960e0c11581871fb90e062329063044211941c0907b071e08b21c0c465044208b41c0838d07b241747368fdc84431194030907710be088480c8499209a0e8c831886117f22fcc416935d12ca256495788030fde01d492e83d5164a2e8c1c6938687470974135826920ea40b45d58f2684431264232904d00c241dc4e3885f08f60fa483184d504420e8c901907a89ab0dfc26a907b105a0e141c8905d1fba5ac40b686c90d9a0de41e08bf91336) (ReplayFast.packedGroup 6 0x144378b071a920ef45c381c924ba39dc35b818b18ea1f8cb5e817b090a402a1f9c5930c610ef60ef820108210e0e2eb8051000a21bc3a98b872e363522138d88308e9014666d800500a2340c1388005195e2c1c0df8681018e337c0ec4271800a014468188671a9200141388471037e1a044068d4503f63acc69d843b25f61a5c2948e3112a6244a138ccaf077a2e1a028ccdb1a9200144338539000a32bc6978451160e175c5c38d4508e215bc0288271066a10ec883832787ae0d42138c18b18ea05ec7ff405188e2069458387f90d0620340028caf037e121463a83f306aa0cd47c5843b07a62434487891118f25d7c1eb824111ba22ac92a88d50232048c1c18271064e494441a874b00a1175e0028d028adf11c40d287f90d42172c35b8e6f0abe07d433292090d6618c2228c683101a00146578d2f1a0629e453e8b871a8a07ec2388e6f0d0e173c9f6866901b24bec2bd8451121d14e60028caf077911463b192aa877b480468143818a661d821bac26f276104a661c82f4811b15bcab84077800e14e2002c077000a1e64697812910c2118c0fe8f83176645340d1808d160e031c6a5807506ea116c7c08d2d247a3c9cb7c807b1a3d0dd60dd879f2c263e1a046c0050f3201dc094886114e23acc0fe8463229a18b45d988631a5e352453c8d4b00ea202c9f6845b011a4efc04587332bbd04a60028863025106f606386810a52436c61041bb9a961e4c69d4129800a21846a58d492aca2e1a03bc00510c601da046c0751a763d7468f4077800a02340948d490f3234bc03b81bb160e336c06395711152492c03a41bb90c23acc66d880b0d321e646978681037e108403a95871a76066c8af84510a5226d44db92f724aa226c95a83f52b560eec1c0834505fe3ab20c1c455286904a66a4800500ee0f549ea8c74811b023469e8cda811b001403bc8611a9501ce06389f6800b0dd40dd81bd08c620740e4840906aa217c3cc8d2f1a8a17fc4b088f924d600140398b07018e16d46a5808d03361fc422d884d077a0c2c19189f680e7001442f81f9030601d46a589af1a7500162ff896d1132258c497868124ba4cb43da81f901d62c1c06385b5025201dc03d807314ee29ec0028c748aa751cc2eb44b7a55e32620decd450376217c5278d4a83771e641ba89990376351434888650f3234bc4119099187a06f45838075187e2fb20dec463039207e40c18a67117d06ee1ba8a81133100160bd956b2972192c0dd81bd0aa600143798923096d199e3338669081126665c28b1b0bfe25848dc899900e92c6e58d83d518e92e165c28c73195206e43f78c3d17d531ce5c28d47267a0f546394ca79932551c4c7437599b635141ba8cc910be352264ec1bf2f690dd66a2837519b6108424d848f07aa418c226807486eb20a41ba95cb18e919e6ad2898e8a9b19e43c980f50a992ebe29387168f332ebc6538d59255a344c4308c9d170e4afc0c995991a3e4f6c3cc4c9d975e329c6898bb3170d2ebe65388631a42329c6ac957d10c256640cb92ad193a4f6c6a58d4912520f6c5d74d2187aa35746a44c9d9a4634844948c9c9ab3329c4318d59194d357699e8c749ab335240fe8b8703fe2c1c4308d591a95344e6898cda9ab306e468bd77b22c655225f5c8fd17d5344e6538d131a2e4ab468f8d4b26722e1c4318d4908424f5463a8d59160e01ec3dd8f249ab3352c40992ad1a3e3acc69d84d90f3e11543c98edb223e529c23380749a2f329c0fe8d171a7b4ce45c34d179a96344e4308ca78a7612fc6a24495892a329a249c4932095266e0df841d13350a6e14d95cc904f1d8c4134d07866a2c1a1f9c415037e352421d8f8b101a08441f94cf390b241b266fc8ab19bb243c7c548e78fe2239a651c1bf230112fe25f8ca32fde340a651cca3097e0f5418d8c74999317fc4b0926b2a52352a657c421082a3412651c4bf194601d41808d02994701d465185ff12c246e442f8caf08d211346a484211983126c8314cafa9862e1a653c49d21f1328e03a8d651a9531e6c2d82110825312e22693bc97df109424448e58c1e19242c544bf99b6239425f971c97130d944119850897f239425f86a517de497499682090202340c99680eb0f6a2e24b87878b18ea2e2e2ff89631156258449b867702f61094aaf8b8b03ad2e2662585ff12c622ac33b8b8918f2192c8654b898bfe25b448a8961126e312c63c8d3d084a49bcaaf84890c1e2e22625c5ff12c249ac2249087289631b25f7c8e50d4a08142ff896123722fbc5b5819728720f740788b0697df5c9c5c34b8b8c96183c2c58d3a97130c3c2c548e599b612fc54088e496bf1a944324b51865e12747cd48e5897e0f544728c75163717fc33b8b1b02f62594957938696372e24c33909e91cb12fc69788e519b62a0624d925c91cb217c4728cdf287a2d7a472c5ff12c246e42309787103a217c3478a4f17162a04a1d900901d603c469e8b070a5a170c2cd97b72c02187c27188e52642455423a80d90af5293ea1e8b869367117c4d947fd8cee2c6a25fc4bf0ffa5c724f6c0d327591ff666d807513da293c61e85ff12ca4abc4ac896111f21fbc9d88bed268a1ff46a54a958ace0bf2527c5ff12c223e49f5898f187a2fba4f6c5ff12c246e44ccd3e7170d25460fc81828b1f126c82544bf9a5e12fc2c7488b876e))) (q (ReplayFast.packedGroup 6 0x11ec07681130402072434286330d3a178c411846f0cda468cc3783f30d6e35f4299853511a6104c00381852ffe087c3ea92f11a8f543c94e44138d3a1a142f1866d0a6a14cc319961f28560414997841291a71a1434e85e31a8e234a6bec1c9104611bc6d643f38402364c1f940ed88f603b4433478da752491a076c47b01da08046be894900ea1e345874d9388de072441186850bc6368c9908d189afb03b4587841f15a1351e0e48823265a1654b8743f384020fcc469d62d10e50fce41181c90d0a18cc34e85e3265a1fe40d283f281db07ec076878d0f6f1a143198609117245445c9478d885a1a14319863f8c121e32076cdb700ea07ec319869d0bc611b435b97871afa35d40c981a703421edc0dc80ed0c7e06e43428633088e48949808a4f066203446a38bf881db1edc34e85e30c6635d40c9842d01d91ede34e85e30c6635f46ba81a70c5a064c236978710460d943fc87b72e1e2e4c21688230d0a1a746e5817511a606dcaa18dad1b264cba6e5c8230d0a18cc41b96ff043e12943dc950f1b5a073423a811123f25684b8c815d06521224487891124aa256441888070e8e0d0c7608b7c9afb11b4bc381e51af936de6db971b268236ee2128c809b6f07ec5c981fb1a432d1c20fc7c5083e05ec3268d2125ea234a260c7dd098238f26d6c6850bc61a743368a67081536a640e85e30d3a1f6c992891d1c79368e34e86850bc60724411866d0a5e14c4237986f234618cc6cd942b00465174034919f2c82367e3ee96da984b1e4c612849e89f7072427d4d9d87a627dc1cf96fe9b3706144de4d8382ea5e426bec8230d0a18cc2f1869d1aea069c4b884c7270135d61b2846d0ff20f5c55983d299db173c34285e30a5a17ccb6f81cb13da5d9c23a4b8788e206940fd98170abe48240fa4a7b903a29ec5c3469f8d3e1fec6764d738b2614bc3eb91609a7b14a469e44138bc6164c10f976a8423104c10893bc9ad7453c9924d67904611bc0e486a30bc61a343ed916d0cda21cc84c953505c60ba47ce839d1fe5240e4818ce69abb0d0cbb74d598f720e5a6a5c681243535268cb89410dc9351e1a1822903b5351666f8d509a7b1694a214d3b88ea008c15288d09a470c6c5a34d21885a220268fc5e321a5337693e8cdc9a3360b48ad412b9a56031c09549679afa1d5a2cbc0690b2e20822d3c5a712ce579a689c33500e5337e03a8c7b1206338266dcd1924b6120c308936494f305ec53c4cc98bc65a449034cb580ea090c5f94caf8b3602fa654d3a9232931e626086048ce3586c338929498eb48143c04c4b8956312a639c5b31d4d31b63a983e09897149c2ba4c3f882a10b46754c3985b63dfa610ccb504862fda5f5c0cd03a622ac48784808a7f11243c9853f093d2e2e21492e490971574072453f8a7e212a5c3d403229d2e1620a842518a12c6e20a842518992af63479292897b29742bc857b097a51ea3f4c5c10fd12ace3188f4530990eb6b7494b480b7293c1d6805a94fb2af44da4a7b834e462423a973c94f31094c274a778336484252fc17d0d7129763bd8ab2949f10a499a4a2d8fa63982511c80d189527de0d284710ff20e741e9494988e225224ccc5c127f1254e22086b8929306945c4932c925f0a1c1f3492b817e3d0c94d8638922719f496f8949014523f67ed90650bda41ba47dc7f908e2100e201885a91db3f1494f90dc91bb068c77141bd8b5206f246ad02720a6099c79140b58f421a4c05a456b8aba15ac33648cb85ea5b0417c48b5882a109459d474b8daa1d2a44cc415085a2d92405d50f02191f0620a842d19cd1e661ac8bf48ec310542168ae48e9b110403a474b8db61e7238cc10124c91a4634885948d7324acac64697845249b229cc3350882066c3f7903d090e232c8d4890d122223e44ac92af07762014ac68c99048a1bac29c838a8c871a5caed85ad09b2227449b86430b1115be2ff8965255e25644b0926b11f21fb422d819b2c063a5c9d8958d289a0edc51687a70dd605dc40886c68a73288c476441f8d0605ec20f445187ae01d2221c6870ade1ae221cc0fd00dd0ef60df841503b10c062378a5e837716449bc4051877a175c02883010d1210e46a593030fda336c40e81c9088601d40cd844503762c1c19a8dbf119646ac81e8d3b06aa1ccc68f8ec309ba297420481ed233906ee6a58699302e07ec7598d1f1a761e7c0dd84d9093e3914a834443a606336c3da8c7118e910e6028885d06010ef62eb805106022e1c0cb81b910520ef403a87ef2296110c8eb975911720cb447e8c750652256495792b501662fb440281b3077608a4a1943bd90ba352c45a91d317da0f5c63a43018bae01446a285ff12c246e447c83bd00ea066c3f7830122a2336c5c393731a9621cc1aa88d8877b351425f80050872336cba38b87077a082492e4439afde35121dec7b5265a03ac08083bd0f165c3c0dd43bd8bfe258449b95e7171631b21c1c81702021e5c3ca81f7229e455c9c8435b83f64b3c30e92b880a3175c0288a7714f6352403a842d03361fbcb929857170e352c0508cdb08824b840bcc90d11f2222a050c7ef03361a0c21681bf101a4c2421c923711f62434487891102f205dc1ad88f9120222ac92a8959255e0eec1fa9571282220d49d8944500aa02843e0874d0e310146002971d000a01442eb838310ce) (q (ReplayFast.packedGroup 6 0x1ee441e83970af60d54333441f81da134442e841f1556367458844d181da217420f924d15a210940bd924d083e03b496c86330d0a178c34e8b1113964c0c8438a7915c610dc03a81c9143a14c40d287b90fae54ac2688e171325107e07692d90c661a142f1869d08f6044c20f92ad0b963994b0d9295097608049ca857f18a61f4441e85752b4214bca1586e509be562c28d441f81da18cc23d8113083e0804b73885d09fa14cc59f844b18cd14ce5a38f2f18dd13f6319847b0226107c10096e701da1e2442e868509fa4a3494b962b0ace15fc2f28d7f021225044979060883f4784076885d083e14cc438cc832606313a299c42523c2107c0d280ed10ba4b6431986850bc61a7424284fd251a4a5cb6d86c10956314c0e288710a661832438c52d0d3e522a306cd2b2606332a299c11300f621dc4888483086e346227ec35f090a10940bd80ed105217ac3dc883d2912200ca958807290e485c44f88a30c1a4e9c45591a503a634ac09084e909f9107e0d2811301da4b6431986850bc61a740e4881d265a11ac50e8e5530de35cc29841f38c661a14946887b23e61c0414c41bb8906469c40141a19afe3072077c6330d0a5684070857f143503b620f80ed03e611ec43380ef07ba2e4c3fc86330d0a178c34e81a5170e18c2077c1f301da11ec0d080ef0f12107c43387f90c66178c34e8ae52f022ab40d281ba883f03b420881f30d0a107c29991a110e249f46908993113e2ddc9e188d387ae2c92438c0ed083e10440778b628a67107c076841101de06842998aa4883f07cc31986850bc61a7423d81a5083e219c5c39860883f07cc0d280ed0f1218cc2f1869d08f6107a419c5a91eb11ede24a90628f57097c3d544fb8cd213ea2cfc5990b3d1dbe01689428d8f12644374143828657b22f8c67d0be118be311862e8c93099cc02463f8b52436a2eac02b0edd17262a58870841f1c1410740598dfe01622c1c1391959028e33e80a28a6b18343634035806a246a27dc66114c113a616a89c8898b11248bf4443842a3232216c0711ec105fe0bf987688271a0c4f041f38c7e01d42ea80ef81da07cc92e847b08260f745c980ed03e649742099753287e1e242e4847b07ba219cb87878b08da208c05f85a30d0a18cc34e85e30d0610b46908dad2f0e35d40e681cb034e4624ae497ff23f256843dc8159065203bc486890f122224dc92a895907e620c441988030e8e19243068d5d0b063b045bc441381da07cc92e81a130d507ce31f81f301da11ec20983dd0f6e2d5a209c1a115ba372c55643bd800e09420f9c0ed0d0a1a742f1847b03e613ec43341f38f1218ccb7385cf10ce364c0f941a1888613140d08d3719ce1a0406383bd1156243c2094443898a11ec07688670c66234c22187c1034214d427448d3834201d42eac8d319cd1316262847b10ce18cc34e85e30baa23446ba8193259523466e580748bab11ec076811310ce13146e984e8898b11ec076886703421a1434e85e3098a13ec6dd8e9309d306845c944c58d0a18cc6208a0f08f603b443381a102264ab4b7381f31b76175446887f908da14c426294ff0afe17946bf810909d2467c8c495a112833c44c32811b19492346640807523ae2e4a2eac32908f603b443386332dce4ab43428c41141e12244888959255e47842368531098a1ee40ba948883e7208c0e4925d259e11bc0f9962d0346208420744c38d0a18cc17e82f501565ca20d0c0ed0342130c2088cdc898703b423d886711a2044c342869d0baa3b0c26181a50ff211c40fa8f632d3a042a2eac1130f12130c0d2855f08e217540fa48d18c66110c261c0750d0a18cc6d1441f90ce1fe40ddc55f1cde11c431881c7037607d20d0c0ed0822044c23d8dcf10ce374c31f83d706ca11b434e85e30c6635d40d381a12f0e23443c481132e1e4bf43fc88230d0a0d4468f8971094a250476184c3083d25063a387451f7a3cb408d905291a3208c34286330d3a178cb738d9b017e11d469d88d112820ab26e9c6850d3a178c6c984fa8c7f10b434286330c7e01d26e7c0ed0822478492e8d2090ff2564957952b2f1a493a3c7ca4f0912243c48888ab12b2423c02d44f18d0a18cc26dc609122211164db8057a4c619143f68445109a121c0cd8699268e127c3c7830b2fee23fc47c898d10fe2644a228057100a200c27886eb09b5372e34286330c1222e48a84db7866a2b9a225c1b928e2112c3dc98732b5d0d7e212835e8a93112421d8cea8a631a14319869d0bc658ac36089cf2db6072c0d084d0898b1a1434e88372dfe152426294ff2d0a14c2268cd490ff61342298c1cd0a624b322a4c6850c661a742f196ff07fe26f43fa87b1231215226cec44b2f324c6c0ba89112dfe35f64ac97b099bb33745b1441f88ea36b2076c47b01da219a209cf8b19cd03b6076841f19ce104c03a88d38d0a18cc6be441381da107c67387c108f6104c089820108e23674640848511a5107e076847b0826044c10086850c66107c6ce80751b471824488833501dd3676319869d0bc61fe423881a507ae2acc6ce441f883e337462748d38876446a209c0ed11a603b42094d7d8c12244496848d383f62b8c2998b0e88271f042098b930a6b48046734413882614ce93e890f25f5104e9a08b6287e72564ac8978d100d03b623d80ed10cd087e29c807481db) (ReplayFast.packedGroup 6 0x87c344981700c60144695817d279a17c49e288ad09ee564220fc21f10ba068420f8ce9043e1ed40d08689302e018c02884851a7201d453b8d2a890b087c0d0806300a211ec1cb84850f7248e4527448583f64ae430e8e4d01fa207434481c90b7214bc93986151baa1ed475980bf10521a741f28c9301660ab41618bdb20d60dac1ce839b123a47540118083009d107e077847b18da31420d0c21f10ba2c440d0841f090a1054674448580c6014454c80bc872f19f424241a1843e068419a8396883f0cd458843ada3da2d020d0c21f075a217420f80ef0342293c27e87b5155e279c05e44fd943e02f456a41a1843e0eb442e841f0cfa2074344847b09fa10dc0d087b524fe0804557817d283a1ee41eb916d12aa0d44174937b1a7113f610f83ad10ba107c40e868901de018c27e87b5172913f634e818b169605f40e4925d265a11ac0d28e0509a3102435a8593078a18c20d0c21f01de06821d6c74d083e0eb403a421fae76087a225c05700e90d8e0be8cda80af52d444e92af24d6244402b421f883e3cdc27e85310ff2087c268844b083e1a741b181fb034a157c73793f30cca605c5c386310d66339c69493c50be210ec27a978886c72d9444c93cd06c65d5a298c07509a2112c20f8d4d19cd087e268844b043e107c5728761279a10ecbab44fd89a2112c20f8c3f19d61524bab93cc89a3134479b841e89a35cb4225821f01de134427e8753172513f6569894915591346b96844b043e107c268807508962e4c20f817d1046112c07781fb08de07242208c8117763f72268d75b09a22b72278c3311785136ec108074843f0cd410f81b9088e4bfca81421f883e5cb4225821f066a1f0454880bc843f2e4c077821f1292320210fc3e9043d134622083ac890b05f4a0e444baaae107a1c4d359100502f60be867d274a122430881950332243c48892f91156462c957939d0f8e074c05181b509ee02f2077c06301de491402840ef81de018c1c4441f80c601421c4c7ed28f20142077c42500c611ec028867d03021f2c47b93172af2451c0db8355071203bc42e8ce881df0dfc40e840901de11ac1f0438986fe062c3f1838887e710940eb939b26350e5e42e8b1081df21745ca40eda95e20da060c81b1ad5018e03180ed2f2206140ba86850c661f6c94692d91052178c34e83f32606112c0608b6313ba45b40778b7d2a1a0e5c03a836906ca29ec0598a4f08922faa1cbc4f107e503be1f9844b018227749818b6301da018cbc881750fb64b6491c8397149e613c03a40c187e64c0c3f688450d0a03bc20f8ccf090a605c0fd8eb30c1a1e2466a85a30181121607783f32606107c6678681148e1fb442286850c6603b403187db251a12acbc8817525b220a42f1869d15c6031c242860d1cca134403a81a506d2500c40d8d6b01660cec3c744d18c1222b44db92ef03a9121603d85b3297a06d220fc3f300c603b434286330f6a136c03a40ef87e64c0c42280ed00c65e440ba87db10524a54077924d0c1a2b8c03d81b5113a227c93588ab00b6255440491fe87e703b4031979102ea0fcc42e8b95088e28d21f9c41f00c603b4bc8818502ea4b6442e8a9b1a721a042428ce9082a4a24455890f07e62c440fd8ecf27d90fce07680632f2205d420f885d1a721a042428ce9251222bc49981bf082a4f8403888ad0d0a18cc3ed928d095601ecc55860d1a86171492b873307e5121642e9791030a1a1431987db251a0fa48b687b52a1a01d4c0b85391621107e076885d083e33a4242924d2f022e52242c0ed00c6217420f8ce9082a1f6c94a8d2b0d0a18cc94684ab2f2205d44148b1100f606d444f88a31156469402d81d30efa02ec52c89990b4645746a1441f81da018c42e8a9b25b203bc1cb88d117290e5e1b49791030a1f6c31986850bc61a748b68da922aa073423a87fb09ce5a7a077c1c91b51018e07680ef10ba018c20f412bab02102a077c68501de605c031839718d22b4434080c70256313c20a81bf05465c2cbaf412b80c61a14077981715a20fa410f80630d0a03b42f1869d103a072433680ef1432399496c8633034a11ac50e94030dca1d7c205406381da018c42e8425072e05ec27e40638d0a03bcc0b839702561344638817b084a34e45888ce90d0206fc99393e1115222b445788ab126e24cc4878071018e1a04319848507e62fbc399811b25a6018c6a1412b82f61a140779817084a03b4732839725b218cc2f1869d0392207442e812b210e29e421b807530de0694a018a1d1a920d54b1587b92af654aa095c1c902f6109473285e3153634e458880c703a622b447992af1d2e06bc03a8193280611ac50e8d4906aa3564b1540ef825603b40778b470896068642e8c8281df04ac076839710ba320c3f68c6318d203bc7598c2518dd03be6318c6901de06845688e2f018e3ec2095c12b084a05ec1cb84d109fb31c45ca8d390372352a095c39701da04ac0fd878910ba168c6388eb3084a05ec69c8d430d0214a427e8ce9264e22ac2c2890f17de0c3498d44fd8ea6254c03a412b872e1344638812a89a32174076412b884a05ec69c812b1621030626c849f0f2603021cbc0ed09a221741cb841f9906112c5a34397883e173c2688c71084a05ec076885d25b21a145ca8a9b037249ec1c797931b964e1c67480bb086e01d444f853111e2)))) (q (q (ReplayFast.packedGroup 6 0x333c524838319aa531ca6d84d70c1e332c72c956900a1068607785ff12da245402d81bb00c6122420a847b025e02d42d5881712aa11c43da81a5041207d40758ccf1a262b8a077c1bb016a016c07783d72da103be0dd805b00c602d43da80ef00a2127c02d8489121e22ac9e68ce081df06ec02d847b025e23ec03180ef016a1ed424f81a508e21fe4bce83690912243449b88170fb625543c586a3150e34c41c18d6b1a7e1ca4a6d8e591a4903be0dd8063016a0da43da805b034a11ec1048de710da450440b88fb08e239bcbce878b01de10545218ae1034201441cb87b912aa4f2466687790b0e543c46041a180b6290c3c58063102e06ec1b487db264a25543bc8ccd2a1e161c66940ef864e412a05ac1bb034a016c03180b5025e11c423d88fb0f160684077824b05470a8c20a8c4e85470a8c938424b8bfe258449b955f0636065430781b70c9607dc07581010b1633520d0c1bb00b611ec09780b50412497473781b7032a5c2c15192ec832b17fc4b188ab0cee432a05ac0630376016c23d8195025e1fe447d847101de02d41258051072e1f2c63d40b5834a5e7493980b52bf207d408080fd07ce02fc068802306860682125c05b18f6018c346805b08f606ec0ca88fb01de2c6c0d284710ff25e7440b817b07120ca4b68824b036e19a40e381c503d21e8417b86811a621df406d87171f8e054c34681a52f3a1314b148619235a268406896e2898b5b0cbc542f782f6018c34681bb034a016c0eb93e1115a01c44ac92af29121ee4b148619235a2a1c4d080d10341092e34685e3034a1a8c0fb8757020204cc34985950f3a1df412582f707a6086c1aa839511de23d449b898d035e183c262438982f6018c346805b08f606ec0ca88fb01de2c6c0d284710ff25e7440b93a717de11fc3078611121a243c0388389126e22ac3dc81d3017613140e381c503d21e84b148619150e0f9c1a191ad03422682262c68d0bc61e2c0d286a303ee19b407581010a4e162c69f40ef834a11c43fc979d102e0724996925d0812426408080f9027203f409f83e706de0a9c05f80ef0f3906560dd805b08f608246f3925d163606542448e6f121e06dc45584c51e3a0142262c1bb00b611ec104925d032a11c46f38e6f0cd206dc9f988fb18f606ec0d2805b08f608240fa80eb24ba2c6c2448911255e256448788ab121a24dc3c5806302f64e9c23f948903ae074c30787b90c761a0405d89950b164dc468a877d1a2a346c2c8857a85431e8417c429fafde0a7c5c29271086e17fc4b689150912258c4558961126e19dc628955f02f60c3c186860f03ae06dc32581f70b16040466c429f8bfe25b448a8b8509125fbc6db419984920a620cac05b16361314241890d121e244448088ab12b24abc2ac8ce518fe2a2c54681bf279a05ec99381af29120144ac881b503a64d9c340819503321ee43e487bf004e0fd469a829f05424a54a0a87351a4d156602d9303210e31320ddc0750ab2105423d87ef03760f822d5c7b90fb626940284559a3c215642d580748ab3018c8f0812f00ea016c670844103361fbc02d869700a21564a5a889d11f2222c5c64697945a205c02d847b0bc61f6c346932524721de43b986971bce2a1c54292f10e7208143b0c3dd17191ce66a397128d2f110402d8d6713562e320ddc47b03364b84220890d03761ae447c87b902ea0edc34b83e48d673ecc03a45ab888217fc4b292af288a01c44ac93b10e66066c3f7896111f211ec97683bb065209042d583e48c1b1f0c82c45f1882a10a460045b388820cb4596458580b62e322a4c0bf020229ca29ccf47022a3f12299c429074114c615a82b70576405ca978f7e8a5f03943458c4689fb543417e449f882a3382242c05b19c1120640a82a107e9112e212805b18f5107e19a8331157d0d8e2248480843f10a42ff896d122a0e820d0c22b05e504be02d98a281df008c11591990e420a62031d72300b7018c02d8f3700a1016e0d0805b090a018c02881a100b603bc5a3844b07ae107c10f81a100b604bc344806300a20e5c3dc916d16ee2c940d0805b0fda087c031844926ae0cc41b1890d2356293c93587330ef2127caa28b80883f018c02881a1072e1ee410f9239083d04be0d0805b025e12169818b62883f293c2248362825f018c02880ef0342016c5a3844b025e2df4c3c88d2825f087c07781a100b62d1c1cb87b902fa112c33e9239149e0d8c21b9375036e0f5c9f0807f1649016e02d806300a2211410f8689025e605c0fd860d24ba112a097d30300b6018c028812f15c6332c31b93030fda0cd42248dbf2356121c66a8733121e13742e2851b231612ac051412f80c601441cb87b90392087c40e806300a205f434480ef08961ed4235818b15a25c2c50b80bd0892293c7f9916d05c6102a02dc12f2606016c759806300a22114077887119aa112cad3873907ae2f0a097c06300a2016c3a9844a80b74c0c02d8ae300c6014420f821f0f6a112a02dc06300a20e5c3dc930302fa107c3f6821f105201ec0da947d113e228c43c88ab2316225c4ce805b0146201425584f309da304c03a87b5199e527c05d8335025d107e42280ef10e2018c028841f072e1ee410f80ef24725c2c5688c7318d1107e10f882901de02cc5278ad10676285c05e41a18342217410f41a1972a087c0d0841f10ba) (q (ReplayFast.packedGroup 6 0xa6e14d8ab700fe2ba214dc07b00f22f220d0c0510342015c2dd8cc6843f1a7434486c1038a280405a87ed0d32149c02b8af11986204c10f868119ea4a542968cef19f616b4a31424b8f2633ea122c05715e1028696c8633034a1a2434e881d039228743a9846b265a3754050421f837e05ec99388a9115a2494957860b035d084602b8cc28257465c09541bb81760a6a077c86710ca03bc5a380ef02f22e4a077c0ef190207f40dd9277036e08449828004842307f493b8665036e119cafc92751766069407786c10f72477431986830d3a320c02d89ad1162075c0ba83ff0fea0f4c1ec8ab2837755cc077c17901de30c20d0c7ed28f103be0fe81a124ee06dc0778d5503fa068423395f924ea06940fa8bb30d825a14c0187b902f654ac4c988ab11e2074c1cc80bb043612641a441a19aaa55f40bd81a1120601d20d0d62d03fa18cc3428463039249242048fdb0d8220940c380492c6e568424c82fc832b065435b8f251afe3f6a0cacfff1afe3d4a0bcc7c502f622044c9889f291104be8af8609136d03be98b80048183015c5b740b580ae343a050c593081610248cf82a72c561fec9c2406394fa457a02dc6832389015e02b974700ae11ec02d81df040a02d4031842907ba065c9658ac680c74d0402bc057018202d405080ef00c61054214938d165d018e03185ff12da245402b80b5032a1222077c0a108f6030405a8179025e10a4077412f80c617fc4b6891500ae02d4097417980c617fc4b6891500ae02d45c5812fa4e20c9c24440a180ae02d405084291669028603185ff12da245402b80b524e216cc24440638b0a015e06080570bfe25b448a853300c65fbc05a8c1a80c7087c03181c9129217fc5df80a1016a2e2c359406380b611ec3b281c90bfe2efc03180a180ea2594957896111f21fbc0974063816a2e2c6188fb324a6305202bc0c100ae10ec02d806319c1015e050805b00ae11ec23880b500c6454c0bc832d1b0a43e2050c075016a016c031915302f20cb4244891112b2243448088f906fe11ec3f7819b088258ec52f86b927ca4ec41db86eb0f4e21bc41487cf1312238c1c581bf05ee120432086450142128c3094179816a016c031915306fe30644fe89ff037e10ec241890d121e244447c8901115625649e684810142304405a805b08f621bc077c3d72695028621d87ef033602849f293b1076e0eec37587a7048a3ea2031c05712921d34077832d0852015c4a4846f00c628b46b388732d2e01440be8ffa81df015c4a480b500b6304422080ef2da6121a077c44103361fbc0bc405781de016c23d81c90eca015c214832d0912016cac98bbf121a244447c92af2e5a01d4097c81d016a066ca5a844100a20edc50083552a6a103202bc05b2b262efc05a8c2f18221124c2b819b00ae30c4028881d140254d45ed8355076e23e495a890d0889030609781a1018217fc4b68915016a06ec2998b2a837702d409781a1018217fc4b6891517de06561968b3481830654151813b016a11bc0e4986f237e06542ff896111f202d4108842910e62ffc1aa80c0832b04ec05a805b08f6557c9378195032610dc0db81f1041247840dd97ed0f16092a0ddc13b30de46fa0d0c12f03760a7c45a927106be068214fc0b506c617c49388211034a0a7a1b1d55f24de064c14fc449053d06ee09785ff12da245405a81bb06be2d2c1b18b2a86bf17fc4b68915016a49bc5f78327865a112459b41bb8bfe25849358937016a016c23d81bb23c24cb492e80eb0412040419384290bfe25b448a80b512c224dc93581bb23c24cb4075805b08f64974104810107420c9e607853f180d08462ff896d122a122419680b51f662ffa0ddc1c90d4617fc4b6891512c623c445589650cee02d4afd842524de05ec5f78051086e4f1cac881d3065201c439991e12e5a20745009535081e0d541ca821b1aee0f0414c412f837604bc8f080b50276112c02d8211168a3024626847129324ac421d919321d1084605a805b02f612140df843b07e618f41088c2c85ef10ec10841bb825e016c0dd8b8d0ff202d46d8932c837704bc225805b03762d4c5a292e108821e420ddc44b016a016cb69887309120d5448688f900ea03063f7819b11b102f673286352806030205ac2f70bfe25848dc9727025e02f417b80b52fde2d8a05ec1bb0ff202f403182f70b560da41b2970f1cee11b41eb840527920a9c3bc82e72efe05d479c81932f3d0bde17b844705ee11ec02d80b5040a0f740cb81b9017a06ec98083d7083d0bde05a8584817b02f42ff896123725c9c17b80b5168d0bde05e85ff12da24544b188ab12c224dc33b81bb025e1fe403188170d42016c23d80b5040a557cafd9509084a49bc0bd831b032a55b45f7860f00a210dc9e381d3036e192c3dc83290bc61a3442d8071024202ec555979b2d8a05645ae92390b2902f602d847b016a081405e8b452dee0bda05ec05b08f602d41028761016a02f42239794817b05ec212805b13ae2aa41af833517de11fc9d380bd121e01eca43805111562dd43dc81d3252a031c5bd42f787ba2b3a0d0c44708922d2a077c05b1aa24c0c67040b58376018c05a80ef03425fbc3da83d709e106860d080ef0bfe25b448a805b0376018c244841508f604bc47d878b034a11c43fc979d016a16ac40b895512c224dc1b487b50d46) (ReplayFast.packedGroup 6 0x156613582691ea90976613826904ba3cfa29fd017059e41aa299c58320d5121e27b848689e313ac27a891f224d1346093811b1f950b8e3a782e3118a0ab440e88231ef21e02262c2df0eb62ce225dc295093f12641a8449d8eb60b84aa542858e420a12244c2e51e91121e01686ed238257cc4704483879e18c2222c4450b6a3ae2240c80115fd11fe635980688971c24176894c88930b7ca2b444595f62bfa220c707295510a638886f50f550e3e03c838e884b00ecb404353856a0d4a20ac9ef19c903d607a80f101ee2bb207acaa701ea2da21c7c07b17ad028629480a0843738f42b2878884171b3436d87808197177c0518c4b0c9d028634d889b116e24e4861405b80b60b6c63d805710c6316a02dc05b05b60284065838f0436062c34682b5041620ec41e841515b6010c2b885632fe616e48a14415871e016c15a80a105b6032c10d820b2d5a15fc1f94399830e5fccb4a420b85b6062c346857f00b60ad424192a300865fcc1cc97cd2fa220741058f4b029a0eee161906a87330ad435f8b9d29f61204500438f80b60b6c05080cb02f60e3c1cc8ff102f60144224900307760b3c16a82bd0d1e3f9420a97e08733016c16d80a10196086a1c7c2b50d1a086c7f8844b056a0b3c16a8fe51ee64ea426a88de8437126443640cb856a1a2443180cb031615fc10d8399090602ec951924d00ae0e3a1ccc18b0732052c0a7878887330ad40c5878d0afe0ad46f7868902f6015c1f082ab0ea645b46878b6f0f725a0a065c68902f6032c7f8839900a211241ddc2b520060b3c16a82bd1fca5f847f6804509aa02ac8b68f4a87330ad43c696ff1fca20f416790028197044c0bd839900a20eec22480ca877705ec0a58fda81970ad4bf083bb1852032c06693a9303e31848ef8ffd20023c6c7f484f719720154133965c87330ad43c68837084a1cdc0a58788814305ec16d805b01420e64220818b000a10a4222444180b60b6c05082b50d1a11042bf947f08fe120cb5683f2890b0b3480b4483856a284c5ea97cd090320743ae447f80b60b6c050817b09320e62220c68d02f60e6415a84291fe21104225d003107a237cc2393a91ee60b347f24441856a0b3c16a82bd1fca11047b9442982f612747ed40a182f602840c58051085211167f884452006112641e84478f964012222c2b5059e0b5415e8fe52fc21106c258fec814305ec15a878d0142109410d842917a910ee8358c39202d086e31985e30d121a7441d883d2d2238f4360816b123a086a214c86320191096b7f883d0775107e01d8a32882b39d47f642db80b60b6c43243ff96a23dfa1f9d1f52b750e6615a805715de08240628fdb07323dfa16dc86705b607fc025818b000a0d8e0be8fda85b7219c16d818b000a1f8c0be83f285b7219c15a86850c661e341ff857f28fe0d8c14f849d05b50d8e15a886707fe15fca3f878d06c60b6e3c485a30c661a1415a90171efe0b6c48292170eaa5a443c04363856a1e34319869d093a1adc1b18bd52b765b6cbe743ff856a1e3431986850bc61a74b7f87a52d0a1ebca208c47055a37ba1f9d6bd20090eee7f2900305b63dca1d0d69118e90e662bf947e872f4f54556438f871e2dba1cac48f21f10e2eafe8ca9046d0a7e15a829e871307e492e43838b8614b4bbe932086c70ad4b4296cd28820d7e2978bd4869303343b38fa6864f3e9c17bcd0d0ece33d2151c057018a0334575429f97aa56ecb4891e8843748143c140a18c661a2434e85fd0a5e20e4360405b8142016c10d829f037230249ee80b2853f30b414f80b2843730bc607933d0165016e17b80a10546086c63d805b10c6320202dc683136605d40be80052dfe1ee402d96ef13450bde05082f70437320c05082a3064e05ec0cb81b903be05e4707838f035e28d46a980050176227c34688ab11e212640eb86811a6a1df417e821b07321ee48b689e4864f4cf419380050f96269a193c86300962c4c19381a0865b116410f432783720e3c08b812122d50a8e05082a300ae316c17bc17b17c10a8e05080571a16317c0bd81970372015c0bc838f035e344405d889d113e1a248dc88ab03ae1a0467c877d1332402467f429f88be325210fc48f198106c622e97c281df37ecbfc40a181de02844318c7b01de02844318b8d01de0284431817b03622a04233849b093257e410f846716124c343cf8d5119c234fc22a8793223d06c6abe8d510362337a10fcfdb2096061c021803d30023dfa0d8c68d103a118c0e48409093605be95f92490c3a05bcb1441a18932163a050c0a1032b015c62d40a181de21b406083e10d121a740bd81a50142062c70181a1103a07243a9846b24ba134499640a180ae307c1f08689014206547599817249a343c02b87ed0307330c6778cf519f6204c0c1419580ae307c1f080a125b218cc2f181a50d3a015c0ca8e6528060a7c0d88aeb15ea270c56f86811036087c3dc952b2f4e264a0d8c1b10c66069434e85e32806399496c80571986295467a81bf10363a6c10f8d7d11590a7e73292d90d121df4b0d9295053e314c98f41b18c66069434e85e32806399496c868902f6015c52d8cc7103606fc10f87b90fa220f4372829f1a7206c474d429f8976172ca3a419580ae2bc40bd819500ae33ba0cac05700f606540da85a30b5a38d444f8cfb19ea22ac3be8e290915))) (q (ReplayFast.packedGroup 6 0x56c60f86a70696015c60f86a510da205c66185ff12c622ac2c28c9d097e231499246a7883a330a2c2c5ff12c622ac33b81bf193a12fc0ec81d70fb602ec0ba95bb23a2237a1fcc41d19890fde0ad971c87e3090c22d90ce87732f146478ca715c9074e062843303a50ede22188d486eb0dd4a22436b92de16120adc84902b60dac42f81c91cee01d43f7819b10e60d541bf8677045a1a9c1dc94f711fd0dae424885f02b60dfc673822d07aa01d442f8bf90d4e0dac2268b0f1116551c64c436b88d207e41ea844318ca01d20adc84906fe056c1b581c910e639dc116839d00ea21cc1aa8677033656a42ff956912c2259400288f9255e32645ec87ef2c360edc1dc831f060e01cc5ee436b82b60dfc11683d500ea17fc4b292af19322f0c2108347889a087a0adc84902b6072473b807510e60d541f8834707b60fda1a3c19b21320a9415382b510e60dac234978710be07e41a3895103564b3cb03839b017e466c30e8065285655a436480d1000a0bf46cd877e87ef066c56085ff0fde090c4c1896087e321240ad8469031b126c45a415b82b60f541bf822d109201d40cd84690cee17fc4b0896312ca2404455925512b24abc0d9807107e22b8c560837503190fc615a807508d207e41a3844307e229245238bc3276222141198f3087e310840dd83f9043d056e1ea80750bfe2584480815b15c6288c564415b87aa01d41bf822d13f6056c2198bc3065606821bec4212ae2203441a80bb104d06ee0df84212ae2203441a81bb07ed0636210844d0f6d056e424846903f222d43d495f907aa17fc4b188ab10be015c35e821906fa1ec436686e10f6622141f8815b0202196433481f52536187495985d7126625340c648b5835622d484c48498d4a2122481c68312051efe3df961e890f09bc24346e98dd22382478c1a723591eb65e987728c5f11c44b546298fae26622ddc00511e1109613b85ba826304c421245358c5218ba220c5710881128e25185348adf35942b7476d80321eb2339c65912750b26164876c8c4b033c4b345a78ce6169a2c9c6250b2526ae55c8a7e92eb11b45c447758eea53324b5c1a512d5212643285ff12ca4abc4d583d500ea066c4248b1126fa0f6c5fd4849833617fc4b088f90fe2116c4248463039220744ba49ab8bfe2594957867707aa01d44d5958d296a05d400283db12fa2fec3558d2a935717fc4b0926b11f20f5403a87f108b6263c4268793109225441ed8be4909317fc4b287f10d2a066c4b0926b08b62124322861309463594522856e817b178c1b480bc934712648294347868a0d1c4fd44959ab609440d1945c89271edc24a849293431e4c86c49998996237a4cad4b500e9170e29685c32e8258044f6498d80ae294a4c4c057192d25b602b8b6c92a70f74578450183f214024a6c17d2aa1250e9db8b6e889f0cac9a941c3889e070a49cc9a1004603e41048f62897f12fc499c1bf140924be943958c921b2434928491faa9a50420d6c1df0359246e08087190c5a07d248ac63518f124463459744921f1fbca3c490da50a5632479ccf111e62bca22bc4570009240e40681bf124923de02b8d0c91eb015c5b848f399fa3cbc5b8454d8fda15321fac81307e923c602b8b6a91df015c55348ed80ae2ba2471c8a50009236642e8d0c8993037426448d383722d6a468c07f1d552306791905304da404a1d0c5e3074122d6a2b96069163173cc0448af82fa58c496f4899ae1e4cb43c5943091171fbc9f84881add65fe243bc11f024a3c0a438c1231ed5209631986850c11205633d87c327a5202627c8be30ba9200617391d08f83065ca1c46b38d661f02241c3cd09051fd609898368b4b34746928d310b4a34fa3e5d0eb1fda17b487a47c9acde1e023e0d1291ea613dc891419f833e60d23dfc4a7095232ba3d2c7550f4a23123dec01129451ebe2c68a668f57395c75782cd1b4d1e9640e82ac8be31e943d590fd0be23d4a3d5c123024a3d1a3d2cf9b0be23c2a2cac5951d5d0b0601c82c11b4d1e464828f7e8c973f8c80b425d8c960974866478f84f242c23c1c1330f051e3628f86388b0b356c6b4858511d91e0e03381ed2d5515662ac90a71e8e09b487f464183da5f4a268c4d10c823d1a39cc7391e491dce0038a0c8a730ad41574117822e14e23b2c0ab05ca5562320c64121f9161e2c3904a8c931ef4b0686488ec304fc835475782ae41aa3a6c14b20d51ce67bf81151f6d182e3058caa8e6f0ad406f47358cb24102325c25d0c96429a36dd5350f3e3d04a2b86da847308e411b86cb2b1d195e32b921e8e2f1964a70471580ae2f32388c0571a111b6e394859a8bf315442fc46c1862a43c235cc0670e291ace359912509f23d42327c6970c9d1ace27984f51ea91a5e34b8fc106263f0a34bc31f06324322327cfc921aa0c54874464b84be3d1a29cc5391f35190608e8fc48c771c847a0448b8022002404b447da3e6122c8f743358d1611f2198c33506620ccc578433595820cd45e645518d461542307cc3d07b628a2305c60b1f860bfc7e0460b8606281a2f8c12702423e92268c4d11ea6047c78a45878b0e3eda2ddc03f1b8516ce3e180048b2b00bc6d341178b2a3c2c08b8f148b2b046c0908f6c8b1f3b7c76885ed1c05161e08d8f248b0b305c18283031f9d160e167912e8ab3156479a826f2175) (q (ReplayFast.packedGroup 6 0x1506030845900e91406842903104ca414227ed7872b9d13ee19f88e9122913260cb888327d1131e17982fd054e1dfa1b3c1b90cee4fa44b091b906cd113e04d932e86fb1f5473042218aea37442bb41f7800207dc5c985ff2ee6339c0fbc37d044207dc00095cb168d0df611081f7089e0f549ae8963115655c44b292af12b249544b08421101a45f435281bf000219dc34a84c71cfa150476080751556240c1be93b1288a0d14756826f06b1131e0008b7c844308840fbd2bb03ee0fde2ff83d507ed07de0dc81f6897f065c74f444f889e339c25f81b9089e07dc22783d50a9e000433b86a5098e332c355822d06b1131e05e8f5f00e912fe0008b63089f113cbb985fe889f00045c981bb084202f4000867107b61d143a3849b20d110b60008b3b2bde2d320fbc1f7189d109e85085fe812b004c04a40bd800a57ec216885f084e02f49c7845f190510b600280bd085a5af44c3442d82fa0012213c0bd020200045a343f792c246e40dc836686f72e5442f953f172502f6002867707aa02f49f44367a5b601d2110c00116c506ee0008d22832b1deca4284c882531b5c36e879b0b3103e62d78cfa80e704a417e4001832a05ec039800103761a9407c820900ae57ac18d955f190e064c9674001800206ec09d81950d4a03e402b8073041219dc92e8e6f036e05ec2ff831b12c6259456f88ab12b24abc2a794892ad6088466287b9197e255460f41bb8d4a01cc436419580020654039c1bb0bfe25949578e9700e601d21aac1c9084d06ee000957300e72a04039885f03760c6c2a78ce683770004039885f01f22b440dd8355000a320462780751a66066c3f78a0918d25e5c63143558bfe259495789a5296a55da0ddc00101f201cc42f8ad10bfe258c92a88ab12c2240433b836706f60d5424c8c810376313a1bdc7f9034a11a41e9822d093618ba1b3c5ff12c622ac33b8c4f1946302a039c5ff12ca4abc0398e9706cd01ce03980012ae50d9e03a8073950203e4039831b15c60f642ff8965255e05ec927831b17850d2e8ad837a83231a343149719137a1b943a28c2280e70d2c2338b5f03922074205932d016203ac0c880f900021a8c11685ff12ca2564641836717460ccca9580730f7248e46344367903a0d3460582392a6a47d41578a0117aa50bcc4580e48697000464185ff12c249ac1b3419181f20004568415b8bc61b0a080d5fb000903e60c8800107c20644000815b02761a8c02b81a508e21fe4a4c979d07ee072499680f9020202fc1f385ff12c224dc1a5971d1402149c3ac947726b6226467d434b869617fc4b1918b02f64f6402843f78696064402b831b19850d2e00081950323056c1fb842d10be07e41a58191259d10b6000957307ef00040ad846910be07e409d86a50ff239bc9f9855f0712593c98681b70f160fdc07585ff12c622ac216831b12f6335c2d38cd0885b31bc2d38c6887ef4c3405f81a52f3a1404b2780fd0cd219941c481f92bf21a8c4f69883241218c431c84c70afa60343a789f918850da622d844e8323064caaf415bae9a00045af836902b617fc4b292af00ea3a5c0c8415b83f21a8c0e48463103a2544924895724c210243ff87b102b648e45338a012af90da60fc800124ba593c98680eb06d2320c18d8ce886d317fc4b0926b126e0d9c18d8cd50fda557c3c988e5108d0d9ea948c4e869717fc4b292af1d2e0c6c2a78c8e83ef17fc4b188ab063625ec673419199063594627415b9406255a000c191000217fc4b292af07ee1ed435385ab247212fc516846f039220746ea86a30e3628046b584fb0fee1e5c94e404f894a50ac265950e8003056c02b8cc3000206440ad86a5009e17fc4b292af07ee205c0fb820900ea5634a5a960302ea01443dc897d11be4c944aa84450bb6110461a906683ef013c1fb88170bfe2594957895912c223e4000819102b607dc02887db0d1a25541a5819b2b1a1fbc9d8944502ea1ccc03897a1075e0f941aa83432a2a0a621a5c00100e907de2ff80bd92ca4abc4ca404f8002056c02b81f71a1d0006000815b042100063538471034a1fe4bce83f7102e216c0df83690322056c35186a50bfe16ac4b189551156462c0008051009e05f4051820909564fcc73781f51ec6210c33295ed0ef202f48a7950f0e421ca4085863100ba1e3205ec057149a4c8c4e2400187ee064440b895508e21fe442d81a52f3a0da40ad86a30d4a015c992877903ae02f46b5950f26b6174c395872113ee0f4c1eb839b11be0d544a58001085a2f320ebc05714ad013e2ff8963231622ac1fb86a70b5611c40d287f92f3a205c42d81bf06d206440ad86770d4a01440be8167014602ec255834b009e453c9e481d6809f11c40d287f92f3a1a94395872913ee0f4c1cd8367278e01c4027843912710d2e254892a854347cc27e41f79aca01d20ebc1f103ee216c07c813f0541071e03893fe83230fdc2c283f70696015c0ad8c1f0d4619dc34a86a7102e295452b8cc30bfe16ac0df841d053a25844b18965032222ac4ac92af00a2328c64e81d70bc61a349928af119ea05d4462947711be4a5c743903919de131c48e86191f5607140e381e900ea008c04188f08d4f056cba643f980ae10cc1fc434b86960fdc2c2c15b103a1ed40e486a30bfe2594957974d213254d450084bf932a01421a5c3f700ae) (ReplayFast.packedGroup 6 0x4afc30e81c90fd625c41ba85650469068e24c80c3009e07f495f81a30c3a4924231978700162ecc24a886107c60e5c061804f1766002c23181fd092a218431793af00e90e5e2a480d125724fb411982fd304e257c01e8fe6846b1a1411a4325abb2001211ac69d06ea3324261412d80f2153a061c04f025a2184025800501860f5411a832502fa19f43f696bd25f10c966428e0f172d08d6aab80048187013c096804b000a218411a80c3064a2e4a061ccbb01862e5a11ad5d904690c9622f8c9e846b14acaba8b58825b013c005823507aa21840968325072e2c5459493d5164d0e5e1cb8ba5129e5e521cbc1b9267a345c5d3432595622b149ea8ac2825b08d41ea804f072e01e4338812d169205ec199924f113e228c8c5889726c200143f585a3247e585c5c185c116fd04b611a83970ce201e4027886107aa1a445a583332aae00143f5887f0b4622544db812d28520c94a304691809e21841ea86a50862016a338c1b90c5b01e4078916a872f08d4027886107aa18b45578397154518b6027886107aa06e43168ad3162605ec22f95ae8c5b0f5402788610d4a0b6c2188ad08a9f0ccc0788f230a9e3ed22fac00503161f3211ac49b046915962b28a94846b123c11a459992be48ec7fc44d3820e44dc4a044cb821a106a152c10d1ff108d624c8629009e002c4308235073a0e9c9878405054a134c2cc85f512be25cc82684cb205917d612982511e2e1cb4b22806b233d16663a292ad226e60aa269c3a7009e002c3dd803d255a18dc04885992c8908d60278861001617d411a8973209a25cc265902d1ad2356c83c83111f71132e793830b20f23de43cf920f25a6512211ac5f5009e2184314800b046a094c1288d5b1e2e1cb4035919f000a132c1cd840505ca250431744cb9b0205f40e38fd0846b17d40278629001608d426986332dfe20dc1ba839f09960a9420244d38bea00140be8fd71e32098c7e94235a55a1a1c3a2895f07520e6c11982352dfe199c20284d305ce0b942be45f5801618a40278861175a574cb5a87bb0bea25cc816904d06123ee22fad5d32d6a2eb4316839b0cce17d2335c4c700e918be03a8b0f098e2c42316d5d3255a57a45d68fe68c53002c1f146059ada041a2fad16f0835157e1998b088a9f574cb5a454195522e446538b5289f708cc06b81851fcd131e4c7845b256a26dca14404f809e21921bdc43105b50dd61d383a907364c3c94b436d8ba616942804195807a0e62030c08b010a4624011836f07a5006600e80110012006427e404f80c221cc540800b07c60e6c1ce84650392208cbfd8499009e1a8424d92bf2c0e06ac311869106ea065406d8fe717e506561ba80610392126c95f86230356013c41186a108ca581c34881a30c5a187496088731502002c1f1839b073a5fec24c909910424c842c8819506da257c5f94375800201821b6c62d0c3a1eec02f89bf0a35065684c82a508ca5e1c728833f032a1542121d025038f230413582691e5904f62d185f50b4901860278061009e04f2030c00509360f54422806100ea11641bd8b8c827b126c0c587e3000a5af40be8fe0809f1194bc38823001604f44399099054a2a041f18b5506da0e7c1ce839b038e126c23292bf2c0e06ac30e81a30c0a013c41041c7a1320a9c232978703f20d144a892bf035602fc3ce861d03461b2494c80d1098d04f609e83d5038e2e345c9854f168d071e09e83d5038e090c0f9434180f21322121c5ff12c254248dc94b715a1071e005813d07aa5c3c24c8243093601840e381f383e631ea0e3c5ff0cee25848dc83412a1248a431a90090992071c63743418bfe25944ac816f100a184418694388487208c23284fb067e1c0c91d9585073105be24d89a2827b05bc005813d00ea066c5c68aab164a56d42ff413d80ea080c09e416f8936002c23288232d9e150403a800b068a2e3459285ff048625948138959255e0dd2087c63504b1002e1a088630016043c0b78463171905be1a0810f187a1a3440e800b171a0724204849b07b605bc61e43418016043c11683db07b230f41a0886105b610c40bd95c10abe07f495f9249032616beaf196328abf57045ab855f172d16ae0bd855f88b6066cac692a926310d06087822d03e7353c0b4c43102f1002e247816910c605a442f810f045a0f640bd800b0f7206beac9968682d3123c0dc810f068208b41ed83d9187a157c16d84310b5618cc025962d141e199c0bd86850c661a740cb978703be178cae081af2d0e22743dc91b904b258ccb7f943b0cd6004c0b48e21160a588c8b798551afe07ca2d5cd53196611743f892828abf043c11683d9187a157c342933d2b6232ca2afc10f045a0f642af87b910c205ec0cb933d26321fbc659455f904608b41ed8c3d04b218cc99e8d4e821f157c11683d9021e000433b93e912ca25640bd955f2bd6184496b8b568abf08b42af87b90b4f19dc508455f891e002e61e868d103a0d0411683db07b2002a12cd62b0d5e58a2087d5090459002e8b689550936002c877855e80171a348b6881d20c258ac31a800b0bca5a5c1cc86d5007a1d04b05400b903a2554346916d11be54344a5800700160de436a8259021e0a622ccd72903b5132e2cc84cb008e131a2ccc0e100e61c1c26345859c8629ca2afd62704565e84bf994a889f71d1419f86c909f5))))) (q (q (q (ReplayFast.packedGroup 6 0xd1440e89550016026c346825922da186c30e863507a61d141b780c3030e01240ca895e81875e8406186068137000c1ea80250712013c1a28863000a062c05e817d171a327c7e983071fad018603080bf0b8e04a2030c08501160064bc3918900c213f423a83c502e5000e01283452f0e013c40e895510be18a45aa800303922544b0385490816102453380fd073622fc068884105f9000e027881d0c522d54012834510c65e1c4aa885f0016026c3469325021e31240708973000605d40c2819302b2058407585a302b610fc0d189d101f5068e21f8b29162e2c7c4d78b20832705d4038819302b728d45914003903a4c9434685e300062554bd0897d0c0e0ebc179894b080205640b087af0cd9043ec2382e9073a1012070c04f0c52207404d93250bd6000c1bf8025068a218c00c978712aa217c414800b07d20ad4070840505d20b9c1d78175021e01c40ad874508f6064cac9864b202a06d421a8879120e26744c5880510061bac3d387ce832719dc9e3415b895a0214997410f8bc605640b0895f0e8a47b47288b410a2a113a070c68d07360e744be86070e8a030e4a5895e8137013c40e862916aa000c012834510c6255442f800b06da026c9878405081245b433282e905ce31241d781892c8a00f40d4816112be1d148f696a081370db4002839b073a01cc1298bad1b020944364815a80e7001405e8fe701761fcc5c640258932013c43180e1009e207442f800b004a01cc3ed839f2c120db2039c48f009e20744aa802501c2217c00583e9056a08d41ea837f105211ec101897320f6418c1b684350d1a241c8e6921320320e9cbd04025891e0384012839f009e1f6c3dc83d5103a217c20481c9000a02f40be81af0a810096247804f103a255407083d50016026c0e48409004a043c992402581c2013c40e809b039210241cd839d07aa002c24a849b000a20740e4840b12aa20a41f4802505d23f9a012c37f056a11ec17e8073008e00943259025086a241c8e682270dea1be4848409b809e207400c978712aa03841ea800310be002c10180c3264a16140878667080a0b9c17483af265e026c1298d69175a36046ad806b0e5a51cc2a981c72d3a169480e409b8bc65e8c31a84e12286064cb5a81a30135064ebd1820303262504286859b0835064ebd185990a1a4e64a65859b0f3e12040c9410f8d1a0e741cd897d0c0e611cbd183bd0541030e00280e10406013c40e895506fe20a41f482b508f6030c8b6930f073a0e6c17e8073008e009447e9025086a241c8e682270f8e1bec84140c3809e0384101885f103a00644aa83d500161de411e840508163b341cd8669021e01dc1288107018651cc265423d809e1de40708203103a2d5400c895507aa217c00582e705d2043c0c4839d2c8a00f4973866704a2134c4af920f017a51cc0c9410f800a080c0878bad1b0209440adc76b0485043e1018fe681c3126407087b90c521184027881d10be002c24d8863107e20f492e88cb021e0db40c8815b17e6249c33b95950c22557a0add25d032208f420483c102b506465d08b15287a2e9a0adc40102b6132a087c0e10016013c41e88cb054e217c314849b24ba1614431883f0f72207423080192f0e043c1cb92e70322178c3eb87d10dca1fec15283cd07825f5c5ef872f0cce10242a985a10cbe2acc72c85f70132169484490851f76414483e84871e550a9615296af007e5c643a285db11aa1404222855e854b0bf4bd186352e510646002818b017a0a940c0855f1fad043e070800b009e20f446582a710be18a424d925d0b0a20fc43184612f0e207408787d70fa21b940c883c12fa65f5c397824f0cce10242d0847501ba1ab20c8c7d111960a9cbc387d70dca1fec40e8019032210241e981cb0c3a462451083ac83231f4446582a7103a0dbc200815b0f3e0eb47c796af03210eb617e97a301ba061cb0d423d880208f41cc80430ce5043e92e87b908c200140c580bd021e0a969888b44821f08f41e0810e847b199c7ec920d2d8215f2087c7b1236e1f94bd18f7927460a92070c04f103a2554314846110be002c24d886324ba08f49738e21030e03841b6868d04b218d4303950d22d90386314849b24ba08f4973800b009e20744aa8461003203847c6860500ce5ad443183ad0d1a043c8b643ad809e20743148461003203841d680bd0e76130a11ec629093649740278863103a2554230801910be002c11e836d0d1a096431a916d0132145c4a09137308d145e55f8ab12a122a821b6c005017a2c8c4a28c9e847b013c42f8629093649742c28863139e2074230978700160db49878405081245b411e82e70cbe5a9c8a783cd16e61cbc83085171cb20264295d229038e407a28bc0bd18f50db602788630c52126c230885f00160f0c1e0823d0ca619543469627017a3fe43cf8f791e82483c394869f0b3618e428b84c2847b20744aa885f22da1de4087840b0cd208f412c86190c6a1d142ed859b06d908f605e8ff92476030c11e803f0987157c46a410f85ce0ba4bd1810f075b062c7f343979f1e01ca11ac00117e5068e1d6895e83272c0458689a115b1030e17982f500ee1f849fa895e809f030c02788611766002c0d18193009600145fc967f2665064e06181a300162fe402781fd093208d400292bf0326397211ac04f1766002c23181fd07c6) (q (ReplayFast.packedGroup 6 0x2fd421082da80ff000c0fb8d4f004a000c0fb800b068a030c1ea807f084219ac20a8c2106d6123c86a407f99ca131c6454025800607dc005834500fe27c45fa89f501f6221400480d7004a08cc045402588d207e4afc813b07c6593c98681a5004903ee1ac83d502d22e8203fc00303ee353c096800b068a030c07d846903f20f5400181f700fe056c5178a31114a221427d800482b710842348cb5089a4352096c00b018603ec0fc83d5000607dc1a28a411486322c44287ef2666001c004823301ae001499782f312de3f9a07dc0c307aa000c0fb80fb19c632cc5c781bf304103ee00181f701860f5407d8421043e11342298b5281f7322cc118b608187000c0fb81f281175a2c65e40258b3a251a005c02510c60094005822d07b60f6406186a5000621840968c9127aa323a005c02510c6030c012800b000603ec045815b07aa2ed42108919043d056e00580250186000c07d808b02b503ee5e28ba907aa21845cd93d5178d030e0128863004a030c61e848f045a0f6c352800310c2043c0cd817b01f61fc40bc81fd2bf216ba0bcc17b27aa497c5b240fb833633ac3f793368187009443180250016030c0458179000a18cc34280fb025e2ff207dc0fb121905e60cd88af17fa4ee496f415b8d4a016c2108419174903ee0ba96ff0f72247a061c3b1004a002c0018bc501162f1c0cd8e5d000a18cc3428609136e2464a14408b90c2009604583d900ea022c11683db004a000caf7807919c1022e012800b0116030c070c3d500e9030e001885f01862f040878ba081870004061831b0b6d030e5cd95091631022e012800b00060ec41f1808b17e6066c00080bd0cee56a4af593e902ea25844be91b91772530c58e408b956a2afc0008d89154101e620c807390be016a012c00b000607dc01283db17e500960fb802507b208b40398169196501ce0bd8061121a353a030c04f00c2338a012c1f717422f042a18bf48017002c431807307aa002c001885f011601e40128b0900024edc55540798186338403c80010cee13245b140c381862124570408b8016217c58880791aa2000433b84c917290096012807480e7002c431808b0006056c0458003032605e40d180fb00e603820d1c677276606ea0bcc1790636320a0c9cce103232d8ca848c4e82f3016c20c8c7e82b7000402d815b02e7106463d415b8002338207dc05b08322d12070c05b08322b3a061cae115ce2b5cab78aa48117217c005c4990016000c070808b018603ea096c41905b5030e1ea86a505b6030c673410f8832016a07dc00301c2022c58780fb1aaa32dc012c02522bd03ee12d83b919d5030e20c8c808117038400586a50006022c1ea80c30842016a061c6a501f60b6a045c0e10006022c210834700e9022e24d848f00ea043c12d808b16c6110c9d7408b8372022c061410f95ae131c57340fb8862313a070c8610015030ea0288b9256a13ba045c1b90c5a133a039d4ad032e56e2005c499001501860bc8c4c804b12dc4db400b8006002c0fb83d500e5002e001800b00c2123c2af87b904b60f8c1d5839f0752022c03f849b1fce009405d904d2092409c37883b31915022e10181a1209a41241f58ce080e7157c0394061800607da005c48f0006002c03080010abe068467084211a9d01fe24d844280c3096c10181f70abe068482c904d00c220b482a968d04a632d481340738342013e0278ce3083231f2027c43108423132005c25b00060f8c005804f252a1d143dd80730936157c12d83b680e70004005404f800a02f42af849b009d0186671844d1965013e12d84430c1a00966718c651965002e12d83e30406002c94a87450f76026c1cd81f70abe412c791904d20920e3c1f58ae28017001405e820304b6002c33787c3025a2c2a005c55f20b1000e005807307aa00941c4804f10c6018442f80030f7206442d389452f2a2c8a030c003009e217c01287b900e60e241ea80c301c21f5c3e8868d08c20d1440e800b093620f446580fb00c25b047c7803f1442022c0ac81610c2e03ac3d78a01036e34945c6807f22d5018607d88cb054e1ee417e80d7073201845c68197013601c40d98879133a54ac6a840fb8f7219dc07d96c11f1e00fc045815902c203ac2d186a912ca25643e08747100d03ee46582a70f720bf406b839900c217fc04d896500e2256495794870365018600c97870e8a3944474872517be386c030918917d23962070c005017a4c445c640c3804a01cc1c48003068a013c005877d2e56036c24d8b0305f901ce0398003009e207442f800b07c61f6c1cf960910c60db2039c00b07c6000c1cf804f0fb60ea41d58025068a2074247849b10c610240e48073175a360404dc8c1038e3c7c137901e8007123c24d804f004a0d1440e885f0016218c001838907aa026c0c8836d0d1a096431a916d0e8a030c1e0840505ce4182061c81d12aa1a348b680c304b2187430d86190c2e18d44e7978707a60dbc070815902c247ec2e987310b1a453c500800f08023e32070c0d7030e611a061c2590c6a0654061409b8006273c1ea80250712013c1a28863103a2554005809b079a0f041e7930f080a10248b682a705d20b9c332865f03961de45b98b6715661b5c12784fd011618e407090610a55038601e80c39296181a045c08b02b205842e385248137000c1ea804f004a) (ReplayFast.packedGroup 6 0x78e03a815b0166078caaa899283c702cca00815a83c306940f041b7836e2cca0f0c46703e9071e02b83d5183d06de0008c2c82b706dc0e3804b02b5071e564815b03c22b2c0e381fd166907860ad86330d0a02cc0b484ff18160f6c5cc41c7838e307c43081b903c602cc0fb8197267a303c07881e111724abc9be83d7173107de0dc8d170165078e0f180b300ea24a461941e39856071e08980b30822077c23d8200836f00140ad41b38d1a4ada0d1c05714a906861e583c5080905ce2d68cee82df102c1df8bda82b7015c60f40ef81de0b6416b8f8481df3ddc16e902080c301840fb83d500c2000c352885f01de00044f9950906362cba077c06107aa0f6424c80bd0d1a000c2d8849b038e05640d1816f0342405c41e80ef252a2b6cae14159885e107462740ef8d1a178c41d88d701dd04068c682b9138d03be6b891c880c3018400186a508c2056c080885f1eea5c3c4118c3107b2126c24c81b702b2068c0b9820b2c6e0014077818b03c505661d18237186e4b14022815882e7126424d800303461e14bb689090d16026c0ca817282030f641ea810108c22d7c00195fd186e45b411c962682030f5400181b3181606cc24c849b16be11840018101103a1a342d38b990f720964830863507821d1482f97210c9506ce0d980bc83c737247ec83c3078a0f0410e82211c2a140c81241b389322d7c23081e30365088610e9013203e099480741a38932126c0d1820384060b2c16c90548407404c169902083c71a3424d881d0006071c0f1883d02de1d54531416f8e8a48a40b7906883c7126424d8dc900062f540d1816f0c6a2f2cad083992c3505be3a2922902de0b2c80f41c7893610bc0d09017059a17fc2d38963072650b20d9c68d080a56ec5ce836f107a3d94c2341599426056436988d513560b4416a906a82b70f640ad83550d4a080c030885f000630c47ba81b7093219dc0e3842f0366412a0adc3d502b5071e5698341169106de0008ba52a122c9a0adc46100c2000c0db8c3107b2000c00086a5017a1a3440e8203173216c460585a70f72096424c863502b506de230800316be0f641a68003017a1a342d8881d00021a941018dc9036e18d400086a50cee4fa44b289590d1a080c2f1815b0a2e03140dd985d01be535402386070f7254ac2d38ba683773df47bf82cb1eed06de346881d071609646e4883d06bd06ce19c8b0e80c3018405e41af865e124a0d1c53f0341064e5ea898517390186000806082f318943ce406180c220a435281f7000605e20c8c505173905e67ba886482e71d3c3e4406187b2018203cd3a9118d018624d800302f22e6433a80610c6a1d1482f81a320d1018641481f708c2000c0bc80792f0e12645cc819100c205cc0c98f7120d50186001838b02761fe435084610bc61a2c030809b032a472c8fc961b012d068e21886ab1805064e7609509181505e624d817883231e143458a0f04165db4b1b96912c5658a4372919703961d542074179886620a40fb84610cea000c35281a110ca04ec0bc863526ba1d144b1906911561d1c0dc81d905aa35dc362906a82f30e2c80b82cd059e3dfc8358785041615ccb1b825882e72cc499e8c0482b71d1404c809a827b2414afa879080f3000c09e8079166d04f60dc87fd084e303a096c075098e2fca051d18b1156059cbd480a280ef01dcb5540fbafb6390c40540f38d4a218416d40ef817a31f2061cfe5216e17b485f408b8cce08842024089a32e11d4011840906e604aa03fc0ef08ad01e69988b4680c707dc3cc4061866a0cfa027c82308ea102a012cf5b2bd1002e0cb937d22d2078a001c49b0016009461e804b045a0f6c1ec8003009e0184000885f1a890186030807916c25e5442f969880c30c6c044404f80060094116800b187a012c03081f707b6013c045805b00c6009400183db08d2002c61e804b045a2a2403f4063800600940058c3d00960f6411681f700c63382045c04f02f629d49108b8c80ff01fcafc80d7030e2214b638c5480c3126c0128c3d0d16018442f800b068a036c2ab877d1f8e51dcac1828d2e56012c11683db07b2000c09e808b083245e402d408b9a8a0226a84842c80c3126c00181f70016009461e804b01b608b41ed83d9091e21940308089123602fc03f408983ee018c65980f3171d01fe1a28557110a57e4003822b011246bc6ae40638f8a247c03a4025804a218c005802500c601fc0258005114a2fe2031c00b004a012c002807f0116218c0be83d503fe0d144308063114a030c03a819b1a6e234469440c38b9e036c0af816100ba40a404b82331ab63f9a031c1ff009646849568655018601d445280631a6d030e2e8895b29d9018e45281bf1aaa35044098062811701fc005802510c6012c002817d03161f8c04588e31901022e20c844680ff002c012804b000a01fc43183d5000601d40be957f19cd01fe005802500062184431804b19ce00142fa95d918a1009603f8bf300fe009404580c307aa03ec33c807481f701fc0128d50818705cc02d408b80fe000c670407f804a0004001807f07aa06440d18c830e862e5203fc07f00ea19dc96a8d89172901fe33b8ce927d225848dc8b63228a01d2012c85f00160d1400181f7004a01fc5e08bf517ee06fc210808b07aa2ec448c915f136a26dc97b92b507ea222c17f83948117))) (q (ReplayFast.packedGroup 6 0xf5403981f2825b08b43888003016601cc6a78433025a3384406844d053a418c24981c3065e2e340fc8b08825b1c4400180b300e6353c219812d065a2e32096c22d0e2201cc6a783b1031a35440bb812c831b1c44001818c845b1c440398d4f045a11942318d5112522e32116c711000602cc0398d4f0866338440681bf053a070c4738b8d08d23542039c0730e222a0c1b68ce110be35441b7807506d22e34231822c86d30dfc0ad422d8e22217c6a8807500e60dac1bf800301660dcc116836917e50dce388885f1aa201d422d80730482222c47f88bd2bba2e341ed849486df1c441ea807286db1c441b6885f08aa35421b6c711000602cc20e821e86d7126438840738e22000c0598093085e01ca1b3c03906ce0ae415b8e5686cf3abc15f8e5286bf1a244214359836206ec825901311ae0afc81a43559efa0b4c7c24349a12225dc7ef4347903a000c6ec4203a25642e416790fc8363080c8359017059e412a04bc75b012d05de00180b3003a08b20add3390372065c3f6869908ba06c4a3692eb2a6628d43228811101e26440bb86131006201437584a2801f003c0ad4345801e12f2044c00f01110d060079396867f003c2e14339801e17e219ac00f07050cae00785508257003c0954325801e33b218dc00f14b909c6007827085ff003c4f64083801e020a17dc00f22ad0be6007942a85eb003cbff40d1801e0342177c00f23110ba60078474859b003c9f642af801e549a152c00f2a1d0a86007881a83ff003c9974161801e4bc20afc00f254903ee007919681e7003c8aa4097801e1b92011c00f0045012e24c88630542025c0258c3d17f1025e0258005012e0a94150804b187a03ec00180b301e6123c0ff8c811a6e0f5406680750fe62e4c22183f081f7000c19580b2812f0a8400781ff091e012c61e92ad0b9e03ec002816109160b3404b93ed00ba0abc0af42cd8b9e000c05980d9290a00fc1f94161801e173c458816127da0abe05d87f317250a966aa82a180960014128804b06490946aab8d54809f003c027424f849e42ec2c190fe849f093c16582d9221d093e86382d32159090e001954a847b21647bc4239858e437a11ac41d19c100761bf801c81e70dfc21780f284674d6c684422b9d6a4af46fe42218d1658dc303421d85d647420f2c2eb04e63632077c0ef0875075e3fc8215043211c40d283d2819303240d14129907a0e1a071c2f5173a02ca064c499042e084c00180b3173a038c04986e32c6e032207dc00301661b7c10b82130da21e045ce40e38932085c00180b304262e74049883d0193314c62a40bfa47202ca049c05718b6000c059809318f6218c0798433190102f63648c3a812700045a3805703ea316a010c1fb08de498200bc53b01921d9c3c280e51f4d003e00b800103ae01840078093094a00840ba88df0f7202f4b0189d2817b02f40078093094a00840ba88df0fb6075c00b80612ade542450540bd801e024c252802102ea237c3ed80170002075c42f89e92a12320a010c00f03ae217c05e8021153902f600b800103ae0184af589d28043075c00b8061000602cc00780bf094a21acab780bb018a03344e08abd1455005e049800f03ae217c43184a5151e005c4ec80210fb6237c1ea817524be28c2010c00f03ae217c43180030166285400ec42f00b5005e049800f0d1a075c42f8863151e1fb400180b32432625c521400f83ae003c00b800301661b7436787872c8600745448a6d08660d2200ec093094a491c115400f8006024c05f84a5001e1b7400e86cf0d16038c07d80de802f003c010801d002e018405e8a3b00024b744f140e381261b7436780e2817b000c04980bf094a003c36e801d0d9e02f4b2180df0d1603ee3c088da817b000c04986dd0d9e02f4071c68b046502f60008003016610cc00786dd0d9e1e1c05e823f07ee0d244ea40bd800608aa049c05701262a5c05e85b324b202f609480fb017a038c52640bd817a02fc36e84a70dae1e6c3f440fb817a1b8436780930fbe02fc36e84a7046a079407d8a6504421fa443087811ba2216410e82ef2132441488490e707da28fa11ac129226a02f2094c53b14ae038e36780930dba1dfc05e86e10fbe003c00e800301663924157913321ee0b147d680e310c229c205ec093017a21ba049c05714ae024c05ec0bd150d024e11c8a710b0a024c0008a868127218c11c8001131a04a405f8eb3046a1a2490c800f0042015c5288a3f0312024a094c0bf0b8a04a2049c17d037e015c00780171496024cbae807b149a3c6c532877d124103ee05f86e1094e1b3c3f480fb233908e642f81d6846b015c4e2410182020eea119c7811f8d08ae36e801d055e06da113ca1305f202ca110c0bf094a12a4259421d9bc2000c059832f139907de0c980b283c70ba4a0541c7858641ac81c8531209506de17d8def0165056e35096dc8167015c60f81c703ee06dc0598c31043a0b6c1bd84211812303c600815b0bd624a43f18bff08c230240ad80572ace1f0c22f907a816707dc41480b3185906de0fb81b703ee071c02b8c1f1862087416d837b03c610846048b2b1766300210ec1f700ae307c4308c2c83c730c41bd81e3181106de41480b3036d07de0008b3500ae307c0fac06106cd071e0fa8c2d038e000496e8b34838f00040e38b2d00ae0fdc60f41f5838e) (q (ReplayFast.packedGroup 6 0x5d3402b853d016a01cc046807f0bc618cc342821b16de219c3ed9143095604bc0e4881d0f6a45b4500891d00ea1d8c2938cf50c12031c34089310aa904bebc8863302ea1a143f68cc3025e01d499489b7255e493c1eb8bcc843701cc02b807f011a02d40dc821b1a2e343210dc1df0d0a18cc08997910fb605d41009339198645b410d969119ea21ec41984cd19f50ad615a920287870ad45a143bd856a267a0d9c2b52b3d064615a8190816706cc0594345868a02ca03cc2b500f1064e15a8192811302240594341868202ca00cc0190165000e00180b28777525405943b9856a22d21dbc2b52ed90ed615a936e87670ad436d43ad856a3cf21d1c2b50ee50e8615a87a4872f0ad46ab4395856a212a105c2b504150e4e15a860e871f0ad4a3f438b856a14ba095c12b01650c6e18d80b287130ad463a4383856a47d21bdc2b516710dd615a8c5686e70ad41d1401b856a006a1b7c2b50f590db615a876886d70ad4a6a4369856a13521a6c2b52ab10ab615a82ac86870ad42fe4337856a1db2196c2b523910bf615a83d085e70ad435d42f1856a0cda176c2b515ed0bae15a913a85cf0ad496242e5856a5f7a170c2b527510b7e15a981e85630ad4c2f42ab856a54b2154c2b51b610a9e15a875c853f0ad4bfa429d856a54d212cc2b52b6d094615a944084970ad4b1e423f856a231211dc2b529ad034606880b2846f0ad47a5422f856a357a116c2b51b2d08a615a9456843f0ad4a7941fd856a31820fcc2b51ce107de15a8e6883e70ad46bd41f1856a3d220f0c2b523a1076e15a913c83ab0bc405941c385da02ca0dac2b5047d06be17280b283530bac05940dd81ba02ca0cdc2e70165063616f80b2830b0b840594183854e02ca0c0c2a90165035606a80b282ff08a40594177856a08ea0b3c2b5046d056e15a834c825b0ad415540e7856a039a077c2b50561038617e80b281af0bcc05940cb868602ca051c0d7016501fe00b8867002e0144039807f0d0e023405a8699014603bc677807b01c2330c06585c10a9a33ea070c7ed0cfa05fc049881d0f6a2dbc93380e10f72031407dc9550165032e05a817d0d32330c40980cb036903be05a869901461fb433e817f012605f43438113255a172c10087b51986204c065924f07ae1c52065c1bf0cfa227c43c88ab2316032c65180eb8efa02ca051c0750336177c4ca889d10f2244c2c4899d0956135c9d8873309da33bc31b85cb0a3501fe00b8073011a02d403f88f700ae03ac0288cf50fda031c0518cc301c22dbc3da8075132a066c44e891724d61934a2d40a38fda1a640df8813014659e2075c01700ae33d402880b501260604ace407f905201fa06fc29f03b602ca046c017048a01fc00b8073011a015c0fd868916de343c99c87ed19862074072845f193e037c51a40e5832e024ca35817b2f2a4c6402884370f7218cc12c40e18fda065c0dc845f21a24594454863d02ce075406fcd8300a102360398689002e46841ee808d00ae2dbc6878cef01be3acc34c87ed19f6136407080510bbe092c0728cc30306625c06dc0db016503861ee8b6f1d6633ec05d8a550d124684319924d0f121f6cad08cf50b4638f416686810956110421b917b22da24b4a278cc281bf0f7434491a116de343c6778eb30d321fb467d84d901be01442ef867d04960384072d25d00ea066c22d83b481c31a646618183037e204c99498970b9e26d4059889b0efa2eba06fceb30d12468492687db2f2238f40c2950d22da060a046c01700e60f7434491a10126015c5b78d0f19de3acc3f6805b19f61064661925d049601d422d884d121e26e4028893d249a536c67a407f90ce005e00180b300e6007400b807f011a024c025800310c6355454880e101be0392070c08d1aaa2a4404980e101bf03ac06f8b9281d7000c0fe94671f064afc956807501d6187469496e70c863502070c08d1526000c05980c50126012c3c280e1172607f47c192bf1efe03bc49a80b105f20d54117834c81c32a446aa809301bf056c070408d8096218c587407f80fe000c05988631336355203fc86319cd005e00180b3003a024c039807f0096005c571808d155607f495f861d00060724231804b162202cc21988290d3a205400286850742000c059849906ea25c40fb804717a9023602580df1621005e025808d025a005c06fc92901c1005e5b18003016610cc414801716fa2774062869d102a00142f186331b36367c0bb85fd0ee653cc29780df01f602ac0c681a91e8a1a5c10f418d88c249fa0bbc00307fe02ca096c08d009607f400180b3018a10cc7bf80e5255a107c792807b199620547c192bf000a53cc30e8d9a811b012c00180b3086620a400b80c51a7233a4343808d172a118c0e481fd1f0607c47bf861d04a253ccad08004811b012c00180b3086620a400b8d3903be065c20988a9115a46e4957943b01d6461c8ba8d2b26fa576c2288bfa80ff000c0598433105201cc025880d025a01fc00b808d27be2e52046c003016603140df84330d0602345be86f10f72229400292952dfe2ddc0ba928a80ff000c059843300962c4403f8aaa825b01cc0bb812d00ea06fc00180b30866012c4738b1082ef000c059843302ee10dc0d7417780e6000c05981fd07d210cc3d4988c825b07f41f48003016610cc0f08e71311901ce09680750e22) (ReplayFast.packedGroup 6 0xfc043828d2d25052670983611b81021e001861f0c2a0aec4cb851b010e054ca4e40878b7a0aec4cb8277010e052415b8d911c8238dc71684011c9620b427442bb8576000c30a861f0a420a3c1f342bb8c2a187c29087030a3a16f404381b5147a0b9a15bcdfd1d5e0ac60e88da08293178c2f48647010e187c30a81490a42147416f828b0513000c0fec1fd02ae0d420fecd911c5a07446f94149851207f430f8615132e146c0aa800306a1021e30f86152362021c53581a903fa1482043c0450c3e1854043873b0a41021e146861f0c2a265c28d814900525c4401c821321ca3224b60808719125b043318653108607942f196bc810f198c32988430bc637f47578ebf096208ac04342778cc6194c42186650bc63b547058ef91dd60e141c8860283cb0c0c6f840879d8a0e4463b402980520ac42e585bf0b9a198430f86210ca61854043857d0e120adc290844b072e016413b80390856233c39881e510be1e7a15bc2b70516056a15bc70900b200e421587550e7a0dea043c029056217342b68087045a0a2c3b283f0810f0ac42b680450052173410985e90c3e185429082b707e202ac0438022856f0a240ad4087810e36aa087c03900b301646d382b91b41016616282bb1d5d00a615885cb0cc2194c014857d01d6000c4374029835e00e40ea80030562172c2e6853b09d6178c2f4861f0c2a08248f381e51c8238dc7168df31ac614843798029096a49044c0810f105220b402c8e4a83cb082410985e30bd200fc0c48df303ca0adc3b281a921ca00e471283031b8d0ade6c881d11c5907960f2829e8563198430f86530c2a15d42bb851d0a3608bc0ea429f8bc6187c30a8d911c5a0b7416282d11c8200e471287090eea3d3cb318d631b8e045414f828b06a50a7e6b18e370c3e185471d852109ee23b20f2c29f008a1d9415b821f00721c246e38e2d057238940f283151c310a7e15f82b1053e38b215fc2d9056f1d941618e408563374401c4257857e36520ffc7ab1b420b2c6ca41c1800606d41ed8176818700e415c8eb68167092c05940638932035c16d8063107a000c449888906ce1c1404d80a90ae209443a8840f05fa005cb4282b1091e216c30d860130520e94202409b881e48141c4983d10764752031c49b00060b6c24c80d7081e026c1b3888910320d0c2b8806310760dacc2380c280c7026c24c80d707ee000c1d183db27ea0f5416d88190ae215b41a183ad0936123c2078367076e095c484895f01861facc2381ff10ca289403140c381ae000c00291e70382030a04dc49901ae0b6c001809b0936103c15b9847000a189c0e0cbbd2049026e247849901ae010c1fb804b0176000c1b3888905b6126c1ed83d5073a1014207837501a660a48ea883b076e018c17590a306b2026c13582650382403a1bac40f112620ec1ba43f787ee024a207c8410ae6224a15bc0d7308e030e06b8003000a189c77387cb056e030a1fbc49900060dfc24d81c787ee071a16dc49901c50b667208e1505b238b200ece391ac638ec71b801d1c8d086e14e82db0435101e42f8016880338dc6f985ed1c950ff681f9067057e40721e8c6230c3e17a41e8429f857e3852096c8190e6e15cc054913f10760e22074c29d07fa0a7414f80e902590ffe3aa83f487ef04041fb82d105960ae48088c891ef50fde81a82c5057e3df46449012872715b440c42db87060024bf141bd85b64082050c681037206f451c882b01410906120881e8043208c010416f903a05ba10ac393000500b610a802c812f085c04b404b90c2012a1fac5390005035eadd80d6814316a405043f3800621b219bc5e9066d03865ea80e087e300e41f882b9058e3afa1f8ceaf057a3b5a1f4c189075d074e3e181d287a301bc01143c9a27e0d32167c2cf1ca6398c1698e56859f0b3c16582d91d7d0b3e76b82cf1d5d0e16331866107d2144c76a4095a2e202542cf412f825e0f241c283d11e250f361f8910c825f04bc1e643ed87e60fd41f68f3287eb0b3c1698f3487e73d3479d82cb1ead0fc616c90aa87db0b647a341bb87da06ec168848487db06ec82582d7202500b6053806700450076016801c87bb0ba4206438587ba0e141e443eb853a19b21f4cef71dea19b21f1cebb1d7a19b21eec38510ed025e390809686e70a341b943b988de0ee20fac42f083a07d21ecd1b912c2597a019c4f300661bb42a2840687a3047c08c8f08825f047409743cd9ede049c43843cb8ad2156a1e2c7f907a503e61e280f92f710f1603985b515e103e603980f9274633d207cc0f915e10b6e811901b1f5e3c7c3b7901c83a705f4257918503a5086e170857c83eb015c622412f870a3dbc08a8f9e82570be421c8022821f1bcc91a40e597b6102c2358f68816b0c0c87840b385c215d2030c21300460bfc0268576803b1bb427987132ee1005e00e801700c201d400080b313b6277c2b78b94816700740fa8016803b02d402b801d198601fc000894280ff015c0978c5b003a043c661401d80ae04bc62d801d1a1a10c416d8057003a343405a80010ffa2dba00ec057016a007403a807f000255bc5b7407f803a01d402b812f18b602d402d87f10b55007640e8057025e316c05a81a30fda086c039808d00fe1a240898a1d003a03940598b6f03920694235932d0256164c3fd919e84370004a848b6e825f)))) (q (q (ReplayFast.packedGroup 6 0x3fd2096d7bb025a44420b3d7bb05a60ae487b412d858e439a080c3af0191021e35185730ae2178cc23928d06d6186438c4043808a1c240964005837604046e88499000a059c71381010376000c02181b0800b06ec08080ab0932000c00283ff07ea08740d84005880e076c00181bb020212640b38fd7010e001482783db03c1021e0ed81bb020239d44888086800b00142f690592cfa090a0edc49903760404116800282cf06ec0808dd10376040424c80030362143c0b38043800602ac1a6804b008a0e9cbf981db046e482c021834710c9059e0dd81010932000c0d88e75008a085404381e102ce0ad4488800511fa0b4c1a4410183761264001810104ee2e7c4f5901684ef12640018101037627ac5db41bb8932000c0dd826584ca09dc16882c5206909de459904a84cb229c7be41bb80061264132835d04a206ec467800310820e82132cd911c4a0b44716425184a241ac82a82d11f09094612882dd06a9094682582d51efd092e3508016848f035c0708755107a0942116cdd1036108ae01f824a843b1b2c155420385661e84ae341ff92fe3f720fec8530b2507ce42a972e8333020c0cc405580aa233412341e5837e234a0e0c471038107562ec89bb0bb5074642d97ed06ed070e996834a838306941e241af80e6091402b8cfb17ce2dba0c7d7ed2ff503362d480cc8087062c05581f30d16010cbf9818f02760faa0d4c2ef0789066e17783d2801b0864006801f07d105ce109821701c5055602b82f6828f015c9cf9311169d04de10183cd05a60b2c86240ed80ae08ca068c17319f5033634080c7106618fc0ba892d01d9027640e82a6811f02ac0734087808a070202cc1ff0f560b4416b8e52806f1084686402f82964032014c029050e021a014c029013a033401781e1051a0a3c14b8059006d00be01480cd02fe0ea4026870f0382023c2f194cd005e189c06d83310a0d00be066809d0b2a04dc06683a9013a07f40478595105a00a40bf804d0e1e07042f194cd0426179c0178db910020c6c01c83051b7a1c843958db51b32099438a40cd8052013438781c1011e178ca66861f0c2a483439d828d0a46172cc4a40a59a0e340a04ec029009a0292043c02903c2000c2f194cd0cc2187c32986150eea087404340598052023c41488cf00b1023e04785e30bce438a047c029009a178ca66870f0cca198c0e080cd0a161cec147839b03c203ec0a3808f007210340688ea9013a3aba068c5e300525334066828f03c2013439d83a70cc603ec0aa80db00520134147870f038203420aac02903c2142c04785e3299a084c2f3865308f20d142ca8bf10e4e04dc0178d99061636f209bc2b11bf90336014804d0e1e07042f194cd0c3e185406681e1051a04dc14b8523053e172c104408f8bc65334330861f0ca618543ba81a90af500de01b808f0b29054e24c900c828f06bc0cd847880b3178c01c83f10c4e016209bc61f0c2a1734b6440d1aeaa2bcc1998bce813b015c04e40cd8bc600a4a66866301f6000c47b409d87de3312043ccb106a100a604383a70051023e6dc82d31b4100de01b85191d5d00de16882dd1d7d00b613c822c8053021c1d48029006e02740e180391d8a021c76f82b902fe01140478d87073600e476f86650cc617a42068ec907de0c0c6f8802d1cfe098c5e1408f805200dc04e81c300723b1410990e503c900a604e80290c3e185453581a90a42051c40c4037813a070c01484eb019a08ac6fe8eb5153e00dc491888d02a60fc440c8a690226034412d808f026e35bc3d18dd682a7000c75786630bc6194c0ea88431d7e20b40a940cd813a070c01c8045010e084c3318653019a3b4415c81d502fe210c776882d0606378c2f490e5005a35e413b8e78819b02740aa858f019a03440a68e2c81a3084c2f4861f0c2a147428d822f01a103362f18b07065e021c2f1800302fe03320aac09d038600e402280870426198c32982b903aa05fc0aa8843052217b441681d10512439420b42898bd23584587811b1b8a00b46fb827784c62fe20e8c5e90c3e1854068851d029a10020e1c0291ce9055604e80870426198c2f185e90ca6000c0ea817f1086055406880cd160d034604280d082ab000c2f1861f0c2a14740668b07029a015c720882d1a0903365f6833d1a05027604380290426187c30a809d0a4203340e181fd03a236840aa8bf121de0d3c6de41d18b2a00bc0e88dfc83fb37040178ec4838703342f180050c2a187c04e851d0a420a2c0fe41558bc6194c0028663108636e415b815380ae3412066c6150c3e02742908703010e00a4275827702a600a404386150c3e027429087030a3a0554115828b0b1e070c066828884ef0554115858f1b82070c06682770521070e6d981c3058a00e20aac32902aa00bc6e0409d810e0274225814902aa178c0284155845600bc0a9409d810e00a433185e30ca6210c066800300ae052415d82b71a0a33dc0a986630ca6210c2f180571a0a00bc11580c7013a055457942b78bc60adc416858f1a5d0aee2468db8856f0adc2a58ef1105a3b4215bcda7105a370213bc58f1de237042e486f30a9600bc164822b031a00e2066c6630ca6210c2f1814904ee00140668d2e84ef163c14882dd02a7362c2f68dae819b178c02b80cd1a0a10cc6d3408785760dcc2f385e3010e1c343f240878576) (q (ReplayFast.packedGroup 6 0x3f3201fc25b007e3d5c0408263220100fe013801104b600fcb404027804e012c880402780a6000c02a802700ca09ec919406d8b46485a02ac0551eae01b4149803280db009c02a8f5701c204c403682808103096c019c499006501b6185910080bf0c5c86b4055804e42f4025910100aa01b42fd90d700be009a036d12b225e1bbc7c44065a1ae017e83584910642447202ac04b2202014e24c8030809b011c10f404b8652038401382a3061e44743c1906a804f3f34013804986224402013c0271f9a004424c804906a60c8c0364049830a0afa018c0112019009e7e690bd01c206dc013803109320044bea806480630384008803104b6127a018c031224e44bc85e8fa701c200440248f57022a014c27b815317a10126070801100ca09f424f403380220d42018d12f01c200440188f570a1a0a4c04c4031a17a03840088031110e230c19185d521ae09ec0ad403180223e9c08a90bd04da014c01880e1010213ac83584970646435c13d80570535009e10b8fcd1f4e1e2c89581190b02009c7ab8049225e00cc893804100223b5c76c829300be025455d826121ae257428894e68093009c7ab8fcd23660192013cfcd225616047d3878b004e44bc0248fcd1f4e44ac08c8011224e15e449f854522e22bf2024c7011f9a0c8c43a90d6804f1bbc389826d09f211fa008c04b1f9a01340448fa7004e42f4008912f0dde012404f8f5720d6055c89584f9300e2234485805511c244c202ac09f1eae41ac002804d009200448978027217a012c7e680530226055c8958237222e0154036c27b21ad01560248011225e009c85e804b1f9a027c7ab8053022601348358157225608dc04481b702220eca024c011225e009c85e804d04da0122008c089004e06dc0268ed71db2015436486cb0dfe02d486b827f04a60954008806d05660f1c24183c1261e1d148b686370d8d02d6026804b1f9a02247d38027217a00c402a86e70e02449c09c8f5704be02d427a85452cb6601a09cc04b1f9a01348d990d70576012c7e6804d2366435c02a831f047a447202ac089004e06dc026804b1f9a21d486b8055226218ec088c859063e447202ac04b06463f32013c027009a015413980ff800a1c5202ad0d7009a03fc065805481ff013424c8287222d027e0a8804c80ab0014026804b1f9a445c0c686c0804f0134013804982a23d5a013c25b00963f340448fa7013e0134029802700aa44bc38180ff21e206348ef84c503c20b7c0bb90d72262449c0048049041a1c742509003056a0e6c89991150dee058c3d3941510fa1d24475934d01dd03fe02a912f00963f3412d90b1062a435a02ac25b00963f34026826721ae477c02a90f0816b1d5c89540898e9a0132032c32321ad015618e8315063244c486b8ca1223901360258fcd22020ac402a804d21ae44040258fcd00ca089cbeb8859061a4472032c04b1f9a122405a4055a20242f407180e103e20154897826b20d6012c7e68113028a05347ab912b00a608da02ac04d21ae038c07081f101b642f4880804b1f9a044c1428f5700a609a4835814d225613c45e891270e021782026c04b1f9a0c24880404b828241ac0998fa7009615e4002912b224e151402b8cf4809741ac09c81330ec2089c07091011db2015402591310616435c3c7830f223a07b4b3693a309ba4ffc30e822c80971d84835813301c21c3c026804b044e02c40b982290d26000c03280ff23e202243cb886c80cb1d84099822700ca440202ac76120d604cc11380e1220211f402a913100cb61148cc829f223901563b0906b0266089c07091f30e2e195c23e91010f160c2c86b966d03da063c00b404b8ec241ac099822702723d5c07091011dae3b640fd86b50096015423e966d21ae0adc05881110f3e01940f940559f4e44ac89385790e3d012e83586b503f604e40998761044e4404025851d2df2137cb36919b054d012e83586b10d6a1d8409981391eae3e9c01380e1095613ac02591010226005c42e88f70586014402a87b90f8a5bfc1d3809280ab44cc41889a912b2182440383a907ce09bc02a827521ad0b0e3e1867b0bdd05060a0906a845b47cca66822d1cb10afe18e90f085770c8c89842818502435a15bc30b22610ac6188913082a30544835426384c609bc86b8dcd225d0a9e89882a38616435a14fc30721ad0a5e187911c83a7015c151881911260c9a0aac32f04890306060885d03a6077c10080c1052e1a1c1518154852f074c060805710461a8414b86150c66175c47b81b903be0a7c062820108663dfc1b58362853f015c579843326090a5e12281d303be080406080c502aa080402b96e7255a03d408698a111e505560aa881911263e120e9c1d30182208c35082010392426435883eb08de188c31082a928b9074e14b80c110461a841dc88ef11ea03140e984330b763dfc319838a852f2174060c2090772030438884bf04890a4605580a911120d9c8ea406380c60a3a03cc68d140216e429e807911110a3e1038baa806f015c01b8cc28517081c0d8400589360012144ce21021a073c99042798f2a0e0213bc00100e50856004821484871a3c10d423b854a466211bc02b101108b630d862a843b159c023823a842b1f9c29c407f8d4a217403f41db851a0e5a0b3c2d3058e3faa096c167025903f6053821f01fa008a0ddcfef0572) (ReplayFast.packedGroup 6 0x1dc494a91fd23ce021428e83af0c6e21b4024934f24760f9447d81ce809302148fe82af05060f5c516812b08e61eca00fc16502d60cdc1d7401d803e1b6400e9777031100be03f8003201a08245d5401581c606dc001802f0029004e0098016807f035c2b680e2806700e416082c504ad00564b480028027217c40b80c900061a3c00980d701c60a441b387710eee05840198015007e20f404980d90d4247540648049039e061c19a838707f6363c1bc4049866e05ac1c3403f8066004c01f40158066004c00a803f8006217414740158192004c06b800301c6205c14880d900660d9c35091d5002a11b4b878405009e072c1b880f30e4206641f3401581c660a40b880148067004c06b80e300060d9c350881723aa15b406481c507c211c4a4c885d012620f401980d91eca03f43df83870e96070a019c209038d0056094809280270f840198015002600cc0019117027e09ec84c847103ea193a019c003222e09ec00988170d421a3c42e8033213211c4a4c81a5038257e448d89f902f100ce001911704f60a4c14a8013102e1a84064868f0066034c06c814f026a0f441fe896923aa15c4bf9851f007e08cc19a97b703ea05c43c58cf3035100fe0498fd908460efc3274033827a000a00ac85d0409004e8068003800603ac0db80db002e21741048013002a005c40b80fb0066000c1cf86bd042100ce00b881701f600540098033007e57e402f8092807f005c40b885d002a004c01980eb036e035406d80030d1e024c7ec80cf02e20744990804a803b086408040158092005c40b80fb0fa61f6400180eb036e0054019839f283200740d1803f0681007600b885d01d606dc06d80030092038c00a83510066205c07d839f283209ec14984bb10b25f64992885701ba0354347801d00a6237402a4053821661c4270873105f5007610480e306a2096c42c88570a761764a6e86390e6a007402981fd30e20caa029c1ef03460be200ac68f000603ac0098049036e035406d805308ee217440b885904f2081c07d87d900ca5aac02e9735051200542398af91c2a390470c8d63076210a2032c68f299e289c27181cf003e0bea029c00301d6004c02480e3036e015c23b800303ca611421b832901b602ec075885d102e03e4992805300ca2bbc07a843e80cb10dc07a91ba80a70ca400188ef12da16ec33e80f52c490126009803301d6038c0db80030092014c9838da480a7000c983800310da205c07d80931fb20efcc054049802600cc0248053002d017e8ee8fd880a7205c238809301f6602c7ec404981d606dc06d8003002e2174104401381d6000c0718013017e0e7c202805323e22f6c0e481b703961f6c02486190c3a18e49d18003080a036c913829304f60434037805583460d02024c0bf00260e7c07581b701b61014071922701d62074bec8013017e0e7c0db800300a610140b280e301ba0a548c781a317b6199440e83dd00920bea029c013017e0e7c5ed81c9080a03ac0db80db01c6000c42e8c9b244d0126273863100d61cc2009c81d0092072c20580c901d606dc06e801307ba02fc00191b48093032405f803301d606dc06d83410092014c02a8003040255f40d0809307ce069c0b78fd90492199432f87b1077e07fc31887e509ca01a432780bd04820e34807405581d606dc06d8003017e0124100805301920d0401980e30c32024c7ec87b107ce1f94149870b1ed223c4086816f0e6a17042df863880a702fc02480eb036e00cc06d800300a63da41008fd90125014e07581b7017e1f443eb80330092032406d80030402014c41b85670f11014e436970f054a012e3c581ae809320740e480e4807f041415295b28067000c024804b01d606dc01f80dd0065012ea2380fa807f00fc024c00300fd00fe0b5816d17b617a400f801301d606dc06e80d501b6038c001868f0a760fcc350881701f626ec2b5866d0ac200fc10389b100920d4412d84bb04f60eac28f804b0ff2066c42c818b037a17ac25c908120fe41f47948649205d012e447847301da41ca024c00300a500fe0098003021608240cf4033a5860622013c2b302c24a72008c011000a09148358027006500c602280dd0452038a013c06d007e00c4880912b024a3e9c08f8fcd024e3d5c8358d2d002e2b3401391311dae07a442885f30fe900fe8358033800a00ca018c49900aa0124013913100be3f34018804b1f4e00fc0088ed71db2048c895906b0b2212448fd987100ca11240588597104242f435b8855000e17740a1833909d614ec2848223224d019688e90d7062643c202fc04b1f4e045402acf570022014e1498350809741ac0139131093a43c401f90d70626447424883151f99012600883de807f126401f906b002208242d1909a807f126401391310a8e3d5c39580111dae3b648958123023a3e9c7e6906b0d723bfc03385fb03ba02bc0d2803325a61ad435881f32f8900ce0088208804f00cc88082a300923d5c0199101004e046c7e6906b00220a5c3c18641044d009e0199101004e00fc13a82a2807f00fc008800500ae2ada024c0332202012418290f08093012c02490d68097009c0088424809300cc8808307064644742998fcc8067009c0198053031900ce01390f1006609cc02f403f8092009c025803f031a43c2025c25b0022056a01fc03f063a3f32024c03f0092))) (q (ReplayFast.packedGroup 6 0x17c06285f1003e035e2d186b7215204847bf40b180be17c412886b7022e089c058807f002a007c347809d108501fe02f85f100fe035c12886b7003d035e03f801710ba032a03fc05f022e01fc02f80c501b6035c44940db9d5e04846d340d780be17c438480c50b46045c8778a37307a210490280d71f3620bc85480d983d2007206bc05f02423dfc0f486b7003903160628f0a810703b404140bb9e8e02ec87f40cb809e094205ec94100bd023e04780e2817713dc87d40b5a1f608e4885408b8a3e1acc02a408181ca05a404997772aae175a033c29d0ae9016606b8d7100b20e82030c1f904060604c01405f81b6010602b80fd002e2174003c01701ca001c0378021003e019cc0b80750d0a1fbc9998050800f015c0728007001f4cf40494007810201442f1806101f2005c00380dd0d0a2894007970f1cee19a402087dd017a5b7c17a40418116017a007c08100a2003c06e4007800e020402880610372010405180e50cfe005c21b846d2bba01d445b91b9115625840ec951301760394020982126ba03fc03980cb02fe1a1431980de800f0204028806101ca005c003843708da577403a88b9237225849ae8019904a01ca003c061002e020402880072e1e007c007c0750d0a18cc9f386091171001e00b80f900c20394219843101260204028837d000e1f744118019001e0104051878b054a027c29480f720120f6445c88bb00e6256449e86851a7a162c9f2885500aa135c03a810305de467a045c37d2e1e39dc1b2927f003e196411d863309fe06a40818054800f0394030808100a210cc00b88230032003c2188093037203e404580ff016a39dc00f86590c66001c17a40b589b603fa045c1b903be0f5c03a84592b5e41ec0ba96ff0169003e2188093037203e400b87b901ba1a1431982f52dfe05d400380ff07ae0d5c03a4007800e13fcc108055001e01d2040c1971cba0392030c0e50082028c0298037010201840458050810320340dc869b03be19fc03980b526ee5ebc715896112c62494455973680c3018407240418082005c0868687021601bc040805110ba022e07287c3006e269a040c041002e0434343810b00de2174072805700c322040294041821a1a1c2e780170d4203e4411804100a2178c3198325270601846cd808100ea1fe4236836502220bbc786819a81030104028810d002e1a1c085882301f20c9404f863300de182445c81e680df015c0444061821a005c42e80e502d2024a020c017021a17ac020818b10ba024c2f587cd01c9010607d80171046043434385cf0d4203e408a80752e1e11b473b836524fe2d543328669039a01bc8cc83c50352069c06c83d700c215dc2bd80ff0e8a0104171895e80df5c3c236927f1cee0734334866510462d541b286870b9e1a84b00879700de0cfc04582ff00c21d04171804107ae057404080fe822b005c08687ef10ba4ccc072409f80ae027a089c85d01c903ee08680170d0e042c2e780f910ba03943e188a1012603ec088c7f92e1e11b473b836524fe19a40e682713106066cb329198821b015c07ec11304ee022405a80fc8217605c01040a380ae028a012c63709ba60e40124005800a074a082c00502a900de0028036818300140604101800a0a2a03cc00500f103f6002895281a3001406840a5800a029207dc005028d03e600281a281eb00141fc40f3800a0bc2076c005077903ae002898881cb001447b40dd800a06b206dc00504890356002840281a7001418040cf800a3172064c0050a7902fe0028206816b001410240af800a0802051c00519e9027e0028cfa812b0014680408d800a3162044c00516dd021e0028b5a810b001459e408392be0a6407f408184b648544af407f85ca035a037c66708125b7c174403f8542057c01f406d8ff206949f7406ba55a0152033c1fb27e6468401040658c7e2242010c00500ca015c686802100ce2294028406780ce1a14319802100aa05a427f809301fe1144034c4210d0606fc48f93cf125d019e002886f00cb217413b405f87ae03fa010c0570042001446c827680430014010821080a7001466140218042014c02b800500aa2bc4439807b02d2024c4a480752aae30342eb87b90c661a141ce92968043017c414801f000a11bcbc3909903f63acc1ad8753077206ac16680a323361d2cb46802107760f9202fc0050421015602b800519dd014e0029894809f0014104404ba1fa3d1c27a90fa809303841e180e2807f0014434402f800a03b2011c00510d9005600a8246803f0014437401d800a081c1324015875207dc1708015003a1a2c10d401d83ee0b8400a8243042a096200ac227107a082c11097ca8007001410982170005004e00980111fda0af47f8401382ce06ea006c005000700543bb8013000600bc41e883b003a00fc2b6857101b2034c00f8049252a147c042800d004501260018013002a1ddc41e883b007e007c024802f0ada012c1fe81a305fe0dbc076401f82ca17a400f809a809703642b68165029604cc1b3843d013608140f580ed0ada021c00687be809300bc08986a510ba023201fc07f000609dc102813c803b000c00e9117052a007600a883b107a00bc00981650006035c1b3803f052203648ea801d003e0bfc02487450e82020c1268725025601fc1028baa809320f406c801d1076007c17f836f0ae2) (q (ReplayFast.packedGroup 6 0xf5c02f80ff093e0ccc7da80771ef9001eb7380170c3218744ba919c8003000404f8003000e09dc2f18633002e01b40104007800609dc0038eb300121a1c2e080170ff2075c01084711292003431b9175274601b403080310f2e179c87280330689002600182770012005c006c1a50ff2075c010863709ba4b4cb7c806d0cba1c042f382a5293100260018277000e0144759800907ae0264ae986370b8a009400680e5002e1f0c3fc8471129201b410180290292083c0db400d816209da004c00304ee001c7599645007a0f5c048400784ee000c0028017034a015c3fc885d004225e431b8051019e062c3f1806d02fa384a002c09f00030014011800500e6001c40b80030ff2015c02f80010cee50240444007803e001600b80b1000a000c003805f0b52031c072805702d2024c4a48053006e1bc445287b926d2175a003c0b101ca0014020805f00de019406680a10bbe0292002c017014621740728005004205a404997772aae0142002c05f01462174003806f015e3cbc035400380120034001801700ea044c00b80210c6e03e402b81692aae024c2eb85e30d0a3d7c260806900a611bc84c971306fa28940c182a5004d000e0048041000603942198057002e00140408020801b09dc004c00d002201bc02f80f100121f04075400980be03c40ce93e7287222e495780092bb60152008c0b1001b015c072805f00ea01bc0ce93e72aae03c4a1c88b90032175a004c0572b1a52d474b8175012a25f404640038036000c00680e10012076c001801b001a0384386800300b9003600680ab001201041da400d8006006c1f880090082011c1258011102e0032008c0030036038c004804100460a3453781e101e60bb409696ff016a004c2f68050801b44fc1da4003802208fc00d800300120104023881d001a08ac38480c9002a007408793830a6e60f200ec1cd0456032405b866d00521ef200ac3830023006c00180410162012a006c01b018a000e6e880090076010402f801b008e0124001800d0ada15c42b180b3008608bc30f8029007243942cd805500220cec15c80d11da5004633286631d6a3adc27983e2801302c400a80090082004401688188023004440e80090082006c02382cf01c61afc00e875f006a19b200ec0090036038c35f82cf0022011c40e82ac8023002400d801d002200ac0ac401d802a002402088d7001a206200ac0090036011c02c80e08013005c022802f0082006c023881710ba005442187710012007405f82e501790026109870902c20084014804b007e0022025c04f04c901160258045005e006c8778a37021e011c384983d240a004403181c9009a000411a404d808a00bc00d90ef009a012a031c045005e006c8778041003a013635b826480970114017801b21de28dc08780470e1260f4902804100be04bc42781e9015d011600b802f10ba018a017c0411032011400880410036019c02680c900e220ec2b68737043e010c054804b005200bc0614071809a032403380410036011c1f8805d10720f22026c2130022322415581b306d21b24026406780821d92031c01b0082032a02ec0471086205c00b404d808e210c8b682a104620562025c9bb0a5a5f22017c0b1005d011e347804110321a2400d8841019500c602e80b880570384071802b07da02ac01883b4805701c4008802b01ea011c0608016808f00ac003403f8552034a01ac1c9020100ae0388011059e038c07080ab01920274992803500aa011c01584f709ea093c09b804b0fb21f4c8ac80970e4600fc01186b70361012e07180e10156027416793c906be01040ea4047811e537c06b403581c200d40238041032500d60c880e1006a01260208818807f217406a883f01d100d607082cf006a15742e585cd1caa040201ac0e30d1e019a018c145036100ae77782d31dde0b2c86040118022006e0208152802301fc008802b008e15c438386270036039c0f180a9015a224c1b682a100f100ae020802a805b3744006402b80fe017c01584d1014e0d34008802d002e09dc06088d700c500b603f802b01160e8c00886fd00be1344053869d020a012c757904b00aa5be404d81e9021100ae008839300fd0046015807f00220114020821e805700d401f807f002200ac01680bb00aa00c4020805f0b0e01242e5804e8093010440c807e807f00c4020807f0ace206201ac32f00bd00ae03f8011008a01043b2821f0c15004602f832f01c601fc0f891030062010410e90fb214e02ac008838f1fe200ac05d824f0ab200d4374402b808201fc1d1802b07da1afc167803100be1c9c01f825b00fa14d43288055079e568a01fc02b050603fa015c3ed00be00ac03d8054805713ac12e8011214e1bd41f6802b00fe00c402080e3043a43ec05582cf02e620641ca838f010603fc29d961b0b961cfc39e84b50202007c01f92411caa2324024822506fe50ba018c04100be01fc268804d1032087c01893a305e502ce32d80c90165013603f804100be13440538055009a0d3409b404d8082013402f807f09a2029c093834d07d9013602f84d100fe0134025403f807e0362047c04723e6023a06cc01f01af1a3c421407f808201fa004c7090eaa03bc1968009019206d2062c84100b102c642e801680ff017c2f8807f0162031406d811701ae0b9451b826501ba20ec06c83ca81bb) (ReplayFast.packedGroup 2 0x1c02f84bf00e600140df80010006015c044805f08a6002cbca80ff07ae024a002c0b10082039435280010006015c02f8005015e003c0438085086205ec02d8fdb027611b40c5857f0bca06541cc86850c66041cad08738800f00040374005800201bc002805700a60004057805f01e2000c00380a3018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41840 : (runProg 6 (evenMask 217) (s41840,get4 s41840 0) p41840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h56 h60 h64 h76 h78 h87 h92 h94 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41840 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7260 u94 94),(R u1 Z4 1)⟩,⟨(R (R Z824 u76 76) u78 78),(R (R Z4356 u56 56) u120 120),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1509,Z5432,Z1509,Z1509⟩,⟨Z2203,(R Z6197 u94 94),Z2203,Z2203⟩⟩,⟨⟨Z164,Z3328,(R Z7379 u16 16),Z164⟩,⟨(R u92 Z1023 92),Z4692,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5648 u56 56) u120 120),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6402,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z335,Z3589,(R Z7656 u94 94),Z335⟩,⟨(R u23 Z1150 23),Z4884,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z1862 u44 44),Z5774,(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2551 113),Z6702,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3816,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1312,(R (R Z5294 u56 56) u120 120),Z1312,Z1312⟩,⟨Z2006,Z6016,Z2006,Z2006⟩,⟨(R Z2782 u120 120),(R Z6924 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3145 109),(R Z7303 u16 16),(R u65 Z32 65)⟩,⟨Z905,Z4466,Z905,Z905⟩,⟨(R u14 Z1529 14),(R (R Z5477 u56 56) u120 120),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u107 Z2233 107),(R Z6244 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3434,Z7417,(R u1 Z200 1)⟩,⟨(R u23 Z1057 23),Z4768,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5683 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6438,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z365,Z3639,(R Z7774 u94 94),Z365⟩,⟨(R u23 Z1166 23),Z5201,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1887,Z5805,Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R Z6766 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3868,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1341,Z5347,Z1341,Z1341⟩,⟨Z2048,Z6054,Z2048,Z2048⟩,⟨(R (R Z2838 u87 87) u120 120),Z6977,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3198 128),(R Z7327 u16 16),(R u65 Z65 65)⟩,⟨Z936,Z4534,Z936,Z936⟩,⟨(R u23 Z1577 23),Z5596,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2304 45),(R Z6278 u16 16),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3488,Z7470,(R u14 Z256 14)⟩,⟨Z1101,(R (R Z4795 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1771,Z5711,Z1771,Z1771⟩,⟨(R u49 Z2499 49),Z6480,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z388,Z3690,Z388,Z388⟩,⟨Z1238,Z5239,Z1238,Z1238⟩,⟨Z1953,(R (R Z5848 u56 56) u120 120),Z1953,Z1953⟩,⟨(R (R Z2675 u120 120) u124 124),Z6800,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4004,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u92 Z1388 92),Z5368,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2077,Z6094,Z2077,Z2077⟩,⟨(R u60 Z2957 60),(R Z7086 u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3300 128),(R Z7351 u16 16),(R u65 Z117 65)⟩,⟨Z993,Z4596,Z993,Z993⟩,⟨Z1599,Z5617,Z1599,Z1599⟩,⟨(R u109 Z2322 109),Z6332,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3547,Z7572,(R Z295 u78 78)⟩,⟨Z1124,Z4854,Z1124,Z1124⟩,⟨(R u107 Z1819 107),(R (R Z5743 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),Z6602,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z405,Z3758,Z405,Z405⟩,⟨Z1278,Z5263,Z1278,Z1278⟩,⟨Z1976,Z5962,Z1976,Z1976⟩,⟨Z2731,Z6869,Z2731,Z2731⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4240 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),Z5396,(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6140,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2994 u124 124),(R Z7186 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3105,Z7278,(R u65 Z20 65)⟩,⟨(R (R Z829 u76 76) u78 78),Z4423,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R Z1515 u94 94),Z5438,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2216 43),Z6210,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z179,Z3353,(R Z7385 u16 16),Z179⟩,⟨Z1027,Z4704,Z1027,Z1027⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5657,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2358 109),(R Z6414 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z348,Z3602,Z7665,Z348⟩,⟨(R u23 Z1154 23),(R (R Z4894 u56 56) u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1874,(R (R Z5779 u56 56) u120 120),Z1874,Z1874⟩,⟨(R u113 Z2555 113),Z6719,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3842,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨Z2021,Z6032,Z2021,Z2021⟩,⟨(R Z2786 u120 120),Z6933,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3158,(R Z7309 u16 16),(R u1 Z37 1)⟩,⟨Z920,Z4480,Z920,Z920⟩,⟨(R u14 Z1533 14),(R (R Z5495 u56 56) u120 120),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u107 Z2237 107),(R Z6249 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3451,Z7427,(R u65 Z225 65)⟩,⟨Z1078,Z4779,Z1078,Z1078⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5693,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6450,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z375 u16 16),Z3656,(R Z7782 u94 94),(R Z375 u16 16)⟩,⟨Z1201,Z5207,Z1201,Z1201⟩,⟨(R u45 Z1892 45),(R (R Z5812 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R Z6772 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3876,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u92 Z1348 92),Z5352,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2053,(R Z6068 u94 94),Z2053,Z2053⟩,⟨(R u49 Z2908 49),Z7010,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3234 u64 64),(R Z7332 u16 16),(R u65 Z69 65)⟩,⟨Z970,(R (R Z4540 u56 56) u120 120),Z970,Z970⟩,⟨(R u23 Z1581 23),Z5600,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2309 45),(R Z6284 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z263,Z3495,(R Z7492 u94 94),Z263⟩,⟨Z1105,(R (R Z4809 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1776,Z5719,Z1776,Z1776⟩,⟨(R u113 Z2506 113),Z6526,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z392,Z3708,Z392,Z392⟩,⟨(R Z1248 u87 87),Z5245,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1959,(R (R Z5858 u56 56) u120 120),Z1959,Z1959⟩,⟨Z2681,Z6823,Z2681,Z2681⟩⟩,⟨⟨(R u109 Z660 109),Z4020,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1392 92),Z5373,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2084,(R Z6108 u16 16),Z2084,Z2084⟩,⟨(R u60 Z2961 60),(R Z7137 u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 (R Z3313 u124 124) 128),(R (R Z7365 u16 16) u94 94),(R u65 Z127 65)⟩,⟨Z1001,Z4624,Z1001,Z1001⟩,⟨Z1608,(R (R Z5628 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u109 Z2326 109),Z6340,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3559,(R Z7597 u94 94),(R Z299 u78 78)⟩,⟨Z1131,Z4859,Z1131,Z1131⟩,⟨Z1833,(R (R Z5749 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6630,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1284,Z5270,Z1284,Z1284⟩,⟨Z1983,Z5976,Z1983,Z1983⟩,⟨(R Z2756 u56 56),(R Z6885 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z752,Z4252,Z752,Z752⟩,⟨Z1466,Z5402,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6154,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2998 u124 124),(R Z7206 u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3119 45),(R Z7294 u16 16),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4440,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1520,Z5449,Z1520,Z1520⟩,⟨(R u43 Z2224 43),Z6222,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R Z188 u76 76),Z3392,(R Z7393 u16 16),(R Z188 u76 76)⟩,⟨Z1031,(R (R Z4713 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1659,Z5662,Z1659,Z1659⟩,⟨(R Z2381 u78 78),Z6422,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z352 u87 87),Z3616,Z7683,(R Z352 u87 87)⟩,⟨(R u23 Z1158 23),(R (R Z4900 u56 56) u120 120),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1878,Z5788,Z1878,Z1878⟩,⟨Z2575,(R Z6732 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3858,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1326,Z5306,Z1326,Z1326⟩,⟨Z2032,(R Z6038 u16 16),Z2032,Z2032⟩,⟨(R u23 Z2806 23),Z6947,(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3180 u64 64),(R Z7314 u16 16),(R u1 Z41 1)⟩,⟨Z924,Z4496,Z924,Z924⟩,⟨(R u14 Z1538 14),(R (R Z5504 u56 56) u120 120),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u107 Z2241 107),(R Z6261 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3456,(R Z7435 u94 94),(R u65 Z232 65)⟩,⟨Z1093,Z4786,Z1093,Z1093⟩,⟨Z1746,(R (R Z5698 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u128 Z2477 128),(R Z6460 u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z380,Z3674,(R Z7791 u94 94),Z380⟩,⟨(R u23 Z1206 23),Z5214,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 Z1925 109),(R (R Z5828 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z6779,Z2626,Z2626⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z3880,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1360,Z5358,Z1360,Z1360⟩,⟨Z2060,Z6076,Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R Z7054 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3239 128),(R Z7337 u16 16),Z88⟩,⟨(R Z983 u87 87),Z4568,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1585,Z5607,Z1585,Z1585⟩,⟨(R u109 Z2313 109),Z6300,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z276,Z3505,Z7507,Z276⟩,⟨Z1109,(R (R Z4834 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1780,Z5730,Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R Z6574 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z396,Z3716,Z396,Z396⟩,⟨(R (R Z1252 u87 87) u120 120),Z5252,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1966,(R (R Z5865 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R Z6849 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z688 14),Z4192,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1397,Z5381,Z1397,Z1397⟩,⟨Z2093,Z6116,Z2093,Z2093⟩,⟨Z2978,(R Z7173 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z141,Z3317,(R Z7370 u16 16),Z141⟩,⟨(R Z1010 u28 28),Z4644,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1617,Z5637,Z1617,Z1617⟩,⟨(R u45 Z2330 45),Z6360,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3564,(R Z7601 u94 94),(R u23 Z308 23)⟩,⟨Z1140,(R (R Z4864 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1847,Z5759,Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6646,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3771,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,Z5275,Z1293,Z1293⟩,⟨Z1988,Z5984,Z1988,Z1988⟩,⟨Z2768,(R Z6901 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z773,Z4294,Z773,Z773⟩,⟨Z1477,Z5407,Z1477,Z1477⟩,⟨(R Z2177 u44 44),Z6162,(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨(R u43 Z3018 43),(R Z7229 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3137 109),(R Z7299 u16 16),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4454 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u14 Z1525 14),Z5459,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u107 Z2228 107),(R Z6238 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z192 u76 76),Z3399,Z7405,(R Z192 u76 76)⟩,⟨Z1038,(R (R Z4717 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u128 (R u92 Z1669 92) 128),(R (R Z5668 u56 56) u120 120),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6430,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z357,Z3632,(R Z7769 u94 94),Z357⟩,⟨(R u23 Z1162 23),Z5197,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1882,Z5795,Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R Z6748 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z3862,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R Z1333 u28 28),(R (R Z5323 u56 56) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2043,Z6046,Z2043,Z2043⟩,⟨(R Z2834 u120 120),Z6967,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3185 128),(R (R Z7323 u16 16) u94 94),(R u1 Z45 1)⟩,⟨Z931,(R (R Z4500 u56 56) u120 120),Z931,Z931⟩,⟨Z1573,Z5589,Z1573,Z1573⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6270 u16 16),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩⟩,⟨⟨Z244,Z3463,(R Z7455 u94 94),Z244⟩,⟨Z1097,Z4791,Z1097,Z1097⟩,⟨Z1756,(R (R Z5704 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2483,Z6472,Z2483,Z2483⟩⟩,⟨⟨Z384,Z3682,Z384,Z384⟩,⟨Z1213,Z5235,Z1213,Z1213⟩,⟨Z1939,(R (R Z5834 u56 56) u120 120),Z1939,Z1939⟩,⟨(R u60 Z2648 60),Z6788,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3884,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1384 u28 28),Z5364,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2072 u56 56),Z6086,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2946,(R Z7060 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3246 128),(R Z7341 u16 16),(R u1 Z100 1)⟩,⟨(R Z988 u87 87),Z4584,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1589 23),Z5612,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2317 109),(R Z6316 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z286,Z3521,Z7543,Z286⟩,⟨Z1113,Z4844,Z1113,Z1113⟩,⟨(R u43 Z1789 43),Z5737,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R Z6588 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z400,Z3735,Z400,Z400⟩,⟨Z1266,Z5257,Z1266,Z1266⟩,⟨Z1970,Z5903,Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R Z6854 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4236,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u92 Z1444 92),(R (R Z5386 u56 56) u120 120),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R Z2100 u120 120),Z6124,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2990,(R Z7177 u16 16),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3322,(R Z7374 u16 16),(R u12 Z158 12)⟩,⟨Z1019,(R (R Z4678 u56 56) u120 120),Z1019,Z1019⟩,⟨(R Z1623 u87 87),Z5642,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2334 45),Z6374,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z328,Z3572,(R Z7652 u94 94),Z328⟩,⟨(R Z1145 u94 94),Z4870,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1856,Z5767,Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3799,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1304,Z5285,Z1304,Z1304⟩,⟨Z1992,Z6002,Z1992,Z1992⟩,⟨Z2778,(R Z6918 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z811,Z4307,Z811,Z811⟩,⟨Z1503,(R (R Z5413 u56 56) u120 120),Z1503,Z1503⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨(R u107 Z3044 107),Z7246,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z7261 u94 94),(R u1 Z9 1)⟩,⟨(R (R Z825 u76 76) u78 78),Z4366,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1510,Z5434,Z1510,Z1510⟩,⟨Z2204,(R Z6198 u94 94),Z2204,Z2204⟩⟩,⟨⟨Z173,Z3339,(R Z7381 u16 16),Z173⟩,⟨(R u92 Z1024 92),(R (R Z4693 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5649 u56 56) u120 120),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6404,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z341,Z3591,(R Z7657 u94 94),Z341⟩,⟨(R u23 Z1151 23),(R (R Z4885 u56 56) u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1866,(R (R Z5775 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6713,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,⟨Z1313,Z5296,Z1313,Z1313⟩,⟨Z2017,Z6018,Z2017,Z2017⟩,⟨(R Z2783 u120 120),(R Z6926 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3147 109),(R Z7304 u16 16),(R u65 Z34 65)⟩,⟨Z906,Z4467,Z906,Z906⟩,⟨Z1530,(R (R Z5484 u56 56) u120 120),Z1530,Z1530⟩,⟨(R u107 Z2234 107),(R Z6245 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z205 1),Z3436,Z7418,(R u1 Z205 1)⟩,⟨Z1067,Z4771,Z1067,Z1067⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5686,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6440,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z366,Z3641,(R Z7776 u94 94),Z366⟩,⟨(R u23 Z1167 23),Z5203,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1888,Z5806,Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R Z6767 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3873,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1342,(R (R Z5348 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2049,Z6056,Z2049,Z2049⟩,⟨(R Z2839 u87 87),Z6978,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3209 u94 94),(R Z7328 u16 16),(R u65 Z66 65)⟩,⟨(R u23 Z941 23),Z4536,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1578,Z5597,Z1578,Z1578⟩,⟨(R u45 Z2306 45),(R Z6280 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u14 Z258 14),Z3489,Z7474,(R u14 Z258 14)⟩,⟨Z1102,Z4797,Z1102,Z1102⟩,⟨Z1772,(R (R Z5713 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2500 49),Z6484,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z389,Z3691,Z389,Z389⟩,⟨Z1239,Z5241,Z1239,Z1239⟩,⟨Z1955,(R (R Z5849 u56 56) u120 120),Z1955,Z1955⟩,⟨(R (R Z2676 u120 120) u124 124),Z6801,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4010,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1389 92),(R (R Z5369 u56 56) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2079,Z6096,Z2079,Z2079⟩,⟨(R u60 Z2958 60),(R Z7098 u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3306 128),(R (R Z7362 u16 16) u94 94),(R u65 Z118 65)⟩,⟨Z995,Z4600,Z995,Z995⟩,⟨Z1601,(R (R Z5621 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 Z2323 109),Z6334,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z296,Z3553,Z7573,Z296⟩,⟨Z1125,(R (R Z4855 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u107 Z1827 107),Z5745,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),Z6612,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,(R (R Z5264 u56 56) u120 120),Z1279,Z1279⟩,⟨Z1979,(R Z5966 u16 16),Z1979,Z1979⟩,⟨Z2734,Z6870,Z2734,Z2734⟩⟩,⟨⟨(R Z747 u16 16),Z4246,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),Z5398,(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6142,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2995 u124 124),Z7191,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3108 45),Z7281,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4424,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1516 u94 94),(R (R Z5439 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2218 43),Z6214,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z180,Z3357,(R Z7386 u16 16),Z180⟩,⟨Z1028,Z4705,Z1028,Z1028⟩,⟨(R u92 Z1656 92),Z5658,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 Z2360 109),(R Z6416 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3613,Z7669,(R Z349 u87 87)⟩,⟨(R u23 Z1155 23),Z4896,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1875,Z5782,Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R Z6722 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3845,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1317,Z5302,Z1317,Z1317⟩,⟨Z2022,Z6034,Z2022,Z2022⟩,⟨Z2787,Z6934,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3167,(R (R Z7311 u16 16) u94 94),(R u1 Z38 1)⟩,⟨Z921,Z4484,Z921,Z921⟩,⟨Z1534,Z5498,Z1534,Z1534⟩,⟨(R u107 Z2238 107),(R (R Z6257 u16 16) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3452,Z7428,(R u65 Z226 65)⟩,⟨(R Z1089 u87 87),(R (R Z4780 u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1731,(R (R Z5694 u56 56) u120 120),Z1731,Z1731⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6452,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z3660,(R Z7783 u94 94),(R Z377 u16 16)⟩,⟨(R u23 Z1202 23),Z5209,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u45 Z1905 45),(R (R Z5813 u56 56) u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2614 113),(R Z6773 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3877,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u92 Z1349 92),Z5355,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2054,Z6070,Z2054,Z2054⟩,⟨(R u49 Z2911 49),Z7025,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3235 u64 64),(R (R Z7334 u16 16) u94 94),(R u65 Z70 65)⟩,⟨Z971,Z4556,Z971,Z971⟩,⟨Z1582,Z5602,Z1582,Z1582⟩,⟨(R u45 Z2310 45),(R Z6286 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u14 Z264 14),Z3496,Z7493,(R u14 Z264 14)⟩,⟨Z1106,Z4812,Z1106,Z1106⟩,⟨Z1777,(R (R Z5721 u56 56) u120 120),Z1777,Z1777⟩,⟨(R u113 Z2507 113),(R Z6570 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z393,Z3710,Z393,Z393⟩,⟨(R (R Z1249 u87 87) u120 120),Z5246,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1962,(R (R Z5859 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6824,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4034 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1393 92),Z5377,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2086,Z6110,Z2086,Z2086⟩,⟨(R u60 Z2962 60),(R Z7139 u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 (R Z3314 u120 120) 128),(R (R Z7366 u16 16) u94 94),(R u65 Z128 65)⟩,⟨Z1002,Z4628,Z1002,Z1002⟩,⟨Z1610,Z5631,Z1610,Z1610⟩,⟨(R u109 Z2327 109),Z6350,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z300,Z3560,(R Z7598 u94 94),Z300⟩,⟨Z1133,Z4860,Z1133,Z1133⟩,⟨Z1837,Z5752,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6634,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1286,Z5271,Z1286,Z1286⟩,⟨Z1984,Z5978,Z1984,Z1984⟩,⟨(R Z2757 u56 56),Z6889,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z753,Z4291,Z753,Z753⟩,⟨Z1467,Z5403,Z1467,Z1467⟩,⟨Z2155,Z6156,Z2155,Z2155⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7215,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3121 45),(R Z7295 u16 16),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4448,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1521,(R (R Z5450 u56 56) u120 120),Z1521,Z1521⟩,⟨(R (R u43 Z2225 43) u44 44),Z6226,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩⟩,⟨⟨(R Z189 u76 76),Z3393,(R Z7395 u16 16),(R Z189 u76 76)⟩,⟨(R u92 Z1032 92),(R (R Z4714 u56 56) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u128 Z1660 128),Z5663,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨Z2382,Z6424,Z2382,Z2382⟩⟩,⟨⟨Z353,Z3618,(R Z7697 u94 94),Z353⟩,⟨(R u23 Z1159 23),Z4903,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1879,Z5790,Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z6736,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨Z1327,(R (R Z5308 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2035,(R Z6040 u16 16),Z2035,Z2035⟩,⟨(R u23 Z2807 23),Z6954,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3181 u64 64),(R Z7317 u16 16),(R u1 Z42 1)⟩,⟨Z926,(R (R Z4497 u56 56) u120 120),Z926,Z926⟩,⟨(R u14 Z1539 14),(R (R Z5505 u56 56) u120 120),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u107 Z2269 107),(R Z6262 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3458,Z7442,(R u65 Z233 65)⟩,⟨(R Z1094 u87 87),Z4787,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1749,Z5700,Z1749,Z1749⟩,⟨(R u128 Z2478 128),Z6464,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z381,Z3675,(R Z7792 u94 94),Z381⟩,⟨(R u23 Z1207 23),Z5217,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 Z1930 109),Z5830,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z6781,Z2628,Z2628⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3881,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1371,(R (R Z5359 u56 56) u120 120),Z1371,Z1371⟩,⟨Z2062,Z6080,Z2062,Z2062⟩,⟨(R u113 Z2934 113),(R Z7055 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3241 128),(R Z7338 u16 16),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),Z4572,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1586 23),Z5608,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2314 109),Z6302,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z277,Z3506,Z7514,Z277⟩,⟨Z1110,Z4836,Z1110,Z1110⟩,⟨Z1781,Z5733,Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R Z6578 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z397,Z3719,Z397,Z397⟩,⟨(R Z1253 u120 120),Z5253,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1967,Z5868,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R Z6850 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z4208,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1412,Z5383,Z1412,Z1412⟩,⟨(R Z2096 u120 120),Z6118,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2979,(R Z7174 u16 16),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3318,(R Z7371 u16 16),(R u12 Z146 12)⟩,⟨Z1016,Z4648,Z1016,Z1016⟩,⟨(R Z1619 u87 87),Z5638,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2331 45),(R Z6366 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z309,Z3566,(R Z7602 u94 94),Z309⟩,⟨(R Z1142 u94 94),Z4866,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1849,Z5763,Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6658,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3773,Z455,Z455⟩,⟨Z1299,Z5276,Z1299,Z1299⟩,⟨Z1989,(R Z5994 u94 94),Z1989,Z1989⟩,⟨Z2769,(R Z6908 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z774,Z4295,Z774,Z774⟩,⟨Z1489,(R (R Z5408 u56 56) u120 120),Z1489,Z1489⟩,⟨(R Z2178 u44 44),(R Z6170 u16 16),(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R u107 Z3037 107),Z7230,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 Z3139 109),(R Z7300 u16 16),(R u65 Z29 65)⟩,⟨Z883,(R (R Z4456 u56 56) u120 120),Z883,Z883⟩,⟨Z1526,(R (R Z5460 u56 56) u120 120),Z1526,Z1526⟩,⟨(R u107 Z2229 107),(R Z6240 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z193 u76 76),Z3401,Z7406,(R Z193 u76 76)⟩,⟨Z1042,(R (R Z4718 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u128 (R u92 Z1670 92) 128),Z5671,(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6432,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z359,Z3633,(R Z7770 u94 94),Z359⟩,⟨(R u23 Z1163 23),Z5198,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1884,Z5797,Z1884,Z1884⟩,⟨(R u49 Z2587 49),(R Z6755 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3863,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u92 Z1335 92),Z5341,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6973 u94 94),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3186 128),(R Z7324 u16 16),(R u65 Z62 65)⟩,⟨Z932,Z4508,Z932,Z932⟩,⟨(R u23 Z1574 23),Z5590,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2299 45),(R Z6274 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z247,Z3464,(R Z7456 u94 94),Z247⟩,⟨Z1098,Z4792,Z1098,Z1098⟩,⟨Z1768,Z5707,Z1768,Z1768⟩,⟨(R u49 Z2491 49),Z6474,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z385,Z3683,Z385,Z385⟩,⟨Z1215,Z5236,Z1215,Z1215⟩,⟨Z1943,(R (R Z5839 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2651 u56 56),Z6789,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z3885,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1385 u28 28),Z5365,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2074 u56 56),Z6088,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u60 Z2947 60),(R Z7062 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3263,(R (R Z7344 u16 16) u94 94),(R u1 Z104 1)⟩,⟨Z989,Z4586,Z989,Z989⟩,⟨(R u23 Z1590 23),(R (R Z5613 u56 56) u120 120),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2319 109),Z6318,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z289,Z3522,Z7552,Z289⟩,⟨Z1114,(R (R Z4845 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1807,(R (R Z5739 u56 56) u120 120),Z1807,Z1807⟩,⟨(R u113 Z2515 113),(R Z6589 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z401,Z3739,Z401,Z401⟩,⟨Z1267,Z5258,Z1267,Z1267⟩,⟨Z1972,Z5956,Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z6857,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z696 14),(R (R Z4237 u56 56) u120 120),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u92 Z1450 92),Z5392,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R Z2101 u120 120),Z6126,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2991,(R (R Z7179 u16 16) u94 94),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3324,(R Z7375 u16 16),(R u12 Z159 12)⟩,⟨(R u92 Z1020 92),(R (R Z4679 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1625,(R (R Z5643 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u45 Z2335 45),Z6390,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z330,Z3574,(R Z7653 u94 94),Z330⟩,⟨(R Z1146 u94 94),(R (R Z4872 u56 56) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1858 u44 44),(R (R Z5770 u56 56) u120 120),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u49 Z2532 49),Z6690,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3800,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1305,Z5287,Z1305,Z1305⟩,⟨Z1993,Z6006,Z1993,Z1993⟩,⟨Z2779,(R Z6919 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z812,Z4326,Z812,Z812⟩,⟨Z1504,(R (R Z5414 u56 56) u120 120),Z1504,Z1504⟩,⟨Z2197,Z6184,Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R Z7257 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R Z7263 u94 94),(R u1 Z18 1)⟩,⟨(R (R Z826 u76 76) u78 78),Z4421,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R Z1513 u94 94),Z5435,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2205,Z6202,Z2205,Z2205⟩⟩,⟨⟨Z174,Z3351,(R Z7383 u16 16),Z174⟩,⟨Z1025,(R (R Z4694 u56 56) u120 120),Z1025,Z1025⟩,⟨(R (R Z1649 u16 16) u64 64),Z5652,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z6406,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z344,Z3598,(R Z7658 u94 94),Z344⟩,⟨(R u23 Z1152 23),Z4887,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1867,Z5777,Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z6715 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z505,Z3823,Z505,Z505⟩,⟨Z1314,Z5298,Z1314,Z1314⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨(R Z2784 u120 120),(R Z6928 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3150 109),(R Z7305 u16 16),Z35⟩,⟨Z907,Z4468,Z907,Z907⟩,⟨(R u14 Z1531 14),Z5487,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u107 Z2235 107),(R Z6246 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3437,Z7419,(R u1 Z206 1)⟩,⟨Z1076,Z4773,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5689 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z6442,Z2435,Z2435⟩⟩,⟨⟨Z369,Z3649,(R Z7777 u94 94),Z369⟩,⟨(R u23 Z1168 23),(R (R Z5204 u56 56) u120 120),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1889,(R (R Z5807 u56 56) u120 120),Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3874,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1343,Z5350,Z1343,Z1343⟩,⟨Z2050,Z6060,Z2050,Z2050⟩,⟨Z2893,(R Z7003 u94 94),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3211,(R Z7329 u16 16),(R u65 Z67 65)⟩,⟨(R u23 Z954 23),(R (R Z4537 u56 56) u120 120),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1579,Z5598,Z1579,Z1579⟩,⟨(R u45 Z2307 45),(R Z6281 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3491,Z7475,(R u14 Z261 14)⟩,⟨Z1103,Z4798,Z1103,Z1103⟩,⟨Z1774,Z5715,Z1774,Z1774⟩,⟨(R u49 Z2502 49),Z6486,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z390,Z3694,Z390,Z390⟩,⟨Z1241,Z5242,Z1241,Z1241⟩,⟨Z1956,(R (R Z5853 u56 56) u120 120),Z1956,Z1956⟩,⟨(R (R Z2679 u120 120) u124 124),Z6812,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4012,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1390 92),Z5371,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2080,Z6102,Z2080,Z2080⟩,⟨(R u60 Z2959 60),(R Z7109 u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R Z7363 u16 16) u94 94),(R u65 Z125 65)⟩,⟨Z996,(R (R Z4608 u56 56) u120 120),Z996,Z996⟩,⟨Z1602,Z5623,Z1602,Z1602⟩,⟨(R u109 Z2324 109),Z6336,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3555,Z7574,(R Z297 u78 78)⟩,⟨Z1127,Z4857,Z1127,Z1127⟩,⟨(R u107 Z1828 107),Z5746,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z6618,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3760,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1281,Z5266,Z1281,Z1281⟩,⟨Z1981,(R Z5968 u16 16),Z1981,Z1981⟩,⟨Z2742,Z6871,Z2742,Z2742⟩⟩,⟨⟨(R Z748 u16 16),Z4248,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R Z5399 u56 56) u120 120),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6144,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2996 u124 124),(R Z7193 u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3115 45),Z7285,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4426,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1517 u94 94),Z5441,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2222 43),Z6218,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z183,Z3359,(R Z7389 u16 16),Z183⟩,⟨(R u92 Z1029 92),Z4707,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u92 Z1657 92),(R (R Z5659 u56 56) u120 120),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u109 Z2361 109),Z6418,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3614,Z7674,(R Z350 u87 87)⟩,⟨(R u23 Z1156 23),Z4897,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1876,(R (R Z5784 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z6725,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3847,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1324,(R (R Z5303 u56 56) u120 120),Z1324,Z1324⟩,⟨Z2026,Z6036,Z2026,Z2026⟩,⟨(R u23 Z2803 23),(R Z6937 u94 94),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3176,(R Z7312 u16 16),(R u1 Z39 1)⟩,⟨Z922,Z4492,Z922,Z922⟩,⟨(R u14 Z1535 14),(R (R Z5499 u56 56) u120 120),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u107 Z2239 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3454,Z7429,(R u65 Z227 65)⟩,⟨(R Z1090 u87 87),Z4782,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1742,Z5696,Z1742,Z1742⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6457 u94 94),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z3671,(R Z7785 u94 94),(R Z378 u16 16)⟩,⟨(R u23 Z1203 23),Z5210,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 Z1918 109),(R (R Z5819 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),(R Z6774 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3878,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1353,Z5356,Z1353,Z1353⟩,⟨Z2056,Z6072,Z2056,Z2056⟩,⟨(R u113 Z2921 113),Z7032,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3236 u64 64),(R Z7335 u16 16),(R u65 Z71 65)⟩,⟨Z972,Z4560,Z972,Z972⟩,⟨(R u23 Z1583 23),Z5603,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2311 45),Z6296,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3498,(R Z7503 u94 94),(R u14 Z267 14)⟩,⟨Z1107,Z4830,Z1107,Z1107⟩,⟨Z1778,Z5727,Z1778,Z1778⟩,⟨(R u113 Z2508 113),(R Z6572 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z394,Z3713,Z394,Z394⟩,⟨(R (R Z1250 u87 87) u120 120),Z5247,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1964,Z5862,Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z6825,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4036 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1394 92),(R (R Z5378 u56 56) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2088,Z6112,Z2088,Z2088⟩,⟨Z2965,(R Z7141 u94 94),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R (R Z7367 u16 16) u94 94),(R u65 Z130 65)⟩,⟨Z1005,Z4632,Z1005,Z1005⟩,⟨Z1611,Z5632,Z1611,Z1611⟩,⟨(R u109 Z2328 109),Z6352,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u23 Z303 23),Z3561,(R Z7599 u94 94),(R u23 Z303 23)⟩,⟨Z1134,Z4861,Z1134,Z1134⟩,⟨Z1840,Z5756,Z1840,Z1840⟩,⟨(R u49 Z2525 49),Z6638,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,Z5272,Z1287,Z1287⟩,⟨Z1985,Z5980,Z1985,Z1985⟩,⟨Z2759,(R Z6892 u94 94),Z2759,Z2759⟩⟩,⟨⟨Z758,Z4292,Z758,Z758⟩,⟨Z1468,(R (R Z5404 u56 56) u120 120),Z1468,Z1468⟩,⟨Z2175,Z6158,Z2175,Z2175⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7218 u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3125 45),(R Z7296 u16 16),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u14 Z1522 14),Z5453,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u107 Z2226 107),(R Z6234 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z190,Z3394,Z7399,Z190⟩,⟨(R u92 Z1033 92),(R (R Z4715 u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u128 Z1661 128),Z5666,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6426,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z354,Z3619,(R Z7701 u94 94),Z354⟩,⟨(R u23 Z1160 23),Z5195,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1880,Z5791,Z1880,Z1880⟩,⟨(R u49 Z2577 49),(R Z6739 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z3860,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R Z1328 u28 28),(R (R Z5309 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2038,Z6042,Z2038,Z2038⟩,⟨Z2827,Z6959,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3182 u64 64),(R Z7320 u16 16),(R u1 Z43 1)⟩,⟨Z927,(R (R Z4498 u56 56) u120 120),Z927,Z927⟩,⟨Z1541,Z5508,Z1541,Z1541⟩,⟨(R u107 Z2270 107),(R Z6264 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3460,(R Z7453 u94 94),(R u65 Z237 65)⟩,⟨Z1095,Z4788,Z1095,Z1095⟩,⟨Z1754,Z5701,Z1754,Z1754⟩,⟨(R u128 Z2480 128),Z6466,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z382,Z3679,Z7818,Z382⟩,⟨(R u23 Z1209 23),(R (R Z5218 u56 56) u120 120),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 Z1931 109),Z5831,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2636 60),(R Z6784 u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3882,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1382 u28 28),Z5361,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2064,Z6082,Z2064,Z2064⟩,⟨(R u113 Z2937 113),(R Z7056 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3242 128),(R Z7339 u16 16),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),(R (R Z4574 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1587 23),Z5609,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2315 109),Z6304,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z283,Z3510,(R Z7531 u94 94),Z283⟩,⟨Z1111,Z4837,Z1111,Z1111⟩,⟨Z1782,(R (R Z5734 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R Z6582 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z398,Z3722,Z398,Z398⟩,⟨Z1254,(R (R Z5254 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1968,(R (R Z5871 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R Z6851 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4224,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u92 Z1440 92),Z5384,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2098 u120 120),Z6120,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2982,(R Z7175 u16 16),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3320,(R Z7372 u16 16),(R u12 Z150 12)⟩,⟨(R u92 Z1017 92),(R (R Z4660 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1620 u87 87),(R (R Z5639 u56 56) u120 120),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2332 45),(R Z6368 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3569,(R Z7603 u94 94),(R u23 Z310 23)⟩,⟨(R Z1143 u94 94),Z4867,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1850,(R (R Z5764 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6674,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,⟨Z1301,Z5280,Z1301,Z1301⟩,⟨Z1990,Z5998,Z1990,Z1990⟩,⟨Z2770,Z6911,Z2770,Z2770⟩⟩,⟨⟨Z775,Z4296,Z775,Z775⟩,⟨Z1490,Z5410,Z1490,Z1490⟩,⟨(R Z2179 u44 44),Z6174,(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨(R u107 Z3041 107),Z7234,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 Z3141 109),(R Z7301 u16 16),(R u65 Z30 65)⟩,⟨Z894,Z4464,Z894,Z894⟩,⟨(R u14 Z1527 14),Z5463,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u107 Z2230 107),(R Z6241 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z194,Z3432,Z7411,Z194⟩,⟨(R u23 Z1044 23),(R (R Z4720 u56 56) u120 120),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u128 Z1671 128),Z5674,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6434,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z360,Z3635,(R Z7772 u94 94),Z360⟩,⟨(R u23 Z1164 23),Z5199,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1885,(R (R Z5798 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2588 49),Z6758,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3864,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1336 92),Z5343,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,⟨(R (R Z2836 u87 87) u120 120),Z6974,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3195 128),(R Z7325 u16 16),(R u65 Z63 65)⟩,⟨Z933,Z4512,Z933,Z933⟩,⟨Z1575,Z5593,Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R Z6276 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3465,(R Z7457 u94 94),(R u14 Z249 14)⟩,⟨Z1099,Z4793,Z1099,Z1099⟩,⟨Z1769,Z5708,Z1769,Z1769⟩,⟨(R u49 Z2492 49),Z6476,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z386,Z3684,Z386,Z386⟩,⟨Z1218,Z5237,Z1218,Z1218⟩,⟨Z1946,Z5842,Z1946,Z1946⟩,⟨Z2664,Z6794,Z2664,Z2664⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z3886,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1386,Z5366,Z1386,Z1386⟩,⟨(R Z2075 u56 56),Z6090,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u60 Z2949 60),(R Z7063 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3293 128),(R Z7345 u16 16),(R u65 Z115 65)⟩,⟨Z990,Z4588,Z990,Z990⟩,⟨Z1591,Z5615,Z1591,Z1591⟩,⟨(R u109 Z2320 109),Z6320,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z292,Z3536,(R Z7569 u94 94),Z292⟩,⟨Z1115,Z4847,Z1115,Z1115⟩,⟨(R u107 Z1815 107),Z5741,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R Z6590 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z402,Z3741,Z402,Z402⟩,⟨Z1275,Z5261,Z1275,Z1275⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨(R u113 Z2725 113),Z6863,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R (R Z4238 u56 56) u120 120),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R Z5393 u56 56) u120 120),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨Z2102,(R Z6134 u94 94),Z2102,Z2102⟩,⟨Z2992,(R Z7180 u16 16),Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z160,Z3325,(R Z7377 u16 16),Z160⟩,⟨Z1021,(R (R Z4680 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1627,Z5645,Z1627,Z1627⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6392,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z331,Z3575,(R Z7654 u94 94),Z331⟩,⟨(R Z1147 u94 94),Z4876,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1859 u44 44),Z5772,(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u113 Z2549 113),Z6694,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3810,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1306,(R (R Z5288 u56 56) u120 120),Z1306,Z1306⟩,⟨Z1994,Z6008,Z1994,Z1994⟩,⟨Z2780,(R Z6920 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z813,Z4349,Z813,Z813⟩,⟨Z1506,Z5417,Z1506,Z1506⟩,⟨Z2201,Z6186,Z2201,Z2201⟩,⟨(R Z3047 u124 124),(R Z7258 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),Z7276,(R u65 Z19 65)⟩,⟨(R Z827 u78 78),Z4422,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1514 u94 94),Z5436,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2206,Z6206,Z2206,Z2206⟩⟩,⟨⟨Z177,Z3352,(R Z7384 u16 16),Z177⟩,⟨(R u92 Z1026 92),(R (R Z4696 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5653,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6413 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3601,Z7661,(R Z347 u87 87)⟩,⟨(R u23 Z1153 23),(R (R Z4890 u56 56) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1869,Z5778,Z1869,Z1869⟩,⟨(R u113 Z2554 113),Z6717,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3830,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1315,(R (R Z5299 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2020,Z6022,Z2020,Z2020⟩,⟨Z2785,(R Z6929 u16 16),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3151 109),(R Z7308 u16 16),(R u1 Z36 1)⟩,⟨Z908,Z4476,Z908,Z908⟩,⟨Z1532,(R (R Z5490 u56 56) u120 120),Z1532,Z1532⟩,⟨(R u107 Z2236 107),(R Z6248 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3439,(R Z7425 u94 94),(R u65 Z221 65)⟩,⟨Z1077,Z4774,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5692,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6444,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z372,Z3654,(R Z7778 u94 94),Z372⟩,⟨(R u23 Z1173 23),Z5206,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1890,Z5810,Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z6771 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3875,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1347 92),Z5351,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2051,(R Z6066 u94 94),Z2051,Z2051⟩,⟨(R u49 Z2902 49),(R Z7005 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3232 u64 64),(R Z7330 u16 16),(R u65 Z68 65)⟩,⟨Z960,(R (R Z4538 u56 56) u120 120),Z960,Z960⟩,⟨(R u23 Z1580 23),Z5599,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2308 45),(R Z6282 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3493,Z7479,(R u14 Z262 14)⟩,⟨Z1104,Z4808,Z1104,Z1104⟩,⟨Z1775,Z5716,Z1775,Z1775⟩,⟨(R u49 Z2505 49),(R Z6498 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z391,Z3707,Z391,Z391⟩,⟨Z1244,(R (R Z5243 u56 56) u120 120),Z1244,Z1244⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6820 u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4016,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1391 92),Z5372,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2082,(R Z6106 u16 16),Z2082,Z2082⟩,⟨(R u60 Z2960 60),Z7112,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R (R Z7364 u16 16) u94 94),(R u65 Z126 65)⟩,⟨Z999,Z4616,Z999,Z999⟩,⟨Z1604,Z5624,Z1604,Z1604⟩,⟨(R u109 Z2325 109),Z6338,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3557,Z7576,(R Z298 u78 78)⟩,⟨Z1128,Z4858,Z1128,Z1128⟩,⟨(R u107 Z1830 107),(R (R Z5748 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,Z6620,Z2522,Z2522⟩⟩,⟨⟨Z429,Z3761,Z429,Z429⟩,⟨Z1283,Z5267,Z1283,Z1283⟩,⟨Z1982,Z5972,Z1982,Z1982⟩,⟨Z2754,Z6872,Z2754,Z2754⟩⟩,⟨⟨(R Z749 u16 16),Z4249,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),Z5401,(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6148,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2997,Z7200,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3117 45),(R Z7293 u16 16),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4432,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1518,Z5442,Z1518,Z1518⟩,⟨(R u43 Z2223 43),Z6220,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z186,Z3378,(R Z7392 u16 16),Z186⟩,⟨(R u92 Z1030 92),Z4708,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5661,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u109 Z2363 109),Z6420,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3615,Z7678,(R Z351 u87 87)⟩,⟨(R u23 Z1157 23),(R (R Z4899 u56 56) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1877,(R (R Z5785 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z6726,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3854,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1325,Z5305,Z1325,Z1325⟩,⟨Z2028,(R Z6037 u16 16),Z2028,Z2028⟩,⟨(R u23 Z2805 23),Z6942,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3179 u64 64),(R Z7313 u16 16),(R u1 Z40 1)⟩,⟨Z923,Z4494,Z923,Z923⟩,⟨(R u14 Z1536 14),Z5502,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u107 Z2240 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3455,Z7430,(R u65 Z231 65)⟩,⟨(R Z1091 u87 87),Z4783,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1743,Z5697,Z1743,Z1743⟩,⟨Z2474,(R Z6458 u94 94),Z2474,Z2474⟩⟩,⟨⟨(R Z379 u16 16),Z3672,(R Z7787 u94 94),(R Z379 u16 16)⟩,⟨(R u23 Z1204 23),Z5211,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 Z1924 109),(R (R Z5824 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R Z6776 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3879,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1358 u94 94),Z5357,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2058,Z6074,Z2058,Z2058⟩,⟨(R u113 Z2924 113),(R Z7053 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z87,Z3237,(R Z7336 u16 16),Z87⟩,⟨Z982,Z4566,Z982,Z982⟩,⟨Z1584,(R (R Z5604 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u45 Z2312 45),Z6298,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z270,Z3500,Z7504,Z270⟩,⟨Z1108,Z4833,Z1108,Z1108⟩,⟨Z1779,(R (R Z5728 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R Z6573 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z395,Z3715,Z395,Z395⟩,⟨(R (R Z1251 u87 87) u120 120),Z5248,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1965,(R (R Z5864 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z665 u78 78),Z4044,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1395 92),Z5380,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2090,Z6114,Z2090,Z2090⟩,⟨Z2971,(R Z7142 u94 94),Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z139,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z7368 u16 16) u94 94),Z139⟩,⟨Z1008,(R (R Z4636 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1614,(R (R Z5634 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2329,Z6356,Z2329,Z2329⟩⟩,⟨⟨(R u23 Z306 23),Z3563,(R Z7600 u94 94),(R u23 Z306 23)⟩,⟨Z1137,Z4863,Z1137,Z1137⟩,⟨Z1841,(R (R Z5757 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2526 49),Z6640,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,(R (R Z5273 u56 56) u120 120),Z1292,Z1292⟩,⟨Z1986,Z5982,Z1986,Z1986⟩,⟨(R Z2760 u56 56),Z6895,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z772,Z4293,Z772,Z772⟩,⟨Z1471,Z5406,Z1471,Z1471⟩,⟨(R Z2176 u44 44),Z6160,(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7223,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3134 109),(R (R Z7298 u16 16) u94 94),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4453 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1523,Z5458,Z1523,Z1523⟩,⟨(R u107 Z2227 107),(R Z6236 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R Z191 u76 76),Z3395,(R Z7402 u94 94),(R Z191 u76 76)⟩,⟨(R u92 Z1035 92),(R (R Z4716 u56 56) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u92 Z1668 92),Z5667,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6428,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z356,Z3620,(R Z7703 u94 94),Z356⟩,⟨(R u23 Z1161 23),Z5196,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1881,(R (R Z5792 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u49 Z2578 49),Z6742,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3861,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1330 u28 28),Z5312,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2041,Z6044,Z2041,Z2041⟩,⟨Z2830,(R Z6962 u94 94),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3184 u64 64),(R Z7321 u16 16),(R u1 Z44 1)⟩,⟨Z930,(R (R Z4499 u56 56) u120 120),Z930,Z930⟩,⟨Z1572,Z5587,Z1572,Z1572⟩,⟨(R u107 Z2273 107),(R Z6266 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3462,(R Z7454 u94 94),(R u65 Z239 65)⟩,⟨Z1096,Z4789,Z1096,Z1096⟩,⟨Z1755,(R (R Z5703 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u128 Z2481 128),Z6470,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z383,Z3680,Z383,Z383⟩,⟨Z1212,Z5221,Z1212,Z1212⟩,⟨(R u109 Z1936 109),(R (R Z5833 u56 56) u120 120),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z2637 60),Z6787,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨(R Z1383 u28 28),Z5362,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2067,Z6084,Z2067,Z2067⟩,⟨Z2942,(R (R Z7059 u16 16) u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3244 128),(R Z7340 u16 16),(R u1 Z92 1)⟩,⟨Z986,(R (R Z4576 u56 56) u120 120),Z986,Z986⟩,⟨Z1588,Z5611,Z1588,Z1588⟩,⟨(R u109 Z2316 109),(R Z6314 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z285,Z3517,(R Z7535 u94 94),Z285⟩,⟨Z1112,Z4838,Z1112,Z1112⟩,⟨Z1784,Z5736,Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R Z6586 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z399,Z3733,Z399,Z399⟩,⟨Z1255,Z5256,Z1255,Z1255⟩,⟨Z1969,Z5882,Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z6852 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4233,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u92 Z1441 92),Z5385,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R Z2099 u120 120),Z6122,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2989,(R Z7176 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3321,(R Z7373 u16 16),(R u12 Z152 12)⟩,⟨Z1018,(R (R Z4677 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1622 u87 87),Z5641,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6372,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u23 Z320 23),Z3570,Z7628,(R u23 Z320 23)⟩,⟨Z1144,Z4868,Z1144,Z1144⟩,⟨Z1853,Z5766,Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3794,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1302,(R (R Z5281 u56 56) u120 120),Z1302,Z1302⟩,⟨Z1991,Z6000,Z1991,Z1991⟩,⟨Z2777,(R Z6917 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z776,(R (R Z4300 u56 56) u120 120),Z776,Z776⟩,⟨Z1491,Z5411,Z1491,Z1491⟩,⟨Z2195,Z6178,Z2195,Z2195⟩,⟨(R u107 Z3042 107),(R Z7239 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u109 Z3143 109),(R Z7302 u16 16),(R u65 Z31 65)⟩,⟨Z904,Z4465,Z904,Z904⟩,⟨Z1528,(R (R Z5469 u56 56) u120 120),Z1528,Z1528⟩,⟨(R u107 Z2232 107),(R Z6242 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3433,(R Z7414 u94 94),(R u1 Z195 1)⟩,⟨(R u23 Z1056 23),Z4732,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1678,(R (R Z5676 u56 56) u120 120),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6436,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z363,Z3637,(R Z7773 u94 94),Z363⟩,⟨(R u23 Z1165 23),Z5200,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1886,(R (R Z5803 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2591 49),(R Z6764 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3866,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1337 92),Z5346,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2047,Z6052,Z2047,Z2047⟩,⟨(R (R Z2837 u87 87) u120 120),Z6976,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3196 128),(R Z7326 u16 16),(R u65 Z64 65)⟩,⟨Z934,Z4516,Z934,Z934⟩,⟨Z1576,(R (R Z5594 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2301 45),(R Z6277 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3467,(R Z7459 u94 94),(R u14 Z255 14)⟩,⟨Z1100,Z4794,Z1100,Z1100⟩,⟨Z1770,Z5709,Z1770,Z1770⟩,⟨(R u49 Z2496 49),Z6478,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z387,Z3688,Z387,Z387⟩,⟨(R Z1227 u56 56),Z5238,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1950,(R (R Z5843 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2670,(R Z6797 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3942,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1387 92),Z5367,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2076,Z6092,Z2076,Z2076⟩,⟨(R u60 Z2950 60),(R Z7065 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3294 128),(R Z7348 u16 16),(R u65 Z116 65)⟩,⟨Z992,Z4592,Z992,Z992⟩,⟨(R u23 Z1592 23),Z5616,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2321 109),Z6330,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3546,Z7571,(R Z294 u78 78)⟩,⟨Z1122,Z4849,Z1122,Z1122⟩,⟨(R u107 Z1818 107),Z5742,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),(R Z6594 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z403,Z3756,Z403,Z403⟩,⟨Z1276,Z5262,Z1276,Z1276⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z6867,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z724,(R (R Z4239 u56 56) u120 120),Z724,Z724⟩,⟨(R (R u92 Z1461 92) u124 124),Z5395,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6138,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2993 u124 124),(R Z7184 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3327,(R Z7378 u16 16),(R u12 Z161 12)⟩,⟨Z1022,Z4688,Z1022,Z1022⟩,⟨(R (R Z1646 u16 16) u28 28),Z5646,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 Z2337 45),Z6394,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z333,Z3578,(R Z7655 u94 94),Z333⟩,⟨(R u23 Z1149 23),(R (R Z4879 u56 56) u120 120),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z1861 u44 44),Z5773,(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨(R u113 Z2550 113),Z6696,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3813,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1307,Z5290,Z1307,Z1307⟩,⟨Z1995,Z6012,Z1995,Z1995⟩,⟨(R Z2781 u120 120),(R (R Z6923 u16 16) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z823,Z4351,Z823,Z823⟩,⟨Z1507,Z5431,Z1507,Z1507⟩,⟨Z2202,Z6190,Z2202,Z2202⟩,⟨(R u60 Z3054 60),(R Z7259 u94 94),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41840 ok41840)
