import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 7674701312056231444522) (lf 57349)) (node (lf 57727112241189) (lf 102261024309283) (lf 57727112241189) (lf 57727112241189)) (node (lf 1597507) (lf 1144001175226794014) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1044951123838697520) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111943) (lf 3342661) (lf 130855037943876) (lf 110512261111943)) (node (lf 59926672416805) (lf 756691608480841758) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 7822284270745919422504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 8707691939896383438856) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403111059) (lf 13086605347) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 927851484065415240) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 927853678659469358) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341966) (lf 882809985133166604) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12550627475) (lf 878304192522305566) (lf 12550627475) (lf 12550627475)) (node (lf 864792845495894168) (lf 7379517368183718068248) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777753) (lf 8855365002464456196160) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 7010528450110397169700) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3473695) (lf 127555160834096) (lf 1335443)) (node (lf 57728185999369) (lf 105564055797824) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 7527136360068471586846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 15571083368) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3490139) (lf 8560226103384309628990) (lf 1138699)) (node (lf 61026184060971) (lf 900812294115098664) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 6863008545114027376684) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 8781695088973470040072) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 107214867136570) (lf 1237015) (lf 1237015)) (node (lf 7852154917) (lf 1144030863249358932) (lf 7852154917) (lf 7852154917)) (node (lf 8855378520966094717072) (lf 7600923349557583544374) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488242360368) (lf 8707655914397899292686) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302681) (lf 107213658374184) (lf 1302681) (lf 1302681)) (node (lf 1126004372998013082) (lf 7600923333064909127704) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007691) (lf 1080973869248675912) (lf 1007691) (lf 1007691)) (node (lf 1007731) (lf 130852890460196) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 101167015591986) (lf 13221568645)) (node (lf 128104447385737) (lf 1144026468625399884) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 8855364983772758523934) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 6124958618387998687240) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 1144008873016803372) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472097464516) (lf 927836087681400876) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 936838887815544844) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330428896601853558792) (lf 131954482741360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 6346436649659320827928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 7527136375461634375738) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175145137) (lf 90169885884436) (lf 16175145137) (lf 16175145137))) (node (node (lf 1368227) (lf 100066497314862) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 7822347312344609701912) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 1004407179635572744) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 7010564480006927826982) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 8560145035292481929272) (lf 13356032135)) (node (lf 102815948431499) (lf 139651063988320) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 819747494782418984) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 7010510420318724866056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 3375485) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 91882494649641645491191848) (lf 1080963975791640630) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 131405532717255) (lf 102261024309294) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438291535) (lf 11945787404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416393353) (lf 918841536568459288) (lf 12416393353) (lf 12416393353)) (node (lf 9076653868811560468630) (lf 7527046284777389129752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 9371900854828492554298) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662549) (lf 104463537258516) (lf 16443662549) (lf 16443662549))) (node (node (lf 88859811120685952419553314) (lf 918841538581725238) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 8855193846986918133790) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1044951123033391140) (lf 778271) (lf 778271)) (node (lf 2089153) (lf 8707908129171172032550) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 8781532978078582079530) (lf 1106053)) (node (lf 31338833174537) (lf 1080966176089964602) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 7822239229252087496734) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 14161477688) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 3457359) (lf 130855843250256) (lf 92919001325701)) (node (lf 97318390292645) (lf 837756401773658142) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 7600959370658021179432) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 127552476479496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 83572547936280) (lf 1220629) (lf 1220629)) (node (lf 133603213631667) (lf 1144024266179592264) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396716465226540220488) (lf 113256140750894) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946257) (lf 6125057700878335901710) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14765211796) (lf 918841536971112478) (lf 14765211796) (lf 14765211796)) (node (lf 11585104751532957909034) (lf 819738701508034584) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288969) (lf 9371900858127027437632) (lf 6510288969) (lf 6510288969)) (node (lf 2023609) (lf 6789203550022498926628) (lf 2023609) (lf 2023609)))) (node (node (node (lf 872488965) (lf 3195173) (lf 7231979457584931782704) (lf 872488965)) (node (lf 128104447402149) (lf 1144019869408149568) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377215173) (lf 8855301933377975222302) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 15973736558) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 3440993) (lf 8781713133058793504830) (lf 10403045515)) (node (lf 34637904994319) (lf 92368641196072) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 9371765739143089799212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 9529573388) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 109960827043907) (lf 10268893331) (lf 10268893331)) (node (lf 7852204053) (lf 6198817661073102192664) (lf 7852204053) (lf 7852204053)) (node (lf 696403) (lf 9371810780636921724982) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 8707691943194918322190) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12953313433) (lf 92369916264488) (lf 12953313433) (lf 12953313433)) (node (lf 35738356244535) (lf 9371810764144247308312) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 9371900864724097204300) (lf 1827037) (lf 1827037)) (node (lf 17114816747) (lf 8707718976887310499876) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1105927) (lf 3178801) (lf 114361155321906) (lf 1105927)) (node (lf 6789194545579406164104) (lf 116554675683363) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503777927) (lf 1080950779504492574) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 3342701) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 109960827043886) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 1080958476085887020) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 828753594659684364) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573028832560988168) (lf 734173610880778264) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015777091751) (lf 7084306412609045069848) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 8855301948771138011194) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 6789167512429386874900) (lf 1990771) (lf 1990771))) (node (node (lf 3020234789) (lf 107215269134382) (lf 3020234789) (lf 3020234789)) (node (lf 34638307647519) (lf 954846690329395224) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 1004399483456716814) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 8560118003799113007142) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40133852209157) (lf 3522875) (lf 8707800052675719594040) (lf 40133852209157)) (node (lf 1053944578930204834) (lf 774702708455473176) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 110514274869385) (lf 918826688060964904) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 93467615510536) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11879456911) (lf 3473789) (lf 11879456911) (lf 11879456911)) (node (lf 106114751766697) (lf 954865385248292922) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297862) (lf 918839882200645678) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 936849882931986444) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7969822186296669536392) (lf 89620398997528) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655833) (lf 9371720692151699734552) (lf 3825655833) (lf 3825655833)) (node (lf 2023641) (lf 7600959383852160712768) (lf 2023641) (lf 2023641)) (node (lf 8523800691) (lf 129752305074196) (lf 8523800691) (lf 8523800691))) (node (node (lf 127005875314855) (lf 107214598307894) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028280) (lf 7084324430306089467934) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 14161330214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 97867943788586) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 101166881374256) (lf 1597573)) (node (lf 26940786647049) (lf 900827140743299136) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 7084387480700872769566) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 12751364158) (lf 1990891) (lf 1990891))) (node (node (lf 110512261177481) (lf 3391829) (lf 134155988795496) (lf 110512261177481)) (node (lf 96768634470564) (lf 954849992085504030) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893197963) (lf 918826689403387944) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 7231979435594699227144) (lf 7449976939) (lf 7449976939))) (node (node (lf 5704458261) (lf 107213659177000) (lf 5704458261) (lf 5704458261)) (node (lf 1089973376620322978) (lf 1080976070419546188) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 131948912312366) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 7674584203072756809742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551960982613777399822) (lf 89620801650718) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610995) (lf 7379535382582227583000) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777877) (lf 918844281589432392) (lf 1777877) (lf 1777877)) (node (lf 16443580601) (lf 7674674287159932289060) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 7674728336952530599984) (lf 1409392645)) (node (lf 101716168335497) (lf 954873085252239432) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172896167502018) (lf 7822320294045380313118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 1044951125180874820) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3539297) (lf 8781713142954398154832) (lf 13624500363)) (node (lf 25841409253391) (lf 819749699845537836) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 7600923344060025405484) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 828743699054886924) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671546515) (lf 113259361976387) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 6862900447727854010392) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 918834385984782390) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 127552879132686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1581201) (lf 864785690750451747) (lf 1581201) (lf 1581201)) (node (lf 35738356211759) (lf 900803494800850968) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810587) (lf 1080980466318442580) (lf 1810587) (lf 1810587)) (node (lf 1144052310303654074) (lf 8781587017975575740452) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 134152364916786) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 1080980471888609364) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535120453641) (lf 6862963506918730334248) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 3457393) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416622121) (lf 139647641436206) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929465358) (lf 900819985864507438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 855777391849848844) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 878301993096364056) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841255) (lf 7822176175558769311768) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 900822186498523194) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 6789194534027151147028) (lf 16443662515) (lf 16443662515))) (node (node (lf 774711505958748292) (lf 116561319460910) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691405495) (lf 1143997876692320280) (lf 106115691405495) (lf 106115691405495)) (node (lf 761941) (lf 1071979316391034894) (lf 761941) (lf 761941)) (node (lf 17114783983) (lf 114360350015526) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 114361960628286) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 864774701003046936) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 7084369471799921393704) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960348811304) (lf 7010555456314998652936) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 900825488254632000) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092016033906830) (lf 1080969471201902638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 1098979471933243404) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3959676955) (lf 1144003925751349272) (lf 3959676955) (lf 3959676955)) (node (lf 4362543145) (lf 900803493190025240) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 9371846814931498893376) (lf 1728663) (lf 1728663)) (node (lf 13798732086116386390070) (lf 6789149506826970382372) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1035927981128999074) (lf 878307492936286266) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691389105) (lf 819741997224280094) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315920) (lf 14966669354) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3252619) (lf 104465013653546) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 9002839867066505691184) (lf 1597575)) (node (lf 57727112224777) (lf 954868679756480547) (lf 57727112224777) (lf 57727112224777)) (node (lf 55531042086981) (lf 837756398552432670) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 14966882372) (lf 1990819) (lf 1990819))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 7674728344649111994430) (lf 7379454313395251101828)) (node (lf 129754184655012) (lf 774711504548495400) (lf 129754184655012) (lf 129754184655012)) (node (lf 42336231399437) (lf 837764092583591980) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 8781505937789120135176) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 13087408174) (lf 14295441557) (lf 14295441557)) (node (lf 3825623077) (lf 1080977169931173966) (lf 3825623077) (lf 3825623077)) (node (lf 114912724066449) (lf 7822257256844736544822) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129454063665) (lf 8560036925811680657422) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546511) (lf 1144003926154002462) (lf 10671546511) (lf 10671546511)) (node (lf 138001260109995) (lf 8855274908481676066840) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777817) (lf 8855365006862502707272) (lf 1777817) (lf 1777817)) (node (lf 1777849) (lf 107763145932836) (lf 1777849) (lf 1777849)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 8781587024572645507120) (lf 4630683653)) (node (lf 97318121808009) (lf 1144024269602144328) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 7822338308443889827870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 9126903816) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270128132100) (lf 3342691) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049810447) (lf 918828891647868972) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 9371810775139363586092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 792723697592205324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282159239) (lf 10939924576) (lf 12282159239) (lf 12282159239)) (node (lf 65425170178103) (lf 7822131139562495524888) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726248130400632900) (lf 8855392018564662329398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177937) (lf 8781532962685419290638) (lf 16175177937) (lf 16175177937))) (node (node (lf 303139) (lf 918841537910636588) (lf 303139) (lf 303139)) (node (lf 69823350956079) (lf 7822338305145354944536) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 950356287525617672) (lf 1728715) (lf 1728715)) (node (lf 208915397443676) (lf 6789194543922755797030) (lf 208915397443676) (lf 208915397443676)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 127555697705016) (lf 10134610055)) (node (lf 90067113590792198824411146) (lf 131952334995552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333810761) (lf 7822194198753371848744) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 6272640657369000624136) (lf 16577847527) (lf 16577847527))) (node (node (lf 711647915559436422) (lf 3277175) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62125695672361) (lf 918834389206007862) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858300559) (lf 1144014369366392878) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 936845484885409804) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416393365) (lf 878307490654584856) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 774702701878804504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778263) (lf 8855355991966666555450) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284114751620) (lf 139651063988270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551833759) (lf 6715371534432717832222) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810637) (lf 1004403882979688484) (lf 1810637) (lf 1810637)) (node (lf 140204578824383) (lf 134151559610406) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 134153170223166) (lf 92918464454791)) (node (lf 24741897609229) (lf 954846693550620696) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 837761896110571560) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 97865662087176) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 864788446778294416) (lf 105562780729408) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62127843434573) (lf 954873077803057198) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 15570108428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1532059) (lf 107212987285534) (lf 1532059) (lf 1532059)) (node (lf 101717107875993) (lf 1080947480969199640) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023623) (lf 8855355995265201438784) (lf 2023623) (lf 2023623)) (node (lf 2023607) (lf 7674593222366639472676) (lf 2023607) (lf 2023607))) (node (node (lf 1384489) (lf 918841538850160698) (lf 1384489) (lf 1384489)) (node (lf 12953526449) (lf 918821190502826014) (lf 12953526449) (lf 12953526449)) (node (lf 876647) (lf 950363986791481392) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 129753781469226) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 8560145027595900534826) (lf 90117)) (node (lf 31339370061863) (lf 102265520914490) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 6863008537417445982238) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1044957720908464176) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3424585) (lf 134153572876356) (lf 84122371432581)) (node (lf 59926672416781) (lf 774706006990356510) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443753096) (lf 864783493874843688) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241449) (lf 104462731952136) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 107214597963811) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 954873081829687368) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 954875276826345518) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983758) (lf 1044939574134423564) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550627467) (lf 864780749256523806) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 7527091320773662916632) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 9371873836529263165504) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 6789194542823244169252) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3490079) (lf 129754184122416) (lf 1597587)) (node (lf 97318121824421) (lf 107215269396544) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 7600923336363444011038) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 15839420524) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3318163) (lf 8781587032269226901566) (lf 1006739467)) (node (lf 34637904994343) (lf 918826692624613416) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947140) (lf 7084369473998944649260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 738668406630367244) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 105564056191040) (lf 2080579607) (lf 2080579607)) (node (lf 7852154901) (lf 131951059927136) (lf 7852154901) (lf 7852154901)) (node (lf 1080978823360118928) (lf 7822284278442500816950) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13577312604388730732592) (lf 101164599672846) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302673) (lf 864783498371137576) (lf 1302673) (lf 1302673)) (node (lf 1126002723126591642) (lf 7822284261949826400280) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 1144024264971386952) (lf 614427) (lf 614427)) (node (lf 1007675) (lf 134151425392676) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 7010591508201761865778) (lf 11074183301)) (node (lf 101716705222793) (lf 954876383787122766) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512007) (lf 954849988864278558) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 78074452492296) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789794827) (lf 3342697) (lf 43432789794827) (lf 43432789794827)) (node (lf 91277957943850287122169894) (lf 100065222246446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472298815684) (lf 954857685445673004) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307497500845) (lf 1044925280483049484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573011789929414664) (lf 139648916652158) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 756688303369289752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 7600923351756606799930) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 9002749779680795328532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1400995) (lf 107214597963822) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 927825092565123096) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 1044957718224109576) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 101166210285606) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7674728341350577111096) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 1144046259834699888) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 837761893560336424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 9731956873) (lf 3391869) (lf 9731956873) (lf 9731956873)) (node (lf 11216124826914795126824) (lf 1144014370574942262) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 113813078204559) (lf 1080966172666970158) (lf 113813078204559) (lf 113813078204559)) (node (lf 61029808201775) (lf 1098976173398310924) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 14563877001) (lf 927848735823216664) (lf 14563877001) (lf 14563877001)) (node (lf 1515577) (lf 7822194189957278826520) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 1080966172667281466) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 107762072190996) (lf 16443547861) (lf 16443547861))) (node (node (lf 88859811084653856798556166) (lf 927848737836482614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356228145) (lf 774706000413687838) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 1044957720103157796) (lf 1827023) (lf 1827023)) (node (lf 17114734785) (lf 8781695105466144456742) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 6789203556619568693296) (lf 1138821)) (node (lf 57728185999399) (lf 1080971125435793466) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 819742000042917918) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 14966784056) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 3490127) (lf 134154378182736) (lf 110511187370117)) (node (lf 130304007577771) (lf 864777999537930270) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 7822320299542938452008) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 129751499767816) (lf 15638012073) (lf 15638012073))) (node (node (lf 1677893651) (lf 107212585435160) (lf 1677893651) (lf 1677893651)) (node (lf 133602945163411) (lf 927853683088670796) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858317001) (lf 116554675683374) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 90169483231246) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302559) (lf 927848736225869854) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 8855256894083166552088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288921) (lf 1080969471202164800) (lf 6510288921) (lf 6510288921)) (node (lf 2007273) (lf 97867541135396) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 8560145030894435418160) (lf 1409359877)) (node (lf 101716705222823) (lf 1144021520621748288) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111478853765) (lf 9371810767442782191646) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 16376291444) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3473761) (lf 8707800059272789360708) (lf 11476787339)) (node (lf 61027123601455) (lf 1080956279210246184) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724082885) (lf 837764095133827116) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 855761998686830604) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671562903) (lf 109964250185800) (lf 10671562903) (lf 10671562903)) (node (lf 7852040213) (lf 6346391613663047041048) (lf 7852040213) (lf 7852040213)) (node (lf 680003) (lf 7527172402059630149686) (lf 680003) (lf 680003)) (node (lf 16175194345) (lf 104463134605326) (lf 16175194345) (lf 16175194345))) (node (node (lf 12953313425) (lf 107213658783784) (lf 12953313425) (lf 12953313425)) (node (lf 35738356244527) (lf 7527172385566955733016) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810643) (lf 1080976068271931468) (lf 1810643) (lf 1810643)) (node (lf 17114816699) (lf 7674728330355460833316) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 127555295051826) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 116559172075604) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 1144001175227203614) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189365801) (lf 116557896908846) (lf 26941189365801) (lf 26941189365801)) (node (lf 61028197523471) (lf 1144008871808598060) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218401956012) (lf 11140382732) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10330573028832560971784) (lf 878288798956634136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015777091735) (lf 7379454317788934766616) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 9371810782835944980538) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 93468420816916) (lf 7986913395) (lf 7986913395))) (node (node (lf 88255274378863047984037892) (lf 109964249595950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 8855392002071987912728) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 14966439950) (lf 6510321741) (lf 6510321741)) (node (lf 17114816759) (lf 8707691956389057855526) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 8781587028970692018232) (lf 40134926082057)) (node (lf 1053936882281627786) (lf 83572547764248) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 927833887449923624) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040680) (lf 7010528434717234380808) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14026940559) (lf 3506557) (lf 14026940559) (lf 14026940559)) (node (lf 97318390276241) (lf 102264245846074) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191291231262545068174) (lf 927847081589604398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 1044936275599491084) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 107212585041944) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 819738698689396760) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 7822320312737077985344) (lf 1777815) (lf 1777815)) (node (lf 8523800679) (lf 130851816718356) (lf 8523800679) (lf 8523800679))) (node (node (lf 127004935774343) (lf 1144014371850010678) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926223028272) (lf 7822194193255813709854) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 1004407181648838694) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 9002812842170206535722) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 7010591507102250238000) (lf 1138823)) (node (lf 57727649128485) (lf 918839888039215168) (lf 57727649128485) (lf 57727649128485)) (node (lf 55530505183301) (lf 7379535385880762466334) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925315) (lf 14161526846) (lf 1925315) (lf 1925315))) (node (node (lf 110512261243017) (lf 3424597) (lf 130857722298476) (lf 110512261243017)) (node (lf 1062946280693907620) (lf 86871083057182) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772246155) (lf 927833888658145320) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 7674701293364533772296) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 94568939913260) (lf 10268876947) (lf 10268876947)) (node (lf 1089971177395601554) (lf 1144026465202847820) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 139646433230894) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695761) (lf 8781388847497343172622) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777367054) (lf 107212987695134) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911211163) (lf 7527109335172172431384) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 8855355999663247949896) (lf 14564368537) (lf 14564368537)) (node (lf 16443449529) (lf 8560118002699601379364) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 8560172052492199690288) (lf 2483134469)) (node (lf 128105521160359) (lf 109962102308936) (lf 128105521160359) (lf 128105521160359)) (node (lf 7822338331541218279556) (lf 900806793335734302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1071972722945146948) (lf 6778560549) (lf 6778560549))) (node (node (lf 909820593553129611) (lf 3195235) (lf 8781713156148537688168) (lf 909820593553129611)) (node (lf 61026049810471) (lf 837764098355052588) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 7822284272944942678060) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 9932275724) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282159251) (lf 113262785069134) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930803) (lf 7084261376612771282968) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728659) (lf 7822347328837284118582) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 129751902421006) (lf 16175177961) (lf 16175177961))) (node (node (lf 12953264273) (lf 864785697394393132) (lf 12953264273) (lf 12953264273)) (node (lf 35738356211743) (lf 8855337958876459368472) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 1144030862041153620) (lf 1827019) (lf 1827019)) (node (lf 1711434936395595868) (lf 8707908128071660404772) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 104465953177656) (lf 10134560903)) (node (lf 8560118009301034107016) (lf 1144030864524427348) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 7084324435803647606824) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 7231862342004387381256) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124972175) (lf 3482023) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688745) (lf 837769595913191478) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929432590) (lf 954863182198259758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929871) (lf 828759092217905164) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416393367) (lf 837759151089598488) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841239) (lf 756688306724732952) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 8855337977568157040698) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 96766955749396) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026915284316102818) (lf 10939531310) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105015911309471) (lf 9372026936926361485336) (lf 105015911309471) (lf 105015911309471)) (node (lf 761933) (lf 1004393987374891044) (lf 761933) (lf 761933)) (node (lf 17114783935) (lf 127554489745446) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 9740205152083657170950) (lf 3473729) (lf 127556100358206) (lf 9740205152083657170950)) (node (lf 26941055131685) (lf 900803498022076440) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 819747497601056808) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960214593576) (lf 7231916385199915925512) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 114910844559497) (lf 3408255) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751733905) (lf 918839886764146752) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712209) (lf 1144019866924613678) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 12751192076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302683) (lf 1144021517937393688) (lf 1302683) (lf 1302683)) (node (lf 4362543129) (lf 918817891967942680) (lf 4362543129) (lf 4362543129)) (node (lf 1827015) (lf 7600977398250670227520) (lf 1827015) (lf 1827015)) (node (lf 2023667) (lf 91270471270436) (lf 2023667) (lf 2023667))) (node (node (lf 1035920284480454790) (lf 900822190994817082) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953575601) (lf 837756396002197534) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 1004403883784994864) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 107763548586026) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 104465416306736) (lf 1204363)) (node (lf 31339370061833) (lf 954868685058244672) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734412128261) (lf 8855274911780210950174) (lf 46734412128261) (lf 46734412128261)) (node (lf 1597603) (lf 14161674320) (lf 1597603) (lf 1597603))) (node (node (lf 7379454317793297612932) (lf 3490135) (lf 8560172060188781084734) (lf 7379454317793297612932)) (node (lf 26941189349415) (lf 92368640786472) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 864785690750468140) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 100065222352950) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623061) (lf 1144027564714475598) (lf 3825623061) (lf 3825623061)) (node (lf 132505178579089) (lf 837769592691966006) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 93468018163726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12819095695) (lf 1144021518340046878) (lf 12819095695) (lf 12819095695)) (node (lf 855786745484361882) (lf 9371783742546483036184) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761931) (lf 9371873840927309676616) (lf 761931) (lf 761931)) (node (lf 1108019664322756792) (lf 114360215797796) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 8707908134668730171440) (lf 4630814725)) (node (lf 128104984289445) (lf 927853686511222860) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 918821191845249054) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 855758700151930888) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006484530044938) (lf 3178857) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 34637770711055) (lf 954857688666898476) (lf 34637770711055) (lf 34637770711055)) (node (lf 990906280989769924) (lf 900814489917128748) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307900154029) (lf 11006148620) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6715326495144419672198) (lf 9664462915) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 711652310450946072) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 1080963973644025910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177905) (lf 8781695092272004923406) (lf 16175177905) (lf 16175177905))) (node (node (lf 319523) (lf 94568939520044) (lf 319523) (lf 319523)) (node (lf 69823350956063) (lf 918817893310365720) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 1004399483054063624) (lf 2056403) (lf 2056403)) (node (lf 208914994790492) (lf 96768163708966) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 129754720993336) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 131948912312387) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874249) (lf 774711501327269928) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 6494001586253917896712) (lf 16040911047) (lf 16040911047))) (node (node (lf 927820697673220230) (lf 3449251) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62126769446957) (lf 927841588460765238) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405666967751) (lf 864793387331960878) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 1062946276330831884) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14563877013) (lf 900809545872900120) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925142) (lf 6715389545532692463640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 927843784262795322) (lf 974919) (lf 974919)) (node (lf 958579) (lf 9002812830075578630164) (lf 958579) (lf 958579))) (node (node (lf 1368103) (lf 837769597188259894) (lf 1368103) (lf 1368103)) (node (lf 864796144299327646) (lf 7084306415907579953182) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794719) (lf 14161313828) (lf 794719) (lf 794719)) (node (lf 140204310388927) (lf 7231979452087373643814) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 110510650499207) (lf 3178821) (lf 114362363281476) (lf 110510650499207)) (node (lf 59926403964965) (lf 83572548173848) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 8855274917277769089064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 101164197019656) (lf 15638257833) (lf 15638257833))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 1080969475564863656) (lf 1080969473349779520) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750412361) (lf 109957605818414) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374758) (lf 15838576652) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671579283) (lf 819744752982736926) (lf 10671579283) (lf 10671579283)) (node (lf 12416639145) (lf 1143997876691910680) (lf 12416639145) (lf 12416639145)) (node (lf 1630359) (lf 9371864829330008408128) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 8560036937906308562980) (lf 17114783987) (lf 17114783987))) (node (node (lf 26940786663461) (lf 927843788759089210) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526449) (lf 954849988058660894) (lf 12953526449) (lf 12953526449)) (node (lf 843843) (lf 1004407182319927344) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 130853293113386) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 8707718980185845383210) (lf 90119)) (node (lf 26940786663433) (lf 102261024383034) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 7084369466302363254814) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1071979318672736304) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3391821) (lf 127557308317776) (lf 92918464454789)) (node (lf 59926403915789) (lf 86871082647582) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 8855301938875533361192) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 107761266884616) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013756563) (lf 10939531331) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 109960827240520) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192781) (lf 112156629106734) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1062953972912341004) (lf 1974385) (lf 1974385))) (node (node (lf 1269909) (lf 878307491057238046) (lf 1269909) (lf 1269909)) (node (lf 34638576115755) (lf 7600878297068635340824) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 954868680561950784) (lf 5973385289) (lf 5973385289)) (node (lf 2023669) (lf 96768029491236) (lf 2023669) (lf 2023669)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 130853695766576) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 1080969474624847936) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840344261) (lf 7822284265248361283614) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 15839518828) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3375457) (lf 8707908142365311565886) (lf 2885787659)) (node (lf 26941189316623) (lf 927833891879370792) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 7822239236948668891180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 747675606019325964) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 105562780491840) (lf 3691192343) (lf 3691192343)) (node (lf 3825508373) (lf 139647641436256) (lf 3825508373) (lf 3825508373)) (node (lf 1080978823360086160) (lf 864791190456238134) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192107241) (lf 7010591488410552565774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1581215) (lf 900827139132686376) (lf 1581215) (lf 1581215)) (node (lf 9224227823600260169882) (lf 864774697781821464) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 954875277631717452) (lf 1007643) (lf 1007643)) (node (lf 8523833403) (lf 7231979450987862016036) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 9002839868166017318962) (lf 13221666949)) (node (lf 128105521225897) (lf 113262784675918) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503843527) (lf 8855392005370522796062) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 8559928836122088685576) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750407) (lf 3244397) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 102264245534766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 8855392013067104190508) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 1071946878649925644) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10330573028832560988180) (lf 139647641436227) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107957927) (lf 6715371531134182948888) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 7822284280641524072506) (lf 134705007206597) (lf 134705007206597)) (node (lf 16174948529) (lf 91269397528596) (lf 16174948529) (lf 16174948529))) (node (node (lf 1466531) (lf 102265520603182) (lf 1466531) (lf 1466531)) (node (lf 69823216705583) (lf 8855364980474223640600) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 1728524) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 7010591501604692099110) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3391803) (lf 8707746009480191049784) (lf 1122313)) (node (lf 129204227498123) (lf 711652313672171544) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614661) (lf 864783491727212584) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227529) (lf 8781397851398063046664) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 97316511015049) (lf 3416479) (lf 97316511015049) (lf 97316511015049)) (node (lf 11216124835161333678120) (lf 864793392700719162) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 131405532717199) (lf 1144016568389681198) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 12348489740) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14564139161) (lf 954852741401444376) (lf 14564139161) (lf 14564139161)) (node (lf 4362543159) (lf 774702705234247704) (lf 4362543159) (lf 4362543159)) (node (lf 1827033) (lf 1144016568389992506) (lf 1827033) (lf 1827033)) (node (lf 134706416615636) (lf 114359142055956) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120682653817520134) (lf 954870335600754742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047669808) (lf 6715389548831227346974) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 1004399485067329574) (lf 2089183) (lf 2089183)) (node (lf 1974465) (lf 96768432144426) (lf 1974465) (lf 1974465))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 97868346441776) (lf 1204357)) (node (lf 57727112241161) (lf 1144016570873266234) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 8855256897381701435422) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1004407182856798264) (lf 1892547) (lf 1892547))) (node (node (lf 92919001391241) (lf 3211601) (lf 129757942218856) (lf 92919001391241)) (node (lf 130303739125925) (lf 900806796556959774) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 8855337967672552390696) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 130851011411976) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46730922074131) (lf 86871082819614) (lf 46730922074131) (lf 46730922074131)) (node (lf 133603213598867) (lf 954875280852942924) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595533) (lf 1080980466318344238) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 7010501416418004992014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960965571011592206) (lf 954852741804097566) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11585104751532957843482) (lf 9371765728147973521432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973286937) (lf 1144019866924875840) (lf 5973286937) (lf 5973286937)) (node (lf 2007257) (lf 9002812838871671652388) (lf 2007257) (lf 2007257)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 8707718983484380266544) (lf 2483101701)) (node (lf 97318121824393) (lf 918844288233209928) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 7527172388865490616350) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 1071979319612260414) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3490145) (lf 8707908152260916215888) (lf 13624270987)) (node (lf 61026184060943) (lf 1144006673993547816) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323595) (lf 7379562415175108132908) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194637) (lf 1071934784021839884) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893319) (lf 112159850332227) (lf 10268893319) (lf 10268893319)) (node (lf 1387139474911428628) (lf 711652307095502872) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1745107) (lf 7600959378354602573878) (lf 1745107) (lf 1745107)) (node (lf 16175194321) (lf 107761669537806) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253521) (lf 1144021519011135528) (lf 1253521) (lf 1253521)) (node (lf 35738356244511) (lf 7600959361861928157208) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 954876377143345230) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 8781532974780047196196) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 129754318340146) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 116554675683395) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 774711497971826728) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 6493992579054663139336) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 9664462894) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465414) (lf 837769590141796398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 855775192826560524) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893333) (lf 107212584632344) (lf 10268893333) (lf 10268893333)) (node (lf 101717107859607) (lf 7527028270378879615000) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 7600959380553625829434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 9002776801278559600660) (lf 16577896691) (lf 16577896691))) (node (node (lf 95119098552453) (lf 112163272884270) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216672799) (lf 9371900836136794882072) (lf 69823216672799) (lf 69823216672799)) (node (lf 794717) (lf 950363984509779982) (lf 794717) (lf 794717)) (node (lf 17114816751) (lf 104464745218086) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 8781713129760258621496) (lf 9740061028098481635332)) (node (lf 8633913990596238000266) (lf 819738704729260056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 92365419561000) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 6789194527430081380360) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114910844559503) (lf 3539325) (lf 114910844559503) (lf 114910844559503)) (node (lf 132503030833321) (lf 1080966174814896186) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297806) (lf 954868679756480558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 1062950674377408524) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080595987) (lf 1080953530968047640) (lf 2080595987) (lf 2080595987)) (node (lf 35737953558553) (lf 837753097467314200) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 900825485033406528) (lf 1728711) (lf 1728711)) (node (lf 8523800631) (lf 134150351650836) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875298439) (lf 1144021519950659638) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047669808) (lf 774706003769131038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 1044957720237375526) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 101166478721066) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 8560118009296671146032) (lf 1204359)) (node (lf 31338833158153) (lf 918841539252813888) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336097181701) (lf 7527109338470707314718) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925283) (lf 14966833214) (lf 1925283) (lf 1925283))) (node (node (lf 6198790635083801870468) (lf 3490133) (lf 134156257230956) (lf 6198790635083801870468)) (node (lf 129754184655018) (lf 1080950781652107294) (lf 129754184655018) (lf 129754184655018)) (node (lf 8634004080183119200394) (lf 954855486422417448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 8560145008904202862600) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295408787) (lf 10939924526) (lf 14295408787) (lf 14295408787)) (node (lf 1089973376418857106) (lf 954876380364570702) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595473) (lf 7084387493895012302902) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 91268994875406) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579279) (lf 1080953531370700830) (lf 10671579279) (lf 10671579279)) (node (lf 138001528610987) (lf 7822257240352062128152) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777865) (lf 7822347338732888768584) (lf 1777865) (lf 1777865)) (node (lf 1908953) (lf 9002839860469435924516) (lf 1908953) (lf 1908953)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 8560226095687728234544) (lf 4630618117)) (node (lf 128104447402121) (lf 109964249792584) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 8855337962174994251806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 738665108095467528) (lf 15906709733) (lf 15906709733))) (node (node (lf 1206988890263601156) (lf 3260771) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 34637770743823) (lf 864785696119324716) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960662733) (lf 864785692898099244) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016382146554406048989228) (lf 1098959680723648524) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546503) (lf 116559172468820) (lf 10671546503) (lf 10671546503)) (node (lf 31339772796967) (lf 7379409281792660979736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 9371873831031705026614) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 130851414065166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105563720712336) (lf 864785690951942188) (lf 105563720712336) (lf 105563720712336)) (node (lf 69823350956087) (lf 9371846792941266337816) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 1144046255204073568) (lf 2056415) (lf 2056415)) (node (lf 208915397509228) (lf 8781695104366632828964) (lf 208915397509228) (lf 208915397509228)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 107764488110136) (lf 11208302727)) (node (lf 1400875) (lf 1144030866671910996) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7379472340983537303592) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 3506545) (lf 113810124955787) (lf 113810124955787)) (node (lf 62126769446959) (lf 864791193677463606) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644899552838074382) (lf 100062001020974) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856897103) (lf 11811553292) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 101715094462601) (lf 878304192119652376) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322675) (lf 8855193843688383250456) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 9371846811632964010042) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 9002803822876323872788) (lf 16846315699) (lf 16846315699))) (node (node (lf 8412490009117514285188) (lf 13087014958) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 6346436652957855711262) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832804045) (lf 950356289404665892) (lf 14832804045) (lf 14832804045)) (node (lf 17114718399) (lf 129753513033766) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 9740205152083657170948) (lf 3506497) (lf 129755123646526) (lf 9740205152083657170948)) (node (lf 26941055131661) (lf 918817896531591192) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 7084387486198430908456) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145191) (lf 7674638242969750470664) (lf 16175145191) (lf 16175145191))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 132503030800529) (lf 927847086018904128) (lf 132503030800529) (lf 132503030800529)) (node (lf 44535523156041) (lf 918844280247222318) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 13153894412) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269907) (lf 756694358199435294) (lf 1269907) (lf 1269907)) (node (lf 3825541145) (lf 954846689523777560) (lf 3825541145) (lf 3825541145)) (node (lf 2023647) (lf 7822338327135587500096) (lf 2023647) (lf 2023647)) (node (lf 2089207) (lf 7010510435711887654948) (lf 2089207) (lf 2089207))) (node (node (lf 8486322021408760414342) (lf 900827140340645946) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575601) (lf 864777994169073694) (lf 12953575601) (lf 12953575601)) (node (lf 876645) (lf 14161412144) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 114360618450986) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 107763951239216) (lf 1335435)) (node (lf 57728186064937) (lf 954868679756505152) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 9371783745845017919518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 14966980688) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 8707746012778725933118) (lf 7379454317793767399558)) (node (lf 34637904994347) (lf 819747500822282280) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535388872717) (lf 954857684640055340) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 8707800026287440527368) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 107214598701110) (lf 14295408773) (lf 14295408773)) (node (lf 7852204083) (lf 116557897007188) (lf 7852204083) (lf 7852204083)) (node (lf 132505178546321) (lf 8855274924974350483510) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510992432) (lf 96766553096206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 105014032031887) (lf 774711505823563816) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998078634) (lf 7379562404179991855128) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007709) (lf 954873078608461896) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 127554355527716) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 8781695110963702595632) (lf 10000343173)) (node (lf 101716168319113) (lf 112163273048140) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 8855355976573503766558) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 882780298318807048) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61027123585063) (lf 94567664451628) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062963875027697860) (lf 918828888426643500) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823949) (lf 855774093314916364) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1253401) (lf 13087408224) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 8855148807692109463576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 1144014369366736950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 6567779561946705330196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 352291) (lf 107213927219244) (lf 352291) (lf 352291)) (node (lf 34638576148527) (lf 8855355973274968883224) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 14161084424) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 8560081975002093977638) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 130854232637496) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 131954482479200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877828) (lf 8855211866882985787432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764490) (lf 3187075) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 62126769446953) (lf 954863186225037366) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858267791) (lf 900822184887795758) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438324303) (lf 1071953475719790604) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101715094446217) (lf 900827138058944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 6862963498122637312024) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 8855364999165921312826) (lf 581655) (lf 581655)) (node (lf 958565) (lf 101165002326036) (lf 958565) (lf 958565))) (node (node (lf 30239724216359) (lf 864791194952532022) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019871287689374) (lf 7527028273677414498334) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 778319) (lf 14966620196) (lf 778319) (lf 778319)) (node (lf 9408965512754617893054) (lf 9002866883166711824422) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92919001325703) (lf 3195205) (lf 127556503011396) (lf 92919001325703)) (node (lf 59926403964941) (lf 1080947483117223960) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 7527136365566029725736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 7010591485112017682440) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 10939924547) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863632) (lf 1144019868133081152) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843434569) (lf 1080973869248479278) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 15972810764) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671579275) (lf 878301993499017246) (lf 10671579275) (lf 10671579275)) (node (lf 12416639129) (lf 6863008534118911098904) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 7822347334334842257472) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 8781397866791225835556) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174565) (lf 927848738104918074) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581241) (lf 86867861422110) (lf 1581241) (lf 1581241)) (node (lf 106994141370981130044981282) (lf 950367285326413872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 134151828045866) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 8781505956480817807402) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 107214866743354) (lf 57727649128487) (lf 57727649128487)) (node (lf 614467) (lf 7379517371482252951582) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 14161428530) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3359055) (lf 129756331606096) (lf 110510650499205)) (node (lf 11068532859376786243596) (lf 819742003264143390) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302231115) (lf 9371810772940340330536) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 114358336749576) (lf 16175145129) (lf 16175145129))) (node (node (lf 7748434236364146507923) (lf 89620399390744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 1080973871396290632) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192777) (lf 1080976068271767598) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1071961172301299724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1810581) (lf 900827138461597726) (lf 1810581) (lf 1810581)) (node (lf 11584834533905444192282) (lf 7822239225953552613400) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 5973385241) (lf 8855392024062220468288) (lf 5973385241) (lf 5973385241)) (node (lf 2023657) (lf 8560081973902582349860) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1089541) (lf 3178789) (lf 134152230699056) (lf 1089541)) (node (lf 92919941079177) (lf 1080971125838446656) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 864777996316704798) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 15973638254) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 3408225) (lf 8781695118660283990078) (lf 2885804043)) (node (lf 61026184060967) (lf 954855489643642920) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 819749696624312364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 792711602964119564) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 107215269789760) (lf 3691241495) (lf 3691241495)) (node (lf 7852204069) (lf 1144046256412147824) (lf 7852204069) (lf 7852204069)) (node (lf 1080978823225868432) (lf 8855301946572114755638) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175194349) (lf 8560117990604973473806) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671562897) (lf 918841537642201128) (lf 10671562897) (lf 10671562897)) (node (lf 1564735) (lf 8855301930079440338968) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 8855392030659290234956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 8560145024297365651492) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 104465550524466) (lf 13221798021)) (node (lf 128104984289417) (lf 1144027568137027662) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 9371900839435329765406) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 8781289765007005958152) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794823) (lf 3309933) (lf 43432789794823) (lf 43432789794823)) (node (lf 91277957943850287122137102) (lf 105562780467246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 9371900847131911159852) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 792724797103849484) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84628054252196339615170568) (lf 139651064135806) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957911) (lf 6862945483724127797272) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 864793389479493690) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 6567806583544469602324) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351717) (lf 107214866432046) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 9371873814539030609944) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 1826828) (lf 1810525) (lf 1810525)) (node (lf 14093884494345342271550) (lf 7674674288259443916838) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 40133852209159) (lf 3506491) (lf 8560226100085774745656) (lf 40133852209159)) (node (lf 837764100167843978) (lf 756688309945958424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595147973) (lf 900812289283047464) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 6494019600652427411464) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697059465) (lf 3441021) (lf 114908697059465) (lf 114908697059465)) (node (lf 11216124835161333661736) (lf 900822189719748666) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131405532684431) (lf 900825483422728238) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567834670) (lf 882806686598234124) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 119309428007049) (lf 954870333587488792) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655849) (lf 8855211858086892765208) (lf 3825655849) (lf 3825655849)) (node (lf 1777863) (lf 7527172407557188288576) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 127553281785876) (lf 2023543) (lf 2023543))) (node (node (lf 100616656707719) (lf 100066497658934) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047669808) (lf 6862963501421172195358) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 1004403883113906214) (lf 1826975) (lf 1826975)) (node (lf 17047617728) (lf 6789203553321033809962) (lf 17047617728) (lf 17047617728))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 9002812845468741419056) (lf 1335429)) (node (lf 31339370061861) (lf 900825489529700416) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 9371765731446508404766) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1071979319209607224) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3375445) (lf 130857453863016) (lf 110511187435657)) (node (lf 130304007577765) (lf 918821195066474526) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 7600977385056530694184) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 134149546344456) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074117) (lf 107212988088350) (lf 46730922074117) (lf 46730922074117)) (node (lf 837769598262853778) (lf 112159850496076) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858316945) (lf 1144030862041055278) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913457) (lf 7231862345302922264590) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551960982613777399830) (lf 954870333990141982) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911276715) (lf 7084387477402337886232) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 7600977402648716738632) (lf 14564368585) (lf 14564368585)) (node (lf 2007225) (lf 101166076067876) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 8781505959779352690736) (lf 4630585349)) (node (lf 128104984289447) (lf 927851487487967304) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 7600959365160463040542) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1098994320306765886) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3514795) (lf 8781695128555888640080) (lf 11476885643)) (node (lf 34637770743847) (lf 94567664042028) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871749) (lf 7527136367765052981292) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194605) (lf 801722100888010764) (lf 7584194605) (lf 7584194605))) (node (node (lf 12282175639) (lf 112163273441356) (lf 12282175639) (lf 12282175639)) (node (lf 1387172460663029780) (lf 6715326495137909162008) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1728707) (lf 7822320307239519846454) (lf 1728707) (lf 1728707)) (node (lf 16175194289) (lf 114358739402766) (lf 16175194289) (lf 16175194289))) (node (node (lf 1581209) (lf 837764099630121004) (lf 1581209) (lf 1581209)) (node (lf 69823350956091) (lf 7822320290746845429784) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 1080977167783559246) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 8560226089090658467876) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617368583) (lf 3309873) (lf 130853829984306) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 116561319559252) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 6715389554328785485864) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 6789140484234552836104) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431691) (lf 3375473) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695688749) (lf 131951059927086) (lf 62125695688749) (lf 62125695688749)) (node (lf 100948774286038799349235726) (lf 864791188308672558) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994217999302828) (lf 11408850956) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84122774184073) (lf 819744752580083736) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 7600815246673852039192) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 7822320309438543102010) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846332147) (lf 6567833605142233874452) (lf 16846332147) (lf 16846332147))) (node (node (lf 125905692598437) (lf 113262784528430) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216607263) (lf 1080947480969609240) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 1004407180038225934) (lf 6241820749) (lf 6241820749)) (node (lf 17114816703) (lf 107763280150566) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 107764890763326) (lf 9740205152082650513412)) (node (lf 1053944578863022218) (lf 837753103238774808) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 1080956277062221864) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 96766150443016) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 1144016569598197818) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125265038) (lf 105559559241774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 1071957873766367244) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080595979) (lf 1080971123154092056) (lf 2080595979) (lf 2080595979)) (node (lf 31339772715033) (lf 864774695634190360) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023635) (lf 8855337980866691924032) (lf 2023635) (lf 2023635)) (node (lf 7986798647) (lf 6494001601647080685604) (lf 7986798647) (lf 7986798647))) (node (node (lf 819747502366670982) (lf 864793393975787578) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 175926222979120) (lf 9371720695450234617886) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348688) (lf 14161362986) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227907) (lf 9002839863767970807850) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 8707691961886615994416) (lf 1335431)) (node (lf 57728185999397) (lf 927848738507571264) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042054213) (lf 7822257243650597011486) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990851) (lf 14161576004) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 3539285) (lf 134156391448686) (lf 7379382255801213173892)) (node (lf 129753983303844) (lf 1144001176435408926) (lf 129753983303844) (lf 129753983303844)) (node (lf 1679437) (lf 1080956277062631464) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8707718961494147710984) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 9664225326) (lf 10268876933) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 113259362123854) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178579145) (lf 7379535399074901999670) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 7674593210272011567118) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12819095707) (lf 1080971123556745246) (lf 12819095707) (lf 12819095707)) (node (lf 102816351084699) (lf 837753100017549336) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 927851480844189768) (lf 14564270233) (lf 14564270233)) (node (lf 1908921) (lf 104464611000356) (lf 1908921) (lf 1908921)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 8707800048277673082928) (lf 2483200005)) (node (lf 101716705222821) (lf 1080973874818842696) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 9371846796239801221150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 792708304429219848) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006482449645572) (lf 3309923) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 61027123585067) (lf 900814493138354220) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629957) (lf 8855301941074556616748) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 747687700647411724) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282224791) (lf 116561319952468) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930791) (lf 7526983234382605828120) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 954863183003811894) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 134149948997646) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1335331) (lf 878307491996762156) (lf 1335331) (lf 1335331)) (node (lf 35738356146207) (lf 7600977376260437671960) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826971) (lf 1004392885984198664) (lf 1826971) (lf 1826971)) (node (lf 208915397509212) (lf 93469628776486) (lf 208915397509212) (lf 208915397509212)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 114361557975096) (lf 13355786375)) (node (lf 32438747504683) (lf 131948912312355) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 7527046293573482151976) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 8781388844198808289288) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416605737) (lf 900819990696493110) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967755) (lf 1080963973643681838) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 882802288551657484) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268876937) (lf 864780748853870616) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 9371702677753190219800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 918836585008037946) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 6789203541226405904404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026913085091496068) (lf 131954482479150) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200551866527) (lf 756691601904173086) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810645) (lf 1004399484933111844) (lf 1810645) (lf 1810645)) (node (lf 140204578889967) (lf 130853024677926) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 84122371432583) (lf 3522881) (lf 130854635290686) (lf 84122371432583)) (node (lf 59926672416811) (lf 927825095786348568) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 7822257249148155150376) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 8560081958509419560968) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 936845489248256136) (lf 3473791) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132504104607889) (lf 954868683783176256) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412365) (lf 927851479636181038) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 13959299084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 878296495940796446) (lf 1269899) (lf 1269899)) (node (lf 35737953443865) (lf 83569326538776) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 918839883542921280) (lf 1826967) (lf 1826967)) (node (lf 2023655) (lf 7231871364596804927524) (lf 2023655) (lf 2023655))) (node (node (lf 1035927981061849222) (lf 918836589504331834) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581247) (lf 900806791724908574) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 14966718512) (lf 827459) (lf 827459)) (node (lf 3514795) (lf 127554758180906) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 114361021104176) (lf 1597579)) (node (lf 57727649128457) (lf 954870336271843392) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 7379562407478526738462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 15570985064) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399556) (lf 3391835) (lf 8781532989073698357310) (lf 7379454317793767399556)) (node (lf 26941189349391) (lf 864783497096069160) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162573) (lf 94564442816556) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 8707908112678497615880) (lf 16846282987) (lf 16846282987))) (node (node (lf 954846693886673028) (lf 102264245608506) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3422855189) (lf 1080980468466057300) (lf 3422855189) (lf 3422855189)) (node (lf 1080978823360118984) (lf 7527136373262611120182) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312605488510795824) (lf 7674638246268285353998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8191210140077751713934) (lf 878296496611885096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004372998078618) (lf 7527136356769936703512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761883) (lf 8855392028460266979400) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 129753378816036) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 8781713125362212110384) (lf 11074084997)) (node (lf 128105521160357) (lf 1080976073842098252) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 927828391100006430) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 6051171642093026263048) (lf 15906676933) (lf 15906676933))) (node (node (lf 1207006484530044932) (lf 3228009) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 61026049777679) (lf 1080958478233501740) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298815690) (lf 9371864818334892130348) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057823917) (lf 882795691481792524) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759285257) (lf 131951059927107) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 9371657641756916432920) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 7379562422871689527354) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175145169) (lf 6789140490831622602772) (lf 16175145169) (lf 16175145169))) (node (node (lf 1351843) (lf 1080971124496269356) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 9371864807339775852568) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 14966390792) (lf 2056395) (lf 2056395)) (node (lf 69826975227967) (lf 97867675353126) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 134152767569976) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 139648916504672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 9371720700947792756776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 91268592222216) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764486) (lf 3219847) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11215908654132681343016) (lf 100065222590518) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131405666967695) (lf 954865381221548078) (lf 131405666967695) (lf 131405666967695)) (node (lf 61030076637231) (lf 828760191729549324) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 119309428007061) (lf 918823944382414872) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 7084324427007554584600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 954865382027067450) (lf 974871) (lf 974871)) (node (lf 958549) (lf 9002839851673342902292) (lf 958549) (lf 958549))) (node (node (lf 88858040197222780681601030) (lf 878307492667850806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019871287656606) (lf 756691605259616286) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1040479) (lf 1004407181514620964) (lf 1040479) (lf 1040479)) (node (lf 2089201) (lf 8560226090190170095654) (lf 2089201) (lf 2089201)))) (node (node (node (lf 110511187370119) (lf 3227973) (lf 129755526299716) (lf 110511187370119)) (node (lf 26941055082509) (lf 1143997877900525592) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 7600923341861002149928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 8560117987306438590472) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 107213658325027) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564830864) (lf 918844284810657864) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62128917192783) (lf 1144024264971190318) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374734) (lf 16375513100) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12550660251) (lf 837759151492251678) (lf 12550660251) (lf 12550660251)) (node (lf 12416524441) (lf 7084369463003828371480) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002143725928598) (lf 927847082797678656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 93469494558756) (lf 17114783975) (lf 17114783975))) (node (node (lf 22542605918217) (lf 954865386523361338) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581233) (lf 1080950779504082974) (lf 1581233) (lf 1581233)) (node (lf 1892581) (lf 1004410480854859824) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 7231979454286396899370) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p38179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6490a52178bbe1db41da87c2a42b172490a81a11681485608891eca427229485f499d8bae05e48f9899c989f177c3b683cd0f85267e2e687b711c6239445385ed0b1606bc5a0499d98b617343b187610b2214b42ef8759133a267c62991cb240648244718c4f17aa23943bc85e707a604dc453857f0bda162462a84411d9218742e286a7074148462cf87b6a41f162c2f6520d8f86482e47788f110da0fa2904c3bb0bc2481e2e691cb23ce238c2aa88e5114e17b2902c1710f4617840938303077e0e2c43288e5103e063a901c76d076a479a900c117022600928ffc2d5189947f621f8480a3f7222c3db51f991ca238a8fbc373028947ae2c385290b9247aa8fac5e1075a05c40c751f383622a628f5c11123d547c644a88af11d61eda8f7c7b7111642fa449c8db112547b6294858323d714f48f4d0df217d479e2ef879f23961f0c47188e511e5479629e814523c722444728816a3c3063c2af87c29117222c47151df8a5a1d8c34f861ca3bb06b454c51d9876647648edc36507d147662f0886d10de23c4472881d11c6430c2d287b6a3af1d643db51d5915e208a8e9c3e923a320748e7c8f110d94736097878106b5472e3cf87b6a393124c2e241cb8076072a8e3c58f0bae152a8e2c5d50846152a8e1c06f106320c446e87faa3831a8c37d51718382197c8b8519f838247041a7857f0cbe467a8e0c1c103e245be3bb916e820b184430a8105062946fe30a860900aa07ca8cec3370c9e46728dec0af0b8946ee2ca857ea3731a7413451b78c221b1a464c1c5119146d634b8296a3671a5415c80a704b946c632b822f229946be05684e3235b03648d5c0590afd46a632886faa34f029c158825ca34b1cbc1fa82fea3471de48d0c5950d161e6a8cfc06103e546760dc81fd057a07828cdc0ab04d546660ac811ea32f100c25084209017228c40580b4a32b20ec4135193838a1d441895191838a1d54189518fa28a209a8c6c1c50c060c4a8c5c44109014626329861c87e30fc417f5187888600928c2c0a50179460e2018537083d46060e28015062545fe0e286090c2207dc00a8316a2fb0714009801b03ee182c18b517b814602d28bcc7050d8945de2c7857ea2eb43b434651738e4a1a328b8c06103e945be32f857ea1d3011487448bf91ae22fa8b6c6970d8d45ae0c181810049201e46f88068fd31fa4003516980b609ac30481f6a27f1944395913ea2cf20c446e884905bd1fb63f68006a2cb190436351638c964586387866aa2bf1a942e2515da2720b928adc4030c5e14dc21050b9837e42e28acc4b7095e171240dc1490ff31fe440d51578b7e12fa0ebc1bf0c76075a8aac64122a706fc0eb4439881210e28a8c0610afd453e328868ca29b016c0f9514b900e237c42551498c8a074e0df81d2a28f201405a5101837e4402464c0ff220d1fd63fa88c8a28b23744185133837e011c32381d68fd71fac4184835a26620c23f8c7f1106922e62fe87f51171450e27285c4a283102c02e84e70cb6112a89fc7d50df544f6362913b8d321a6c2e251399062237442451378c3a00940f6861d004a1e0c89ac13906bd1fae3f5884905c507660df86450ea207640068312a2671fac45d866aa263029413a8258a25f20cc41ec8df1079130e11181bf225a07542ff8601098544b6004800b03e61824135512b8d3a09aa894c73b0d8d449e0bc839ea24b06fc0ec512381d20362890c83b1009447e20480470c8e10d288ec409008e191c21b511b837e18ec0e9483b91ba20ea88cc69d0d91445e3bc835d0ad61e6a261c1f3002609aa25ec4c30b5a12f288ac409087200942ec9113891a12fa888d0e10311231e463910f9146202a886c58f2217175c2a65109901221fe46b887ea20f1d4418a41d1837e0742882c1bf008e191c0ea48c5918a20ae46b882aa2071a9c058826ca20319143a88315001a076287fc0ab0d9f1a8c13546cb8d96180436750fd837a013c15881e281bf23c440e40dd81ba004c06f4e61a1fa398428184f5163143f67308b0709f22c02733c1c502ea05e418a4e6196162c4427e8afe9cb3013432681e2853b0a7472c8e67054639aa14ed0fd1cc20a7472d50fd855e0a6c73850fb8c6a0a5a87cc17721ef02c42e250f5815a1712879c0ab0d3a09ba878c74505fd43be10381fb1ca943662f190d8a1db11c4233857e9bff1a8c37e4dfd9bfe37f42bf50eb8d4a09aa769c3a31d931ebc3d6861c82fb05ec0cf817d0049120e76982a51d9111f6241856708f943a620485470c8610e2873c1bf0c8e076234fc6a10d3e1712872c48f0b8a1a7c27850e38b2e05a2870c17502ee009286fc8a70ce7239444846718ce617cc33850dd82fa02ca445c8e5114d1f2e2f2857f0f9617123fbc7f7111515662af85590f85436e2f1843f0912142c27550d9887e13ba86bc489097143563d587550629434e72d8e6d041639da380c6a304dd1bfe38086090dfd434640e88f11029433e3c083dca19b1f0c865c823115e23e2446c26704d605e435286a70b890e7643e88df11190e6e1ce85c30735432632586950dd105ee098817b033d431e1b283a906060d02862c303065d430e1d990bca1831c34384908ca17f176c2c185c90bd942f6093818ea177162c2f450b98086076285bc0ff062542d60dc81ca9c7b42d4019802d1c7942d675f80291ca5) (ReplayFast.packedGroup 6 0x2294478859510ba328c3bc92a12461224694c81448a7732dc65a881d0a7632cc1ba92bd0b16176c2e685ed114e22a447288db110a20642e685d70a5a16542c58149257e01942a691c7238a1e2c959453ba57632dc65a87e70bca14ec27984ff0a0a32c4657843f0912176425f84e9097618fc37a86c68a77048c40e853b06ea4aaa29dccb70a76207485f88ad115e235465b8519195e1ab493b8221252514ee40e90bf115a22bc46a88a711ca22442e485290b1649dc09f8221043614ec391840f0d521ab425e8caea58704440a252c1888215fa953ccb506c62d7c93b8cb3196a2d7c9538cb5156a175c296858b0b9a176c2f688a911b620641b192bf0f1e153295fc109028a4af609192bb83462fa2959ccaf081e4adc28292b2a57306342d184cea5634adc658848108fe146420792b1195d4ade21f851309014ad665792b399624ac6356848709454abe00a811ea55b049485dc58b0bb6052492890baa557162c40d90bea553122425f52a78b2232cc5af836324ed206e40d88b0a4ef162c85f81111152236c40c814502462fa40d18ab490bb2174092876d24ed4a96078809ca46322449184c4d8292313440c52a38bc610fc2bf52a18eb21e6a94fc32906563e3a93bd27719354a761e9813706b54a6e20786a909794a660928ca2a52f0f2464d5295912a23aa949c21b0e454a462ed85eca51f1784091818ea51b13ec93f528ba39e0f9a944c86d07d5220e46d8882a50f49440a052858b1a0522941d1710afd0f063d285df07821db43e151e1a3c2155c2aa90cca47b1c6c26686a92479315e2f3843f0a26315a940c5290a7544362f0910ca4ff10f4230527d8a0a141c27f8caf195a436c65847f3800e228c3f9520f8bc2483a367c1c30d9d49ee0918144a17b17841e690bca4f3032464d512b8bc20f2485e4895915e2252732cea11cae0804732488791e2221a0a5c1c3225505060a58557028149de1e5926aa4eb317c4365273828a49c692788708a9314b42a44fdd8a5a47127e0c8b110ee0fba468c8d311a13dd67e08fdd06423dd24cec781133a3162937c2d107720fb2869cfbd0442434a936c3b917c549ae0ee8342a4d3144486c51d38bc2474a933c3ad024649961f491d123e9498e8fc886e933b1eac1ea817f133a48da866c5df219948362ef920ca46f179c09b817f033d2a6624485c486b3176c2e6879f15310d5e1ab857d06b148ae09191e4a19b43340c751dd8b5e16c41cf510d831e47441f6510b89be0372041d1cf07d501de0418077004943fe296910c90cb23944324c5f91e2217244cc8f11132158262ec77b0efe187262dc52d221531462d28c4e989b236c45485ec90ef21e443b4bd591ee2226469888895331f0c90d85ec933b43fc1d0481d903a316a477c111028520766288c5f103a1f9462e879f133a173491b88a511e223bc54c8bd5189a314e2ef83cf24552d0619481429533069440e45e98b12141c2f4481d98a6314462f85df133a2a645ea83bb23ba2d042c5812324921e7c2e69237114a23c440e88ef03261f1462682ad06e60fb2930c5310b89497e32b868ca4bb14cc296811ea4b714542774a9983462a6292cc0430049495e2ae8142a3e721b443a88f1115e207445691f3031d483e90781231162063c412c8791049495646d81091032051242fc8db10bd494e0a292519152493e46d8818a49b1ddc3b9861c933f23c44cf51d3a3a6063a925c8e511c61ee2924c86d10ea23c4457881d115a063c2cf85eca4170ed49059216a39f473c4774c5198a21f8462952158bb605c42f588a511e2048c1e19214a44f489c40e52478f521e9c30e521f8a621e9c3ab48239046487c1f551f78572409262cc5e50f560f5c3ee4c5781a613aa62ac52d0baa1532628cc5b0b9a1f7c62e8a99133a48dc0d181ad11522f545a088db0b16048c40c91f718a214142838c5718aa16549234c51953206b45a08c5b18a2164462c91ff8ebe47aa628c7df18ba47fc62851f7821247da923c5d906e605140888c59248b14b42a64c519532068c5ea899d18b6173491b87df18a231722a4c4230a9148de2ed90bf0bda31642c0858b0a5a175c91b52438bb2143c24484baa48317342ed886d114a23841f585ef0e2e1ee291fc6350d8d48f624284c0a47714b42a45239915e22b291bcb4102321532868c0ff061d027e8688144813b0274004809ea46b0db41f4523386da0fb28b9c6510c6a45ca628c8ad115e21d446a87750bca26741f583ef074e0eb41b18c510f361eac33187dd0da21c824ceca99133a06b45a051f38aae17b24cecc5b0b9a162c2ed85ed114e22b447288af11c621d44ce91f2a463044429e51f38eb247cc6298c5d0f1e1e2c1b987bb07de1c5482c522f85aa0fb24cec99d0fbe317a916c7a30f6d48ae36c87c4a4530da41a051e18bbe4782913c8f11149267e2ef899ea42b20740c751e18bda2294478899f903a23bc8f0499d933a31443ac899f18a60ebc62d92078bbe481a4cfc99d18a21e942ef8759133e316a4cec99d18a648545ea87592412316a40bc373102d47962c3852923c9218643c8860a44b42fc911c3e9244322b490fc8af10e9205e2948587024604440a28815102e23c4472881d1122063c2cf853c933b06bc5a0899d18b2316c3ac91eaa43b1e7c85f8c4f2437229490cc8f111dd485662d899d18b2)) (q (ReplayFast.packedGroup 6 0x14642878cad196210f42f888a501be221c918433996be162c65985c9238e229445388a90ce6493c20b8caf0bfa0ce491e8cac8673221c06f852916be048c2f0853b03f226d44d8844d0a3a144c2ca868b08fe32dc658843b090e23c444c84cd0096030c8f792810a7a051420c841b0e960ce22feccb316be103c91b441796be17248e388ab11a222a492788a70ce6229444380df0a52162c09185e1136a26c42ec85190a1e146c6568cb1196e019c034843d11e222640619215250214f40a2840f082e115c3a590ef06731b5436b86d30bfa1dc444f83390fe605b4947444f96be32d42c581a317d2048c29d844f23e6175c2c89115195e172c8e388a9249e050c08492450a963a1c3b18041012210d288acb5f196a164493b85d70b1614ec4d989b7222a038c03c80850122477c2a584bb022a123401252778b16220c45485f0a3bf103c65691df08be12fc21e84891961445665a81a317d214ec88a868705ea49da8f9cb5f196a162c0d18be9024632cc477c5c9238e22a492788eea263001c404444f96be32d42c581a317d214ec03291f30d0e0bd42278cb30bae164493b8caf0b96471c45288a9110e493c89892972476152c3b1811d257e44941b18252a52f16442eb853b05ea1a1c5af911f2527094c1b192bf0f1e4912898c59122621f7c65c52778b22175c29d89b3136e49dc91d854b09761d843b1811d022a122c24691250c3a00940f5824ca4ef03dc5af858b024614ec217842d224a094c1bd8ca324ee49e645285f0a4ef030406f92970325113e5af858b089d47ce0328cb503462fa465b91f3222a32bc36586ad210d496e3bc879aa4931ab48b4c4a30b421ee288accb516be162c65b85f1114a445465681a317d2048c8b49249248632c28b4ccb5196e44546568b5f03462fa409189b3136e22949248cb10bae122425f85e3085a10bc29686c722d21a6407b915901a24382924c88701be10f491851158b2214ec5af868b08fa108c65785cb238e229c4429114a3e72d7c2c58cb3089f17248e388a5114e037c443867323e632b42278caf247b104491bc1112501113e5af91f3195a048c90a9281081e113c9218cb1246349e4478521582222d7a8f9c06516be048c29d81f9136a26c422685950d164adc240847d196210ec20788f12502030c06391ef8056043403787ed0ff947b61b792aca3bf32b420780410c7e117c21a843b087a12bc2758cb0a37300f4020854aa34f04e402bc0570afd465e216923aa2d3175424480e9097e12ec276842d22d944c6240847d256e10ec2118cb1195e121c27b84cd0dca326a896c1330049445623e92b7081e108c95a50ef8bba48f2872c045222939663b091de91e3177495c48e58b9a47ba46fc5db249123762ed91f282fb179c0be488d8386223246dc58b242923662e491ec902f178440b48d78bc64392469c365218923362f1925a839718cc0e548cb838645a2461c1c3237122de0dd91a6916b18ac8cb48b3840a43ba457c20d1cb1228e0de913090f3070c89641918bc206420efc1bb03bd17c62ed85f083c706ec0f141e18376078212ec1bd04b909660de825884bf06f412f425b837a096a20ec4030839107e201841e8843100c21044cf8bba133a29ec5290a7914e629485388bdf176c2f747c38bbe1f0a0c6c5e10319064e2f081928f8b177c3e247c18bbe1f023e4c5df0f9113562ee84d489a7177426944cd8bba1332268c5dd09a121a643c886890b721e442d45a7915e169a2b0c8af0ac1001e46b80068fff235c3ff489d91be22723f6c8df0fd921f646f887c9053237c414484591a6211242bc8db10ad1fbe47287ee910b2394442485591ca215244dc8f11135218e4788862908f23c4423486b90d62332450c86b1185220643588809027228c4094801914620023b8c8cb0ee11fa646e87e8901f2374407477191b21dc22fec8b50bf9227e45b85fc913b22cc2fe45a79142169a44dc89d0b4d1fbe44f85a68ac3226c2b040078fde001a90fc64d03cb06ec0f245e98bb617a28ebc127031f17840c751c78b1617ae2ed85eaa38b0e3c134861104ce46ce00d83148a93163c2ea85488f8f177c3e350c38bc2430a868c1c521a146c629691c6a2b700e48ad51a3837a46ca8cdc1c3233545361bd91a2a20f07048a650f3838643ca881c1c5220d43ae32e8dfea1ab070c87550b7838a4352380c1c30e0110c62048430886f102421b47578a621d5a083c533020d07560df81d483eb07040fa41f7838207da133c1c304cd07ce0e081f283e307040f841ef838207ba2a8c52d0aa1152e296854a8a9f14b42a74495881a1252219c409086510d6204843489d7178c275444b8816112a137c1c304dd09a60e1826884db070c136426b838609aa276c5e309d913a62f184e889df178c27744f18bc613c23eec5e50fb90c560e28314862f071418b4313838a0c4a187c1c5061d0c460e28310989b071485b48e387a648da42ec77b243d20660e091b08bdb070c88144c38512130a0bdc5e702f5153602084ba8a774a9c5af853b1569067e2f3819e8a7732d42c585db103a14ec656806b06ea173495e8c4c8a7714ec3428595196a162c2ed881d0fbe32e42e6879f0bda229c45488e511b6238c40c885d196614b42eb8375257e475c2a648ad82f2062242eccb5103a0dd4294858b0bb617342f688a711ca) (q (ReplayFast.packedGroup 6 0x4e7691391c6a7371db41ac53998ebe2362949c5c925254c1e983841ca72f19b403788c1900223029cac4df0a454e4e27b9249890e13428f2c11123c904d609a9248a7231ab43d187b8a71f019423d533982224ce22d3c5a711d547962e891e4a3e347c429e538d8f521f7242cc53d10b20cba9c5c26726f54e2641588089127161c2e8875f2556224c473922ca70f1acc3dc5385852243cc14c538390b243129c0c6890a3a11f29bdd37b27064e047f2538384e609fc767538184f23b529bdcf8526f63dfa9bfc27305023fe29bec27b20454dee13a8ebaa6f303f409d52af80124aba9bbc04326eb191489253738016006c08f522b8b9248aa9a3d3470289027e091809f251d4dc60228438a6df1674948536d8f8e486c2f5536b8caa194c2bf53698b9214f29b3c885094d4d961818adea6c7142c25d5361824a05129afc5cd25214d762089280a52b4a548e5535b8ea231329acc39f21aa0e6a9abc00b04d54ce62e89338a6ab029c14f8258a6a70ba414c535184c61872430c86111f5216644a8858a69f20f4425534d887e1444240534b8766049c46f83e8a69305e498b51b1885604748d85347a49e22a485f53458b2a1a1423c5339824a1d7c99c53438a3603da9a0c3090ec94cfe8fc87b6a67b1b643e3533b81560092465c0ab1195459634e9164a6730da48f2533782224cd61b48144a66732e445253318a1a13b2997c40d0b894cb62e485eaa6571bcc2745329a1961f1a993d30906714c963af922ca6470f1493e53218b8a0e8498fc6a7016209aa98ec1710786064298dc171078e1e948f053198c7a4c2e34b861c95770ce49858abaa587432c961531580164c5298bc7ab073d4c562ec9110a627442420e53118bb21712985c33926164c2485f88a70ce64aac98852c382e24b0a988c1b114d14c3e2ec84baa61b06c40d28a82a6174c2c5b1858b19854c2e2c3858316c94c260d88abca60f22044174abb83622aea982c6f70dea1872981c63f08694c06225857e91371e8c44d52ff881e130297ed2c9031921a643488eca5f7123426052f9a4724a4297bc7ab0fb94bd62bc8480a5e710fc27452f18b42129a95dc6ad2576128a977c8eb247217ba976c51b097d4bae3b98756a5d3170425f52e7887a2242972c5c90b0614042089276a5c7034401252e1808a10da949d2930a794b7e2ec924309124b7621b863f097d4b6e02d81f6a1af143486b52d987aa1f7296bc3090ead4b562b3857b02d14b4e3b6923ca5a31a0c30e52cf8b320dfc0b452cd8c8e10e2965c88911554b262ae84cea58f13dc4484ab5877e05c48eb4339956a06b419c52c58ca21bf2961c3c7251d4afe3aa8c4ca57b14445f452579106117a231c46308c214dc92b52bb8b421eca955c5d102224aaa95cc40f0212152a95ac55d02914ace2df84c0a56307a43c18660a55b163c3b1842924754aae3af853ca54f1e041ec87dca5431a2c3418434812f014404b52999112208293ec6d90f8948563cf87c0a25b478c0a050df8916187285ec5a50f8532e606f921918a3314485e4cb7891e1bb4274433986722ad265ac3990b8932ce0bf819e996300f404b4caf8f561712656c0ab0d9d1dc61e68771189d328e20784bc99371a7c272849497d310fc2754b5f891a12ea44ec66b113a22f24dbc63d0d8d26ce24585c48ff304e4896477191f21d2e8ea81928bfb437c29c453b812226ca19cccb50b9a2d7c2c5833909e614ec2fe8cb10ee226dc65b8687253232b42808caf09121d2c03280e309da1b443798cb90f3e4a4445288a92432493c3e0855f02851d2e65a85cd0bfa32c419c853b136e32dc3439299195a1404657877116be162c244853b0d0e4a6417a833909e62d7c0d185d924862fa407b84bf0246030435e8c9b0ff232cc217912504a60dec3a58ca3102a0f2406f81928ff3103c29d8535250210dc44b80470ff21d2c12949b7a4fa141c0718cad1367165434592b68ee3178c19c84f30a7626cc4db81090ee232dc3439299195a140465784890bb2490c90a84bf01c601e404286bd09d613b487084370ace111472c8c54a42b122429d868705ea042419c84f30bb2490c25f86bd242a32cc2c88c55085e44943c78252a53302442ca92b68ee30ce42838505195a1dc465745fd96be162c19c84f30a7613ec27b8cad195e024420b85fd081e32cc3b89297a5024a4e33988a725211dc629d8091067213cc2fe8770a4f3134c5ea87c4a4ef4a0433988a70bd51fde3fb88d4a49304c4012523d8f3e1f0a91bc643086948c624484e8a3e71b6c26951ef890e133a8efc627216944d62f590df0a79227e34f86fc8fe71fcc44f51158c7210d2877c1e72269439e356871a936b048c96149b1808e439a477c0df24f1224624384cc8ee34854659474b8a762d7c1b1837b11211b5602284348da71b641e587c68bfb108c20b444fa3c64a0220cc4ad0b89105e345847c86732d7c0d18be9196a048c2c5844f01e2105c659833911dd105e22780f501e22d7c65a858b0a76175c2c88417195e172c8e388a9249e106491d854b0ec6047495f912506c61e2c129441b8f3e314a20ccb5f195e172c8e388a9249e229c44285910bae162c29d840f0832447c20d8cb70d0e4a4a20dc5cb238e229c8fc8885249110662c8853b0a3a1a2c23292b1196d105e2278b5f196a162c0d18be90246) (ReplayFast.packedGroup 6 0x2b464d54cf8a5e102c2cc87750afd533683883e320ad532e82d8ee509424152a64c4f10a3d531e2c58587149d531682d9095064e3e7aa61d05b063a4252a58c56906b94f86204840d0bb2146c25d51f18ebe47c24dfc591276926e64dc86ad0d6626fa4dcca3f0d5e26e27bec5d921593a862eb93e09ccb3a84732820d04323df2857c519296d42b6204840d09813f8e85690350e1642ba7afc51909753d0e79e8f5f06323d0a7dac6fb09e13a867508fe303fe3ed2459ce5b296222cc7bd82111cc55306204840b0b2e11fa9ead3d51fe952fe0b883c7297b1f0ca5dc55f031d0e4e1c985c4a94f1e04a534a3ba03a3cb414f8ff2945f28ec27b8501145d28ee51d84fb14594f862c993e0a973172c27b848726ce4cb2a5bc4090816023c2cb847aa96b1454a59c40d08164caaa58ce5b1cee3e1c0ff8fbca68b10242059344a95f1644a56c5d70a9552ae2c8854aa9531664297840b0ef2529e097857ea94b04dc1af54a3a09e417418c8fa0a94344941749152a93f28542088a1ea5a3290451c841114a90e262a38436870f0e242d283868f7719ec96847b58f6a16743dd549d8d5e1c7aa4dc59d0b4a483aa4cc4b3223d525e004800b01c151d6a3a8dc6a92b07140e183a2a813013ca0448af837622ba6ebc055012936de6db8dd6a927182413554918b6e16d42f285e7290e0e7a9d0d3a10cd5523e46f83eca91b38946fb82811bb9373e6e78e14a9173f0485f548981d20372a43c34907bd521632b81f0a903371ca408ddca907004c135548184fe37da4d4c657069207c203bc9ab135201daa3fc171251d51f62f2947b8d0e1f9aa3cc63b048251de01f81d4a8eb37741428e24a7db01bc9a7c801105937ce13a934e9bc71f9c3a0879a9b87179439d87e69b6f36dc6e182111bc536de1098db69bcf121c3cf93ec9bcb11dc04c4dd79bae36ec10c8e029bb32a5c1d68aee9ba7374c6f98dd703fa37926e9cdd91ba6083c6f34dd9840607ec6ec54738bce513ca3983cf078a3042a39c5e50bce30ac1e18d4a9b6f087c6db54718cba07c2a34c05b03dd513ea279468a8df0f3c6a5546d8d221ad2a35c3bb079a333aa34c5e50bce51a467283bb17e551a62f285e7075a0ebc60050c9898e4322a33c05503e5519602a81eea88f0154716c65703e537b671694471ba6084c6f65447840e07ec6f14e2d9bae380c1008de49c0b012c0364dfb889a125c28f4dd1889a147a6e7d4471bed37266e88dcf055637226e7cdcf1bf537466e88e2d05523812405c80b1059518e2c49332a8c307cc00c861ca8bf17942f38cdb17ea0f1c679545d87ba0d6a6f5c04d2871372616082bd1b9250946f24dcf855a0a9c6e794251bd5516e116945980aa515e32e81f2a8ab0cdc0f05453856a029c12e54518bca179c1ee544f8bca179c1dc83b707563072a26c04d03c9512e02880e0a893178c2f286fea88f0f8c70554458d2a0972a21c70f2883192c336543f809e0afca1c543d856650e2a1dc055004950e632781e2a86f179456854358e0a4ffaa19c6bb0c3950be351942ea86302ac380532d8b064cb2913d227032550be32e8702a85b320c63f84f718f950ae0f1866d114220e2a14caa509ee2a8aa13c65d220d50962f185e7284702ac02d80e0867f0c947d1433d867e157c19e542184260864736541f8b2a166404d414f829e4de2a0ec035083a442405b541b805a42d2a0cc06100b613aaa0bc641051a1b32a0ac69d0516466a462c62d2826231435a534f814a4d3aa09c0332169504688f84350082094aa07c46f223d4d3e34a82a105c64d3c12e540b809e502aa06c2e3229602e2a05c64d28130a94171913903c5501e4408802a80b1b943e25403887a13ec26744d18db613fc268540182060d4c18953ff8d2e1b129fec6f1088a13a29fdc5d50912143435e842d09714fe623a8639008210da9fbc58909f617aa9fac5890be14fce5ce8549173d4c8e3d29322a7e3154c2ae85eb244e063a9f7c5d903114fb627f86d727d61f042aa855b0bd64b2c26653eb91ee23e44449239099a154c2f553e99daa3e141429022a7cf1a0c3cd53e5808218e423a8434a7c70a349e353e18232152a9efc26f05214f769ee8f931ef6082472a53dda7ba07f410a8e62a7bb39fc0ff8fc8a7b723444554f5b855e271272dce5b0426081c10f8e4a9cb73d6c10c82011cb53d6e7ad8e4ca7b33e7477c827f20414f5e01e809aa7ab3e6c13c8ef6a08b4f548228ecf04f63aea822c27d20894f5677d8f9f04f23fe29e9c201040e3e129e8c195015203629e7c15701294f362838501147d44d62c19134a79741cc1c28ff6a7933e6c77b827f203d41161428f7e9f1b09d476f4f898d4609a27adc20d1edd3d5e32090b89e7b3d5c7ad8f8d06523cf27adc327064a3d6a7abd0451eae0cac7c453c78c82074a96dc65d25b54f1653e850514e94f0e26893c18b3617aa9a6c68926994efe2e585ea81af172c28285ea81ab035c06a8024a77b07040df824ca777010c023854aa773183430986fca76f180437e53b58bae48ea9d9c3c90192064a9c0c42327014cce9999290a6cf4d9c45353b18b5e16c41d053afa2de07da9d6c49100493f762c78fdca7571a6c24a52bf87424afc1cd53a982ee05d49d3c08500f200929d2c58b25214e8e33693a1914220ba9cfc56b0af611fa9c0c0912701)))) (q (q (ReplayFast.packedGroup 6 0x152c91b9244a58f10f49fa88a5110e4b1ab21d2f910e9590602181d0a5bf143c96f563f824e0ecc0c9563d838a07041b056038766580ab1dd50f1a9d1c869ed8720aba7493cae95639840a37aab1bc3b32be12e4e2a48b92ac6b07140e1839aac67010ca89563185920fbab17c3b7245d58b616a8b70ac570edc66e4caf891a060c65756298d820bc414c526b824e0f2493556278c7e18f491d47f789fa10f406487f6ac4b4abc07047f78db61fdab11c63f0d8d58866b883cf19cd587e1df920eac3b18243634d5dac3a141c27d8d5cac3b353427f8d5290d305c43d18868ac37222c9fb56198ba247c22a6c5d90b82153487056178b824bb2434c3c304ae1abc1c688690f71585630a86c6ac2701ac65d5611a26613028f9c43d23e556562e89594ac1f1464b06c4230975582e02e91aaa41f173490755078b9a541a95dc5d325754b7696e84baac13146c25e56078c0a0092b02c3b707d5580e1db8ccca5374a6c3da5601890a5352affc4890a1e12faad1d5a3114d57f643b83eaabf709841d155f985920faaafbc6af0f6957d602d80d89047208c0c755f38f3a1ee2973c4f525cd57c61db8b6aabdf29ac16a8a7cabdb108c75055eb8ada1712af4c4230b1e461c03d847aabcf01343f89438abcb1d1c9fc84bcabc72374aef55e18f4653fc3db55df85aa0faaaeed22126bd495e92b88a8aac746c4ab194f8abb71b0425f47f78e421fdc269510d876e0b54886489787de21dc44b55d982464792aebc2db293957561dd8358aba7042493d55d1824606328b4c5d322d1573e1db8cd280cf019c3f955cd85ba0fbaae5c3b716d947be27b91eeab931c9c97b55c785aa2b2aad8d5b10b89571639782feab87175c08c8188a69b024c9a655c18f064b02adfd1b902d156f63c083d525ed56ee31f8430ab7321dc1f455b7825e0de40b454e3887e144ca7155b5825e024c1bc90e2a70f174c9c355b38fe22022ad5c3bb2b5556c63d5951f074212563538494ab5f47440c955ad9d921712ad5c3b716f521164228872ab5304240c455a78ab62242ad2c479230f102c8c355a3a3f21ed2ad0c6a90f69567e1db8ad0ab3b098414a559b900e1ff2accc3c319e5565e20784a2ab2b04448f855938f3e1e8c6a550f7a1ee2232a97c5d32a5d5646457804d2385563e16a8ce0ab1b563416a82db193d563668882cd1991562eac58d1105ba31b2ac5c2d105aa325aabdc5af2af556262e986b32b0f0fa48e9886f0b4a492a689c3bb1a251dfe3bf87dcab0b17040c45583876e0ecc66a4d13876e344aac0c51321b1492627c80c9249155fe0bb85c4aafb0bac148557b8b860622abcc3b7075a3382abbc3c319dd55d60358148aac71fe4ab155539f1e410418f8f5caa6f17fcaa94fb58c1a102c309840d1f6934f6a9b8d3caae704bc1af557185161b2aab7c05101b14b3602392ccaadb010c8a9556b81fe0c52ab4c1ef03e2017c8b7556783e6017c1ad5565816209baab1c44322ed558634e826caabf06fc0e18290aabb07141839136a22b11b488a555b81fe0d6aaacc1790f560e82aabc63f0d361b12aaac69d0d89554e30486c4aaa31a74137554f8086047aaa6c61104dd552e0288094aa930d5c1af813306290d56125951504a50d4e1aa83530afd551e3d1879f1ac955162b285c49137180c30886c48bc3178444d5543890e13dc37293eb0f8d55062218480a77f13dc9df553f8c824492a9dc115023a0a6414a81cf04c60984a9d94f8a5c7033c971553d84c20e82a9dd1370efa43baa9cc1e904a1544e3229152a1ff175c87f9512aa6f0f2468955358bae1712a99c3c328fd54c6445922caa5f1e8c9c3552d8d721872a95caef28fe0f0c56855298c7e4dc2a93c0550131549635990868bfb140420885fd0bd5548e31e9521a7fe4e34362551f8bca1eac87b83a0aa3b06c453e551b8bae22b2a8cc52709d1545e0d88ae0aa2b01540fb5513a23e1542a88c501160d543e3ac94738b2651caa86c2570719542ea4d87c2aa13172c9d25507a4f6541692893a4aa0723444394b5985aa0b6c5ac550187ce498c3da52498db64922a7fd26307d553f6004800b01b149d694c84ce868349d41a054fb8776474c2d2920ca5e3167497854f9822a047401254f78d5a1ed2a7ad0751ff20e1482654f3881614bc2bf54f18a5a4dcaa77cea10b2648dca3954ed82ee124405954eb838a07041ae54e98ade14c418a835ca9cf407481385371ea553967b0906f0a6e41e2a71c48108f618e421c54e18a0a13e458b407591e621941c5407380e6000403a489b82e2226aa6fc97b12fa0092a39c11918b52fa62898be8a8d71e043bd8312a6bb173c9ae546183825182462c2851189502e103940aa3cb1d7c8f253918ba64e4264dc5ad19351dc6093877091cb1d7c472545f879e51aaa10d47328bd4f3e01e93cea82f085ca1046d38eda1b4a89ac5c922694df634e9416867f0ca419f427384e64df2976c5d925d9533e2f294ce8713190c1c452178f3e485a0a7c053029d53760558266a9b717645af52ab8b0e4aaa0e5c1b9039522d601a88b48ea71d4c308860b0dfa1d543ee52778b06172493b51e18f3e0eec8f054bf8716219c43291d511e652faa6cc82303214eb627784ed088e4eb2a6bc5e90a0e22ac4688722a2ef14b48bb54d589f610f426654d38a5a175ca68c5c51937) (ReplayFast.packedGroup 6 0x17a427f8a732c1a29dab69c2831d755a769cc8a78acfb17342c191f0ab5b22942f7553b8a9229caa1bc94f27f62e14b738b6aa5bf03fcaa750ad8f76094a6e4d2510285314631e8764939f4b7c4e781b10fcd273e2c5935f114e19cc95591f9114a486496f85d9031606d4b3c81092a0e0da44e78b2106c617343cf96e907a21de4b1a96f5162a1224b4e9373215a1304022811f0ff20c1c1ad49cf8b160424a83837506d2062c0da8dc918a21d6419389bf139e56b4296858b0212541c1b1935f114e47e42e68179286e1aa43dc879d074245641468ddc939f162c9af88a723f217343cf87b90d520fdc4e74c5198a254ecad6c3d115c554ee08a811d0b160424a83836302464d7c45391f9114a037c2e681792c6a50dc35486c30d761ecc2d2879d031a0e841cf80c104c259b457183092da644daa1bc5d915c642b45569635286d4c8644380df019206342d184d098a3162c9af88a723f2229490c80df0b9a1e7c3d986a9139e0f4462849cf8b160424a83836326be229490c80df2c6a4c844e7841b12823144555943785d254ea4e7ca9b2c6a164429681790bb20ba49a981cf139e178c244960d0b8a1304ad684092df9273eb1a89cf2a762b6a990d6e7153658d417489192a7631426e4c11d0b160424a83837526be062c0da88a723f217346e4881d2642472c56053218b2214b41b181790bb21d6418e8327137e102421691251f1637741fb81c52dfa4c826e4c18b036a162c084950702464d7c45391f9114a037c2e681792dfe5bec2d2879d293606341d380c1074259f42f194370dfe0ffc6e456ff823a05e43cf91cb0f721d6418e83270d5226fc216912528ea41147c583992cf95bf63d687af0f763b243bb879aadf71ee43578b26aabb0c24aae56f38f3e1ee296fd6f303624b7ab7ccc550eb2472cb7bca2927f6360a96fc58b26be229c33992ab1152493c452888701be4f8409181790bb20624084950702860dd403296f72df2286c6be8cb72486011496f56f98a365be40c980c101ee0bd44d193fb18fd5be61d3963527f6360c1e78ceaadef146cb7b80f705ea3194b738c86adef13140c580c1032606342d194032dee4dccb1256f7adee0f3c6b89381190d5bde632938119cd2d065a08148adeb2c8456596e7879e5b9ab79c18b0fca06d2699cd351a663154b78c759239559ae27d966b164159ee27d967b15b95bbe299853106255bb62f287ab265e12fc25d863f24c15bae31d822924bd5ba6669841b1a715ae606496b8adcf1e7ca02874b11f2155cafcd23926bd1d2e3a59404abcb0eecafc851b07761e7c3e281930f721b4406086a92bca03dab72c58b06da4d2a3a5c8f901921d2ab71c79f0f895b863cc857eadaf205492780df11525b5a267d2cb099d5b7622284eaacfb176487b85330a5a16e49b9811f04d60114b3e5259a1de4964b6e56df98ca032463f5661999e03246904fafacc23ebc6b756618a0e5982b6ec7bb05d6094ab6dc3cf0db2526c3e288f92db348e48ea96d7a74a167c94750cd8eda433262ac59118a95b562c59506ada73ed45234c5198a22b8420d8ac2ada31a043cd56cf8c8612e29d9d21901be5b3c0938c5127662b42b67cae315861e7cb66c3cf28095b2e2e685ee8ddb1ebc37695eaad93006400f840b01b213aab63c12303255b162c5935ead8717342c59332abd7178c244850d2bd648c2ad3c4f72b4d4e7e049939ead8348842f856bf8ac6159487b56bd8af60d7ab5dc0c30dc21fca9cfc597273e05a2b5cc3b703255ade1e18d14ad6b13fc5e056b389fe2c52b58c48d01655abe36084bf097a122cab28297052a0bb4899532f8a5e4cbab56c2cd07d5568628c84230a9212f43ac95a0978f25c49fd8bc6abe7176497685c50d5257cab55c10911595a8eb518af0ad53196c37e56a7898212f42448524ad4b04bc1bc945c80fb01f4adb56a38a0e2beab50c5cd23955a7e32184c0ad3b1aa43dc569b891213b2b4cc7a32d2f17349af888b91161ee2b4ac3b715855a4e2e48538ac070eb4b015691891257ac278568f8f465a3635787b8ac2f1b04b0b568b81824cc62449330a7f714b42f184890a1a4ff49fd4a998bc62a6297ec88701be16942d092fcad1310bc2a5560d8912142cb06568794fe5a1698d8a6ea5ff17642e084c0a4ef176408492ff24ed5a0e2bc8062ad0319b420e967f90fa22f2b3ec69d098159ee7ee8ad6acf305e49f756778a9a0622b3ac3c3241d59ce244850b25e559c624486f724c14f0641080df111222949e084ceacdf178c9fe9260acdb0324568566b9fba2c22b28c5bf097e145cad6c5c30b7e59440c453fba7f656b265bc50d09124ff42f1843f196e498435e842521ad498630e8ec924c159a62cf85eaac1b1764b065667914a471a9e1c82101be222445293c2a6571224286932aaccb14549955663ab0a12ea915c1112455595e18381069fbf13ec92b93f69f5f141cb2b4e9b9d363ebc0ff8fdeacc313fc6b4565f888a15fab2ec04508f5550e2e59542acb7493c93d56598a0e14146b3565789f63602b2ac63f0871594e0bc94948aa30744899811d0aa14b663c092d8aca313041c4c0450711593e0f38062ac9b0b6c1f54b5996b22de41668b66ac8f141cb23564b91ba0faab24c5070be1591e45293f4813f027c93d859f2a0944e6171913903bd59164358838a46f)) (q (ReplayFast.packedGroup 6 0x5b24b37867f0d7a1e6c32190d6996f34cc21681af15b6328c0d68cb70f3e23941dd879f1a6a4d7c2ab85550b121f0c47c91d5162a064c244929a9a6b0eec3cf88a501be48642ac87c5162a064c368968a9a6710b40d78adb194606b465b837d0ef204bca7585cd0b3205e42ec8d330b0642fc453867323f234d46c1875f0a721ed420786a921ad34d63af91ca9a67287c6be85e30912143437693fd24c219fc35e96cf0f35328e21681ad035e32dc1be87790b9a1664699967902122c842c190bf2526229c3ac86730f364a0439f8733194534ce3cf88e52dce10b40d68aca9a1f1cfc39984bc996f0df43bc812f29d616640bc85d90a6a51cc75081192bda1d64204840f02d24fec0328cb715ea482458d4cb78b9a32dc904966b0bde229445391f90f6e59b497e4cb78b9a32dcb358d710bde162421e9256996f1734b7391cb2c36339a56dc42d035e06b40bc85d91a661e742df8d351a1e32dc56d88e516412b6e2e68adb243a4ccc3b885892537030458a92bd16052b6e1dd8add0b0642fcaea88a50abe037c90c81930f8a0304368933115b532de57e85cd28062b5490e8a1b143e32dc9e04d0f885a06b40d78d351a1e535269ac5cd02f21764a398ea1023257b43ac840925364ecc90491d913d64fec69a53b382f217649d996f70b9a05e42ec8cb911c25be29d9c9dd27f6348294dc535253534ce21681ad1a66541c9d98b1b15b72c5490e8adaa767558c59093b3217d33661d983b719b1558eb738acb243a2b0aa83c1790bb2122428695eb0e4e12faa01d4031af95356a6a93b3a7662292687d5071642343c85f55078f3e469c4728adc9a1f1d7c68754d5a17e2bdaa31c5890b063652a01d21d1a414f0669194631ad534ce2e6842d035e06b40bc85d90a6a14b4a398ea1023257b43ac840915324a6c69988eb24724d7c2c48adb1ad2480c6cd4d338a6a5be48ec8d32a5371734687935f0bde4fdc2ab85552cf659ac578836529f5343e2e688a723f2472c57e91d915c52f06088913491e322949e0888711e113461b2934a885b17640bc842d0f56179499784d11a1e06c494d94032df62f041ea92d90da253549f79495269204249b992af060e4e640128b75008a0edc16a924307d6488485f96b52d9553565e58583217e23943af88a5114e1684443867323f25a4c3da840f0d52490c25e8bc50a3253545d94bc18f5617940bc85d927de0424b1b93991782490c24480450b8a14cc08f5403885a1dd494d84d10bb205e43d585e5265e14b42c885c5091a122c24494032cf20474a4a95632a0e4b643fc96a90afd558e2e683b306ca47641f4934b0eb221d42c4854924722ecc5d684ff0bdd541e2e68b8b170a13fc2f788b110ee58dcaef8b6aa86f474c1f4933f8b4a4cfc4375403885a1eac2ec81790bca14b42e28489091a12143ba929b1a1e06c426885cd265e255c5d08ba709fe17bc45288872cf2500c96c95630da253545ce540396fe049c9908b6e97832f045ba8b870192049c1b295af07d113462ec858b09a20dcc92cd6ab2a0d134621685d91a1e06c426885cd274a229c33992ab14361dd4454924f0b16048c0bc87ab0bca4cbc0c4810926e6541c0a1836306d20dd40328d2319020f5496c934907421a8c07f830924b21b3a268cd0f036210b494d87ab0bb205e42f2852d0b8a1224245848d090a17349d288a5110e162c997949503120424a7c950706c60dcc1b483750eea500c3d584d107aa4b6409c835f0cba1bf2268d6611a42134466754039a4e32141ea90eea5371f7c2164d0f885a062c5e3c7e10369273e06f92190f8a1f1c2d294ba885b273cb4e842d0316273c1f081b50a36343c5e38bcd0b0642fc3af88a70ce647e494d9692978f273c0c583e1036a343c216897127c2146c0bc85d9178e1644b07811d022a500c2c494371769500e29685cd0a364d7c45288a7110e47e4ad08bb509f63874af984852bca500ab07c5cd1fba31545da875909f64fdc45288a723f21edc97e95e581922deaad2c6450ec950de342960f08461234ad2536f877621b443a88df243248e49b78558885b273c0c583e1036a343c3cf920911ca1d6421691a7170e1de4a1b85810aae1554b7494fb0d0a0d8c3cd54378b9a0eec9af8359114a229c458855f01be48648fc88772bc9469e3cf8365241510b64e792090eb2062c1f081b527c2343c0bc85d90a92315408e8591137e10b4a1b87792dd2469c8a986872dfb0dec3cd56e9a4121d642ab85550b1253ec1b183710f361a1c5a551a78a5a48243cf85cd07764f8428d935f06b2229445388b10abe037c8fc887703261ee41f483eb01821aa418e8327059203dc9768f8b1bba469c24681c529f150de90487590a921734b749333286d5ba62ab85550b1253ec1b28b809a1f343cb4ec3e10fcd343e28d83730b16048c2e6935f2a0e479445288a7115222c408480df23f2493c43b814907de0fa403282c9076e0eec07b80c1031a16943db875918aa343a4e7c9cf2d3a2ea42ec96e92df72e8cb559398add31734b748ba716de106cb7388f9174248e4b0685e917395ba62e696e9174642fc3af88a723f2472ab74c95712b205e42ec93fb17425b9c5b7569d939e06c43f296792dd25a72a6bc66729ad5a76084969cadeb0a548aa8290add306c453f85cd03625474b7488a52432106c53556e98bde) (q (ReplayFast.packedGroup 6 0x1e6c3438685154e2c0c16885892e4f590c1f552f98aaa4be2b92c3b92e471734b90c58b252222c443b94d4a4cb499449acacb0fbe2c7c16a8b1d126a29e47e0c58b06e63f049af571f8ab61352b8ec3ab07d15c6e4e7886cae3326cc30e56d180c207caae3c3b107ca4744b7d51f18b9a162cb2191f0a4cb469c59051cd85aa0eac1f549358fc224d457b4e2f86e25732548c37f234124de55a87a301be490249acb1d03422a4449a8add24ca10b458685cb0766049c1b291d307d2169443791f90f721ab43ef8b1e926b24d41db8aca926b0df458e8599126e24d43ba971915d256f41ea87df239a2c7c2e683092b8e0fac437887511ba47e491c85a50f6e17a4717875916065b44982571982e2173446e83eb0fbe571c58f526595220ecc093836524ca2ba2b8bc3e10f7a4dbe38287e6a17b21b49b788dd2432155485e5715834a2a42905c36d24155b061b9858b2d820fa2b89c14d2e2303f408f4df98faa37e2944c3bb139e4a227efc589087a3f7ab87d6350f561e041d090ef22d55c363ea86feae17195c88357098c7210dab83c49b08aa10720fac56b069a07d28cfc34d233d5c16304868cae0704bc2cb95c0a2e31b0425e41f5a2e207d402f857ea0a341447a08fa306463e2a828d0511eb20c847b6505186560c7c82857018026002c04a546d8e1251b29a7c02f269e01bab7fc0a7234603344098840a3e30db48f8536186da4d82b7dc0c92bd3049c0c94fdd8a3246c47ee842329b60454af494f8adf305cc0cf512d822244b4955527581920edc0c893f124e94cfe2cf933ea6cb4d9457556f7888211fa247c48f09e15ba656782dd158d5b4e00a801b01b55b3e00580ab2de92f763568bdca69f4d3c0e556b5a266454c31d847ea6cf121c27b86ad26ce17baa03d40708395ace12c912f03c15a7e8aa829503a15a7647592392659581e0df960722a55a563a88310ad271764244850d2bb55a46025968b805201bab3dc625115e107443e8832ace3058404a55d5815609ba9f4d3e92ba956c63d585e52b6151561019454acdb41447d1831920bd59ae2f38173265d569e1b991e48f83486444386e52b4e1f02b34c69d0d320e82b30c4e909da111c06c56378d9e004c0f95623a9561d92b0dc03f03ad583e01880b4abfb084ca0955f3809e0a940f155e580aa089c04d55d79f063e4c1038f709e7f3cfc1918f94a7d3575c9f4827f1df5575e14282811da957567cf96d327d1233e8b7930086871db41a1459b8d4a09a2266c8cf11aa221c91c85ef0be2166c2a984ccab5f14b42988764a67b0ee499e522f876248baad6c7810fb956861838345004a07341264bd5832606442ae855f0b46169426a8bd50f91555e1a49556aacf115c20e5565871e1c02ab1c28d2a7d555e11281eeaa630c3c18880150c1607da8f8c3a907d1479e8f8855523cd541e1dd94d586e60fa2a3fc69d2335513e02a822d03e550861ab860b0efa559aa01c13906b54fee1dd8adaa78304bc3bc93c0a7f31d7c89a53c386ca0f929e0c37d29d54ece045852495b7486406f8adaa71f064c0c885572cd1134e41093c31112154c26951978ec616448cb48ef91de51fa9b4c37324cd326e2e08c9aa6bb160c9b453218b065a4a96bc77d25ad4bf62579556a5b316149ae517fa89e5082353c6a72ac945f61a8838f22fa45fc13744638b1a118a8f0c5cd23c101de0468076a527588c25d5277884646c47ee858f29b6042408a9187271e050a92bc5cd2a624d7a913c7510ec948762e6888aa19b1794b384d358cba470258ac127219919fe05595f4885b19fc21681ad0eea17640bc85e50f564cbc2e69277162a04bc1ea92d906fa58f436891cd06be0c2432e8d35243a122454c86f5260a5bb427985ef116222ac43b88d12bae489c92b8aaf076e577a913c52d15960edc709521d8cfe1eac58a92d9085a48743ba83d5025e0df4949835e9c5f17bc85f96b29a6b2c54216867f07aa06b490e837d239a0c243ba812f06be58f43d592d924ee17640bc85e5265e4a4c2448a99260a14b45678b1f076e1d7c717863d2d3d2c5693b867f085a06b490e87750f5605e42ec8b15153234d491387d52dde4d22913c5cd02f2176497b9227074e155c093935f158622c416a95fc9a6b17640bc867f0f5610b40d6921d24ee2c5454c852d15c234cc58f4b158b9a34d458a83b32d2934d62e68ae107664bf258acd350bde42fc2f484ff162a57b45804d35914a22c406f88772bbe173456190c31a6a16944728acaa5fb2c645708acf024e03240c980df114a42fc9fb8b1f2bda2c1a93bc67f085a06b40d7921d0eea1eac0bc85d924ee04bc1ea92d906fa0d7c9498a990a5a2bdc95ed39925370424b3c529382f243ac1d05277885a06bc90e81ad15f6173433f85d902f21eac56a812724ee2bd454c852d15ee42fc45288a701be47e4563912b0b4a06bc0d6852d15ee1d7c3db52278f56179497b83a7244d49de2e684ff0bde22949908ac6a44f2a642b696912462030427992270bdd495eb3c86c324ed48763ef867e9a6b51cc3ac91d88cff10b40d7867f0fcd34ce85f88a501be430c2d288e4997357f44584cb7997256b2651c22f05fd2c6e9fc8041086e190c3cd499f8776267a56dc191032616942ac467f885a06b456d8ca3196e0df43bc812f29d616640bc85d903162c6c244850d0dda) (ReplayFast.packedGroup 6 0x5eec2ca890113962734522813f25ca2742523c8a5243250144bc4a45887a13ec946814908be18941bb889c94870eac4ec4a178f4a1b5c3e249fd8ece1de44f683af0f85215e9b4885713261e8c20485cd0b164d7c45391f9245a1d644df9595131d215e44988570fbe294452794c726be22c443b91cd13a1278e1bb95cc93170c0c1d4904290af17943ba859129e60484bdc898b02121024206852f02e626fc2eb85c50eb21e7442b89e90b160dcc473d25326bd215e1b683a9218a0c0c429885710c6239c908838a93171024a5649638b221de4a79493393fa291c4998a171a66258c522858b26be229490c921713c622c443b88a70ce64aaca838a4313161644bdd49fd948a5f0469989631316048cbdf89fd0f5617944998a1702f24cbc2eb95a714855f0652297bf13fa1dd462c87df27715efe69989631266285c00f80192f7e262c8f889e3026e0f640d180db2df15efe699896312664da450b4d33948a10247508a431266285c297840b0b325efc52394cf294e04ac4f18d3313155efe2048ea114863e563cf88e49e87179c0bf932e863f3cf47a1831b063e3e52b0dc2412c354d1e088812506d24d1abdec3cb273524ce0d88932af771de4bdcc5e7026e53cabdbc5bb0b6a15fa946c58925195ed69dd81d6aa5b1afca9657b390d6210abd8d13b247d5ebe3229226af5b066cab757ab847a544abd4c6cb0d2e1b1c2ff863f24861bf2b4ec5cd2d3a4c92bd3c109266b049499a57a5851e446abd1d1f926495e8691c96caa6bb1d7c9ae579fa6be155491e579d8b164e6a0ddc1bb0c9e22e29acd35904d61844189579b8ea60c4abccc36d245d020e16a8082aa870f2caa15729ae520e8abcbc1fd202948a6092830324515e563be830906b55e4e0d78338a4275d6490957918aae47d21a0c555068144c689880b4af1f164462d578d8f3e0ebc041c0830f8926d61b989b4af174eec9ba55c786ca571a467d151119d2ade55c8501156d14f62e8853ca18f317c8635567805e559abc4c019004604eca7953838ebe0444955836927055e1e7e482131f7114f62c2853caf0b4a7c72f578387925beabc0c519097d4a160359284aeff3eec78e82b11fc951c61a49470a3c7478c96c577d8a224bcabbdcb5b024e2caa2a8d1490aa1231624f88c4a4a349449b057798c6a1c94363567f8196204c41b46698c4a114c386841d2cfe19a2bbbc6970e5226dabbac19d01525dceb3080dc8fd306f4053804b0fd15dc6450866caedf09c40e851838072460abb6c27113610796026864d041a0792bb5c271007e0742bb4c05302aa0252a15c2010c9a013ca15525f845e497abb3c029093a559abb2c6110ec95d8e24e8afeaec3190485c90fe8a7f42e49ba87652c4614fc9dd575f8eaa0c52baec59124895d6e3d188e4ab2b161caca57598776273ababd4ef08651566479881f0f4a15648fa5755826a15faba9c1190b2605a293cc6e524f15c7e2d0971eaa2f57741f552718ef20d7265ac3971969496693881409a771a2cba34d398eea4682693c55f247934761e7819099af0b441f24c0d874e0faa5c5c3b92a852b865708d3b2a2e349c0d68b8b0b164d7c453867319ae34741b992ab1a72175c0d1925918195c763ac87b48b4f1e8c29485a72649335ea8b8d272ea6303469d971d03422e2c2c5935f19ae22c2b8ed5171a4e0dcc0d08b8a99af21dcb8e8cd6aea734eca8b8d2726d22e2c3d185cd11ca34e4a3987592ea348b447088eb01be48e48fa974f8aae4d7aba6c171241d5d2e9b588a6ae9316549514aa78b9613dc55357478b2a1202ba2c1c503820d5aab3c6252acd43f60bf87ab07ae0e8245bd145107643f42fc88b69d37091434641c7838e3de41068e9a838f071c10c8e9a906b20d40f14f3b9e763ce422b8e469c7b00bc71e477f83e251c43bf571b8db25c6cb1757438c6a1b12ba0d47b0f355cfeb778c4d0eaa1712b56c3ab2d594a1e9439290ae7b1f3c2e254d982e25362b9dc53106295ce616b8c6eae6f02b406d5603ac065cd460183ab17e15cd61d483b117e540be815902f0e0e40b2b99c335231d442688480bcae63115ca0e54a78bca529ab0ec5ff2c395cbe66d8bf5077e333ab54c57f0d3e5aa2b96c12f02560f6ab95c74505f95ca60bc839521ed5c962c69360a6d719cc95546538ca64dac87697178b2210da8ddc68d0ef246ea9bfd37f218242143839086a6ff42248478713212509ceb8b937f04e63f92b8bcf851f3e09dc7bf529f842a08247b94f5d9eba4a7c82f5715ae2a0c741938f8aae2b3e3c1909040a23708ec88d408b80fe022cb3ac02522d654f2a44c19b291154360b281530afd52fe0ae94bea31f00b4a26918f216952fe01e824301ca552a935d19f2ad12c86316828528252bde35986ad19892b2e28285ee94f324d457b8acb14f12c7e2ff8657163b1d943cd4b0d86ce49aa565c93515ee5c54a5f8b1d126a2bdc56587e116421e7c90e842d161a1ab43f28b1ea97f5b1458e53eb8ee6313293ec22f1c5949963d28171078e52fa574c1712ce92b2e49a8af72e2a2b2c49a8af715d205c41e1926514f306bc53c5265a41e2c7203ac30300ea0f02581c7a32a192b763cf927c954f1b9424393eb280924d649a8b2115962c74b928a7924ca2b741be8b1d126a2c8456583b9240e1d64b928a792e2e2c7c2e687790b32))))) (q (q (q (ReplayFast.packedGroup 6 0x17943ba89f109ee102420592c7099a261c38d85950cc65e24047847e8993184c3068997126626240d589810dfa56f44f644138f8218a44998903145e27f420987df13ea266a209c9330c521f044818a2f13fa06c43ef89030e0a1004521858b0246291c47f81f9134a24d437086dd0776526c2f896d92dae229445388a911f24fec4cf88851106542c06384cb0992167c0b68769139624044e68a4512aa01a422e84132d75269652093bf114a037cb5c89d891ff048c47f8a41147226b42e5806b06ee42ea47fc1230b16100449a86e10dba0eeca4d85f12db25b5c45288a7115223e49fd899f110a220ca8580c70186132c264859f02da1da468e89a7134a23fc4aa8a4500d21fcc209845c9a3b0ddc0a4806b13952a9e10e82171c99291e51589351391290e3ef81ad12e624d44a649fd948e2a9c96389fd14852a9e48187df147224d44e54a4792062624963898694871f7c5204a17a7ea5d6445242ef8b124b9c44382ee8f8318a43e049fd926a27324fac6e512f127c6356898893db1b5c4cd4955913a189431084a29243165423f4911876248ca3e0c933125e172c27b8911128224843f0894712aa06a448591c7114a1e7c3e0891892ab24bc4888941124224cc27b87e1128e243c48c893581921b941e784d317a9248649984f7090e249c490890f2d96229406f88871232032496496b8924324cc3ef8947124e13dc2e585ef114a48644908f9514f124862c897bb242e2472488c933125e13dc0d589210812184c30287050a461b1435690ab0dae251c3f087ab124e244453c89350bae3d0a49acea103692446204840b265a1044455892b11a2165423c86630d161c8c16e89108daf172c6f346298dae18a4487895512662464b7389ec8c53255436b8629034a249a314c6291216162c9af88a5114e48643398935123a485c4f6c967128d24d62f3813712c64aac49a46298bce18a40d494a9128e249c8d3891c92ab1b5c0d589208daf06c436b81ab13e21b5c0d581ad12aa4f8412b89f51aba4fd445289ed0246068c4c049ed81be06ac49981a313025ae44e346d78346259c36b49e58192347236bc933081210340d893e11efa176435484bb085a13cc4cd8985132e1b5c266871f05aa25e24d5c5d5295525de1e5979c92cf1eac2f2840d0a5e05e49884857847e55b237cc1a3127917f609b96f88bbb146c8b844f58b0617f21e0c759137d06ae1e081ab09ea1f844a344f583620f0218fc31f1e7a0c741908f3e878313d41e089331446256449386f9142213ec2e689c911b6177237cc4f507822564511858b1266240c51384ff0b9a17ac45391f904ae4e4450a4257881210342ec8f5e83570f040d5892704ae17760d1898485df22949df425789ea0f040d5895905de288a0d5c1ab04ae06944bc425784ae06ac4ea82ef878e5d3212bc1ab09ea25320d5c5dd0f7a18343098703003e24cc37283c5003206ac0708f350c260e0c00f826f0192095c1fb900684af095c14f897705de40922eec5dd034a243a2eec93d09ea242c1e2974c89eb06bc27a83c1124d169e049868b298113d61e089330362288c20484f5142a42bc50884fb1d425a7450f44f5944610247508a1f09ee5a721e0c96710ae0f0427a89330bba25ac37c84870ba605c42048ea10b4e293a37cc3c1147a1be452e93e112791be61e084f512d6259c42b8171075a0e0c37c89e9024e0d948e946f98e0a16641f089330c26185c297802308161834a5394a906fa1de453086f90dae0c5470796a506e226aa4c7c75f2405259e1e084f5034225aa42dc36b05ba0f9a42bc993078324cc42b885b0f4617341e083ad02e2254646e896707d2155c9af88a5114e218c4a843c193da1e8c2cc84090022008c00f801913ca266c45283af240e48643ac83c129be52a42d4923b11ca263a4f6d4cf0242102c2978599294e0044011801f0032259ca6f83a913ca22c443b91da93cb17349fb85ef130e13cca5b890e92cf17343d183ad02e2474c8fa881f10ca25468fc838b063a48b242dc85709ea24cc4a585cd10b64fdc4f285ee90b705c41d688a501be0644064894c90af13d449988570c52179c42d8951026e5eec4b1859512ce257427d969c90b71734314885b12ce27b4bd188a693db4fdc99689e592ba13cc27f934512dd216e2048591137e175c3ac854b021248b4469885b11d9215e27a83831266184c30b87a30f62215c4b983af2cd617644b08aa71299215e2e687a30bce166409594f310ae2294453921923f227f41e089e5264a29524f2c4091d41215e85f85e72952102475089e5234e2952314c12b299d13d642b893309ea18a41d787a313da048c0b8874b241e27524f6c7a3075e264c2c58a4726bd18a69b4899a89eb185c42b83830c261ec4499966b0b8e175c2ec84f514c2295452091f113da5eec2ca8a4314724b4491292e5027e3f7a27ac93310ae185c1c186130f6259ac2eb85d90f4618a45278a3d241627a4bdd8595146a10f420884f513aa0ebc3d1838312661024309801f0c1a1b9493c870304de5e3414f9008920714749a24629875e185c1c186130f6259ac2eb94c70bb2171c3d1840126be47c41ac9207114a229c458855f0ed61da490c91f910ee1f14a028a170f720fa41f586dd0c520ddc699890313c222e4a97885105c534ce458887707d222a492788830802) (ReplayFast.packedGroup 6 0x52240cd828b0fb624cc4d086a709ca0e3c316905b0feb0c64826462d8c5a273459087f5104e127c8a289c2939b3b2c71c8efd1dca3b8432797328feb18b45908827105e45143fa89c328da528a4e1d0891fa2415c74390490c9e0cd4a2649a181565984ab289cd1c0e0c6470449338fb6066c07480ab01b2016402483f305fa268414589c905fe091412381f904e2522426c89330a16270c2604933a22a24cc0da49d1a19e0f6a499c13d0a4e11344e8802d00e21ff441481cb126641fa4e8ce851d1638e4250803a8fb7066c07480ab01b201641f982ff048a091ca4485ad0fb659840da85d9030e438c29347db8b56066c07480ab01b2016402e83f32912178c32891c10fb615fc2cc81b4939b178c2728393286127260cd80e907e60bf417f81f9047620647b982471ca227247cd804d036a04f475d8271005201b43fe8807016a02fc052849f1efe0a2c7cf49c99ca220647b983f30336442c3a18fa105fa0bfc13881f91392036405080ab1efe271e34a82b3138d27261f9874305fe1a2c02c800907e61d0c17f824503f20bf40cd910b1f42394440c8f73138627224e5c7790eea0f7a4e4c2710a4e1764b538ebb282a3dfc34a82b3014a271e6f5912f04b9270eb84975303690e4e1ca83929343002c004912292f31df48c44963959a0b54591494da43a17c248cc17f262d137e1dd971a834f069c06184df0a2a246226fc94d09be24624a6c1a7144e27644ea8eaf1392030c205840d09d603042f1879f268a272c9fa88a524324fec90b8979138604dca548963129a56544e844df834e27549a289cb0a024f844e641a793ae030c2068613081618344ea89191d5e27240d386fb148a276427480c101a6144c4bc89cb27f6591a0d3ceaf13922464302861313ae2754061840d0816137c4bc80d318ae13c427589cb0da213cc2878e6d0b124fd44e686c5114e22a4455888523f2493c46893910e361c7c4e3817f034e0f5c79f819f129a398c22b812107c6052226fc9190186102426f92431399137e302861313ae275448c8eaf13923ad44e5850727ea22ac46888a723f2221445280df01861034205849727221ab436289c71d3a137c27886d10e361c7c33389a11e7e115c0788f3c9e7f1ab48b44f3d8816030c20684f113921f5473183b307c6270c1bd8e8089bf030c06084df2c7e56f44e14e9d81861024206840b09d613a485586d101c61c6c22b8e9c9d6b17340618409081a144c5f494b70182253409193a5114a037c921818d139a1694758c6ad24393abe0d889189d2f069406c4e6d8186103420596650a1e275c35689cc9cc7102484e840d0186102c2758be91cc640b4736845701e23a5a736c9cb05aa2842731c0c3081a102c07a84ea9c9b115c20f47318e624e5271ec3bb217907d62be81f49c1f0ae4b7f4e05ac065cba49ac02f2cf500ee01d89349bcf00a47024d5d81565eb2699c62b2e0d34761d99734993709fcafe425784ae3f7227ac5cb09e927c629989f093db007c4f64b19851a459256ec6972ef1298e0328e3c948f18bc8c149a9807e5792119c2331351278620689e0948b3ed40614a438b72326a24ac03f2f5502c60588494945f17548cb4a27a966030a505d4b50185281e883860923351bd637a90cc93fb5d1489b49f98b5e594204fc58b013d27d60c1951e93e315c4a7449ed803a4c524f0d6c9018526b62e89324934b1624b24499f8b1649ea4c7c1710b9a592a4c0c7ad25ad25562ec85d7087124d63199307039524ce31690b4920324049c48b20920300cc24f80b891ff3e4c1068f70912334345bc933915c11f1e2ea96888f831f043e390d3043a086c73147c78f8239747dc821f1f911f063e087c7040a081c73f47c78f8239b410690148f83080c10582091ced1da63e087692bae080c1058f868f831f04bc3820f042e3ef23e0cf711ede08747bd476983f60804bcb474b8c025d9237cc4f716311b867588eb5063a3aba36ecec71dba0afc75346d7889a112a314c3b915b9134e3cf83cf0e951336204840b08f2039c23f44c9834629e2209c6e507721f1a0d5c5d1131d030e20980c3035624cc50384c914c213341ea89d5132627a409387e11446259c51e96b91042222492487df14b9133606181ab140e132453087750c26183497b87df0df9132606184c9144606c449e44c98186104c4c98933077610242648a4f0bae3a84a55896b0997042409183732a0e53ec43885552cb513263cf85d10ebe472c4709219280a2752209c0c30df110062c597992442035a061c7c10346030a063c4f70b9615542ad85eb25962242061c7c10c52104c26480c3139a24cc51f84ff035627e436d89352772290406487752b7a4bdc4f083a7018d030e31487c1082613240d589330b9613dc26680c30bde22944439249138d030e31487c10826133426584c90fc21dd449993b92b7a4bdc1d380c2818f134cb7d40c38d5a13dc2e58487080217bc9b388a5114e22c406f8887110a21dc92484a3139224044e180352c9a58fc86180c7018605b489844cd899624cc27b85cb099206ac50587e1144e17bc45280df2772275cade80c92c7e2b82265c93309ee13242658a63126a275a265c93309ee172c26484cb0bde2294443924913b1132e36b89328993265c4c489330996266c26486db12f1132e36b8996899313244998989132e)) (q (ReplayFast.packedGroup 6 0xfcc2cb815b09b243c43e9809308fe272c8bb84390c862a420adc597139a46944ea407d89ba066c07480d900e253f4a4485e307e60e9c03e85f9036a53bc4e585990be61f4c4e484e50b761f3cbdb83dd07be1114273839306fa4f04764815b0f3618f432281090eb2411414b88d9240e331a272c19b07e6272c074807d036a1664a4485f30bc613743e987db0ada26844e484e50e5e1f9a4e4c7450a4d26863ea87df2a311f6e2bf85c500ba4f423e9c571025e5cb41ef81792e7917ce2f185b9235d1396274977509c501f60cd83f31396522424484dd00e2178c07481b50b3213941ed83dd2e5a0df43e787df0f360bfc3e992cf00fa08b49e885f28fa706141c485c52d4e18f4ad744e583360fcc07481b50b32272c03884e506fa0f543cd87d30fce1cec4fc47d382f2066c0749489091253f42f189d90fa6442c4e447d387aa0fcc0bc948909ba57ac3f344e582f2066c1f980e9036a16644e594890912137403883df0f9e1f7c17f967906fe13943cd83a307125054b5345f989ba52242f183f301d2066c2fc83df07b61f4c3ea87cf02f2138c0da87df0b32149c27485b9092246b20add4fd02b659823ecc5ff0c021bea2fcc5f902f20f5426e8071033603a4a7e83f3036a53bc09787e70e8a1cec39789cb0b320df43cd87db02121f643ce83950f5a1d943229045052e330c65d85852c311f66a44819b09c61f644d0835c8fb704bc26e80e903361f6a2fcc19b07e603a416483a7018217e23ecc0e900b657d49e880ad09c613a22fcca9315f2536457544dd80e2066c07494fd07e652241d380c10b8e17640c385d7036a17e43ec82fd05fe1de43f385992b6a56dc11c837909ba0f543cd8b1b1aba0a5c3ac86a913e22c3c53c8b0516461044281907a93e329e485f88a5114e037c8fc87b30b4a1e8c0c88a888fb317e40cd83f301d206d42eb85d90b8e16b4038948905920e9c3a2873b0e5e13a4b3092f30ace15e405587df06fa1e6c1ee87d92f5e0a5c8228339157a2adc65c85ee8bf3066c1f980e9036a16c42d785ad00e217e4a7e948907be0f6c3e987d509ba13a4b30856701560e8c3ef82ff06fe464c3cd44dd830e17642d585e301d213743a290f12a1a149c9cf91a10c8625524ecc52d2a69036600c801f01b1275e9fd88a493ab4bcc8fe84912add27362cb809323f927262ec92dc93871154bb144e38bc615b427185c49343178c1a985b909d120f612782fe8fb753f40b4815b2add1f660bc812f01d2066c2d78187074602ac6ae95f5296205a237ac0ab01b1126e774849b1dd919f62ec84be80e31d04038433f9eba0cfc7a083271ed918b6b8a966c8937126c77345f9802a006c06c45f393e21712272c185030e178cb9f425f8df647048da425b8b7a16ac0c4415b8026007400f911080e3096c0ad825f04b6066c1f9807107060f7427294890bc61f642f985c484bf097c12d862d07e603a417f823b05fa176414b93ff02b517ce1f980e9033601c41c183dd09ca17cc3ea97748be7096c074819b2216056a12fc3f30c5a03a417f823b21f60bf212dc3f3033601c41c183db01d20bfc122881913e101c631683f301d20bfc12381f905fa09c440c807104be37a46f7825b1b79097e03886d102b718b41f980e905fe08ec17e82970c6a139412282472912178c0cd825f02b617cc27485f9030e44f22fcc635036a149cba1889b2a6e165c0b486150c265cb4a008ed28be7178c89e818725aa06d20adc4e50c5a0fcc07482ff04760bf414b825f0c6a52242f1819b0bb21aec9f78a9902b6102c222805d01b20074930924707b9056e1f985e3036a056c0a689cb0afd097e1f980e92912178c0cd93d102f2017402c83db07ba1e043ca857e80e301c41f9819b07b60cc41ee862d139203a417f824703f20bf413888190faa3fec7468fd71dfa029441e8833289a17cc2fc941b232a097a038c3f301d20bfc12380711b7a3a34074819b22162784272862d07e60bfc11d82fd2912178c14b81790ca218d434b86fb0f56594c2e2861d0bb2226a038c4e50c5a0fcc07482ff0476091417e94890bc60a5c31a81790cfa01c42ec86bb0fb61bec4b387ab2ca61bd2038c3f301d20bf431682ff04760a5c0cd948904e207e44e484e5005a06d409e8819134211344e18ffb1fae3bf4052804d107a1ff403849c38c6a4ffa4d0c3f305fe0bf4122823b052e06d431a82470a4e4ffc0bc85e30fb613a40c392d48cfb178c32886550cfa1f6c27484b50a4d1f6e71385c50722528a272c62d139203a440c94890bc6066c2d685b90b82122426c849109c6139406c8009009201641f982ff0476091412381f905fa1f6c1c183db07ba1e042bf81b502b6062212dc6950566096c8978dea8fb709c414b89c3139a26843fe87db1cbe50f473447db8fb63b2c76782b31bd51f6e3ed8ff52d16113422a93031fe51f6e0168695014a097c4e388411fa23f0c88787db017127368448ffb1d1a3bf4052883d0ffa5a2c22684552606420241ec829107a506c2fa825e938720cc41b88291002072c4d08e8d1dfa4204b45844d2605268641e89a11cbe39a434a825a934320a40e5883d283617d431889a104be096c0528eca93433ff47f990e91fda24ce1928f4a84b70acc12d47dbad16140c036837315f518b64e483f301d20bfc11d8245048e07e417e82711032) (q (ReplayFast.packedGroup 6 0x2fc2041c6d90772020a93ac48709ee49d2a19c6c32865381e27e8e06a89b19cc96c543d848a08bc3c083d9294947de78e91f71fc93f767ee8f1c874b0f5c0bf83a48cd3192c33451fb86ca2e22863d1fb26bd234e305943c90b30b5416e8bd6867741047e1833b20a5214e18188d310b2214c2ab8555218d3ee61b28fb8a88b0b54561543d8c221bf2a0ac3b11a21500e32d865d0afe1e641af54018a0a1c7a857c2d50d5a42ba38ec6ad0e394fde3608746a7c3138c2bf53d188821c0a9e5d39f09d1183e30786150df94ee63b69542a7470ff4772539f8b7e17041cf528985520b0438f521b8e1a4082445c5cd0f46222a7dcc3a906060f9c7dc838aa41716bc2df84ba94ab29545298024a3e70ebcb914f81a4365b2a703c0c923e537a61668f809b5318ec6f44da78d46196c38144f189e2030a61cc7750fb91e961da858b07d230e49054075878e05c43d280749aeb0f3c36c89ce96832d046ba8da5836229e261cc59d2c852d065a084c91871340e1b983ee97731b6416a928896832ee46d483bb1b4a5c8c5a04bb99b4a1f7c6d38d03076e0b541f588752db22d067038bb88fe722949af416d82460eec3cf95070eb61d741b9886d10de21c490691d301be5d648fc924f0aaa1dac0b6816f2d8e5bcc5a0927b0d22012c01587f2a72f42347ce82851df139761008e5ca6cf0a6414896272aa9492e3cf8c4f249623ca271c05d0ada17142719736a68b4d1407b803f2d3d4d160df93a701ed4cbe01f9154a65b14049fa5325a64a0dcc1b28b44a64b31c41b48b48a633127c24d52878b164a1a98bc0c30bc64cba98acfa3204e09fc77f5311809a19349cb530b8ace15a433053079ff60ab478d4f19881a3c627fec2751fed3fbe409884e9fd7102c20684e901853f9e8088ee50506416a7a6c40b081a030c28a8f4c9eab1a8c3814f4d89d232b498f84ea9e33102c7a680c29c8b409c77f82751ff939067228f19043e3902722c207040a39127a8d0111ea60c6c80643f39bee37c413a8dc684ef0fcc13b8f5104ea3bea7a8cff904ef0a0c13b8ece9e9f0a947db4f4d8a2a13aa7a4c2751e9e3d5418e8f509e8f3d1c7a48fef06463f9a7a3cf471e9a0c6c7f54f4786520c747a35301af1648ea8d4c6970e4a46a28d9c6010c0646cc13652e582224b92188c311061e184400d826c820300540809300a5f305e41d052ef88da0e22969c3570cba4b4a3a6c7a70e9a1f72973d16f28cd04ae09592a2a5af2aac3568aa2a3230e6c8c883a0a5ab2aac2828aa2a5a707c40f9878128054b468298f9725a20c9c192907911923d82968d0531f2e0c6482352cb8baa164491d4f87a596085410d8f86a59740541088f92a59317349c8850525dd153e21a854ea58f23cc8fc9390a1cf141487350058b9a5a327d4c7ab07493e0616d97389e0b0fac768c86d10ea381690c92392f3d262e1b2898a84d309ac98f826903061712480c28512010ef6b018e051da20ef41e48c109da35adc6024ebd9e0a3b447c0827d1d793b46142827b1da13c167828fa904f2401295ac26913ea09aa949c171075a23741f44cd786e2335a93cc58d1106493c95a845e92330f5c48c52538156036a919d23307720eec5fb523399fe0edc61b52218e5e1f72418c06d106237aa901c7fd23b7201c05b51c78c4e086485a51b58d2a0acc12e51af84f2376a8d6c20d056646528cbcda1082236c28cac0292b21462631c90ed2e2e15fa350c6a1097d460e2ea8a98a2e316442bf51678baa4aa23b8c79f0ee1459631d823b0d1945862ca847aa26f0134457845b0056470a897ce831cd20e1473c5123ae9e063a87dd4c32099438e19f956b0c59434e9e089e6a19f1c1c3dc5007ac66401a7dacfb51cbd43360f4835ea18b589c36250c3a18618b2445c88b0bd5430e0ac9050a17b05c4b0f46378c7218dc91d50bb801a0262857d4ff0f7120d6027864d054a20d27dacfb51fa542762c38858a0872cc41d58b2ca05b1e6cb0d833ea0134f2c8255007a2661914b114fdf8086075a7eecfbb057e40927e4c6410c7a0cfa7ded2930d953ee6431886c9f6b08647b94f7b8a665cea7b8c37120213dbe94592d29edb52ec91e4f5f8f4a0ebc1f4920d25f221d27aec16101393d0e15682e29e7f0a0c71141e1854e078262bc20718ad3cf610395b318ad3ba615194549dcf14b42b685632caa56ec020848090d7192c311821d22c1210e298852f26310cd6113946683c3080c19a864f03c11b9e34a8eb50e1e192c421886b0dcd3ad615094449d5f00fc11e96709d3b45145134e6d944e0a9c10291668fa714b4299803f0fa5398e11f81d69c0f06b453c4de98c8a1e6a65cc70505fd315e32695f296430104b2a4ab78c4e0804326866c8a1301142844a91809a01ba513c2a72c7127e632889f8926b115c49a49f98a6214bc31a930a93e31ca44eac6970df92686025806e8fb708b4a2347d382ae047a284c5b90a5a16ac96e8432883b158caa2439d883a0e7428446e98baa12fa2fcc64f287e591437445f3898e1396a1f84dd906e204c06644d988aa1274551868915fd0fce8118ed504fa3f920adc64b005a086422d807da74642d2038c07129120fcc074819b09ba01f421f84d92c1a142cb39815b234a1f5469d83dd115a4dccab744d9833603a41f981b5291201f421f84dd00e2066c07494fd0bc6) (ReplayFast.packedGroup 6 0x4f4667481dd1a3d47f62ca974723fa4f428ddc05f23755ee62ec95fea29f18ec8a7427d9cd23a2c13e8e38a217037488592a8af5b196c27557979fa23fd41599088af0b0c9c845529fa53e5e147e1529faf2e07fc94f8f8eaf2f39440fe8e7a9e9f17fc7a7578baf165e5c82c81fd1f395eae7c781ff1f855e8ebd5907d08b63a1278acf152f455eae22984551d113c56bd58f15055e3c6abd5c2bb056a3eda7accf591f160c6c7a04f5986320c947ac57a39e563f341588ff0af2f5e5cbc557a1af423e7472882211f1d5e86bd08215042e3a22bd0d059043239eabcbc20b04023e3a7dad7971f695e7e7998ea9050a3c2abcec2851de5524e0f781f10026524abcbd7970402083472853a18c4e08649d091c6af2f3e7474481ff1fa545c62969170af173f4c7b982171f855e1e98f80ab1d2e017427481a501b95b468438f9b050a3bda962c6a325892bde57b8b4082c7028cb68415182c605442bf5781a23e459c88e57798ebe29e2ad0caab2b422beabbac15903695d964f6967904dd5d8e69293391b095d6609195a6aeab2b5499c8a70ae5b179cbaa419f826a067a7a7d2af03e5291e43f8a4685373d3c78d829b1e293d3e14f8f4e9baf00fc6eb40bf8ff20d7205dc0a32e59000e05d8003017d5d06bc08388a83f361c99c8ba69fb34abca0f4f459fb23f3c29b8f448bf31a442fc573d8fe25cdab9dc19b03694c1e98382a1053e3cd2b9cd7391ca2087c7ce5739842608447445737854e50e2b9ac64b0c9e3f4ab99c4570075230622684348fb3115c46047298d2e1ca414588c304d21eac3ec86c6ae6309141fc82feae5b00a4b965389809603328c2d1852712504ab97c5d9153146160199184911b17644464add84e22b72b96d43f2b6602da890c0a5224202f211ac2352e154f5e0ae93d6a40700a405192032d215c7e06684c50df95c6e016880b238d11b6236911eae33016c929570f8de62c22460c02f0c4a2684460944296230d3c2bf46f98df22c42b84d17b2b362682b83d691118219b2b7fc00500dd5bee05196e8ad930a246565313806a127498980bea83b1274a0e553f84e254fa26ec0a318ae013c26e5459844e5162a88d6c90a0a5442b74c453093a1894a0e56d18c421284b9846cb84e21b2ab64cb110a0e2bfa451c8a31009588619b921eab430f84ad054b5ac42307a66cd4b519b20ed28fdc37323f55aee2c389b4914720ec451416d82da472c9319506ad6f048cac4558bab16320c6c582d319dd5a9635295d4ad1b140c5875503aa060faa62ac17118a95a2634e86a7237a09bab3dc3af151159c65458afd2cdb0f1c572566b8ba65bcab25d64b14e1457e353915eaccb01447575121a2423ad265ed65f19921ab465e51b78c0646da3d8c6a50f6159867728f8f04f23fb217ec27105f9597e35786b31b55596e39d814b26f559463cf9594961b09c45865329879e27943729328ac9b1abc3598bbc8feb1fd47cf553d8d5e1acc6bc51199f423bf413c8ffa961b4fa49bd9627223121868b580251d9254f2369c76d0da621845864b15879a2c52b25ca9f00d62bc2aabcec92aad54be296952ea53b1df4184929cac93404413f8f8ea19b1e0c86654bb950a0b5454a4d139a2652ec6255647839e0a62b22c7591301590e130826313f958e61148746ac47030c0698f191489587e1668a9aac334c0c14c560d959a0b4455455d78e5a03da99ecb8108222e0a8e7d33d239e575ab01c3b9075e2b12afec09129c5568616896e8aaaf4d441d0498f875a263a8c7c1ff231d4eb67f593ac9c9b1894726490181462402398c0ed0e61432638690c883eb15c40fa43a58f560e928e3c02d238d35760718d5c9a6700bc6994c9b80b6555a521c627193527b600989ec8ddf16cc52146eb8dde1bac37980c30c394ef69de95a0811758d40454b1f8c162c7a329c5ff0ca542b61ea970e84930924856453f8c8a14faa15c6272855432615c90c8838f01940e34559878e1562afdd18709010d5e0f483568bf3131c15f85f8a227146c88955eb8bc61e0cb2f55e5af4221d2278c40b081a13c2af1ca99113d31561d688228a9f31542a755df8272079c1ae55db86e6267aaebc3b92bbd57369719580ab230ee4542556f818614547f555658b124a42aa2c51b2bb5303e091837323a50ed660783b507623002aa1c3b72bc52e4e2f789a50a0a2e4c5c8417bada605ea9f0c17f0bce4f82a9ac3ab15a14f863bc93e089cf01742739252aa5f45bca8fc52d145e1754a8ccec92e3126ce3bb924d1d9226caa85c65b0afd1ebe54c87af1d924934b2f52738ef21644296950b06b548363bc859106f65d025c5d20d07d2157c2aa9272818f1b940638b8aaa1b14b4b13913caa170d841bd926aa9fb0ddc16883ee992f2b8468881dd192d53ee27580c2a8031ab4a0053df8d764f7aa79d13b0d8d53a61db82cd2e4d4d362cb934ca9b30ee41d78bf2811b0234adb54c78eee1dcca9654c3a9620d7aa60c2d116d552ee1dc83bb17f952d61dc94b4a96f0ee41da8ac2a80b19c4460807288270ee437284132e3e50129f0d3e111c552d61f083b528be2fc2a59d4b106b91e961b687a4981b21bc60650dfa86612f425f842521bd52c62bf916f2da152961d88ad0849307040df8248a94704e43fc916b2bf552260f4824aa8db18d492f545585aa5c9a607cc0f0772)))) (q (q (ReplayFast.packedGroup 6 0x10b42e68343274a069406c83c70f3e48741ff86a9021a17349d288a70ce64aac53c83fd07a25d143f28779079643bca8d959d29f10f2e2e693a5114e19cc9558a790bae10b496b83752d565b521e3c5cd274a22ac46888a501be048c5938ad116263ac428286ad30250d0e2e68343035e5a1a1a1c7e5085a06bc53f8a7d278a0f2c53542e9964a2b342698b16821b0694086410fad3a29e2086c2e915be0ba41a183c7021a1f94570410d8b9a162c94888a524321e7c1e64007821e043400343cd950e314c56143cb8f3e3e0462943c7835e29b21a1c2e90fc22b8a174c1a50fca0f2c17483c707961f8459242e98fc20f2c9cd83cd164a125c09283fd15262b3459186d300ea0da420d8aa915d623d447c82e92cf2493c42f91d5021205140a083432d8e163490181db09050f1e5498b23078e2c3a9cdd81d0797591cc11858b034a0f2c9cd56478fc2591c0d28a96b047591cc04c1af034a2992758c5cd274a2c9c7588b12ac8f608c3f096472d8642f45775647885a608c3f087e50b9a162c0c596c330124d7cb238b130d5a60bea4d921cb047062c3f081af14fe1734c118cb7085a1f949e2582da7de1b049744b1d8c1619ec3bb8b1ca2bf457c137582b8e264082c0bc62d21a20cfac07d39f097555060409540af57060c186cec922d600941cf830d2aad14f63af853c879760ac54283cb302d591e5718a9707922b42960d647301d2186b1a81cf039a218273dd7ab1cf534f62ca92c0879b34f41e583cd17f934f669e8c4ab0570f34c0b58298b9617245a0582782224a1ac12c5cd1035608e5368a6514de01d453f582181ae2a3ac0fc1030625464602296188da72b345498adf0da62c8a8c0c4b30531060e0c1801b232107c633997f083df07c40f7860b230160760d78a7aadeb5bd4456581ba7de5bd6b7a80430521541608496d4933f54144cf5819a6d623ca473c58b02f24fbc08488e6b02f2b0c1e78a86b02b007c009800b003659d29e5c43f27950f1e35683c6b0271694a4d92890319036606c8a44a8430c24a1054198e5a50bca0c9456b0230c4c316580fac6a0a5414c826104c6073430e87f9219959d6b1a96749037162c091881b274937262c581231b924e92c01ca4501d6600ac06c50521ce4f6cb65580b8506407a85dc015217560265709333164d601e58f81f2b00b0f4cb1a58038c1a184c37d8feaa05b1d64084902d02d15e6e3cb88b28e4317a428386670e410b163838715058940e63839038a5831ddc9604131ac6a05fc0988135232309848c851838a5a460ab3dc17b2f352ede5db850530052ede5de84ff176d4d669ac9190ac33447cb0c566dacf659b2a0ec4552839448613a9120820316dc080564f805245ea3ecc21f0fb104e609c964eac3f0b5cb0f4dd7844e375a0fac57703e91ebe2f187aea68b53ec9a253e1826e4f824d9c56f136542be2e990aea8071ddca0152758b9649d2988c20d262104062998100963f1ddc58f44e38ae6138a8cac20d232944de10691368dcf0a843734835840e20d2c01c4f717895fae06497eaa97b0eeca5e4e3d877638f2c00c7330ed138162c18a7891c3238470288ea878b0ebc1e254bd87d638f64368e3d01be48642cf859d297932661db8c98afff0e2c2ab831d24ad51561db945485b30b3c16c8c64a24748e48ea9122affb07140e183a513dd05f60e1933b02f9431e2e690c6aff714b42c894b0960705c458155e38bb2578aabac58f29614a561ec85fc96070f0c58149b5a2562b1a2e7c36f2ae914e62e98538889f16342e781110822113c4da4539882216143af92950a715fe63bc812f06fa0d72bf5ce0725324c72a75c5d12fd550eea75943b017d5fde35786b3187953661dd94d8a5c30da4690509d8ba21d7c84e524b8bda09b4260860125c10f1e2e9924a878b0f1c1e2566dacda2a2abfac3b3024e561aadcc8ed075256e28e8d62f23a25ae2bf9c12310470b542e983b7215e16944114c0187563002b3dc3bb2cf545a644291f922d15fc69558a7882db0eec0b6566b8d5a59aa0b6c16d0b3e303abf7c56d246153fe0918c54878b0f145fa5387a70e0b34a7f57edab2a29e2bf5c5d316815fa60848b8aafcf00b410c93ed88b64fb48e357e5954249a455244e981ba57d405684e8a0f75e8c83d57e3851a51fabf0c5ff2fc12c461a68b108df31be459157e18c121b32befcf1b04f23c2abebd7d71c7139360178e4cafbb0c9482b57db82ea1712becd7130afd41ee8428e8708ae41eabebce6904f23942beacecb1df238e449a8ef4afa700fc8a957d184ea3bdabe7c19b07bd598e2ec9662a9f7102c20694faacef1764b3b57cd9bb637d413f8dc4af973acc77a85371dfd5f26759831b1dc146be6f791af1b895f1e7ce8ef904f23fdaa42c18902e606d2952c47725494c1e114863b237746eca4251f7a60e47dab9cd7391f0a39bc10c9020af8b066c33f57b3845211dc01f9526a377195c7168061237558de32e9636a90717fc300948303e55c0e01f80551bae5c0c04c4da19b5e56046d050c9af664322b99c2192e655f0e138826aad0715f4b41515d854e4574513577f80e241d202bc05300ad0a6e14d977eaf8300fca8957ad8002078a9abc04d2d15470698f86ff238232b4bd641d183a607443009356af7f16442ca911ca2af16bc8ab52b38b5e4aca974c5b125d1) (q (ReplayFast.packedGroup 6 0x162c4d785c70bae4a44ba584c8935f2abc0bc8383135e1eac55883d5027a4c5c5f38013001627d4a78911097cf2abc55895bd07aa1b3caac4abda5561322557cabd06722f9c55781b115652f9e55e930d06712abe4dd858b26be229406f953303622aba55ecabd2e4626ea5f1d22326bd2af655e83ad19312af655e83ab17ce068c5f14be7957a0eac5574abd97ce068c5594ab1957a2fb409e8ab103692446438891097cb175c72c8c5a95632fb45588abd17ca0ce44dd91f115652f960b98ab1193e17944dd858b0f5643f498f89d919552ac65588abd97da32a455e8ca1194a068c5f24ca5a6d20ce255ecca917da0ce44dd817903462f9455e84c90bae0dcc6524ca99376162c9a38ca8935f07140e189af0f560e8a654c4c90bae2fb419c89bb0b1632a49b08109031205ac0bc817319760ecc9074cbb97da0ce44dd91f117cd32a664e89ba993f2fb419c809f1952327c1b689bb0b16027c9a581a317dd32ae9a384c8994f049499b4bed97da06c49868ab1036226ec85e8ab297db4c344dd858b26be229c33992ab0992175c0bc8bed06d23296ad496d4993f027c5604bed813e1f846544beb8eb2481a5b2ce3d07760fa204fcbed16ca027c5414b6596ca0ce40d789bb0b9a4c6c3cf809f156629a421693a51572487435687e5157d2d964dd85cd013e2fb45b284c907c20eec0da88e117d5027e4dd8c9f0b16027c5b284c90bae1e7c86387592eb9327e5f68c9f035a2caa64fc09f16ca13242eb89bb03620ce41dd85cd11c21644b789244903b38f4a83409f937604240d88339193e38f41dd8ca5085a027c19c8b65099204641f489bb16c2172c19c8b6509921ef41b2837116b6207490688e12de132960d88339193e26ec5b284c9023232945ae817123c132960d88339193e0eec08489bb013f0dcc04f4c9f97da26ec5b284c902322cac0d8833924da5c8a64ed24f11524d7a5f6c1a317da06845344bed834a26ec2c585cd26be229c8fc96f11376162c9af88b110ee2d9426483390f7a2fb4906881d06e249bc5574bed9376162c9af88a52432485c5584bebade251ca5b2cf9513752b6e2c185c9252222a492796ba957b47fc4ddcadb157a2fb44dd9326957b068c55e4adb835a2af24dec3eb15b621b24ddcb65137a26ec9b48caa937b0f840c58c9d194d26ee0bc8beb0bca2d94091818b137626f4ade83730fbe332464f95a7194a132440e852d0bae164472c8e2f0d3e49144c0923b10e2042430e924f028210a4b094beb83162fac6654ca596ca2fb49b48cab02f2048c1b983e1137626f45f58c9d2b4e332c65384c90bca1dd41bd83d52b7a1f7c2eb859121de33246528c5b1cb2327e37b8c9f23a23302652c5d70a5a27d4a7c4c9d97d6332c5b28bed02460ce41b683b323ca13241f491d30b2221bc438859f0b4a47e492795870f6e1d643ef8c5b197a04242a4972519752fae3cf8bed16ca5654264859116ca048c984833907760dcc8e983e90b3e16944378b8b23f20424b788c5a97ab13fcaf283ee96c717349494abbad9a432c5ea48f1a362461c8bb44c9998623c42648bea91e323c46638abb194a5b0c5b1979311e2331c55d91a719492aee55d8da506712aee55d8b630b164d7c458887711e2541c6634abb91e2331c2e681af067238f41dd88e106720df42cc877923960fa43ac83710f3651ec40e48f191e22aecbc988f18fbe33142e68c9d076e0b54b938a790b1606b45b1443d887a13ec2c4812311e24fd27f0c2c921623f8a234c46908e615fa7d9cd472aee309a74fc1c326a11c2638687091f663f840ff8e9ea07340dc81a903b0e1240f281bd0370e261c3481f5037a07240da7f1cfe30e221c5c85950b18e1e1c64858539b81ea27229a9c1c71d0d4c8e24584be8b2703c407194fb274d046e2c9811aa60302ac98f90d50b8926c64d89608a5af0e5cb5f52c793624c02961c06b1035046e08d95be8b9f16342e752c18a364fda93bc5cd0f3e23843d952158b1617346e4881b0652431a7c0d44d103d3ac63b08980964f003401180ff017d2c569ef829891e72f0c0648b7691cf573406185131fd521862049243018503660d880d890bf5444582968d16451ebe33d95388da719ec12844d389e649da241c1cf039a557220dd3bb05310d0e2ce8b1485d356743fc40d98fca0ba40d28a930fc2106c17480d90b16069454a8a8f152e608445391f92cd504362c897f081b31f8420d82e9034a036454a8a970f3e04340d28a850db2162c2e6877907fa4a4445288a7243219cc8fc87c5242a4c8c95583a70abe2a2453c88e72cf228bc08e83750f720454354834329424d4c5404343868643bc96087ad2ce9106e1749808879b0f4497c43c78bae0f1a1a1c5d92842590cb7a42e986860ba457587e1164a2b341e687e5161e2c8c9639322879b0d0c56683cd0fc22c941748aeb25861e7c20d96cd16465a4c58b42e986860f343f0810d0fca2c8c592879f159a106c47988f90ce647e48ea92ab14f20ba458785d30d5a1ee2174c5910bae14b45928acd079e05e4091893d127259e4517811d05d25b1c24487af01821fe413080b2879b0d0cc0e43c7822a04741e343cbae964e921e3c5912e8a1de49b38da922a643bc012886104c254dc14a43438fc20f1c2e68343274a229490c80df2a561e7c98d8ac518a61f9457643c78fca) (ReplayFast.packedGroup 6 0x185c00f94fb01a61f9c3e687850f1e244c3ea94d302f2399c137954925a6088c14b41b3803204340618409081a102c2898be901ca4582011c01101da1b4400c82c9021a218403b8a5d147a293c2c886ad156623a4468871f0e3a13cc281866329f6133451a40118032043443080770812184c30285350022008c51a8a5d147a140c20886c50d5a4e6c85540238a6a004407686d1021a0064164886100ee17240118a2d147e4f342f487211156269c46882eb13721c7a011c5830a6a004403b81a7148a28da008c019021a21840618011081a008a0d3c0ed0da2006416480d781ae22ac468940081db00640868feb01da13c2011c59517d20394a7140198032043403b88610c26181436240198c26007c0d9829504de04340d681a303660a6403b98030eea069c06185e30022008c00f80192c0e0dec3cc9788834f05e406185e30a5e103408680770366600c3d585c50b8e27643ba81ad053206ac0ee92f70da2069c51189590796287a0d3c1790186178c297840d021a01dcc0187ab0b8a171c4ec81a7035a068c43080110046007c00c960704d625845a09759131109ae061810d0a7601dc17984510a0a17bc45588d104d5114651a896b1326113c52742f3946e25bc528844f132d09ae16a940083bb183400c810d036601dcc0183d503ee030c2f181a3035a1dd4bc482990022008c30d801f2c0e164c3ca82508367184c00f8a68835701dc08688610c26181406c86c9002206ac17981d5150506ae03b810d10c2184c30280d90d92007c135407783ba06cc0d58077021a069c78c80c11416588c43084511446261450a83cf0ba614049ce96c688a3043443086130c0a036417b8f4d0d9a259a0eec1ab00ee030c0868a0b0a2a184c3028a611456036404f886114821b342809524836701dc08681dd12d606cc51141dd835601dc061810d034e282cb1185150bc6102443081dd29523a840d983df13be2854a4f850121320f244c241dd80ee1f944ac41ab80ee04340d3956f0da2282cb118903142228d44c38a39079e1e7c3e288f903665b644ae4077821a55bc3688a0b2c46240c2048077146a261c51c892b242625747508a3080ef043450581ab00ee06b44b9407783560f8408681a7077201dc228956f0da2282cb11886103b911461f081ab018604340d383b900ee1624ab786d11416588c2f185d30a02285c9b6894b0eda52a44be41dd881225844c48ea124262d0203bc5df018604340d3956f0da2282cb1185150bc61024011801f0c1a00644b5899329523a84430879f13d226ec0fb83df149e28f409387c90a5210442c288f91fb642642b081dd08a201dc74841ab821a069c78c80c12ade1b4450596230b1a06ac1dc85a713265b1c41288fb2dc5169e08681a7077255bc3688a0b2c4624ac43089890ba64a4445292192dc506ae08681a71e320304505962314c2266c43083b72d8e290406f85d30a02599a086c93d0356169c2c5890b124e24ac9af890f114a229c90c8673242e247408697ba9217251c3ef890a9257162c1dd96d9293623e43e286d11fd613c427980c113ae17c2485c92b035706ac485492f88a63a52495c9e1128224f42c5892b156224bc55c80d714f2229c8fc86ad15652ae62c585a7124e42fc454924f2d76329c48797bb12392ac60618409081a17649b1492b927a250449589a5114e19cc8fc8ab11efa1aa4bf88ab388125c744df4ab1927a250449589a5114e47e43398409125e2ac453c89bf0eb253da558c11125b127862ca892b128224f44d288a70ce604322d3c3ff01b2184c00f85a704d709ac4b3c0d9013e0044302912504e5244e06185e30f1a1e14bc445a781b2030c309840b003e181400c86cd0d8e4cac74b89128a1b0bfc81141ab834206bc06185e32952102475081ab0186178ca5484091d42143430286170eca008c1898011003e0064a678153029a0c7c3ef96070b4e149c4f0450d8bb2030c20684090976143455889670fcd2ac606185e329520f6c06185e329520ef4302861708123a843b280c30bc652a401183130022007c00c90c32c0e0dfc8239079063a414a541c613003e09ac14b4a6984d609de13b8295013d29163af84f4835729e44a3891d0356249a4ddc9e90eda29824c7d8290bdd244e0618a450a1a53ea14bc297208a027a264c4c917e633941dd8cda899313241db946e899330741dc8c1086830eb46004339876650da04fcab10992027c0d08341067206b454143418232546a19cc34106722ac4264809f28e61d644dd8913157a2aca489c1ad013d0d060d7809f92262ac42648a6903462cac2eb852d013e26ec4c78b5b2ef648145ae89af0fc20c0419c8365076613441a083e8931f2ac426485d71226027c53481a3165614b44dd87e106722ae45ae898f0fbe2d6255ec5cd2ea12ae62f281792b7a0f5434f92b52ab12ac604f89131376160c85f88a723f22ac4534875f24ae2d740d18b2b085a2d84a7b87df16cd2ac604f81ad03422a0c4dd90bf114e47e42c1875f24ae2acc2168ab90fbe53dc55f409f813e2b0448981ad16d12abe4ec9372935f1eac0bc85e52e524d22489caaf156204f404f89af12262b044ce8bc6935f26bc55e809f155e068c5f789bb085a32fca8488a9249e05e40d883392b52576a55ec09f155e068c5f789bb085a32fca8488a70ce6175c55e49af9376))) (q (ReplayFast.packedGroup 6 0x180c06c829705320e3cbd5805f00a604c425583e505da0f121f2d817067e18b462687ad01fe0da408f81790262175c2b88a99074a0a5c1c780d90ea61f9a1e5d7851f3504c6008800f067e18b462686030c16605c1d283690f5a15dc07f811f02f2276414b838f2f56014c02f829901b215ac9da8435016204c488a851101ea20f2098c011074a0cfc3168c4d0c060da4c0b87ad0aee03fc08f817913b20a5c058856b276a10d4007860b071e5eac029805f0262175c06c94c5067a06d429d83c5878a0d9e992836706e20dd45bf43c59dca415c73d8f8f12023c8a1d2c011001e605c19f862d01fe31343d68369023e175c19e857702f227642b593b50c22182c301857b0ae2456498186cd11361cec148838f01625eac934851100a61c942404369829a0cfa1b0c44d0d190cf600885770ae201648b590f500490cee1e2959918550cce008860b2ad6182408e85d701fe14b41ea89f513f90cb67d78d6d1afe13f46c5431fa2de0d72181c0110afe5cb40cc90dc85e718f49134273ad462be2135c5990f35034e7a3824f06520c8c069424f9e921b820eec65d13e106de91994b48357115c8ca41a7854646520a3c22f237504ae35986af1ab1034e7c6900a803b1be4a70801d09fe2c3a00ed4e11615005e01e965c801f034c00780171306051c00e89570b1617340d3935f0256229c08891f91436164462d875924ae5ff48e58a28834f003c06980171306051c00e8957021204ae2c5935f114a22a490c924f02564cd44ee412b838207143bc8295026e28a41ae963d06c60e9c6938144802f004400780d3003a255c0a385cd0c3218540df81c1002e04249d296d51b92229c1b1836906ea01948fc89dd13465d14124824f074e1a1ca4d8a25200a027c1758922802f06ac09191e51436164462d87590b16173492b89ef034e27749998a290256005a0d3c7590f1e162c0d341ab8b1606fc0e2836306d20c7c4ee8759034f5d14095c3a72936431a00ec0d3001e06b44914017838607140bc8fa8801f069c0078017028e06ac09581a1028e005c00781a7035604ac08481b7038606fc0ee826b003a1f7c4b841dd8b160dcc9af88b110ee58c408641b78606254c2c5935f115222c49278877028a4d841f4812113b60e9c0db41ab821206fc0e2833b27320c0c4ff96d50232254a095c97f025625248f987df1331069e0df81c5036609ca095c7a302120464b3e898c801f051c0079635074e070c0df801c801f594c3ce82932c6a0e9c0078999300a27ac1b2800f13320fa443a81a124725b144b8400f801e23941b981ab14a604644b8401d91c21734b798f050d520b240764017828e077400e8a090606271400b82d5141a0bcc4bf81a70762173418183e710ea48e42f489f3244a5c9cb6589ff0b02162c27f852d0eea254c09589fa85e70b542e68bd52c5e0edcaa1945513f6008c2d28589018242bc4f990db13ed007606982930fcd005e16a83b9251618a2007c5cd0042003c00e801707d24894437887511ba29548fc96d90b4a1edca87897083bb0ccc0a381dd065a0a5417981a1129d0bce2e6826b0f460d9417981a112da0b541f3886f10ea47e491c89ad0f6e4e442f489650eb2257c2a4895a85e7068c48a426b87520eac1d782f3052a27020eec5cd0b160dcc7af8be304d60a540ee4333828e06fc0e2833306772d8c1b1971515790cce0a38995066625241b9858b23e24d7c5f1897b11620e9cba2887706f638bc4ba4333865a07040e28333074e0ea44bd8781025e0d82199c9950706034c010800f003a071400b93c129be0ccc1ed898a8667005c00e8021001e4f04a6f878f06fe51cc4ba898d10b6498c4d6432d81a61f9a181c37312a64f041b289da85e706844b8426b8346250a0eec3a9075627020dbc7792c79069e506829513b5051e0ee827b028e09ac3ef8a58828f07140e181dd04f60bcc4c883a514060a544f383a906061e8c0d38905036e3ee41f3859f10da21bc4388c5f10c621548fc924f067a0e1c4d6922d0f72292c3ac875b0eba1a4c2eb859128e649144b487df021204949148a59065a15543b7968f028e22e40ff882f28350bce179829314050bce9b48969240a434a14ac781038207141ec813706c10a4e3d5965284e706fc0e2827284f7034c51042738356554a0eec0d31442297c0ee83b913a507760698a2114be043416491a7034e0f9443791f90f3e434c4b48b8b021207743ac91cb0b3e303c4c881a31271069e1b281a713cd09ae16a89d283bb434c4b495952f1e292a0d9c78f20a106ae0df81c51eb1069e1b993c112d104360e181bf2abe06aa076c29304e6027a069c0d9013e070c0e281a70c2a06fc30381b3021a034c0768f8b04f644a4a7a410d8022070c0e2839b0c3218540df8021001e00740e08607021a0fec96889fd13b60ccc19d41b3838606fc06c81aba6f6027a0d3c0d9013e18540e181bf0c0e0fd413987e50d8d04360e181c5073607048238fe91eb63efa076c0d3038607141cd81bf070a0fec96840d3838606fc0e28fe91efe0c641fd8fec818717b42cd8aaf04cd01de2ff93b6804721b443a80df24725d3c0c9401f8022070c99d4019a78e09da008c019004600440d9810d10c201dc5a08a51146216240d34019821a006407a8409137e3a84302810d10c201dc30986c501da030c00c81ab0bc6) (q (ReplayFast.packedGroup 6 0x9c44ce489d84e2232a44bc271217121e6138919a902f09c488245ed84e217b23aec27110f11d6e138910083b309c40ec46e384e2435235dc6bb013d0a3e147809e839b073404f46df84e24492146c28d013d0a26144809e85170a2c04f426384c6027a132c265013d074e13881d283ab09c40ea42f984e20be217dc27105f5099e13882668d731ae404f42f185e2027a176c2ed013d1b06360809e8d9b09c4366426d84e209b214cc299013d1b0e361809e839f073c04f46bf8d7e027a148c291013d1b1e13886c685d70bac04f426184c2027a29fc1372b810d1e5869367013d004659181b100210cf63ea8f2a80230d1c570891d1b160d9448a8db500220cf444b8c49024e14fc2cc8591179e569c6d8453f922a36d46c5834715c20d9448e8011067a225c6248d1114ae296c48989270a7e36bc0648f231e6a1e5c3c786e30dbe3cc479b875f0eba1d6c6d8889d28e607e41c0453f922a36d42f28d8b068e2b841b2877500220cf4488856d0f5605e452c8447275e14fc40b8db113b2316c2488560924f24546da85e51b160d1c57083650eea004419e89110f5605e448e87d50cb655648298dff0f1e138483c89d9124d244e48a8db50bca362c1a38ae106ca1dd400889110ada01749d789130a7f362c1a38ae106ca24546da891d0a7e027c6888b230f1e414c7e187d5192e417417582a72021244e48a8db50bca362c1a38ae106ca1dd4008833d122201743d5817914b2205c6d889d918b602b42b048179b160d1c5708365122a36d448e8011067a225c6248b230ebe205c4894911a2e215fc6d88e090ebe1e3c71548978eea179487e891907ae3164b7781a31966414c27396e0867b0d1c19e8ae089af158462d4011868e2b84008833d9ac624449028c48802324546da8d1100220f5c3ea8c491646244c6c5834715c20d940908b23122a36d43d5856b123a296460795a70b3e0fa419c8db110da21c43ac85d718b6037c9278109023a0454b5c9725067a3682008c53f013e24546da87ab02f215ec2b8856b0eea0d1c570891d1b160d942f28a592692605497b905302061e5c3c7831320f2180c30587530ebe578c6d889d9002251cc4df84d70ac20e0436a80812e8d0d1e6c589151b6a24ac6b181790f560f541cf8d11112e31241db8939025e0d1c5e7837320a524e629f809f1256358c48a8db507aa362c688889718920edc70981790f560e7c18495592b7a1e042f294030f9237fcaf18dab1272276427091709273384c6d8875f20f2190c3c6906f2546465a44bc9151b6a0f54aac95bd0f0217946c581a3034204dc47184e7112e45c46d8492b9b162444624936912262c8a48ed4151b1524563de87e68a7f34446c5891118922c8c1db853f1b5606b45e783732d6d244e0d68bce8a7f24740bc8271164614fc2ec97b90a1e122449586991f7914fe6888d8b123a2c8c48981a318920edc138958d1b5e032429f89bd1b6914fe3bc85d902f209c42f287ab07aa56f4bd488d3122a43dcaf18fa91d7a500c328853f0ad60d1c3cd49159bf203a46e649139646362c48e817904e256346888ae106ca0ec448a87ab03463124489892b8bb25ee42878a992f525fba493c75f1b6124766b18d8b1a225ab46b18d1110da218c5818911189124566da8f6f1b15244eae38dae9223068c59148978346258c5e78373112e4aaa487d361249e2442485c40b230524162e8875f07761e7c8f3408d811a2b82481c1ad03422a52474c52f117318643cd48619c8a539cbe582751e9614dc7f945798ace15ec2bc94b290b7539cbe582831ed241fc29b909483a3074400c483d8d460e923fcc53b06bd00460088be4878f00441e344838022120a3e4c0111d3d1eee00890de85d30044174430d80220c323c2c0112f55035600880d48edf0044b3a417d802205f23b6c01128751c860089676817f004405f471d80225cb20cfc011033d1be6008952e8d9f0044aab46c980225462349c011298d1a3600894328c530044a51461d802226ca30dc0112a3d1866008924c8c2f00444bc4615802254b2309c01125c504d6008813481170044045460d802242b2303c0112779092600882488c0b004493045df802259ba2d3c01127511536008854c8b0b0044aae4561802253e229dc0110ff114be00887ba8a5300448b544f180224c12266c011240111460088e58881b004462e440b8022491a204c01122210fee00890e087eb004476443e580223b4a1d2c0110c390096008802486d3181cb0a414da8ae1d1a08bc57d029a605c1b48c59067e18b46268117074a05fc3d6860b113615dc2b895e286d3045c1b487e7074b15f42b587330f35053619f8131001205349bc4369867e04c43168c4d0016045c06c809f2cb646da08bd817067e0a5c31683970aee045cb9f8187067d045e3169817067e04c414b838f072e002462687ad0c1615f42bb857106d2027c06c8299022e4de40d183e50fba488417f95e3074a34e442f83cb20ad0f961b4809f053203642b5857d1bc50e963ee84d70ea50da6c0b833f026218b40048297071e002c2be8271078a4bdc0a693e90afa15ac9bc81a51bc504c60989817067e18b462687ad0aee03fc1b4811f02f227641d2931f052d0f163678296826300441d294c5001e605c19f862d01fe31343d68369023e175c19e857702f227642b593b50c16) (ReplayFast.packedGroup 6 0xddc94244518bae1142243c48709ee0edc064855303264e3c2ae84ce9597172c5654c5fa4b20fb2478c70d11e123a600788e898bb09e48c245798ae615e245cc00f1171153e2c8854e964f006c59349db8732276a624d69f18012bd633d8af4983b1c446f948e7805e239a4ebc20b2c41173e09285ce91970bc44eb44dd854a137214ac29511951ec63aa87b0907b070c41e4c01a6f60a420e2c1c50ea20e924c8c96f13211be60e086f897df003c8724beda892578a4c1c98301b12f9e0f497028d9f58d4367461d8aea1872429c36510a52f96add92cd05312aee06486e515751116378844497ab0eecac84bd385920a669f48298979f0fd48e483a497970f7c95f4bc7a6f61cec14b4bc584ee24f49bd4bbd80c600925d9c5dd223a252a5d3c6c109791ec61cc87b097331e7c51442819bb6388c1408df496f3014400f4b69a1b242ec9d64b67839a0a625b0ccb103111af624486bd0bbd1116222867725612d764b7828c92db19044b64b5b8dbe54fc4b64b59809a470c5134b55a95e569259ecdbb1b721712595ce011c061712591c97f1356314241ec65110792c763bc826a9637253c25f4b1592ca03da586c7fd1607201cb27455381be22944108889277e154c8f74af7ac665f040b44af586f65222560c37f04d52afe20695c89573006c00a80e103465b4a559c44d01352ac63438380873b114c01a8625073919a624e8668873b12741ce4aaf9f5a115c72b4a8394f22bc42088af294fb198430a4a6988161f720aec1f90ed222cc0ae838094c3450438e453f8bce14fa52fc23124d5083e1078e7694bb003c3494a5b8b32047a52cc4530c4a4c4a52bc5cb2e41202e40590b483df0d140f74a55ab42294e54d82d5153d294620585c4947b3e1c51e82191f05293e01a910922b5292e3b092ca883312d420c489391262cca520c349070128fe07581b4912730444498c24947b087c7c34a3995f2141457d4a3194622bea51bc52d0b221f1c38e4a3591262baa518caf909fe2bd24a8c171075a1e8c2e689508fef2f0c3fb8b76945b00fc4a44a2ba73231da514c86d10de037c90c91f924223db2511d13b0c7e1b32510c94f25d9287e3ef8ace943716442288c5a942f1dd497b4a158c862c6cad78468942317fc58e4a0d8ba2472a505d76d098123be2c588ee820f041c012490b8b2249143b187750a5a1c7421f8445121648da3e3c11d0f8d1c9639292c494131a342604a07ab364d5a4fed763174927ee32089e093ef1c8c9ed85f091d3158c29888e893df40e47f087151fc527ae30c917093d31a1c3a3496d8c761d1a478c62508a6192cb4048e78c4a115c98843c7a3d24c82199c5912a1909c609a88f0839307244f58b3c839354745d389e917a600441388bcb0bae16441e389c513de2e64216964d02f21794a86852d0b9a25b44d78f9f03922d54473836306ca0c94a628ae11ed21d8cade833308a1239e82d837b2fea2b821e3d51d04e22f2c2eb89e917a600444f78b99085a2ef45d385cd14fa25b44568b79023a04541db83c707d221bc43a802311ba47e491c80c90b4a5b2c9968bc50f72127c5d988e70faa3bca1e3d51d04e22f2c2eb89ef173229f445689e917a62e9c008842d06c60dc41b28b5515c20bac1ea83c684e3547400889ef173210b45de8ba70b9a29f429a858304e22de41db972705920b445aa89f311ca1d7c35485a509ea0a6493a8bb3039a2f142ca95fc84e300442c1951d04e22e9a4f7c01113de5d6c5e549ef802254745d38b630f460eb40b88a7d12da27bc55e831d04ae0e2c5d988670b1257e2138c5cd04e127ce85f875f2b4527be4f48bd3002254745d38b6306c61e8c3ba8abd240a23941b8875915c22f2c5aa8591137e45349f386d518b527ae0d18a7c93d327a43de81af0fcd27a63de951d0fcd09c6a748b78813f55f404f41d184e207421e2c2710789279e1388af6818709c406149e184e245b21b4c27106d100661388018935f09c44d749df84e24c022a8c2710aa12776138938a8837106c04f43c7878e027a4edc27125ad120e241809e8f931f2404f47bb8f76027a4ebd2c1013d26c613889b085d30ba404f49d3962a027a4e2c271258d27068c8809e861b0c3404f47858f0a027a4ded82d013d26ee9c2809e93735bd404f49b7b036027a4d9d545013d269e8c0809e8307060c04f49a3b02a027a3b7c76f013d036606c809e933b586404f499b84e25f824ccc27126b1265eb0b809e932709c4b0e499184e2492a4c6c2712381262e1389636931309c4a41498784e251da4c2c2712925260e138978692ff09c48db488d84e22232367c6cf013d1a4e349809e8d1b1a3404f46298c52027a4bec27129e5052e138814a92f709c48d9426984e209a2188c271062125e613892b492eb09c491f425f84be027a4b9c2711f7925c61388a0692df09c4ab0496b84e25ec230ac615013d25a613897a892cf09c4b20496584e251fa2eec5dd013d2586138976092bf09c4bbb495d84e2446a4adc2712291022e045809e92b309c4b95459b84e2166a303c607013d255eb49809e92a75b3c04f494f84e24c7a4a5d629013d25261389374928f09c44db4943ad5e027a4a0c27121ed24f61388f56918709c4461493984e251e2495c2711f11249e1388cac923b09c49e3491584e25372489c27126ed244613891c49197)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162c09a8a7915fa1e7c2e68095241a1d648634095812a117408488fd01aa2be454f964b06ea4a1a04ac13514f2175c956845d023a042457c88fd01aa162c2c8852d15fa17349af88a9249e4cd456a87790a7e2b9498d925715161d642f38137241a26fc04a97fb153e454c8768fb48a7f04d453c88fd01aa2be42c5845d02124d7c454924f266a2b542eb92ad0b2214b44918907151614fc1fa93e0920f04d453c88fd01aa2be42c5845d02124d7c454924f266a2b54758817915fa1e7c2eb92ad023a04542c8852d12464854b6a806506ea2a7c906868b0a8e2484b7b8573179e461a22ec8fd026a117453c48fd826a29e42eb8af915fa068408c8a8b0b9a4c6c4568ae4826b2be485f88a723f204d457e48f786f6496a44cc3cf157521ce2df85af2e824aca3f9caa10a022aa23f7d57b25f11f86b368dd92ce11f1e3a2873b2da11efeabd91268db33324c08461baf9617ee2fd8e850e761d04658907e8bf7270c24e8e8f1c9214dc5a045f79d963bf42fc8efa8bd341d4bce8f968bc31724c1345518bae1542105c20b0442392a295cd452672345226acf592aa5058e7378ed52046408478e81632039101e44484d4826b1d7c50640d581aa29fc09a8a71018e29ea09aca7b0b9a035453f81a514ca5a1406a8a7f0f3e29ac0d28a6501b21f940e486d9059e314c47b88d1293a10b49e240d58eea03542038a710a561f7c62c8a7b039257bc368813514f2160c06b92bd14e904d606a852b14f617343ba8c590da2101c53887df2bde07243d581730bca29ac483852d0bae16444ec93e114da0ec49e1887310ea234491c94010bd229d453987c717da123409a8d3c8a5703540b987750bca241c53787a30a560f6409b96f914f6239453c85d724e645c427187a7216e55ac00d800d121605ea295ca6b080e29c453783ab14da29ec2e687df039257bc9e1886f10ea47e491c922d135a4e442f4875914f254ec53a4407834a035606a87e114e1031e06384070a55176e2de805707f5101e20284068a57031c06ac3e10369031e06381a1234e29b2063c5cd07c21ef47ca800f14f2031c0d08a6f075e3d7c90383710eb2483453340c7826e179c4718eb107a605fc29683e10342117408e811501aa29dc53580c70dca0ee453a90772806186a22ec5d72909101e5ea9206880b1d6465d433986721174492433992760ce44a2890d080a100c2958a790b92160c2039333123514ae4868339128a0eec49d840509a72faca3944078ef20df409785990b92160c85f88a70ce64c84816928086731174492893b0b9a101c48f87ab0eea243420288fd0672246c097837d07aa56f43ef979506be4be449f90eb09e2245c3768e0528a912961b2948e880f243422e8925127614ac20384a382e2176c2e685e10f4622943f7935f103e5e4222ec1af080b2434202818b0369101620287e112891016484891709a624c4486893b0b16176c2958405079e5b6cb6c949b11f21f14368845d0f7e1fca22ec93f1276162c2fd84030bee101420380c124d24cc4494892d0a02172ca8488a71152221444184a50946117422f806b0cd622f440386b32c9d134e4868961127624342c585db0a561014203843d1252134c44387bf09a9134e48681231276162c47e8815114a542485f85f1125a134c53c47bf8246037c44c87bf2d8d24364868ccb034a2492665c90d199624ec0d089090b16245c9af88b110ee1f7c49f82d51a05332e4a2890d19960ee448b4ccb927617340d09721121132eea39977892c3032448b433986ca24ec1d981270b9a489419c96e514f21d64a3989088fc714b4299954e8cd3088c17f4039880600e472687e910f515be33487e30cd244cc29686690c8e14c42b7876523411f8e023852d259a16f4299919927dd1f4e6e28f3f1be91d6e05980248cd316ac2de81890ada158c02187d308fe1a2cb5a43cd9bde371413a8df483b30ffc1fe81d90d3a036436586cd0c8218f419f81af030e1c9c3f187390d3a1b343208ccb0c7a4c5431a93d9290218fc1e683270796009c75d8fa10cd23e621e6c69d0d9a190431e833f1992047c316852d197507661e683ff1802258406c89132af607647678fe91a720ff418d8fec879b0ffc600896101b2244cabd81d919ca3b84759831b2745076606c875b079a0762672c0d907fe30044b089132af609d41fe83f725f21d6c7a848f1806a1ce4399872719ca331c7fb88f11ff5339601a8275198e4094478902092c303641ff8bc507fe03646008961259a21846d2424f87fa3b941948eb281a7034c7a3824f19ca09d4807831b203133960698ce51de135667a582791e8134e67a582751ea5349e80e8d1184ea3fca672c0d30dc20c6c7714ccbac923b92664c33f01fe18b2478c49d11e1331e7fa97d1203d33164df811e99871e0cb5e866099830b341678afa954f08845534cbf87fe300265ec8f3167532ee34e87b104d132ce389870d212532c6032849f2f462bfa656ceeb0e0e3bba505c94f192e282a655d2d51551025602b80949953416c1058fd4977b15c42b685331779329e2b3856b00c532968468e8b0442416a650d7df1d5114862908e612da1327e4a7839304cf253c2cd91bd04cd3266bb781d3001a463264bc14b0016558a00cc019180131de2c592512d891bb63b194728abb4aa437686bc8aa702c49d580ec899f) (ReplayFast.packedGroup 6 0x24463718e8b05ce0bd413b8efb204607e42ee86890452447c7ea907f0e7e421c07b8455124e4d5c8498e9d0ff51f963718e8b05ce0bd413b90230bba198c12887e51e6603dc28e911f1ac624423f2c9270fc91b8e77d85dd0122090488f908d20fe038c0788f332df6421a173c2f520461c141738e8b044e09047ea908d281619c60718f3285cf073c17a8b67204607e42ee870513560b9c42688bf0ce21b8c8464671925a19c24d8c1f9047e08948468fd5125a4d5a4d5cefb0052073c17a8b6701b2408c0fc85dd0e0a26ac82d823f044a42347ea892d281629d48ca8f3306620ec4153907521261f54be749ab839e07e438283730dc64234496940493334234473976d20fd251e3959092925b113422b843520fd244683f87f38fb2424a3f2c2f501d658e414c45dd8bba252c51082968bbb06fc4d885dd132e011c32391530bb24fbc88987e5012201e42b08bb28fcb125c4d88efb03460bc4811800310121ffcbdc85dd008e191c8a981f904ee146c8438e8b26861b8ca11908d1faa116c9ab474f840a087c7ea970b21191b8e0fc87050e5608fc114909320b63f5473682a7009a0d9489c461b870624aa301c9ab212917ee3af908a8bd3244c600869d128e1ce431e86cd2f9a52042ec894f04ce2504987874f0a8e314220ec00f07490b662b08c50859737a416c8cf10596321220bc7f315450c466138d6d1afe0044bf58d4682f704b402b816881870a6469e96d128ea0a5c3ef87e50e5e1d0417c9397083a1e2453b837f06f605ec82888fd08b6099c06183110b5e16ec37183950302004c00585e9125a05f42bd8d3b012a52dc58442678b6216f40bc826686235b4447e829905f20a5c4a7947513b24dccbe18601030e250425f856d1b8a388c9b88d3b196105ee4a787b112225bbc188817913b217142ec8e13125a105c00d800d02f65f0cbbe8601086a17ec6d78efe882f0c4448882f906262664301800b0872105c30d8a789c2703fc9b98998883b0a5c4a79475067e18b43d88185030e5cfc20e925a9a7b13cc3e3829897f70e9c1ec95b717f62dd466f974d1a15334e66f8ced16ea334c8f88d0a924b249453c4a3d807a34f247fcd851afa13dc5a0420b841623fa422ca3d108923fe9ee88ff1cba393a47fc21911fd3816319880a9c0722dc402964e9277029449d46d5889a1b52700d1592ca937e686491a29bdf08f4be94ded8146202e019880a820b02bc082474b80161d2a6f1c6eb09e243aa6ecc5e707a649ca0aac0431cc5005e0aa8595002e5c426e6c02d27d936ee80f921b204936e6887964e8ad315a497a4db58faa1f9a6d8d41f15c136be75d832b1d6536ae42d8a789b4b18f46c54da19f2e41e419390528303006c4a782670dc606042e2474b8e965f0a6c5c69d0d8d358e49395d69a7b16447ec4d398c861d924dac9b50afd24be4978e932132115c850492f925e3a4422d909a925f11544974d2796922f6c6438c832d8631c2446c23d130d0a06a468281111926ae81382831dfd2276351913e87a3036448a83d11139149639f85248637416c7b4831b20991c5e4d58717305526ae8428715203d2476811908d0e1e424a478cef91ffa4082127c0d90b3607644d5976d127a24740fc8d3912fe325c1ff80d91c8a093c4788d269a73166c06c953f001a24f418a831307a21fbc64b80d89357244c3a895a52eda26aa672c5d504d132fe38987192045166e65f80d90b360364672869d03b217641ff8d388b370e642cd4d39a9025f341344ce587fe0a62463d02f118e1c5438590a6918f231c8524ccb807e54fa664c5912df932ee1bd9116996f1d843b1856104ca0e9264ec26f0e024e3222ecf7b08b932663cc926a98a7410c5994beb8e261c1c8354bd58936127498c9064963b5db407f89130086331257ec1152f1d026e12b842f01352b060d180d484174f7410b820a944745645114abba0263c94830940b1f892a86454924f26692a3e9558b4083e307c44374a7f951e1624af68a8c94f70de412548459cfe505c72743e786fa2c72143c287108a0f9a53bc24305f129d602691c303c9231e38790a8868732dc2cf83428d6b18ac25086b5118e000a538c1790bb21b22537c63b0dbd29b65cb8ba507562dda535c63922e9299e1ba80d4820b04141374a658e820bf250dc40d0fb92836014806c927700a405a46e192761b824dad1412df125862ec84c0907b0f54ade8981107a55624a2d3d118f924fe3d587e6927724ec771831b1de124ee19483231dbd24c61a28225193124b617c8ac1036924a60d080d4924b044406a4921a1f2009248fc7911bd9246e35187c90c32542a48bc00f0ec21d8c4f58449074924361d395ad0779242e83a871520e50a46148968905312426002934e920f3ffc7358457200523f67288e7906423a3a29fd011063a4032076c1bf038603b222ec7b10b8904d609a81b5026a1174baa8a7888bb117457280950fbe1dd462c83d702e62be409a80d50b162b542f289230bae4d7c454924f266a042450d86f72cf6246222ecad5026a035457c938314f2162c92b935f0eb222a4bc7924f2f4d04d656a813515ca06849028a8a826b2b5404a840515f20684545842d15e61f7c57c85cd15f62b2c35688a5114e037c8fc87b30b4a26d204acaf911fa03542c5845d0212025456a8c9d2669025657c88fd01aa)) (q (ReplayFast.packedGroup 6 0xe40afc0ef1d1500e601c908d03f203ec7ea820920b61e44899907f034e03cc7998efb01464254317941d0a3d03ee31d80e51c4638948dd40399df600a403281f901e63ccc05181a70cc608346528fd509863fe4167803903de4134899907f0806189422b80fb083e21ec41d87e9060a096207dd13320fe100c0d380f31e66130c7fc8e251c4649ac0f7904d037a3bec014804b014614d407d8f6902be3d3cab640fb81f644c228fc0f5210d00e640b895b12ce41fc84a8f690a6e00e407d893120990b3e15c82b1056a424c7ea947120e9069e0d38fd50a3e07e416741a78a3e07e40798f332046069c84982ad01ca388c71285dd1d1619c414c9307044a423482d87d920fe011c32381b119e225541f18efb04ee41d40518029193e02d48a58f428ce3147c0d3891d04520a622eec51f044e0a6228fc0f31e66408c0d39093055a039428f908d123a31bc1098207043e08747cf8fd51d16416c19a85ff1bdd147e811851f1faa0b3c1018286859f0b3c14c451f81ca388c712930705310b3e0798f33009e408c0d39093287e20cc41b88071002204c1678711210e03c4745908701e63ccc81181a721260ab40728efb014600a4b4880cd089a131405b851e859f03cc79981a7212650fc41b8813009e193c81182ad28123bec05180cd098e421c16785dd01e23a2a2eed02301e63ccc0d390930c9e2664a0442cf81e63ccc0d3909320460ab4027943f106e204c77d80a3019a131c84384c51002039449c8e8b2d2237ec05d42878f2e416a0d3c0e51c4638940d38fd505324c1c14c81a71faa408c0798f3301ca42340d894591d16012c10f8efb01ee09dc69a90eb0a26143c88f87d520fe41d422b82a92d16339c67e82db1619069e0d3865101e63ccc81182a5009e039477d827701461a8c14387fb101e5c7a143c2cf034e0a1c14c863b1df603c47458029204608140798f33009e03944d0806d089a453c11f905b05ef04fc173c8971ed10b3e1438efb01e23a2c0149023040a03cc7998299034e0a9402780e5161a2684036844d229e08fc82d837305be2c0c4254287834e03cc07b961b0531069e0d382768443266417141a7a11a069c74586a3204603cc7998c57228a212410382a51c46389407890871df60a6438c82e32df641fc3238817111a0244a08911d22ae33920d3d02301e63ccc62b8837100220cc4038207054a3bec14c802901465a440d5844d20fe447c05bc497016d03ce07580f2829b081402682a7106103ce8438efb029a41fc24e80e31d16115425e81b101d209dc0558299204603b407280f31a0a341c67a8ce909fe1c4423e82db05ba3404849863b18d20344a188651113a2d9c18640f3a10e3bec0a6907f093a038c7458455097a06c4074827701560a6481180ed04421c4465f82cf05a60b54849908d18fa50c40d38651113a18ec5b380f28443421c83f849d1d1611540728e231c4a364c6bc847d059a0b449838003140e3f520a6c0e31d163bec01480e904ee0a64843902301ca388c7128221089a0a1c8498711029a3f54983908d043e0b9c15590750336508cb39843f256e15ac2b442e7836203946378cf1044a06b482d837303910a1e110844d01d20a64323804704ee02ac07180ed124e1a8ca1881a701a210fc143830d0ca25d1a143c7d5227e47f20d3c0e904ee3bec0718e8b204603946ff970d21d6194483a8fd5034e4232110c0e904ee0a6477d80e31d16421c81180e52f0208848498dff2e1a43ac32890751faa4234151845b2329088607482770532447c24b97811df6038c7459087204608847ea81a3284508863888029040a5db43f2414d840a2d62079c0d1061903960a6902301d203941738221029a408ca2b90930bba03cc93e908d20fe421c3828f33098e0e7477d414d81e6088407282e71c5a0b240a640f38bba41fc0798e8b0e7e42343a2872d2046424c3ec80eb1e6508862ee907f01e63a2c072805b1e66088439f908d0e8a1cb43f99022844303cc072805b01ee03cc74585dd20fe421c22a80e500b63ccc03082e70e0a0b2417b82f10e821cbc846847d21262334263839d191233dc6b4821904420b041434569a23e4b342b491768bbb03cc07282e70bba19c484687412e1603da2eec5dd0a3a447c51046718cc6039417386711e66509c3a382f1102e25c414b467181e63a2c843845b1df600a407282e70e0a030402580f705e2205c7cf82970432189c4c5806f2126200c325977081e703bc07880f301ca01541738e2d0e8d03ce072805505ce515a072c5dd1faa1b8c745891120fe4f94072908d2046081c32682e70e0a0a6440b94090ce103962ee8fd50dc63a2c488907f27ca423417382f101ca03cc40b8f33210e3e7c14b8201129e1cbc84984ed098e0afc63549119faa1b8c745891101de42343718e8b204619c410386250c9a1b8c745870518ae20e4450866d08a603c48434911928e3f54371961b1d151f96153940d05c60014b9e884c8dc71b8c102820d20461d0484646e385ce17743f286e3089a244483f911f1356423422d908714431d1414c49ab8bba447c4a3c7410531244638288e708aa423439f90868fcb00bc01687e48dc70134173870500de200c45086e3211a239c55b87e5a0fe44cc7cf46e38e82408c5ac894685cf0bd414c870505ce1b8c7458911211a1f9411289991fa9) (q (ReplayFast.packedGroup 6 0xc401b908d0e862064b988fd520b602dc419882903965314192907f25de3da205bd05b00c208ac7cf403781b2018414b80ab006e3a2c0618f9f0062388c7128627238e209c417914511424e843378705089a115c83f89c9096212ac05b81950b8a24fc8af40b7815600c47118e250dea57d40248fd52872487c15e833120ea0e4c1ed407d87fe02da01bc06102b60ffc018824319723e7c03094bf1ed200dc01883ff14ee030c0b3844d08ee4234313864b00f9059e12180311eb9030e0308f9f0da200c484380c31d1601440d4816705320ffca5f8243045e29dc7b4908d26fe00dc313864b23be20bc450866d089a114c04c804120fd059e7cf81672046084c0fd908d046a3f520b3c1f91f3e00c47118e25045e42341008fd5220e51a48df865f06920d145888167052e0274b8c93cb2ba908be1ff8031045b1d0417f41fda11a20647ea41a980c2030c745815ba0b601447cf87f5064a3da401e80ff003e0a5a057d05b1f3e072c8ef907f211a53141928475015d030e0308f9f17a6408c061815b103206a47ea905b0c9e07f430f86330c6241fc84a87f5064a1d447b488c9189a151c9a0422ba33a5dfa0fed18f066e5dfa0add0870da242349bf862702b506a65e9902300621d04b9840c397a6408c03086d10062388c71280c3052e02ac48a894f2ee605fc4ef81a920b609144c182f8835300c40d480d5027e061c7b441a9806206a453241bd856637ac41b8801009a01b2061cbd320463e7c84380610da242349bf86270c96086422d866d117a21f414b83ff211a00c47118e25015621e448a82fd129e180430880c32ee605fc4ef87650a6a1514726907e8373131c9c440b780622562030cf331f3e3bec14c829700c202dc0dc8e8b07fe1d0c01882fd05fe328c0fc8fd5287e2c0c41941b9853202dc3a18031048e02e61ff82fe816f0a6401880b703f206e205bc0b720fe42343258f9f0c4e3bec14c803101723a2c02584572d224d3c40188a107fe19b438282fc81730a6401880b9045a06e61ff90f0834f00c487840b99f3e423477d8033053200c47ea943f106620a48ef83ff12b102de8468299006202e405b8e8b08de090c7ae40b79f3e0a640188219016e1fec3fe9145105250fc8e38fd50456042e1ff82f8816f00c477d83391f3e086402580a30532379c05b8f6907f2042c7ea822b05f25c6a085c033014606e4a1f883302161fb205bcf9f04323bec025803300de113401880a30712069c7ea943f007220cc2628829100e471c06180b70a41069e7cf82191df6028c14c803104562a6c160907507e2030cb8d40b99f3e423477d803320b6085c05c8e8b00960c947b481bd00de11340d38389212906f67cf905b052e388c71287fd1052471ca6287f521d223241cc84b102f225020d3c32720b5039622683888173416c7cf846f064a5314057c3891ed101860e18f331df6028c3688031210e131c0578e8b017242349bf839d20fe0104072905b042e01847ea822d01e72da455240e5808200c47118e2504865da45b48aa504023f5497384732a4d02e60578e8b1e663bec84380a30fb63f5403081fd050d02be7999087098e3bec05186d1015e42340728639017211343a0925f1faa07fc03040e59df6421c018907f097a270c24e90d9161502e68438e231c4a18e405c81f903fe3f543a091ba81733ccc26386d10062388c71280611faa08bcbf291ba815f189c325870d0432116cb83403181e63ccc0d38efb00623e7c05c908d0c4e057c0de8e8b01ea421c22d969110062284057909326fe5102057c0e5037a3a2c0d881a702be02e484680311f3e03cc799804b01ea421c6e682fb052e253c77d80330c4e0b3c83f8e231c4a0f14495898d001602bc3d585c505763f5411590eb298a2fa43218545086d0aee0af80b9211a00c47cf80f31e6606f4745804b034e03d48438dcd052e03944c68efb08b65a443fd880f01460b9c06682bb0faa41d2173c1bd1d1603cc7998efb02be02e484681a701ea421c22d9691100622840188f9f0c4e039414b84c5098e424c6ff86490cdd057e05c908d00623e7c0d3821902bd0b3e22a849d280e5a4207dc78b298902e6018878b0f2e531201cc04f057e1392018c0e51c463894018863b260e02e47ea4031859e03ec77d81bd1d1600a40798f33009600c47b480430072069c84682e701723f5411181d50a3e41fc20f806f089a24b4bc084b12bfd107e051841e8a3f00a405184572d22107e3fe831b900e02d2173c0f31e6606f474580391df6069c323907f08ae5a443fe887d2ece147a167d093037a3a2c77d80f31e660b3c7ea80b9057e191c31d907f03564232167d093037a3a2c77d81a701e63ccc072822309863fe41ff82fb234636e442040fb80623da402181a701ca01dc05c8fd50446454a05cc1bd1d1600e477d81a701e63ccc05c82891c063fe205cc03105cd018602782bf0be500c60d380ef034e0b3c11184c301f642347fc8efb006200e40798f33014603947128e8b07fe03d417d90871bf2116c849969128ae1ff402f8061100e21f405c9767092e0c162b4907e859f069c28f8fd51df600c401c80f31e66028c0d382cf05123fe445b9146859f3f540de8e8b034e03cc1ff81091e66039417d82370476423489b831b05620afc15d8ff9212641d41c7892a837b03bc0d34039834e) (ReplayFast.packedGroup 6 0xbf2000c039000200dc018807d0446042a03ec039000200c481180c300fa0ab415082ab19823ccc7fc83d120e901f603e908720461c4401c8099006e1b4401880bc818700e4000807d210e026401b86d100621d1c49c82291d16205c77d8d0f09b241fa01cc07d210e3f5401c90230e22030c15386d1006227a456740c3806e000440b907f00fa421c01c90230e220264368803115561d1c4b6893903aa3a2c013845516b100e600080310216000401b80391d1601f4843823b2182266205bc13f037900e60008037006202da000c039006e00c47118e2501863a2c01f80011faa089c6eb9527220e165c5f39568800300dc0618e8b013200c4000828904723fe41598a9a80033bec03e90870132408c38882a705c6213442587f1100e5cdc00080050169030e77d807d210e026401b8065005204a47ea80c320461c445ac87e5089a115424b911f20fd030e01b828901863fe2094c0391df601f404c80370da200c409490230512088c40c91071ff22a6ca34865f056e13a483a8137029a0f643728aac829b01f484390c1211a026401b86d100623894552839d24620c12094c03900fa421c04c80370da200c4164871104ee19fc05e82ab01e7066c83a40bd953658e456740399df601f48438099006e1b440188f330146131c01c8fd5017a3a2c0258e0f1ff20a248118711055a0b8c7f79388817b06fc01f822701e501f603e902302a6416c04c81290062059454f83e320ea02f47ea81611e660ab454d40bd80fa408c0a9905b013204a40188165153e0654555873f211a02f47458efb005200dc153804d11ce053483f836d102e44e20cac07d20460264094803102ca294a0b3c2d515350596094807d204600dc368803102ca059c1148fd5054e2b1a0b3c031012a24743ef8afa82cb054c82d8129017a3a2c03e9023013200dc36883e320ea059448e82db04523f54513804d106620dc40388011df600c4b278a0d1e6604f4b9d416580fa408c01b803102ca1cfc1148fd5054e2b3a0b2c07d2046054c82d83e320ea02f47458099006e00c4846825102c23ccc3ec907f008e191c15690231c46389477d82770052255464f82e3229645ea0b0d7c504ed054e05e8e8b00fa408c04c80370da2054c11f8225123a3f541538a27228a21241104153813200c40948a9f06c601f481184f31552054c06a858b0be222c443b83e905562a6a0a9c099006204a454f8363017a3a2c03e90231c46389409e815302b205940d08f69150200ac5b2814d155a3f543ba837d250504a60b08129034a0f8405e8e8b00fa408c04c803122ba3f5433f827682c30ff482d81af01b202f4745807d006e1b44018891d0c760bdc06a412980fa408c1fb907505560ff482d81af01b20f8405e8e8b013200dc36880311e66035409f8f690086244c84a8efb02520b94537891c8253028c05e8e8b00fa408c02580990062213442488bf0ffe203c4359691019a423422684c50a4902f603e827700fa408c04c803702c23bec0948fd50c9e059c0ca8f332be6028c4198807017906560189664825300dc01f807d2046026436880311c46389411380551bae549cbd98597089a11bc846891d20fe1894a2188a110a23d0c799801f02524b9a0b3c1611df601f40b38833100e065479980a30179065603e803702c2059c8a2884920460a9c82d803f01321b4401880511aba41d41f182e1123a09046f24167a046193c82d80991dd250fc83a8d5d1e65058601b803f00fa408c49c908d0c96058411e822720b63f540b38f33032a425443588bb228a3ba40f09075209a0e3c48a4195945a00da0b3c03718ae20e4450886b129242520b0d76b006d02de11c810a80fb00dc05b807d051102de04c80371ff202dc11c823b04463a2c8468fd52e6a0acc0618deb107222840b0907f0c4a115c3374161aeda00da05ec0bd006d030e04c89c7014a3bea05ec0b5000600d424b940f20fd026604c8f3303f200c405e83ff05f200dc77d82891ff2030c0add1a31082443c05184c7016a000470740c3a10e07e405b40bda04607e405e8e8b0186416c10e8203211a511c7ea40c3806e02f47458def006e02647999023017a3a2c06186d1006218ec846891d28163f5402a8eae818707e4bb540bda04607e401b821b043e081482d908d1faa18ec32b823310ae074c83a81f903ea0264368803101b207bc3df957b2df224343f0409983f2026474580bd0e9e408a05ec0991d1607e401880bd10323f54104905b07f208b205ec0991d1600dc0fc8031211a32941068fd50986326c0f78ff920ea0e6ca7a82b7158902660fc80370062388c712815b1df600dc061816703f200c41ff82f905123fe40529087007e552c02880991faa46d4420910f02c232a4846847520fe00d424e80bc82cf00c40fc803f2a96014404c85971c4638948118277003e04a49738fd5040e586c84640c39df600c40fc8037007e552c02880990b2e388c712847708d642340619023043a081c82d8fd5162251a2061c1f9006e00c47118e2507fe0be41448ff9014a030c0add10717ce51a2061c03703f200c41ff82f905123fe4028803f013211bc83f8477211a11347ea8ca9236a1254a5f883f212a291c7b44037818600dc0fc8299016f0ffc0d3406182c2416a01bc29900c2030c05b807d006d02de327864b03f900de06180611f3e)))) (q (q (ReplayFast.packedGroup 6 0x18b20b3c48d2afd05961bb836b1709058624496dc82a731d45ed8b4919060cb4477415182ee5ac20a6c3d52f2904a61a4835109a903ee732870926a503ce224857f00be1982061c72f2e1902f6bee8f9a815f0e9c1cd83bc813b4bfc9f740998fde318a04bc64d10561fc4bd691de80a30144929827680ff4f4c81081fb1f3901ce7b98fd71fa23b2c34888c480c31eacb5240398a760d6a01bc3d7033d00c694c96b8800300041fe905b0062166c3fa403180020ff40d780d92eda00c44898b1d21f500c600081af00623da4a578924803b035406381a1152d00060008037204600740188039034203540308ac7159a162c0398ad100fb1e7cb4b40738062408c16d8a1e80c300c400e80372046000401c81a101aa0b3404a8af90b165a6409a829515c900e654582cd1509000601b9023003a00048498031031606d401c90750faa025416683dd15a22b340bc9213009f570c53c40398062062c0da80372046007401c804f00c21f7c04a406180620b34b0f83e315860de482d404f99822b3c16d8ac6807300c419883b3026900de01b801d8062013c0fc80610a1a00740d0804f03f200e4039908d0f1601f4745821b050d01f684a8031254a02749f29087089a41fc31793131df501ce0188213043e081c03940618002424c018872f0e56408c846821f040e084c03080739d163f546eb8f9e803b013c0009093006206d400e872f0e56408c030908c803b00c40da87e7009e07e401c8001212600c47118e250faa1f343e8807d210e217c00e8597087e01ca03ec00121261f443e687d5009e07e401c80311c46389429385230b2e136c039d4a702a20bfc3bf8e8b204608147ea404f80720004849803100fe421c396804f153e2aa45518aab159622ac46881670e3d013e0188001212600e403f908700fa3ccc396804f036a149c226813d01263a2c03987fd100e593c77d407f8062013c0da803909e601fc42f8cab003a1a2c4e6407f8062013c0da80390002424c397872b211a01fc20b8b672eae53bc83f8a791506114c52c8a8d15fe2c14a5c92132e1e2c0203fc00121261cac8468705006206d409e844d00fe026404b8aa88133113409e80312852025e04994051d1501fe0da813d0de64d3404a8aa9018e2ab2027c1a1009d01f63969394809f00c40b9818b007200048498efb00fa01fc0769023053209dc6eb86a31faa025c396872b210e423452c804f20fe3ccc966864700a21bbca1885d70bbe494a04bc03100fa05cc03f82991bae3f5401f8277204603b477d818b0002424c52a81cf048242340278f3303360144055943124a60c3437b87e6809f028c02782a52cfe315a03fc001212600c4397807f037e00fc11c954b2e0246940cf407f8002424ca2d8fd51df600c47cf803305fe090c123905b015e42344138627228a202c00280a313ae030a03ecefb006200e400090931d1601f414c872f05fe01fc843885f003a10fc69d407f8002424c397802900621cc42938f33089a5c2203ece8b0062035401c807d1ed2521409f85d720b629e4966907f0a6e1e3c84a407d9df63a2c014803102e600e400090931c4638940c3807d1012593c05a8f33014a066c0cc94d11ff241d43e696c909ce025481183e30fce416c396872b0f121e6424089b480fb00048498e231c4a00c40b981870d3e3a2c77d80390ffe01f439786691faa4d5c226939b00fd01f63ff804302123a2c77d803101aa0004849827700fa423439581d704523f549ab844d0a4e01fe42f908680fb1ffc3f88e8b0002424c018807d153e2aa455185cb0b164a44454924f26c22a740f28fd50cba509c94a88e30df61a9ca0c407d8cc606fc74580012126073c49689b12d220944799865d25b650c494e83a48073000484980311c46389424b8039089a01f42ec8efb0006202441587f110fe1ffc04c80971f3e06fc03f81b5290a05cc34f80bd1d16480cab393571e6641fc7ea842508461974a1392db044a0e94111929d26e6457c13b40bd8062375c7ea864d01e60124028808103c63ccc05e82a5204503ce01893cf1d5e08e482d90232be63ba4061c0f31e6501fe0df844d027a01cc7458157007e01fc204409980fa0004849803103f2030c0da809900c3087c10e80611d15030e0fc8031034202f48118299043e081c7458dd71fa902f600090930062571204cd5c5204501f603e80012126423401c80310bb21a2c3958aab15521e2c2a48a79217e22ac468871b09e613fc9548aa480fb4234018878b212a1e5c82d807d036a00c4202407d8342299a01cc001212600c401c81f90bb201f4b53913305fe0a6203ec72f0e5a0a648998ba680730004849803920461cbc03e849700623bec0018809100a20ac3f880971f3e19a41448fd51ff222dc799807105fe41d411c82af115e3a2a04bc03323bd01f600090930072408c397908d0ca21e5c8b280fa8073000484980311c460b2401c908d0ca21cac2ec82992d4e44cc3c58683223a011c2a781850fce1f345f64039859200e47998001212645040768497006238942ec8efb053209dc00186a328622024b3c910b10fe010c0cc81a1012e3a2cab3907f223a191c4f540398cc60b2424b800121263bec14c827700061a8c40487f110fe315c7ea865d2eca0cd4745956720fe447432383890a8244cc11288b8806f000484980310e5e) (q (ReplayFast.packedGroup 6 0x3120c9d29b15fd020e1dc91cf01060b542aa859d2e4d035e00680d703462bc206bc00d15e2003460f82e31ae2035c69f80c50b9a4c6a06bc00d183e0b8c0db8ce7001a35c400682e5001a03142168d670b965b6c09193a5293635bc452889901be273c06b81930da2145406084ed09de16b42488447001a03142168d670b964e944538673141e4aac6b5856111590b8e0068c1f0fbe339c0068d6f001a0314171842d1a7e05c41e1920f05cb06b45ce42e3801a03146b396590d5a2b2c45288ab01be23440d68b9d243a048cc0942e1818a3e540bc95c305c2469c69742e1801a1ef413587e685b3068c5734287986a068c583426b818a0a1c1be81a10ef21e7c47282d906e20b84904875928e609ac3438c8a85c305e4ae18c3085b305e4ae182e0850f0a1c16c42e18f3e23945b28c30850f031417085cd0f3e2394143972085c31f7c06282db801a0dcc2c5879f2d8a431c458807d0eb221dc35489bf241a0fbc8998bd285b31f7c15f8ac116690afe006879f018a48245b288e50eb20dc45d7920d169503160068b0505b235b416d8d51057e0b82003c12506da0ec42e88011221a5624b1786ad0b4616940b7886d10de21c406f888523f2493cb1f87b326c2031429b800709522024b0742d98fbe2c1467d82e1001a35b400882db1aa20af46c897f305b10b1e00683d90f460eac8e6901b10da21bc17f943d108e47e483990cf058d0b6e58282db05c3068c61942db801a35b416d81ad16090b6e9b48bb0857f2c1415f82d9835a2ec215fc1231b46132c45685d72b4e367215ec179085a176451981ad17620afc21682bd00210afe28d855d01ae33ec09196b901922084412888911f61f7c2098da2857b10b40d68bb106e610b467d842d02f206b45d881230bb2062426f91d11b46035c3d592430a1e142454c42bb801a0bf2152c1ad16690a860d68a8c852b068c5844287877233e2136c6b30001035e6cb80d7185e068c58040d781ae09b46a640d7801a0a1c5d68d6901ae20746cd4287850e035c6cd428782f2570c7ca8d9481af0a8406b426d850e09b458040d781ae0a545d640d782f21f7c6cc80d707aa33dc696800d024e35a416a95c328c6129206bc00d1ad21f7c6cc8295175a33dc16a87ab02f230e4368842d1b1e570ca3180d6854300341508d68852b00346b4829505430edc67b4295801a048c2c587df1b3235a446f83732c5e33da143cd8f0b964c6c6cd92c90fbe3662136c00d085a35340b88d69075a483c0d68bac84cf15b42bc424fa03e39bc22a901c8493115c77c42439d0a128471c4239807e0a6211ac07f1f76084c7b9422f83661352116c00f0db20b6426a410787f6041a0dac00d0369086e00689fc82cb1d8c3b082610f9215840f586d2813f0bac04f82630491057e00681ad0702057c0d1822d181206b459791ff1815057e00681ad0406086c5bf94c1001a06b410d820316fe2e241168b870b064d7c45391f9135a2df4216815f045e22c443b88a503460fb411a800d16fe2e349fd80c1170e484c3688b8316d60f7c2438d7502ca2b84ac082f1267a2f948144235801a2dfc9af88b110ee08bc1f6842d170622ac46885cd16d6121c0b287df15c2141435680d729ae1c8c3688b810cc6165428990d901c64ada117c00d2be22dfa0afc00d17062dfc16b86b302be52f436587df1719086e0068123045a086c69295a71a6d086e0d6822d0436048c2e695a72b9e5c8210dc00d1a461d7c10d422d801a068c0d685d7045a30146928b7f0b160d9cb6a81092f1e1d6492b88ad1a2908b600685d7035a080c116822f171216441b38b631c162d945be8b8d085a05e43ef8b8315c25434356815e845f16441018377045a08bc9338d1b2a360474084852d046a44cca8993b4846b080c1bb8e0b19aa560cab482d118be019494f42338bae0622117c22d04060ddc933800f0bae1734b6a881b0212019403588ad0312345c0bb81750b225e3c8d891872d6a1e2cbd0422d834606b46058b2f04065b14458887729fa2fc2115c00d05f5088e3c5862c844300341b3420d8776083210dc00d16fe0d9c915420d9c7a0fb2101cc73041a2d141018bd903462a72101c00d18e217341019720841b06b454e4203876e3182100c00d070107f614182990a3a447c39f81fb81e203ac0b1412d825a45420fad02b1ce2115c81441e583ca30046d2829883cb244cbb681e503ea175450541f592265db40f2874b12910796591827683c71e9c959957b0a8e34e20f0c00f0026002c9b9840883b300341ed41d5a0c641a4250849a8363589c6c5400d801a07520d7c6012e0906662f4829881b33b347838e3b1e023aac78182bf126900361ff800c81a70a0c000400d81b200340698179033206bc1fb81b103b2061c0f091270b6a1f4c021976d03c6060408f41e3922626fa0f0c04301fe047c4ed89c483b305e4bb681890f7e175cbd78daa833303640ec893d27dd034e13b824f07ee0e6a006c0d903aa5db41fe83ff001a0764127953f127a002cb31896f0e72034c4bf8b54801b000413b800d033225ec36f41d587fa0ffc06c859b032a4fa20d4ce211c5237dc6df8dcb0fb238620d3c00130163bda0d2c5b704cd067e77c82832041066600689491fce180c29f831d05063b82006c00b001a010c13b8fe704da184418a8f5105065f220cac4d50bd2) (ReplayFast.packedGroup 6 0x346b94525801a3082291c00d1a3d14860068d768a3f0034509450d801a2b52284c00d15c913a60068af889cb003457944df801a2a2a26dc00d153d13660068afa89a700346be44cb801a3602261c00d1b0512c60068cea895300345d044a5801a31fa250c00d1a85126e0068c22892b00346904487801a35fa23bc00d1b1111ce0068d4488df00345d14459801a348a20fc00d1b09105e0068c84882700345ed4407801a3202200c00d190d0ffe0068b9e87fb00345d243f9801a2dfa1fbc00d17510fc60068b4887db003463a43e1801a34521efc00d1a810f760068b8e87b700346a343d1801a1f9a1dac00d07b90ebe0068cda873f0034674439d801a31921cdc00d19d90e660068cee870300346784379801a333a1b5c00d158d0d9e0068b6e867b00346134339801a30a219bc00d18090cd60068c24865b00346084305801a2fd217fc00d18550bf60068b3285f700341ef42f9801a361a17bc00d19e50b9e0068d8c85cb00346a542e3801a352216cc94f09d909a600683a307420c241ef41b38d3a5f0c4b2800b00364eb200bc0170b6216f42db85c3030206cc35b976d04d230020d9c181032b5db414c4181801a1cec00b92e90a3625620acd76d1801005ebb682d9178e230c00b82d90c7e1adc39d810d02b22f1c3ef87b1032a0dfc3cc878f06f6186439993d92f9a12cc9e494810e4e12dc35487050d7a0fd4079818102b20e5498a86230f6206cc022879d2f9a520400f811f0846020c22c845b11fa297c5b081a305c60b941da842d1a250b9680d8f75106a3caa171c00d2d2e35fc6778d8d1132309a16cd76d052e253c33e800d002e0a6417a8958802f003440b80170a3612cc17c8298802f205c00b81590e762f1c15ec94f0cf90a9629d94b282b3520414c97cd22b1005e8ab873b002d026e2ca9716802f00348ab85b50b7616bc40b8c01002e277c4618399045e0654bba815911c60e0200bc817180204348ab863f0b6a16ec2d7814b13be230c00980f707ea0e6430e822f032a055c9eb809b08d2110400b41c1838255a429d94b0854314b42b7911c811f023c041429588fa020a143c8990b4a032444c89e526521684410855b080d09b6244826ba5e6020a018c0311c0d06de19e8f3482ff1ce483d403787ae58d40bf8a61006d064e333866518b9035e13b8c01018b1904362409f8faa406a046c3b12469020e041808d013e0a1a046c083013e02346a980d7075a0314ba681c9035a2c1a041c7df010609ac041808d1aaa064c9b480d68327020c0db41458d9609b2046c083028a0a5404687df186d023614a87df011a064c0418cfe8327035c1db837303250a5606b808d018a051404f8c35085a33f46c983b714ad02360a28179013e031414a81c919fa30d4ae18d9f0b32035c85f88b110ee160c1db809f2732335c2688109191a023458342958fbe020c135cbb5035a2c220c9c0d7018a488cb6241458346020c584809f0fbe2c1a04fc26b1592035c15080c50b16027c092836d04d60a54200979910e2493c0c9814485430a840d0826b14e50a86150826b84d6068c1528295018a09ac0d18bf702f2027c06b836d024a1004bcc858b185a21c492a93ee852b0a541358c1303462b9c14ac0c501ae0af414a809f23e2068453942bd852a0a861358a8c852b031413581a3013e035c8f882a4813f027c1358c070346027c56b426b818a035c04f826b15ae0b8468b82bd1a560b94668426b85420b640d6826b018a035c14a8b9085b3035c062826b05420af417381ad0543035c062829515ce10b456482e515fd0a561d9893684d70314b7280d6813f003404f936e836f0a5461b409f813e0b640db82a1166906de04f80d705b203145fb82d51f81027e06b80c505c206dc3d595bd02f20f54149839f07420c1c18486a305ee09ac17189a305f60b7416a8c6706f6120c2c9809e85f73f0406b426b81ae09ac7e042f7818a0bdc53987812b7a1b441ea87ab02f20e7c18483a105260df4ab98de30dda10b413587052a22263c45588d128022bfa135c26b01ad0bde06280d7057a06b4173c0d717562dc4172c5cd1046155ca2a42e38e0a1abc4b48000836f035cb1580c50b9a035c57381b72e4e162c0d68b90836f06dc06b42e1875a05c43d18b632482037c43197ff23e90b6e1d688ee85b3035c0d18ac905aa06841718a7284d70b5456441b785aa3372041c26b0106068c4944083836e09ac04182db0e0a0b640628b3505ca3e5461842db85b6068415042db81ae2cd40d195ee84d7031406b82e1234e1734b9083b905b609ac66842db8f7a035c8d382bf0f3e56540628ae105b6367a170c0d7018a1e941b987bd0f3e1734aca8f5f1a2e0b6c6a742bf801a4dba0dbc0d7057e0dcc0db42bf8106035c15f82d505c206b456442e181ae020cb1682bf81ae0b841b287bd018a0b6417382bf17010b9e06b83bb0b9a2384b508f95263658ea170c0d7036f2d940624083836e0b8406b808316e20b8e7e080c485c30b8406b42d985c6035a041c1b701ae0b6404182e385c2072413591a71701020e06b808301890b6606b83b9018a035c1b98ed107d906de06b80c5036e0ebc78241b785b2035c06294bd036e304c17282e318610b9606b8c13075e134c06242e381ae0ebc06285832a2d06de06b81b7166a304c1d780c50b16545a0dbc0d7297a))) (q (ReplayFast.packedGroup 6 0x2a4c1be905907de21b4437921923f21ed456683b720a61d3c2af923d164a1f7c3ea80110e0e417205cc037036a0df409785990ef2014405c8aa9080a0dc4705905f1c122bdc3c5857f2f425e2c32f9466817300dc0da837d025e166409e8051018e02e400e8aad080a0dc482f807515ee1e2c53c8f8f20b2084ca4540b98ef200dc0da812f06fa179409a935f114e47e43ef85cd001e166405c810f0eb22bdc916808b07aa56f4ab994c30cba210c14c41358b06162453c80830a5a3a842349752821f1f7c05c8037036a51cc53c8583217e229c8fc810f135a022a087c3e70bca003c1be812f0b321de41ea95bd107a530c4fc8da90531022e02885cd006e2bb40458a88812b0df43bc97f92ae60f54881408ba8aa2b12044c0370cd10146028803709be13a409b808b012a022433284e90eea01442f2803709be15240da96cb0b32043c45293ef01be16f455a850d025e0df40b4817b07f64ecc3904089826a13a4028803709be022409bc42d0a11022604584d9012a13a42e6877500a2176401b84df0a9204dc097859906fa0224ba496730a160dac29886f710d21eea044c12f02e2136427485cd012a17942a4808304e616249fa88a911060dac1e1810f27de05a42de806500ae4fc41fd84610112199c26d410f8232043a09bc03709be13a406a974d07860daa045c7df0129014604a80510fbe0dfa028c037036a139404a87df09b21ab4028874b0a1a13a42e9812f080a16641be81692d96229c44291f9257648b4afb87b3081e14243ce8ea102f2595c1ea808b0d050146274810900a20464202913514f101460da8037806e1d2c028403780a204dc0cd803702fa0cc40b985e715d60ea40e28a79034247ec9b290d12082411c3e787d50f1e1e5c4ec87df209e26fc82592fd00221c1c00041c5821217443af885282fb0cc49b283650342035451a8a792f1e5a543c79040806f01440d080d5006e4ce40be4037826e246407f810907ae285c02881a101aa0db418083312dde51ac01b909d14f100de48c80ff05260f5c2f385d7023a16444fa8271006d066e02881a101aa31dc084817d034247fc06a417d94f2175c3264137925201448d38b25234e1734a52972080a301442868adf0b9a04dc57180c7296e5c8209bc7df00a224a4570850d15be51147e0405183420354028858b02fa02541ec935f114e19cc3c09295026e05cc2f392ab14f214b42eb859122e249cc27190b70f525b4c57e95eb0ec607120bec05103420354b6288a70ce605f42eb97f082fb05f40d0864c82fb1de40d080d500a21734b9083a70bfa5b144538673026e05cc2f38187033605f43d584e322e25fc20bec1090ef206842fe80d52d8a229c3398855026e179c1b98fc126ba0b2453c8dd922e2045408e830100ba05f4624832f0eb217ca0cdc1f12c06066a0f8c13702e6179c1ec92950fbe07c493997f083e30f642f380ff062a3dec85b875322864a9a0cdd53515dd01460288aeb11c62b3427481a101aa04dc2f3819b164a56f487e87df0f02139c4b1837322e207c41f7419b87a613a40d080d50f3e0ee4aca837314f22e2c82981090f1e5e3a028cacd09d2068406a81730f460eac3bf8051252a2c9427486af27dd01463bf84e9159a03040cd82c7164a0f441af960d059a1b04028435f8bb213a41d5978d20361b9439d8b1721ae005c4ab42c78ef20eac3d181370fbe00444b191cd203621b405c886306f60d7c1ad81db06020b1c2cf838a8eff13a456683ab0f462c3c85780110efe1f7c592477f834213a43d18acd07560354bf684e901aa175c32686af86e65fa221fc43f0105046e00b86c081271abc000407581aa1d6404a85d702323a8403a8b250efe2af41b1836506e22bbc5718aad025e4b3c049811b085a5d5a03ac7a501aa02540c580c715d601d456f837d0ef204bc93283010be11e962eb80d5023222b23bfc095164a1dfc3a783e90aae57723bfd59f01291d3e8e9933f07d11d2e19881348e8713cc281826a8cd304f40da437f8cd2139206ec26304c2161206dc9eb086d01464ab82ed0d0e09dc05580db01ba094402881a328950376a1788cb2e31036e05582ed021a1a1c4ab85d906fe1e643c480db034626cc46580e10b7216cc6d391aa81b7176406d80dd0c9a017451b92ae8e6304342ec915f27de09dc0d686bb13d6047a314c8a3127507565ea81d486970d2c314803d09a90b6617880e905b11cae3a3892704ed003600688fe8e130034a284311801a0c42165c00d0595054e00681528deb003466940af801a02ba377c00d18a51b8e0068db48d8b00346d846bd801a29b235bc00d12891ace0068d268d3f0034486452b801a14aa04ac00d012904d600681348d070034541467f801a2ac20aec00d02b919c60068bca8cdf0034449466d801a28fa334c00d147119960068a308c9f00345204273801a09ca19dc00d0675132600684c88c9b0034a42464b801a3eca321c00d25c118c6006942c8c470034a434611801a562a301c00d2a7917ce006920c877b00341de45f1801a51722f4c00d13a1177e00689ca8bbb0034b6f45af801a564a2d1c00d28f916760068dc28b370034a2f4597801a52422c9c00d22fd15e600693f28ad30034512455d801a28722adc00d1431153e0068c828a9300344914545801a34a229fc00d1af514de0068c7c8a4f) (q (ReplayFast.packedGroup 6 0x65c095960903fa1cfc1248ef4825702a408080db00020a6400e819d027604ac301413b8bae16444e2412b8202065c00e80a901b606740418001022604ac09d878b0002067c0fd845702b104ae00e81ad01520a640008101032e007406d819d09e64b7c3e9965f07a259340d181872fee26bc16d812a833b1f4c14c827703ca176404e81ad25f64b2c1e8899125be26ba0cbc1010106036c05480010226069c127845502b30a0c77a410181520a6406d8101009e18ec0ac868903a50566054810101b6013c00084bd02b1040606d80a90002044c00e85190a3a144c080819702b31a2c0ac41978002067c13b80eb03f60a0c0e28ef51d523b2c3ec90eb1df9056614c896712b6154409dc85b13cd0406054829903a20074289851d01520a6413b8001020208fc04586a32f8601dc16341018152000400e851d04ee144c345808b21d6094206dc1950153036c600815902025264080808301b602a447881f104e6115c13a410182b2007428c851d0d9502a60ac80a90e6a007428c86ca8153056439a80db18020f341f9801d0d962b744ba899312fe12d428784b30d3206bc89d81e507a208fc11487870f2a4b2c61c810101520a6c09d80090026065c0868179030a04b40ce83168277065c08083cd07e6112c2bf81ad02f2061409d819d90c22fea054c0a9033a0c56b0580e082b3036c600976d02b2036c600893d2cc505660ac87330d9509d671c82751cd109ce6888ef482b3013c0ac80db803a2c5406d8b1904e50c067108e1908ae36fa163c00b0dbd0b166de8e1708ae387a161c7ab02f21062139c0db04e65f341e8869d096a520403942738d96036e139801d0e72036a139c69d003a259407b873512e909c628b8082846b1f341e8408b8116409438a908e83e339bc06a902083c73fdc22b8ff2815b00a439c80010e5a1d1414c80ad003a1c1428d851d223e020c040808903c639bc71c8e85048600d43f241e3809a078c81088e72039078e15387eb2e6d071677a88e71df102b601487390e8a0a64000819f015a020c0898457003a146c0fe911f1de9044e73782831c7102b628e801c8053013c014801d015a056406dc0f712ca1caa056c04f0052007406d8113049a447c966858f090215ccaa0918b089a011c32380f7021a068c4aa83fb081243a408a8561003e02b413b89d90e4e1854205875507ea066c65d83b5077a3f348398ff11de646b483b4113809e00a400e80db01ee04340e28747226630040558113138254a402281150a8257ea089c029003a013c07b80db038a1d1c31f91330346044c0edc8ad0b5a175c4aa843125e6525a0e2c727034344cc14c40db802e252c899801711961b0413b86a301ee02ac8ab894b008e0a8408680db132e26f4b9781ad1572047a06dc0171296068c02386470d824e042ea9167228226cc07085b300b2036a0cdce6f1d0e3a347348c1d1c7100a6014801c80e7327c4bc402985ea0bc402788170e0a1cbc39d87c7272e03a400080730c42066cbcf845b0bee00a4988419b9cbe3a3474385f91c8505fe074801c82fb027488e829882f71e4c3c895af116636dc9354169ac66055e14c863d0129053664e8276826f104c1f896d50a9d04d6309801c825f1ce41e8412d83b217a405f412998720f42089c29921e63002087c5e507a1035622b901c80ff01fc11a8fd2818f415482b845320b102e6399817e81171c2c383902081133a348408457211d020672f8fcf08ae3f4a028d0271e6e420c84890970fb23a3a027c47d20f6020a01bc51d010500760448051011603540278037018e2a5c00e8ae30766049c040408b81160352027c01d00a200dc04585cd009e02e45438a89080a0d94adc922c8173022c02784050b9a00740288abd23b22b4a027c179009e022c05c87df085a160c028801d09a227cc57086ad15b102e601b840500a2007454383650fbe2a5404585cd150a52ec1d8950129165c9c3568a7f14f1025614c95551801022e01b8a93003a2b7c0938051076602061b284050e9d01d60408082803b014401b81b5027a02e404a80c701161f7c343801d080a2af41f38aef00ea10b453c8b1311b213d408495b50105022e1e8810f0eb202542e680b9006e06d4007837d025e16643bc85e5026a4d7c45391f9245a022c1ea95bd2ab20534ab990cd1bc61bb46d4863d14f2236408492cf289e0a62087c095017200dc0da837d025e16643bc83e728e64f9c2d183d114f204d441e975b0115025605c8037036a0df42cc877900a22a4c202809507ce51cc9f3868714f20f442e8883d12c62bacabc95e0812b014401b8a93017206d4097813d021e191404a87df164a01d453c9227120a5fe40848227259d025601b81b50172014408786452b5e1014549800f06fa16643bc801107a217945668963076e0fac43791f90f6a53dcafb86a9161e07342ec81e302ce02540bd8408812b179400785990ef2044c266812d0129043e3c58051006e2a4c05c81b506fa2b341db810f059229ec12981570252414c7b083251f2d043e0288037036a101454983b707d6043c3ef8b991649043e0288037036a101454983b707d621bc8fc87b50d5221b44318847021e00441e886ad161e078c14b8255026e41cc7ce83d506320e1c57541378bb2179438382c5058603240ed8b17012a122429997da821f00dc0da8051080a) (ReplayFast.packedGroup 6 0x45488e80d9037209dc13181ad0a36068c2ec84c1273e177c959818102120f441ea87d501170004045801103922b8463b86c481b306b43f18185022603ac0dc85190106146c07485d9034606bc08a80ff223a036414686a7098103660e784f3037e125c13b86a90d760f4430c85e508321e743e6840b0f4e1f3c33d8765038a08941bd80af01b2241c0fa8003014a201441d8eb5214e427c0f2c4571d31071633d879b06ae16040579053129a47ec10d41af837e044c0dc81ad039a03ac07485d9023e07140f2827702a212cc35d8025259606bc02f878f04a107960df81130a3606140d687e3038a15f40e6811f021e073c2ec81a3051a457c009816726f221cc664867b03a7102c1e841c5839a06b408f87e3030a04240e7811301d606e428d85190106143c27980e9037e17640d18591021e0714012815104ca0a3430c89eb119e5aa422586d30cf60dec0ec83bd118e00440e48ae10b122a849fa41c5802606b408f87e3030a06e408981bf0bb21cc48af844904ee1a342598a4a837303d408941af837e16444df97b50ec214ba0cfd5b30005056e3c1831e82b31904ab64113822606b425e924301d2068c0ac815b051e03dc0cec1bf2cc6536c2ec84bb0b7216cc25e864109160f4420681972c49066e81884572069065e2c8960b0ac106060df878b0a5e26fc96f875682b7044cb3180432a7e12f20acc1132cc6010c25e953f0d81044e08985d9097e122cbb6848d0b665ee407481a322660bac07b8647054206fc30c97bf0629044e023953f226607e425780470c8e0a8407481bf0bb2068c36086bb051a0a3c1e880f70f7a179420697bf2c1610241fd91590f9a102c3d387cf0f5619ecab5918b01064b741c4856119920284057901b0226066c22d90728227428485186e7200103a60df803f01d2169c8aa81bf01d2169c2e085d92c2103a601f81bf0bb2062407880e92ac612f425f9133091a024403c8561223903a62ec81ad01de09dc0c480e32d62044c4d4864101e200fc0d18def268a586c07e811501fe4b742df83a304ee24f436080e9027749c40ec813b015e41ca09dc29b015e224438c9070822700fc048915481d30a3414784971bee37d478e8ed5203e3f941e880a30006056c4048805204a21fc41d809f0f9a514c15a91590bea096480e8385006a4034210853525bd02de60082990bda1a744b940a9965231dc20940298052044c05b8a63030206740cf80e902763e6478581971efe056402793d50c6a02a47b982b113c2446424e80a30372476c40840a9816e00a409d8159033a013c31a8ddb1bba06040a380a8832f007405480f5033a1a74014818112ea013a09dc13b032e06740c08029038a013c0d786ca838b065c0ce869d030225d20dece09064e38aa0d7c69d005212d428c808306020b14039812e832f06040548197033e044c07480b71942007413c80291fe618cc53180a9059e03d49ea40e98152060407482ba833f02a400e80f5022600a477a81810152013c77b845501061a2c115419d8302044c01480b714c602a4000819d02b2013cb688d3308aa2204401819f035e5e7c025819700dd06be40c822b1d9607e4548419f800234cc440880308aa0a140cf979f103208ac7b981f926ad067e3158197059d05660c08159015104ee09d818181521d140c0419d9dea0a147cc4181815200a43a0804e816f00a405b80a9009e06040ac419783f208aa0c0c029016e013c3a280a8816f02a43a080b70151056607a82ba8257028c0528f1a822704ac08997d704fa00a405480f52f4a013a095c1132fae09f401480a9021608ec09541138152044c34e81590e6e25d20acc113015200a4027873d1b7e36f40a588c30d960f4425a8cae8257013c39e82ba822738e401480a90002044c0278745057602a471c80010052044c07a804e822702a4142895d1ca102de11d822a80530074054811305ea205c0c080b7052e1d0401481591f6a02b2014c11301520bd440b80b70f8e1cbc3a28741052e51d40c0852d032e00a43ae898912aa327c000812b052e0bd407482d92f3e131c6478c6b093e0b0477941978a5a02a408982f5102e02dc3a09475052e06047da97a1130a1d744c4834f069a55d421a41598eba262421c412b9dfa0a147d04113816e000405482c901ea06b4bb68297057a180cb2f8fc12c9902de0cb812b0a5a044c31f80a90d96264c4bf86c7096612dc211842f0d32020c05b8389035e067c0ce9165048a0564511817921c506760ce81ae816f04ac08986cb085e18fc0cb80b7035f1b7cbeb40b78256044c3658423010610bc25b84b30c7e4bf44c98197015206748b280b7005600b47a0419d8dbe06720cfc083102e06bc0ced3d508b65f1a0cbc63f0226362a095c1130c7e04ac88e84370862002c0138045096612dc257814b016f020c05493d52fae116c4c9897313c25f1c74d81af223251b4b3081f9016e06740cb813f1ab23aca0cecfb704f23b2a0cbc1bd126502de7a08f7f016e3dca095c113025612cc36541599b8e37c413c8ddc82770aec054412b8c7e044c09584b702b2362c09d41598b7616d42e1897c8277044c09580a902b2167409d4159884e05dc0ba8369230e34ec115413baeda46bc8ac412b8d96044e39d80a8820311fc04140db9bea386c4fc87111c4d02a600e80a90002044c06d81010106))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef41e840339c7239a40528e89005239440198e5f1f6a0acc8da8097107d00ce7448e510c4e38e46008e690d2a0294014803300e2097441f882b28265e846de8dbf193101c67448e510c4e029401482b705723a0c721946910160d24bd040339c7200cc34a80a5005207e48ef88271076468c12e8e43056e01c4741423faab2044c1ea8c4c836b06b411f802b036908fe61d833d05da07340fc8b3b06e606d411f823d055908fe17681cd03f208fc156c7051dca4044156828d0e4e3fb46f9905c855b3b9400094cb093e267428e9056847f089411f80ac85570cf41b98b8b0fbe312a153c623069a0d3cbdb9126853f16fc2e080b1074104ce0999656853b13c4ade42878d16020a142c6e5050d06b60d6801c85072d8c671427f8e2e000207bc0f7003909f62db8188841316e415084b8833711f4041820904fa066c73a427d88a6116c739420988fa082404142799dea3e6413f901c841340d473b8455206507fe0ff8f7904121e5c7c841ff842a07fc3cb8fc684eb13fc27c852081a73bd4069901c84e740840698ef88217042c06a822a84b30ab415596c6849f3c5c1538f1e849341e47cb8321208d09163bc87f8841f1df401f801b061637bc05f41fda49e49e495c814083f71a7c04c41e39d863a8c62b8eb68373004424386db0731064654783fe831f2d0423b841f08b2134c9dc839a82fb03fc0af879b24b64faa0afc59114b5056664b828c82a758d4186414d908a2a9c7c3820f1ca904fe2b6856f2991044e0bc83a281d324bc14a40d585e203bc01440cb8bb2005c5af409981320cec26440af802e482a053c3c90b360bda04cd4d906821322017c5c9252d00ae2ec80af005600bc0dc81ad0226146c28c80830a1e13cc07481bf034644cc97d809d0212010c3f18fdf22a617fc51783d125be5c4c9578775089615fc3cc81f3017e1f040af80a70322026403681f103b2242a053c1b9015e00ac899809d1fbe044c28d85d9005e4acc1e88775035a1f8c0219153145e5c4c2ff850f0a324abc225857f0f3207cc0df92fb25be02fc08491270dc6022a04cca2b18f101b61d483bf082500be2d99610805702bc0dc85d9005616dc0c4896727c626da015c1130966190407581b90a36146407481bf029a05dc0bc818516ba0264b7580d50056020c24b80291c7239a47428e431c921aec1e88003006a44840528805011220ec32e87d5149e4d541d28e8f0ea244ba015c0d52dd6020c2ec84970052078c1e894ab0056115c0178f671df23cc489080a5053e022452786290faa4244bd7900880573d8c83e8f2d14763bd4015821f0096029c0018629161a2014887806d101e213c09f80cb24ce0b7a06ad6eb03e2020a04cc14d02f205dc5ae8185022602bc0d681b90a36143c28c84f301d2068c06a8e6f0c22020c2c493f51152220c9278099039206440a984cb067249fc091821d2509054e2c486a9099e048c06cd6991835026604193f51152220c2c480d902a60a7404c8bd716860b6c1ce40d98cce0b74169927f096103560a68179022612cc05781ad0372146c28c80830a1e13cc0d180d902b20354308815300d60b74169836682a7020c2c483a70d52054c16a969918c503560418159074e1aa406a817d02a62d4c63c94ff17bd05f603586670fee2cea0acc1c900d6064206ac58901aa27da06cc1130a360f440a6817902ee2d740dc811301d6170c0b580e90a32146c0d680af01b212cc35480830a1e13cc0d1817d066256b4368917313aa19240ac818f03f601ac0e486bd0cce16244fb41fb83221c7c46a9239134a192cabc8bde832300440e48be1082e0b6c63d418f8d52125c16586110b124fd445588d1031e020414d97d52d32078c09596b2831f01ac10f871b039105664ea91730da21aa404181f50c224fd4a0188a51156048406f88d1031e05640fd821f0e3505f60bc817716ba06e408980eb0b8605ac25980af035a146c28c80830a1e13cc07481a302be0ef461c9173120e07d430893f5114a22a406f924f23ae05642e78e41053e2cb20acc15310b22f820a6c0af0bb205640c440d98bb216f43f18188815f02bc0748028815f17640df81cd01b2102408980eb01d2068c287851b037206b4abd967907a207f46538189039e0534304860b08925d94733813904ee02bc25994ad0eca076414d94e50de905362ec81bf039a0364204811301d603a40d184f30a32143c28d81b9035a55ec4f6967907a207f46539683031205d40b58083029a05f435484b3051a2754a56869f0fba0dec0fd82510cc61e2c0c8829b17f61d7c79b89f3197a303c5fe4191810619bc1228589134a27dc45288ab01be234494781910e360ab41b3417d87a217640c4967913da09dc0be8105193a316c3c7812c848b0c441cc41fb802207249fa88a501be4a3cb608338829b0c3c0ec81fb029907f60df81eb83d6079c0ec953103f609dc8758c3883f71a344ea874d25d506be1d2840b0ec24baa06cc1ad0fc606140e681cf022603ac0dc851b0a1e03a40df85d901b207ec13b826304c206bc1c780ff004a0f442f2840d0ea64bdc36483130cb604e20d7c0d90372044c28d81ad0fc607ec0c281cd01d206bc08f83d10bca1f8c0fd8277037e17643d585c5095607f205dcfcb20da3ca474080bb1dd907f6965878f02c907ee1e881c58bca0b0a0d7c1130a32) (ReplayFast.packedGroup 6 0xc9c33e86a9243a0ef4a4d43bb86ee0cec2c5809726be229406f84a12f060eba015c02b06ed0ece2d69584815f455c05786c08763068c19643a9a26652b4b1993b4872f362c8d7433982ea0ba4012853b06710e26b9180711f810e1624482de870301041884377835a0dda1a7c011057a0d3a1bbc37700221f7c1c081a316610e065cd879f07ba0eec19d809716fa23949038b9516ca1d641b885f3168d0df621f82db09dd0dde1ee833b035a068c59895cb035a068c59885cd06fa04241bb83eb2e4e23742c1816b04662e521bec5cd27322e541bb83eb10de21d446e91f9247216943db875917250dde16a8b6c80e3068c1c081ad06760df404b82d5199a2db45f9837700ca1734038438186da00421bfc0250a76556a1bec36d00220b545f98b6d15b6337a1bbc3e3074e0b242eb87790b2200a400796c52daa229c08491f918b61d643b187b50d520a6420d915308120dec877436d8fbe026209ac327026a03da1b5c03705290d9601b801086af269cba14339855a15fa04bc1a3035a0cec04b83391661025e19d83572dca0ecc093836516ca474c1f48b9b0b3e21d43ef92390022025c5c9435f8fbe00421abc365035a068c19d83571a3a48921abc33b172a5b9460b434f85ea0d0621f830e86770cec63c83db06820b44670434198f20f6c0d68b9706ee068c60c81230682569c6af8591069e40443c78797276a44ccb9c434f87b606b45cb8c7903463064091834f0fbe00444f18871249e133cad38d5f0bae0ddc0bf80f519c255e48e888230e9e356c6ab8759087e13ac95484af25950d061a08779069e06b45cb81a31832048c07780f10bca31e450183db0fbe569c7b880111bea357c3c787970f3236ec2eb91b915fa015c3e6892118910d3e1ed81ad172e068c60c8a01140a05b46b2434d853a0c3a1a0c3db1a360d048d38d6486830f6c0d68d1b172e1f7c003433b87b60cec68d8341000e06b45cb43418676346c0d18c1907b61f7c6b29547189e23ec43b81ad2a0e2e5a19dc33b06f606b45cb81a31832280450283db02da0dcc6b287df002203bcac79010867706b45cb81a3183200a40ff83db06f62804502816d06e6359480887df2b1e0042092c43f09dd001e008833906760db41a08d5f0b0e001c084927b249e21c49178ce0800f004419c833b0682357c2c38a01140a04940b593ef1aae001c670412586da04948868ce08683175c1d9836d024a303c3a783e902d6167c3ac88710b220624ac393b5249e0424356972505e2355a19dc3390346306219cc1a31a3a5c8a17cc52d032d0b8e141843f0105072601e8fc90471023614e840a8023068c008402baf4e152a008c1ad002202342e681c9274a229c339802b25560be216fc43f09d500ae0158011011a17340e493a51152493c2c585d705be2b8485e93352d560b8a16fc5d70b2214b40158011011a17340e493a5114a037c1e887750ad217941c0953305c61eac0bc83d52b7a27644fa842d2b6222b4270811d0a7615fa00ec2df00390b6e16d801c810f021c00e4037806e0072048c091003901ee03d801c811f023c00e432f8a360072193c50f00390bae28a801c81d703ac00e40f581ea0072077c0ef0039039e073801c81e303c400e4085810a00720ffc2eb003901e603c801c81a3034400e40cf819e0072071c0e30039068e0d1801c81ab035400e40dd871e03720e3c1ff038d04fe2dc813e8503052c14041c38b6e176a039c5e500e506ce0e181b284d31eb413442cf806a0b3a192d635157d029e1d980a6805f160c017431f8b3228f20b3c5d902cd0c663bc8cc88043008459342098b560822082c39702090c5e2268430862b113421b4311889a10ca041c48101050c3e23c8082861b11ec041430b8856020a17ac51101050bc6211808285d3109c04142df8a32020a16dc51301050b662388082810f021c04142cb88d6020a163c46701050b0e232808285831a2404142bd8d0a020a048c09101050aee21480828573109404142b78cf2020a15ac68101050ace23a808280f701ec04142b18b1e020a156c44301050a76220808285071654041425d8b221be212bd449113d03b607682e8803300644dc414593ba274a06cd1dd301d0236008802b035a072456d801100565b14454924f011a5c8caed83b7021222b42eb8d0c811b00ac1b99723076e0a0a015c011067200ac570890303925b144588877011a2ffa015c01d0056004419c890303925b14453867307a21e044ca83732e463f0495583a7059231142eb91b1255a095c04a9521187a454c1bd914d21de532c2a384088057020c008802b0b9a162412e852d120617ac622974b039100ae041801d06720f442f28589120607249af88a7116219cc43b802b187a051406c817917fe4aaca7e8c4517c2175c2c8950d0539036619c8c3d028a020c2c4935f116221dc48181c9003a0364354829d17c253f45ff429d86f60bac14c8373223e532a015c58906724d7c45288871206072400e802b053a0364354829905923f0214ec5d907a217943d581792b7a5cbc2e286d12c02310212ec58926be229c8fc801d132a0f4428084fb187a3104bdc92430d5218fc06c87b52c8a0a7204bc7590e9d01c61b9881a80673a240148e3900660a2c1468e6f1ca25ce45218627105e22848b140339c723a240148e69014a00cc1478e6f0dce)) (q (ReplayFast.packedGroup 6 0x97418a8082803712f4009801b091a1ba45f7427d8c1617fc007827d01561bac32c865b097a0a640d080172f7e011c10482a5062a175425f89430b6612342bf871d0a760becc0f939e854b0a0c041830f047a0bc4508427d8cee06860d084bc83d7003c0f5426783b20ef438088c684af40843cb862d1fbe3d42081c00f020614ec8c94249856e0852120c641130d087625486db06cd085614e8082841b0e0c4dd41fd81060a5412682b12599070e3288360836355640034199855a015c041418d851a09040554175ab7a001a09ec057156504861758010815727bc046c747002101c619789bc800f0d5c19d80070b9202340d18377065a04444cf402b887e0b6c1864007815602341bb833b0b1601c401581a308e6305c00398292522206c45288b100d621dc0908d610fbe0eec0084121841a4fec16482dd01820d9407b40b38b5209f2003c071000e34643bc81a3182e27fc046833b00560ddc2ec80b300d60a0c00e96d50212096c0c489ed2cc616dc19c40b386ee068c0388c17011a609419d40ab811a0ddc19d8071034601940559825182d02ae046833b00ca17841bb409980ca0e0427a85010822118c10e9030811b00ac1ba837680e301c401581f90b220ea4055812101ea02342b987090b2637046ef8083042a1e5c706408d824203d4055833b076201c42c885d7005607e40468099031202cc91d830d1192099a059c5d70156023404c8189023a00ac0fc8591075201c401480b306760ec43bc800f0a5a068c2a3879b056e0b1c535853b027a55ac1a987550b8a124412b81fb1b4104f601581f90b220ea4316409986760ec43bc800f0b2214b401581f902ee05d40c2978f295e440c18582a4811b048407a80ab06760ec43bc8071001e16442eb8099061602340bb83fb0a760ab48b8408d8156175c2c88071024203d404c82f1005607e41d4802901660ccc0464099a4761e4414a408d805607e42c8812101ea0ea40388029015602cc00782970d4e276404c829501060aec04683d08133175c01581f90b220ea414b86a713b202ac00781a30c6e1e4415b840b076a026422e8248824300ac0fc8591075201c401480ab0166175c4dd80f7003a0d1a059c0d5006e26ec07b40ab80e200ac0fc8591075214b40d1837700d602ac00880d50fbe0db41ba83b51cfa3704935979a815700ac1bb806b067616442eb8507134a22a41ba81fc80e316442eb91b900ca003c01581f907520ddc09e80f101de0cec60082990d3a589c30c81c30312042403889bf01562acc159879b06c6173494340ab805607e42c883a901de0a6460080132aa101c600786190b2214b40fc87610a8e107404b8ab300aa015c48f8dd28057068c1bb802b0166163419d800f069a1de41bd80ab00ca021403c80710bae06342048761119204240778199044e55241ae83a70242050cb6b9723065906662eb85910332300457a8cb6833327140cc4071815603bc01580ab00f202140078071081200ac0558085001e01e41fd834d06f61de40d18377027a04249b9811f05ca14ec299802101fe17c411385e522be30020c6c02b015602141a6837b0ef2003c29685d70b220c644df93e70d0e19ec12082472542300414c81b10d3a1a342f985a3035e1d54b4440ab80560d340078377027a00a40ff80ab039a073c0c6801300e20784204852d07120dfc24683af06321a1c1e885a30816059a1d7c7610a8e28221bfc02b005207fc05581cd031a01c41bb813d03c2164429681cf067602cc2c688c106fe48ea1c4c37b0f5d0dfe9af88a723f21d643c587b5218e0c04354879d21f209da038c02b06760ddc059858d0b8e4a4445888770bae17641d78d0300e25c820c6c33b06ee06342ec85d707120eba172c02b06760ddc059858d0b8e4a44454924f114e19cc2eb85d9075e576c172418d805600a405581cd001e0d340c681ff04ee0dec3bc8377027a0efc3f183c9002a05d41bf870922bd0f26007834d00560dec3bc80252bbe5534ab543bf805600a40ff818d04ee02ac0e6834d06f61de4007818908120414aef43bbac5e337a1d7c02b067602cc1bb83df25ca11ca0c6c6a900560cec1bb80b30b1a068c1ab832d02464d7c45288ab243a037c46885a50b5e526c0c687df00220ebc283928886af0cec1c48376869b0ec419d40ab805600a40ff8c0105325544014802b03fe0a64600869d06ee04f405581e1069a17641bd82530d0e5d0a055c029005607fc60080ab01ee002c00982990d3a003c19d85d70b220ec4204837b15ea32dc129923b0d0e0d5a1a6c33b000e0d3468c42e58346305c96c8c1481670cec143828301660b943ac88f7069b068c003837707c22b6c60140b3812200a40ff82870506068c1bb834d07620dec92d825104a619140f481e70166305c66f8473076e5c8a059c00f0bae1d840c4841d0a8e158465b8295092603ac05943b18346001c1d88376869b024401481ff001e0a0c0d1800706ee16c42de85b70b860a440e683fb055a0d341d8c3e1077a5c8a1a6c7792c1604e2172d1eb06ed062e15e8010812f0adc1a6402b86760ddc1c483ec800f0ddc04b833b0b16001c17297bd075d001e3ef8377000e0ec419d809700220eec0c583df0d5a14141bb858b06624d7c454924f114e22142e6852b243a175c2c8802b0b42565a0c5c3770b160cc40c5935f0912) (q (ReplayFast.packedGroup 6 0xa0c1388e0104ce09bc37f86fb070a038c10a426f84fa0bc4a2482e904e2380415c93ef050609bc2ec87a70fae13c4b8996a884e305e4138427d803a176425f915725d216e413e427184de512400e82b905d2176413883fb0b864ba403d89e100260a440bf838513aa07743288ca7042909c600e827122ae09f60d08bec84e3512417882e9046a3802137c01d021a183c0bf838484cf1f348d4426585e20ba4299825b035a047a112c531056e1072111c5d90d764c8a0fec5c50c0a1f3c1da41eb8a521d6a0e9c09101ed06662068a6882e718fc31c80aa815305e4ad840478312235c87488b8806f02a45ef400b801600dc00e8013008d002e07a8013134e0a64600863f0d3a230418b800b008a175c456826e826b004c14c88ad0c7e1b52082c013062e1afc14c40b193b20c5203ac1050f62276202cc7ab047d011e07a82990c7e025201cc2231b761c64388908e803f22e43b0841c8037183413080dd07aa00e2009c047003644cc950801300364df40df80470c8e2554966805d11820ac489982a1003e226c9ff90c525fa1a6402c805b055a01d409c83130226068c0ec812880b70fec3ad405980b20fec89e85770ae6046202cc2b1055a01d40758082803f004c00d92cd0c8e011c46082b112aa44cc15081bf00b2007c2048a5d006e066202cc57301220c2a00fc01b21d2004c35c80470c8e4b3446082b1226607e400f88b9044a02b200fc8c10121004e89981ff04ee01640df80470c8e255400d92cd00ba2304009801f055a016c95080eb03f9004e32380470036230402c913303fe03dc01b801105b60b0c2368277034606fc4aa92cd00ba0a841e880710026009409c8266802706fc1508647008e44cc4aa801b259a23041588059034607fc13b80f708da0b0c01b83d10bca06b4009826521f2102420697b721d20c649bc40718bca02c40bc83932b61017600a81150811016600d8647008e23041a6401ba266006c03c805927de1704038801b002a191c0239133037e01740e9867d003a07fc09a83152f1e4fbc0b9957b2cf21e2c1e8878f03d609420e9c28f096603da02ec01b00b24fbc0598647054206fc07592e90d765efc30c960a80b3006c0d692af00e20054323804712aa44cc0df818503fe01e409a81d301ee017402c82710d76043c4f542718c8e011c4aa82a10cfa068419682c10b661dcc8c441d3a26606b495785410a8e191c15084b3095603ac087807903fe09dc13885c50d4a074c305827d046a03ca13ec1bf0a5d074e0df81d284e315d4b4185c50452089435288b880e3006c0d68071255e0bc43238047062a1b0489982ed04ee255c00d801512aa06b4150854104e22de40d1866d04fa19f42d9848b06721c0c4f44271a2660bb400d8079065e03da00dc647008e25540df840904e20c542b0848d00361b04197867c8037011c3238955037e102413883150ac244cc150828900360a341478011022a06fc1e8810f02ce102c3e687ab0f9e42dc33d8007044636ec38c90088513011c3238955037e102413883150a8215840d69133054203c419d85770af615f40b3828903464de4181c3d10712102a144c48d037e0a240a883030cd90cee0df80470c8e25542048271062a158425981ad067606fc023864712aa102413883150ac204542a083fb22660a840d1813504ee098413280110c320f44087857f2d52059c36b86550f9e0e241de88c686770a240a881a30cd909c600e80470c8e25540df840905e25c4c0d683fb04e20cec147834d01ee12bc08f82a1157210fc08c434d812244ca19dc0470c8e25540df840905e25c4c138913303424aa414381ff058309dc6ff80aa84e306b417892df0c8e011c4aa9133037e0bb4360895704e20b0413b80ab0cfa0cb48ab86a30b6618643ab87df01361e3ca178a1504a10ce619680f70ef6582a196c1a1097e122c20e430d83ce07a429487c907ca0d44367430b806e020a17ac919000d0bae06a801085cb1e6c163857e857b0f5400342b38e660042152c2a501ee0154a2b94470156090414642a5a84e5f8cb8580aa84bb3a0c22b906e848f00047548f2d0d221ad211bc6350cf6074c094422b8c7e1b1a111cdbb210a1c3c844420b8e4e1ccc3498a7c84130af417a82e282330f4414187ca80c301841e8410385da073c14c406d80ae582c07b405fa5961e2c2a394db001e047430485d5097616cc0d08561122e14ec081852d0eee150c224871d00be015c17c848924160464079820922aa0804105820301ee1ca4061811301d201b4003420981ee257c0ff41a18c1617fc0d087650baa4ba425e8547031106860d084bc83df091c01481fe8343068430580fd001e182429741a183425db407e81cd0412176425f92a90b6618242ff8777013622e411b823d04ee03dc55c960b003d06862ff82a5002206842ec92e903125b449cb801b078a32ca0d0c0fd03fe0a6207ec2a5045612f4899829703424ba42ec867d25524fbc022848d0b6616e489986090bfe003c0d6826f07a21ddc04d81c101fa07bcade838f0402088c02285ff0cc203cc12e40fd8b6616e430585ff001e246c061853b01fa0c4c9cf41ef808a12342d985b90c1618242ff800f273e313407f853b0b0a009432981ee845708ac0d042a581aa09f212ec29d0ac20c520f7c5ff01361ddc30584490cc201540f7805f0b2e) (ReplayFast.packedGroup 6 0xde1318006805f19444ea40178076005c06a8011006e4dfc2ec803b097e12f4017801701aa18e40d0836103fe08ec4a782968077005c06a802f00a6176402b803b2f4a016c0ff83610c160a2c0bc818900b20f4202fc1c71d0d016e1b4899312fe0e5c2ce8a7080af005c02981ef002e014cbd2803b005e03541b0860b0f2e1e2c871405380a6015c257804e80af014c01d802f006e005c06a80110592068c2ec8497097606b40bf969b0052088c009828b02a2016c0728045030a0c542a0800f09ae015c2ce800f0bb212ec2a0852d0c0a1874079405780ae004202dc4972cf2015e003805709fa141c5e1848729fe30fa02bd0851fea3e6c0c98ef680a703bc00b403b802e1b0c0778028805f005c01782b9097a18d40778294805f00bc2ec84bf097a0bc400b80ef076600ec0d682e9091a4ba48ab81a1023e4abc07f83a300c207fc0f9802f097a004c00b92e922ae176425f82f101de0ecc01d949505d2122c2d985b9006e0354008805301f60b1c16c86192fb1014e017801703fe176425f80ef007606b401b80d500a60804ade83d080a700bc25e8013002e07fc97491570bb212fc17880ef076600eca4a817f035a0ba424585b30b7200dc06a849701fa047cb8980ff002218649388a6b044202ec5f58cad1f263c9c4809066807712f4353802900260a5a017c01701aa176424b802f097616e42d985c112fa05fc07781ff051e0a548dd878b0f2e00ec7428ef51e5a4a7c901403ba53e00ec7d18ebb1e1639447cd862f059d00be17882e9002e0354017817900a61b1c34c976d072e167470040538bb2005c06a84af005e05e4077805304460f4414982492dd9014e2b185670ad60462017c283002e06b400382f10d520b240d187a3005e5a5c2ab85830b162ce462a846e805f00dc0d1801704da06b40bf80ef005e0424abd81fb0bb206240b580b304b627b400382e90d521e8c06a82c900520f440ff80130eea070402983eb10da21bc43191f907160c8c3da405380ae153a017c00705e20ba420786a901aa00440d1802903fe004c145826502a20f442f28775038200bc02984870c960cf41cc81b9019206da017c7a300b65a5c170802f0b162ce202dc05b192a015e02b8fb480b71e8c2e887b911d623b444a8877250247342c38b7680af1e5c94f4053805e0cd41cd8ae908dd00de00b80d504ce005c01b805302fe0582029c01701aa176401b92a9091212ec31f869712e607fc0e180d128ae0a2c00994490592068c12f841d0a621e9c8ac80ef02f206b40bf87d500a500de00b80d50bb2183c03b88d3006e19444f886a1074900de00b80d511a61bfc03b85d9006e1f3402b8189016212bc1964057802e05fc0d680d500ee03bc06182c9034605e40bb92e90e02278414781dd03fe014e7da80071e2a0e745eb94ff168500de00b80ef009d005e0d185d9002e09c405780572cc612ec90581850b7216cc2448bed0cb202dc01b8ab901c2057c03640378346015cb3185d90976122405b801704e2061405781ad01ee00dcb86805b010e1b0cb318def051a176425d85b924162fb432e86510912234c37f8697021a0e84122956b077a053c02f813b203500de07b81a300ae598c2ec84bb091202dc00b82710b7206149058bed0cba194432c82670b660424057805b002206b40a280cb01b203fc3b7807900a601b4a0187990ed200c61018037024e10b4636854f0062324a065c01704e2176402b84bb09125c3205bd497007a03da02bc01704e2016c043869700263004bb2801704e2016c0438057051102be00b827100b6021c36194db091a27b405880578b76015a02dc0870d2e016c11594da810f09f425e405b93f60a0460040178bb2016c04381892cc605e400b976d016d021e02d8087178a016c2ec869d2f86253c0658972812f4f2413c845327b1021e0ca84bc80c3052c58d405b835a068c2ec805b04ee300436080132cc612eca6d920b091201840ce80f680c309dc36081291802010c1e886c3035a0434b0d8def00c256f408980ff232605f2030c0430346455403c82270ac24b7c096405b84461764bb28061097612f49058ba70d4e0a34094838f021a088c03084bd0d862e9c1e8805f2b7a176425d848929b606b40d192af01c203dc01e805b010e0a0c04b4087974e0044559867b0071016e0d6810d0d1a21743c7878b00b60d54559405f80be06ba030c185044605cc02280130532046c25783d100c20c54296805680c3179408681a30bb2016c15b822503fa066202dc10d0bb202ac02d8061010e0fec087913b027a02bc36081672f862d6c600413d80720042087c061021a176420481ad24b9026e1308006810f01ec15682830105018604382e90529016e2b285e50ae60f4408d830e80af004c6008223008a061408d863f035a04342ec83d10c32026c2f2915900c208d43d580f7028a015c02d81e1027a0bc2068c44701a213aa02dc0e3095e0434390803d0bb2024431f831500ba016c2b0811b1b16098434e852d0022153408791592ebe00e433d81af07a10a2613e84af0c7e02c60c2804504e2099ca2480b084fb0a64bb6801284e30cbc06a82710236005c009829884e31c9c25e4267803a176413396630976482c0c285b917da0a74328826f85060c3a133c1ad05d20bc41338533023e096a133c27d0d2e0bc41749449003a)))) (q (q (ReplayFast.packedGroup 6 0x1a108c7051ba10826104801084170aac0084203841600420fec01107060db20fdc29f000d07d611f80068207040c00841b5836a00420f9c2a7000d07be1b580108227044c00341eb8696001a0b4c70502d1055e382815683b7076c00340dd81ba001a0f2d80100210256382809483c332d400340d78e0a035a056c0ad002104fe382813e817302e4008416582ca001a0efc269000d031638280c4828f1c140a341dd87061bba0ecc83d000d071e2228010838b00441928006826704cc00341c38cfe00420e0cbcf000d06fe3388006837b1c1419941b9870619ba0dbc70513a906be7588006834b1a4c00841a18e0a1b2a0cfd795000d0676241800683331f2400340ed81da001a0a9c153000d06563c28006803300640034193a842001a0c1c183000d06064d1800682ff1dbc00341798e0a2eda0bbc7051a6905ae382930682cf1c1430841618e0a54320afd39f000d0556382834682a31c14a91414f8e0a44f20a2c981000d04f630a801082771c14ba141398e0a5c32097c607000d04b6b348006825322b400341278e0a55c208dc7052a6d04663829520821f1c1497e40fd8e0a226a07dc383118503ce9fe801081cb14a400340e1a762001a06cd349000d035662c800681970fd400340c38e0a43aa05fc395000d02ee3d58006816f1ae400840b38e7e0042058c739002102be3968010813b1c9c008408b8de60042043c687002101de378801080c719dc00840618cea004202dc7050df9015e35f801080a705e40034049871e001a021c309000d00c61c88006804f0c1c003402187060ed200ed2ab0735005ead788e88013002400b80f100510026021801701ea002414c86c30d763004013800b021a03c4010832f0022007401881f5025e186450b8c9d014201240298e951e063e9c1088e0480a71c3c0f24049a1361c3c84f4031802e03d400482990d763004bb2818500861b0c256800b0346176408680f100420cbc008801d092e00c40fc824d04a60d248be862303b210340e287ab0f1e01246e288fd0006202441580531c661c3c718405388ae072c6f040498ada15c42b18dfd167a2cacb998dd48063005c07a8009035a03c40108031029a193c4594031802e03d4004800b034603c4010801d006205141da8709058a1f3c0b34031802e03d400482990d763004bb2810900620cbc1ea83d0806306b40d18017065e0044193801d00620762021c017003a0084078800b004e0cbc19380530dfd00260138017001606b42ec80f5021a03ac0788021065e00441938009013a258413b92fb0086122c02486a700ae231c9a488d300ee1bf432d92df189a454c09c856080af005c19786e30092005c07a800904ee002c4b0802101e206b404e86a707aa043402b878f0f1a58cc1288165163e4abc0fb4057802e0cbc00480f50042012413b800b12c206b404e86a707aa0424965808a80a71f540194009802e06b4004967900921f8c0e24049802e0cbc1e84009802e0cbc1e88027002e002c0788021003a0024019c25d20e5002600b832f1632002c07a80eb01e20084193801d092e00240f8829b01025c34bea8089000600cc40482052bcd00260d181d90c82005c07a810d095a1aa400581ad0bb203c4010832f003a13cc00481cd00ae18440f84009801217948a9840907f607a43f18a50801300240f39152804f005c0d1832f003a13cc01383d10092005c197832701ea002c1e88053074e258413b86a721d6285a024c3a70d522c64aac80070092192c02bc5891116001a024c3ad075601245fe405380ae014a02cc3c3075a0d9a02bc027074e005c00581a301ea04340788021064e0cbc0e7825100ae0a3404e92b312c2122c3538a1b2692234c37e83891899015e1d3955906f60ef2029c3a7002e002c07a80f100420cbc00e805704ee5564354805280af009c1d3801700160c9c197828d013a258402186a7142e01dc8a94027802e002c0d180f501e20084193832f003a0a6460086a90d761b0c01383d10bca015c02c8701058a08d40b34059802e007401080f1058a071202bc3a7142e014e00381f10c2201262c49698804f0e9c086824d21d60f4450b8a1b06060ef2010c5d9002e015c0058059035a0084260809d2566122c013863b037e18640c0402f81ba02fa013c05700b2008400b800b1fbe0272010c01701d603c40d6805700b2068c2ec8327065e2c640a88027031200bc7ef85d90312055402181510d7612b431d81bf04522ef40e282690ce21a3430b80210a76195403181ea805f00bc0aa8043037e002c7ef82290092010c0df80ff22064b7c0128ca7276901260968236804f005c1978059163203ac078805700a618ec2ec800b064e007424b81850092070c1b0860b0c76198c8a990071cce009c3cb82571e8e1b8489080a5212e42045278f6a809316dc2de930702f2170c58c81bf034607341fd8049194e52b43c5867b13aa0f440fc812903b20cc414d8bfb1e8a5f2c0cf81de80b3005c07a85d900ae01642de85b70b8605e414840598f2e1e2c02c81bd1bb5016600b832f07a217943cb80eb01e2300414c869d064e1c9431a86a9021a007420c879d0f4e102c2978657253e01642c4969680b318447ee8c6c80af005c197805300ae30041e885e50bb20694be6896b0531015e49c802880a703d400b403b9de641cc8388a5920dd) (q (ReplayFast.packedGroup 6 0x519c02082d7059a2f5cc128b4280831b747538ec728563ae201dc2eb002200cc07880e304720a640d3893904e6034c0e981d0806700a4008401f8c762d9c1148006802300ec01982eb004202dc0d6835f00ea004414c801300da007c11c961b22a602ac2ff870300b22acc95783b301a1007e010804f0c7601843c58145083900460048075007600cc0d182eb00ae007c07b804100ba004421c8209292d017605c81dc8083002417580f712a6015c3bc810d0042175c2c881af0252006409e82f9023a018410a9425118202b4003401f8012015c03a82eb021a008400f8041164223044aa8c4900ba01ec04d8024803f0194354835f035a068c023801f06c602b403e89f301022f3476883e8815b1e3c4df401f80ca015c354807500660bac01080b7021a02b40d7801f00c204f2056c07505d60d7c0d681a3008e27cc03e8b51015a2dd203ec00913e660a42c58373103601f4623401f8ef204342eb8591295646e400c801f022a026c00381ed004901d600480330ef200841af8047007606b4043837b00ea015c05880850122230404885890d5202bc4df935f0eb2568a058c2eb009e004c12940af80121aa44f9809116421624063807d06e62f3203ac2eb021a0a6413b810316ce004c04d8007044e013a01dc03305d6008405b810d024203c41b2800b0ef200ec14c8277013601d41c481cf010e0dec5b3841d04a2005c29d814503ce1e3436b83010afd01d6175803b05320d7c1b2804709e64fd44588877114e19cc00580eb01e2048401981ad034601b403a808107d20dc45ab8b29169e5b9c5a14081ab562cb41dc8b3e80eb00241b282eb06e64aac5a094cb0f2e1e640578081058a0c048cf406d8b220ea201dc0f106ca002c05c403385d604340d681a300420d7c66c82fb030600cc14c8c0100ae069403682b30162038c04e807501660804042803b00f2054a01dc0090cc20a74460803a81672aec125822080eb002402a95150cbe519430584ef04621b6411685531b9e01d462840b180da068c01082eb01ee00240868299034a015c0748ee7013a076c9b88e15032d01b617580b1053100ce0d1835f05f63364009806d01e202cc019836480db004c0d1835f05f633640d6806d2c3600ea036c0e90386021c1109052808f011c01081a3035a014c0368b3b06be344c625879f2ca2082c6218109046501b6004835f008e068c68980fb0242178c0108053035a0bac007814117762ddc5e8879f234e4e1c5c4877902da2f2429685d70b22062403680cf0ac2026ca76416d80121e7c5dd875f0a7228a40b68cd716a50506023835f0346344c175814082db024410440fb86be06b40d1804705d6344c07d81418246303c1b995a70e9e05042cf95870eb2175c2c886a904fa48ea0a0ca4d149205b46d940fb96ee2f0c1428bd0816f00dc05b8276815b0b447b8404783460cf402381ad07f9011e023835f05cd011e004802100a60e6409182eb079e0a143cf8487024202b43e188f511f2493c8ea96c7018203ec20f852d0bae16441198109011203dc2c68065031610fc02c82bb02820d8c02340fb87320f3c3cf8285090e02b4c0c87c2815b0024090852104f600843b38555015a1b4407d841f036a04a42d684ed01825b1c9b5881e836b048409182eb021206d406080e32d8e3e0410441b5821202248f1837c81f7175c0948115019e04749d640cf8a5a178c0678196815b1554090879f0042014c09182eb0f8a273c47c8815111e4754b6380c12556107c2eb8189011304240a1806501ed0166141834e8043002404480f105d602b40d681a30f4603ec1028021067a30ec59d83ab0ba6016443791f90f721aa414c81b517be0b4476a849f203d0166a6a833c804308140d181ad011203ec01088a52472218c0dc402183460bac9af85890b16024402c82fd16520d7c1688021203506e610282eb034606b4056887511d607f42e687a30f721edc3548759053209dc0098255137e0e1c0dc831d07d1081617581a3035a022407d87a301c605c41e182352246219c10242358f4608d41fe820510ca15641af8bd0846b1e8ca99881f10ca08161e18171071a0954600829b28b247da07dc23702e208d40b880fa811306b40d18089040a08de5fe81fd165a5c8c1824205835a02240b88205046b2ddc1cc820d875a303a102c171034606b404480fb8b9a4c6c0fe920f06be2dea044c0fb0f460bac0568089035a068c0fe81dd01720a6413b8255040a05c41c6886723aa54cc98e80c111e6048407b4205801202e40008c3b036a2cec121806b17bd03ee3d182eb015a02240d681a303fa03ec0ee858901724d7c5f190c704ee229412a8863063a0e1a0eec18b03dd03ee07d87a305d602240d182fd0b16431c1e081b881f7068c17581fd0b9a022498d974d01f60d7c1fb40fb83fa5d3407d81dc8113002c009808883bb00240ee40fb83fa0d7c0108ef320de384424c84a2815b0bac01480f101f64fa413b8939015903ee07d8ccb180102b607d861b0155022610680f68103058c0448081015a091ca0582051d1108ae92d831f067d089611e824081a7002414c845301a6191c46041dd86be2efa0d3c009198e4f249be81a680b301640ee41358faa0afa017c5e5057d001e0178006815302a40034105826a001a008c1050021006e00d800680e301c40034223861a) (ReplayFast.packedGroup 6 0x242924081801230ea03ec0090a4501ee0048d3080f3002429040778012147a03ac4f9000d01ce281800680e31c64003406d8e26001a034c70d000d019e282800680b7016c00340638e36001a030c71f000d0176333800680b3141c003405780123242024c0091699011e00483fe808300245df403b80122cda019c2d3000d00c616a8006804b0afc00340218e46001a00fc00916e5006e0048d04802f00241cf401580122fe2008c009000e0684049400da6b6044a003c011008e00341af81a3035a001c19b82ff002a0bf2003c009008e0bac1af800d002206b4003801701ee030400d877107ee14fca8488a501be029caf4401b80120bac003801701ee03040d6835f001a0044023852307f21514a8488a501be166cb6340178012011c1af800d002204841b280170a4612542a282ef0dca0de200bc365008e13cc9fa88a501be04841af80110686130cbc182f6802b25dc182400d800e005400b8009001a004c0d681a30022011c0ee806d0b1260a494888a70ce6006c522840708de0dd400c401b8012064200cc0093052101c19a92c308dd005e1bd800d002a07340e7802105d6043400b87810035005e0068015039a073c01080530346001c17580b7021a0044023801904ee03b404d80dd0062007c00b8198803f002400681cd039e0084175827701ba026c0768013035a068c003810d0022011c3a4819f028a1df41d38759003e577c0f78025020e162407c8109022a2364c148b4108ee0cd4237855b0aba1ac43558359241e37243b5816f00d2019a018c6190712577c1ad841d020e0e9c0a281af02121d640244019839a073c14681df027a005e111806304a100560d6800705d6008400680b70022011c14c86a900ae010400a8019002e021c12940198566053200ac02105d6003405b829900ae010435481ad0346001c008804706f6005c0bd81452f360054a304017801214dc1f884012a121e7c90e40158cbe0d143cc81f2800f005400c837b0012003400380570032021404888c1008e162403c81f900420bac05b80150082014c0d681a30d5201940868011034a005c0438033074e016409e82230c92071c57a803b013a080c2e58501265a4c2c2bd843b0ae6229c454879b1422056c442888316aa175c018846108be15842e28625082a0284242866b094e0c6c45e40598d52077c0a281af00860a343ac822f0212012646c927708ed00ce02b8033019606040a94033810e07a404e8cc280330084175800d016e001c02b8015008204340198049265e064c09e801918a20184115404980420bac00680b7000e015c00a8041006606b40868019034a4cbc0868c01017e01240f584d506ba4abc18f980680330084175800d016e001c02b8015008200cc08685d70252006401e81150136037429d81a50ed9010615e81c4806700241b181ad0346003400380570d520194175810d0022011c0108def1802026c01985d7015a04a4082807b0ac100ce01982fd225a0cd2019c0093052206c1b3846f07ee0f3c3af9276802b06b40d1800705d600441af801528ca1acc997820103c900560d68007008e068c008835f001a015c07882eb004201e404280910b124d7c45386730066002402b88c105f6014c0868183032a005414681bf01c204a200ac60b0db20054179878d26b652b2019c0090b124d7c453867311820bec086823d1802026c0128153002a03fc1d994af01e600ec522818e802b0024117815f02121584079853d031d001e0d68007006600341758299002608e407881a300822acc00a80d1076658cc6624041800e003401082eb04ee026c11c829901e202dc08680790206089c0c68025011601dc20e8153041e0bea003c033001a0084175827701360a64009823901e204340088047034606b401d8041047a040c113818d03aa1b4417784a90c861de400340418022011c01d804111524cb2020c009008e004401d85cb0b12038c078806505d6220c92780410952129424d812310360224a57809909a50106177928d0da2198c046403b80120ffc292839f0a4e032421e4033801a00841758277013608e414c80e301e2019405b810d0022011c047807b01220394012803b0066068c1528059007f002401f86b70a4a0e7c29380c91e2d00fe2e585ef114a037c443803f0082129420997830739016600485330266075c8a98187015617fc0388702808317bc45280df23da0bf4254978306cd00fe19b8379092a0324127939280770034175829900260162019c00900ca004402380210c62068c0198525073e149c1af82850a7d00ce2e584f70952126c6e4881b02120dbc0998494801b00441758033005203c40718239034e0a6413b87d3129e24e405582730d46034c04889870bfe191416f8f5500e6002414c88170aa200340c3885a806700a400480331336004417580f101c608940d382b3180202749ec869d029606cc36680a102e6025c13c80912dd2519c3188041040e084c75b40338022011c01082eb005203c407181a700ba0024120893926fa00fc320809111e22304280845314760e7a008c011005200cc01d801100420bac665805d8012520460097cd129e1a74366863d0c5a0cfc0c381e080670024008803b133606b40d1804705d60d8c019806501e2038c0d3822518020acc04e869d02964f6436680a102e6025c13c81d32dd2))) (q (ReplayFast.packedGroup 6 0x47e4339922d02961d649da406d8bca014c05d82bd02aa27640a5406980f2068c04280178126049c00b4057aa66005a02ac8db002d01463cd877500490126059828b03e900163c480050f321e3c00889bf002651cc02482010bae07fc07c40498f1e1e24002978f021226fc00880130f321e5ca3985d70a5a00bc1b1837b034603e4077926b1f6a06140a080010132032402b96d50091001608c801900221e3c1b18797000a011402a802501d603c407a805b00d2056432080b9015e0e9c02891f707d21d7c43a92390bde342a034c00102c6026404d80870ebe424202dd739012a300414c861f00963be47988ded1f39015600c8797000a01143c7804f0bf642140438099000203bc025805b0071011600884f3009e038c077815700721a5c05780d7018a187c0348ef91e623e74810809d1bd90016008878f01a6002c0d6804500aa1d7c8488fa31dfe01b4002800101d23a3a02ac0870132019c0398075000202a46d6404581a63e6c8458321065641247b280ff008a029c08f4029813245a200cc1a30f2e1e3c1b18019014201e40428089010e1d7c9158047011e00a405f800b00a90226a39978f2a0a15e202ac1a3010a01e43af922b00aa011c9fc808f029a0b8c04440bf834602144df80870ebe48ac02a804727f2023c27982948143174c00c81a30f321e5c1b181ad01961d7c07380670bde2f041e388a505fa0d9c2078887017e028425440cb80320334065841e819b0264017878f0a5a175c4df978f0576061406e8000819706b40d1802f0196019c2e985ef1156234445280df01320cd4237921d0b4a526cae880fb073500660d1802f06c606b406680990216032c19a841f265a006490e88a506f6169406f845922560e6a065c5d70195042e52280e7867a57641fe40cd80f203348ff8046808b01140ad40cd8f1e0d8c03c8085010e1734ab2858928e65e3c45495d3008d032e04c878f2f1e061405bc1410001029e022803d0529028e0c2818701b9028621f82db061d01fe16d826a80b71a5c06b402b8056040414e805a80df18f404b405d81fa02cc6284055822201360d68046809704ec025862700ba084c0168ded014201a477e8ef700163bd40e58827228a315c76580a705b6115c0788e38805b0154078813b00aa002c075802d009a115c796404d80aa03ac721402d82760174050804b0426015400580eb00fe0b6c0538e430c4e471c016882d100202dc037804d1d4901fe3318e471e723cec75689092e35015602a8663009e1a7409a405580d2038c797404b8d3a012c09a805d014204ec0ac806900fe3ec47608fab00aa3de405180e71e21028e071804a80ab056409d828b02a20154a2b823107963e4203fc0f100970174050813b02b201fc065800b155e03ac08580a7021e1314728845714c63afc787917b0faa028c02588051f4a203c15480cc82170584262810b08ae38fc71a84dd1c95042e7bb8ebf09ba3c3a065c07f02b21a740348e8708ae04d47d5407f8d3a198c03f8135052901fe02e813b02b20a2c00582db01d601fc0538e5b019638fc7298e351c96039e01a8f3d22f5032e3318a6301ce3a8c78480cb03563c3a065c2a301963c32073c9a10ff61ff48a2880722f6078a03fc0a11f5a395c7898ec5006a087cb84405d827605641458f850276017414580691db201fc0788e3680ff04ec145805d00d23b640058ed708ae08649a7804b01d63a9a02ec13b0d3a0a2c331805d02660174313815902760a2c331800b00e35ce473781f1203a2424405405d8c4e056409d828b00d2198c03880a3101607e402e8217011e404410082831bee37d480f807f05962c42038c13b051601a478e80e7203d01a60388069021604ec145869d026a4072099c13503350016b8d80052fcd042e036800080d301c403684f300d204f40858133124e3c84b7d8eda8217198c20784f308a60a5409e8091021504f6331840f09e6114c14a80ef00d201b4038862508a64c4c76d406988a61894038806902760a2c9898edd0cc6103c2798453018604f421f826e826b18fc04b40b7adfe202a054c63f016e02bc1354007826a001a017c02f000d002600480a882c3001c0048210807300e4003415f843a001a0adc0090621055e13f800682ab00240fd40db81b6001a0a9c007001205a20a8c0070012055a0a7c743000d025600380090129035e00480d7000d04fe004813f000d05360048275000d031600380090189051e0a380068297002454741459596001a0a0c007001206f209ec1b7000d04ee00481a1000d04e6a2a8006826740dc0034127adb6001a090d80d000d046e0048179000d046600494ea822b5fcc003410f82ee001a083c16b000d04160b380068207550c00340fd800e00240b040fba512001a07cc00700120552079cbb9000d03b6a7b800681d3002459040e5a1ce001a070c0070012054206ec0070012053a069c009259903468e68006819f002409d8006819704e400340c9800e00245ee40c7800e002409340c3800e002408d40bfa492001a05cc0070012046205bc10f000d02ce00480fd000d02c600490fe815f001c0049434815b4e4400340ab801243a2053c0c3000d02863878006813b0b74003409b8e2a001a04cc6ad000d025e0049179000d024e004853e811b002429b408b80122eea044c0090a4d021e0048b40810b) (q (ReplayFast.packedGroup 6 0x3c00a901f05160034027944f1fea5e5c7e88007055e41c2006c0030012005404c800100260094207863f00523034006401580060024007800b013200040d1807300ce01d400a80a9002f30fc08a81ad17850056001800900e60a0c03a8067001e002c0d1804f0682023c61f81151785003e001800b0132000400a807300ce01d4141800f1a11005600180050026002c04c80010022415c80f908505160a3c7fa8ef71f36029410b86271015004e00180090016026400082c9000a004c01c8007015e533431f80448027000c0058013000a415c04c80010c6a1e2c845802f0592043406d80a306523d92009c009000600c404e807300ce0a1c636400b8006002c33180990002004c04b869d0d1e02bc27980110ba603d40758c01004a04fc2f2800d074e005c08380152d960484453888523f200a43dc80ed080618bc3d092f1006a04ac05a8805101a20ec0dd8eb51f6d0056001800909e6002c33180990002004c012800d074e005c04e80970d3a03d405780eb23ee31b400a8286802f000c00480992a06008200ac0030012004c0758099000202bc04b869d01ea300409f80250bca028c005878b016206b400683a723ee13cc0d1801513e65b045ba4015800600246858b77089e2ff2005c0030132000400980970d3a02bc008800b01ea03c40758c01035204fc00280a3002a01442b38283091e058200ac0030022002c04c80010026025c34e8c0101662d52009c0030132000431a86410c3e004400982c901e203ac02d4013801603d40788ed500e23e12007c0a90681002600780090f46004c0a280028027000c04c921c801f000c00481a307320cf40d683fd2a66207c8fc80ac801b1dd405c400980220024007800d00260b9c00182bd02ea1e2c3cb81b10d4602640ec80cf0c765312009c1ad000600340048053002a179410d8099000a175c2c880fd0f165314009923a801b002400782e7000606b4006800900a6179410d80990bae02da006c1ad0006003400a82bd036202640638000802b002400782e6801b002400782e700061de405d82bd02ea03640d881810d4602640028027008600340ce90ef15ea094c0bf81c90331003615e81b100120ff42a7810506ea405c02590148013000c02980150276009405d87750012003400c82bd02ea03640d880b9025a060402480ff02b218d431f83e7137e4abc08f803d0036515c4598407148a005a00dc12f04a5006600a80250eea002400680b3027602ec00c80c5019e025c0248c4d05ea18fc4df80c3021206b495781f702ba006c00283548037088409b4019802a02cc004813b004a02ec01b81f4801b02ec09d806f01c200dc15e800c8013000c02980150312175c2e580092aca22ac468802501761aa4033801b073600641d380fb187206c401686d101c9006602980150312175c0d680090036068c35480188037291400140198006172cab28335305e11ba004c0150012033c14180250eea01bc00e400980060a0c00a813b004a1dd405d85e50d52019c02986010d2e00dc096869b02ea035408983a713b2006c03f825b003206b400481450af60ab445288ab275e037c468801f059203d414781ff00c2017c0af84130bba5b1a00fc775012a5ebc00ec0050f35006e00182870cc600943ba80150d2e035434d86a900ce01fc0d68145114a22ac06f88d10042018c0af801b082609641ce401b800605144538673004a02ec02985e5002a1a6c4ec80330039006600181ad0346019c03280ef01c603c40489465007d005e141802a802b000c04c8000801f1ef401240098106002c08040038346000c00b8081035a00ec00a80311f81000e0018005001e005c00f81230036014c1b995a71c12382c04380250bae16440d782bd02ea04a406c80090dee1144278811d0c6e05f2001c005002e004400f81230036014c01285e506e6569c7728e09010e000c2eb859110121dd40a0812910fe000408488b52daa415400c80ab0026163408b82e4803f006c02980170022003c002804709e606b4045811b0b9a01642f18283087e007c01883b701e6040c09c83eb008216942c1886f004602ec3ba808723f203042eb917113b21edc092812909221d6404f811d00a207fc29d81310c6e454a023c017035a022cb6588b110ee007c01896048037011c00b81ad009a068c04096c5116221dc00d404d808e068c01d4047835a011c00b89510115011e0b8820d002d006e06880148033005c00d807b0062243a00bc01700fa068c04281ad00f2011c2e6858b274a42f445388a90ce6493c99a814b0212175c0944017809a0154078801700aa05842f180790b9a4e94453867300ee0064008814b0016175c07a8591295626fc044818500ba054c0b2827680ab01e42e693a51152493c4538673002e01dc3bc805500ca01ac02b808d00a600440a581ff0a5a175c2c880f9035e03dc1c48129039e00bc0e082f880ab01e402c81a30b1a0214091814902860d8c743810900f2016407781a7029602f400994ae802f068c042812300f217342c593a51152493c00b8065012205241ba808c802f01e42e681a3010a4e94453867300aa015c00b805300ee17940ba806d0dee0b8c0a58451056a076202bc0790b9a068c04293a5114a037c02b405580f2068c2e68085274a229c33984f305b601a402a806c811301e42e693a5114e) (ReplayFast.packedGroup 2 0x300220264000800b0026001c31a80cf015e1a6c0048005001a407c82b878b051e0f2a006c00300ce01d40a78d088013000c00480990002001c067869b0d3a18d405780130016068c006806700ea053c00b400d9c36387480f81472f2d001e00180130016026400080c30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38179 : (runProg 6 (evenMask 217) (s38179,get4 s38179 0) p38179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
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
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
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
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h94 h112 h124 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z7606,(R u1 Z3 1)⟩,⟨Z993,(R Z4533 u112 112),Z993,Z993⟩,⟨Z1678,(R Z5234 u87 87),Z1678,Z1678⟩,⟨(R u113 Z2507 113),Z6474,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z177,Z3641,(R (R Z7779 u30 30) u94 94),Z177⟩,⟨Z1108,(R Z4768 u8 8),Z1108,Z1108⟩,⟨Z1888,Z5376,Z1888,Z1888⟩,⟨(R u124 Z2668 124),Z6844,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3918 u87 87),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,(R Z4869 u8 8),Z1254,Z1254⟩,⟨Z2060,(R Z5559 u87 87),Z2060,Z2060⟩,⟨(R Z2838 u87 87),(R Z7009 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u109 Z663 109),Z4212,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1460 u90 90),Z4993,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2242,Z5770,Z2242,Z2242⟩,⟨(R u107 Z3044 107),Z7415,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R (R Z7655 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z1009,(R Z4570 u112 112),Z1009,Z1009⟩,⟨Z1756,Z5269,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R Z6584 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3739,Z7803,Z194⟩,⟨Z1152,(R Z4790 u8 8),Z1152,Z1152⟩,⟨Z1962,Z5443,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6875,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,(R Z4008 u8 8),Z512,Z512⟩,⟨(R u26 Z1316 26),(R Z4893 u8 8),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2098,Z5665,Z2098,Z2098⟩,⟨(R Z2865 u64 64),Z7114,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4260 u87 87),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R Z1516 u94 94),Z5014,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2309 45),(R Z5807 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7458 u30 30) u94 94),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R (R Z7688 u30 30) u94 94),(R u65 Z65 65)⟩,⟨Z1031,Z4648,Z1031,Z1031⟩,⟨(R u107 Z1818 107),Z5294,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),Z6734,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1168,(R Z4812 u8 8),Z1168,Z1168⟩,⟨(R Z1994 u70 70),(R Z5489 u112 112),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2776,(R Z6940 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R Z586 u16 16),(R Z4036 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1383,Z4937,Z1383,Z1383⟩,⟨Z2196,Z5709,Z2196,Z2196⟩,⟨(R u128 Z2884 128),(R (R Z7193 u30 30) u94 94),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4374 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,Z5036,Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z6000,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),Z7514,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,Z7743,(R u65 Z130 65)⟩,⟨Z1076,(R Z4708 u112 112),Z1076,Z1076⟩,⟨Z1862,(R Z5328 u87 87),Z1862,Z1862⟩,⟨Z2626,Z6798,Z2626,Z2626⟩⟩,⟨⟨(R Z352 u87 87),Z3873,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1223,(R Z4845 u8 8),Z1223,Z1223⟩,⟨Z2034,(R (R Z5537 u87 87) u112 112),Z2034,Z2034⟩,⟨Z2804,(R (R (R Z6983 u30 30) u70 70) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u80 Z608 80),Z4092,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1412,Z4958,Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z5742,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2975 124),(R (R Z7257 u30 30) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z958,Z4484,Z958,Z958⟩,⟨Z1625,Z5204,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6330,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7557,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7615,(R u65 Z19 65)⟩,⟨Z997,Z4538,Z997,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5252,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6534 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,Z3684,(R (R Z7784 u30 30) u94 94),Z181⟩,⟨Z1122,(R Z4773 u8 8),Z1122,Z1122⟩,⟨(R u109 Z1918 109),Z5383,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R (R Z6851 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z459,(R Z3975 u8 8),Z459,Z459⟩,⟨Z1293,(R Z4875 u8 8),Z1293,Z1293⟩,⟨(R Z2072 u8 8),(R (R Z5567 u87 87) u112 112),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2843,Z7068,Z2843,Z2843⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4224,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R Z1488 u30 30),(R Z4997 u112 112),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2247 43),Z5778,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7434,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7660,(R u1 Z36 1)⟩,⟨Z1019,Z4586,Z1019,Z1019⟩,⟨Z1771,Z5273,Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R (R Z6592 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3760,Z7812,(R u65 Z231 65)⟩,⟨Z1156,(R (R Z4794 u8 8) u112 112),Z1156,Z1156⟩,⟨Z1968,Z5453,Z1968,Z1968⟩,⟨Z2734,(R (R (R Z6892 u30 30) u70 70) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z542 107),(R Z4015 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1323 26),Z4921,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5671,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,Z7133,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z809 80),(R Z4294 u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1573,Z5020,Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z5827,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3145 109),Z7464,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z88,Z3545,(R (R Z7699 u30 30) u94 94),Z88⟩,⟨Z1036,(R Z4673 u112 112),Z1036,Z1036⟩,⟨(R u107 Z1830 107),(R Z5303 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,(R (R Z6755 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z320,Z3817,Z320,Z320⟩,⟨Z1201,(R (R Z4817 u8 8) u87 87),Z1201,Z1201⟩,⟨Z2012,(R Z5499 u112 112),Z2012,Z2012⟩,⟨Z2783,(R Z6949 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R Z590 u16 16),Z4054,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1391,Z4942,Z1391,Z1391⟩,⟨Z2202,Z5713,Z2202,Z2202⟩,⟨Z2893,Z7217,Z2893,Z2893⟩⟩,⟨⟨(R u26 Z894 26),(R Z4384 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1589,(R Z5042 u112 112),Z1589,Z1589⟩,⟨(R u45 Z2330 45),Z6124,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z7526,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z156,Z3596,Z7755,Z156⟩,⟨(R Z1090 u87 87),(R Z4736 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1867,(R Z5332 u87 87),Z1867,Z1867⟩,⟨(R Z2649 u60 60),(R (R Z6809 u30 30) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u80 Z387 80),Z3877,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1238,(R Z4853 u8 8),Z1238,Z1238⟩,⟨Z2043,(R Z5543 u87 87),Z2043,Z2043⟩,⟨Z2810,(R Z6995 u70 70),Z2810,Z2810⟩⟩,⟨⟨Z615,(R Z4102 u112 112),Z615,Z615⟩,⟨(R u26 Z1416 26),Z4965,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2229 107),Z5754,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3011 43),(R (R Z7261 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z971,(R Z4496 u112 112),Z971,Z971⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5212,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z6366 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3317,(R (R Z7579 u30 30) u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R (R Z7643 u30 30) u94 94),(R u65 Z23 65)⟩,⟨Z1001,Z4556,Z1001,Z1001⟩,⟨Z1742,Z5258,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R (R Z6569 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z186,Z3708,(R (R Z7789 u30 30) u94 94),Z186⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4778 u8 8),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u109 Z1931 109),(R Z5392 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z6856,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u26 Z475 26),(R Z3988 u8 8),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1302 u90 90),(R Z4879 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,(R (R Z5577 u87 87) u112 112),Z2081,Z2081⟩,⟨Z2850,Z7076,Z2850,Z2850⟩⟩,⟨⟨(R Z748 u16 16),(R Z4234 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1505,Z5003,Z1505,Z1505⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5791 u112 112),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3093 124),Z7447,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7667,(R u1 Z40 1)⟩,⟨Z1023,Z4600,Z1023,Z1023⟩,⟨Z1778,Z5279,Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z6634,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z7837,(R u65 Z239 65)⟩,⟨Z1160,(R Z4801 u8 8),Z1160,Z1160⟩,⟨Z1980,Z5466,Z1980,Z1980⟩,⟨(R u62 Z2751 62),(R Z6907 u70 70),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4023 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,Z4926,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5682 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,(R (R Z7140 u30 30) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4329,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1577,(R Z5024 u112 112),Z1577,Z1577⟩,⟨(R u109 Z2317 109),(R Z5853 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3153 u126 126),Z7476,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,(R (R Z7703 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z1040,Z4680,Z1040,Z1040⟩,⟨Z1844,Z5316,Z1844,Z1844⟩,⟨(R u113 Z2602 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,Z3829,Z333,Z333⟩,⟨Z1206,(R (R Z4825 u8 8) u87 87),Z1206,Z1206⟩,⟨Z2020,(R Z5523 u87 87),Z2020,Z2020⟩,⟨Z2787,(R Z6963 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z596 80),Z4076,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1397,Z4946,Z1397,Z1397⟩,⟨Z2206,(R Z5720 u112 112),Z2206,Z2206⟩,⟨(R u113 Z2928 113),Z7228,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4400 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1599,(R Z5050 u112 112),Z1599,Z1599⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6160,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u128 Z3242 128),(R (R Z7533 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z165,Z3616,(R (R Z7770 u30 30) u94 94),Z165⟩,⟨Z1095,(R Z4741 u8 8),Z1095,Z1095⟩,⟨Z1877,Z5353,Z1877,Z1877⟩,⟨(R Z2653 u60 60),Z6821,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u80 Z397 80),Z3881,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1243,(R Z4859 u8 8),Z1243,Z1243⟩,⟨Z2048,(R Z5547 u87 87),Z2048,Z2048⟩,⟨Z2819,(R Z6999 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z634 45),Z4118,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1424 26),(R Z4970 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2234 107),Z5760,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3021 u60 60),Z7401,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z984 u87 87),Z4516,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1656,(R Z5223 u87 87),Z1656,Z1656⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6416 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3322,(R (R Z7597 u30 30) u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,Z7650,(R u65 Z27 65)⟩,⟨Z1005,Z4565,Z1005,Z1005⟩,⟨Z1748,(R Z5263 u112 112),Z1748,Z1748⟩,⟨(R u113 Z2519 113),(R (R Z6576 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z190,Z3716,Z7797,Z190⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4784 u8 8),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1950,(R Z5420 u87 87),Z1950,Z1950⟩,⟨(R u113 Z2712 113),Z6860,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z3996 u8 8) u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1309 26),(R Z4885 u8 8),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2088,Z5657,Z2088,Z2088⟩,⟨Z2859,Z7090,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z755 80),Z4250,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1510,Z5008,Z1510,Z1510⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5798,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7454 u30 30) u94 94),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7675,(R u1 Z44 1)⟩,⟨Z1027,Z4620,Z1027,Z1027⟩,⟨Z1782,Z5286,Z1782,Z1782⟩,⟨(R u113 Z2551 113),(R (R (R Z6722 u30 30) u70 70) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3774,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1164,(R Z4805 u8 8),Z1164,Z1164⟩,⟨Z1990,Z5472,Z1990,Z1990⟩,⟨Z2764,(R Z6934 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4030 u8 8) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1367,Z4931,Z1367,Z1367⟩,⟨Z2176,Z5694,Z2176,Z2176⟩,⟨(R u128 Z2880 128),Z7155,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4340,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1581,Z5030,Z1581,Z1581⟩,⟨(R u109 Z2322 109),Z5982,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7502,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R (R Z7736 u30 30) u94 94),(R u65 Z125 65)⟩,⟨Z1063,(R Z4694 u112 112),Z1063,Z1063⟩,⟨Z1854,Z5321,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6793,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3855,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1214,(R Z4841 u8 8),Z1214,Z1214⟩,⟨Z2026,(R Z5531 u87 87),Z2026,Z2026⟩,⟨Z2796,(R Z6976 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z603 80),Z4084,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1408,(R Z4952 u87 87),Z1408,Z1408⟩,⟨(R u43 Z2221 43),Z5728,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,(R (R Z7239 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z934 u90 90),(R Z4420 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1617,Z5196,Z1617,Z1617⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6312,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3252,(R (R Z7537 u30 30) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z173,Z3620,(R (R Z7774 u30 30) u94 94),Z173⟩,⟨Z1101,(R Z4745 u8 8),Z1101,Z1101⟩,⟨Z1884,(R Z5368 u112 112),Z1884,Z1884⟩,⟨(R u124 Z2662 124),(R (R Z6830 u30 30) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R Z1248 u87 87),(R (R Z4863 u8 8) u112 112),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2052,(R Z5553 u87 87),Z2052,Z2052⟩,⟨Z2834,(R (R (R Z7004 u30 30) u70 70) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4200 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1447,(R Z4975 u87 87),Z1447,Z1447⟩,⟨(R u107 Z2238 107),Z5764,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7405,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z989,Z4524,Z989,Z989⟩,⟨(R u80 Z1668 80),(R Z5227 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2495 49),Z6462,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3339,(R (R Z7601 u30 30) u94 94),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7607,(R u1 Z4 1)⟩,⟨Z994,(R Z4534 u112 112),Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5247,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z6476,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3654,(R (R Z7780 u30 30) u94 94),Z178⟩,⟨Z1111,(R Z4769 u8 8),Z1111,Z1111⟩,⟨Z1889,(R Z5377 u112 112),Z1889,Z1889⟩,⟨(R u124 Z2669 124),(R (R Z6848 u30 30) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3926,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1255 26),(R Z4870 u8 8),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2061,(R Z5560 u87 87),Z2061,Z2061⟩,⟨(R Z2839 u87 87),(R Z7011 u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 Z664 109),Z4214,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,Z4994,Z1466,Z1466⟩,⟨(R u43 Z2243 43),Z5773,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),Z7424,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R (R Z7656 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z1016,(R Z4572 u112 112),Z1016,Z1016⟩,⟨Z1768,Z5270,Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,Z7805,(R u1 Z195 1)⟩,⟨Z1153,(R Z4791 u8 8),Z1153,Z1153⟩,⟨Z1964,Z5444,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R Z6886 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4010 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1317 26),(R (R Z4894 u8 8) u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2099 u112 112),Z5666,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2866 u64 64),(R (R Z7128 u30 30) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4274,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R Z1517 u94 94),Z5015,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2310 45),(R Z5810 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7459 u30 30) u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,Z7689,(R u65 Z69 65)⟩,⟨Z1032,Z4652,Z1032,Z1032⟩,⟨(R u107 Z1819 107),(R Z5298 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z315,Z3800,Z315,Z315⟩,⟨Z1170,(R (R Z4814 u8 8) u87 87),Z1170,Z1170⟩,⟨(R Z1995 u70 70),(R Z5494 u112 112),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2779,(R Z6941 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z587 u16 16),(R Z4046 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,(R Z4938 u87 87),Z1385,Z1385⟩,⟨Z2197,Z5710,Z2197,Z2197⟩,⟨Z2885,Z7200,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4376 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,(R Z5037 u112 112),Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z6012,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),(R (R Z7522 u30 30) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3589,Z7748,Z139⟩,⟨Z1077,Z4720,Z1077,Z1077⟩,⟨Z1863,(R Z5329 u87 87),Z1863,Z1863⟩,⟨Z2628,Z6801,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z384 80),Z3874,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1224 u8 8),(R Z4848 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2035,(R Z5538 u87 87),Z2035,Z2035⟩,⟨Z2806,(R Z6990 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u80 Z609 80),Z4096,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1413,Z4960,Z1413,Z1413⟩,⟨(R u107 Z2226 107),(R Z5743 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2986 124),(R (R Z7258 u30 30) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z959,Z4488,Z959,Z959⟩,⟨Z1630,(R Z5208 u87 87),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6332,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 Z3299 128),Z7558,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,Z7633,(R u65 Z20 65)⟩,⟨Z998,Z4540,Z998,Z998⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5253 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6536 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,Z3686,(R (R Z7785 u30 30) u94 94),Z182⟩,⟨Z1125,(R Z4774 u8 8),Z1125,Z1125⟩,⟨(R u109 Z1924 109),Z5384,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),(R (R Z6852 u30 30) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u26 Z462 26),(R Z3976 u8 8),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1296,(R Z4876 u8 8),Z1296,Z1296⟩,⟨Z2076,(R (R Z5572 u87 87) u112 112),Z2076,Z2076⟩,⟨Z2844,(R (R Z7073 u30 30) u94 94),Z2844,Z2844⟩⟩,⟨⟨Z724,Z4228,Z724,Z724⟩,⟨(R Z1489 u30 30),Z4998,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2249 43),(R Z5779 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7435 u30 30) u94 94),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z7662,(R u1 Z37 1)⟩,⟨Z1020,Z4588,Z1020,Z1020⟩,⟨Z1772,Z5276,Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z7819,(R u65 Z232 65)⟩,⟨Z1157,(R Z4795 u8 8),Z1157,Z1157⟩,⟨Z1970,(R Z5459 u112 112),Z1970,Z1970⟩,⟨(R u62 Z2742 62),(R Z6893 u70 70),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4016 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1327 26),Z4922,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5672,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u128 Z2871 128),(R (R Z7137 u30 30) u94 94),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 Z811 80),(R Z4296 u112 112),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1574,Z5021,Z1574,Z1574⟩,⟨(R u109 Z2314 109),(R Z5828 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3147 109),Z7468,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R (R Z7700 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z1037,(R Z4674 u112 112),Z1037,Z1037⟩,⟨Z1833,(R Z5306 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6779,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3823,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1202,(R (R Z4820 u8 8) u87 87),Z1202,Z1202⟩,⟨Z2015,(R Z5502 u112 112),Z2015,Z2015⟩,⟨(R Z2784 u126 126),(R (R (R Z6950 u30 30) u70 70) u94 94),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4056,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1392,Z4943,Z1392,Z1392⟩,⟨Z2203,Z5716,Z2203,Z2203⟩,⟨(R u49 Z2895 49),(R (R Z7218 u30 30) u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z906,(R Z4388 u87 87),Z906,Z906⟩,⟨Z1590,Z5043,Z1590,Z1590⟩,⟨(R u45 Z2331 45),(R (R Z6136 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3238 128),Z7527,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨Z161,Z3613,Z7756,Z161⟩,⟨(R Z1091 u87 87),(R (R Z4737 u8 8) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1870,(R Z5333 u87 87),Z1870,Z1870⟩,⟨(R Z2650 u60 60),Z6810,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u80 Z388 80),Z3878,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1239,(R (R Z4854 u8 8) u112 112),Z1239,Z1239⟩,⟨Z2044,(R Z5544 u87 87),Z2044,Z2044⟩,⟨Z2815,(R Z6996 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z618,(R Z4104 u112 112),Z618,Z618⟩,⟨Z1418,(R Z4967 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2230 107),Z5755,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3016 43),(R (R Z7262 u30 30) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z972,Z4510,Z972,Z972⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5216,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z6372,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,Z7586,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,Z7644,(R u65 Z24 65)⟩,⟨Z1002,Z4558,Z1002,Z1002⟩,⟨Z1743,Z5259,Z1743,Z1743⟩,⟨(R u113 Z2516 113),(R (R Z6570 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z187,Z3710,(R (R Z7791 u30 30) u94 94),Z187⟩,⟨(R Z1143 u94 94),(R (R Z4779 u8 8) u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1936 109),(R Z5398 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),Z6857,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z486 78),(R Z3990 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1304 u90 90),(R Z4882 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,(R (R Z5580 u87 87) u112 112),Z2082,Z2082⟩,⟨Z2852,Z7079,Z2852,Z2852⟩⟩,⟨⟨(R Z749 u16 16),(R Z4236 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1506,Z5004,Z1506,Z1506⟩,⟨(R u107 Z2272 107),Z5792,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3094 124),Z7448,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7668,(R u1 Z41 1)⟩,⟨Z1024,(R Z4602 u112 112),Z1024,Z1024⟩,⟨Z1779,(R Z5280 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z6642,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3767,Z7843,(R Z244 u70 70)⟩,⟨Z1161,(R Z4802 u8 8),Z1161,Z1161⟩,⟨Z1981,Z5467,Z1981,Z1981⟩,⟨(R u62 Z2754 62),(R (R (R Z6908 u30 30) u70 70) u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4024 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1361,Z4927,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5687,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2877 128),(R (R Z7141 u30 30) u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z820 80),Z4330,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1578,Z5025,Z1578,Z1578⟩,⟨(R u109 Z2319 109),(R Z5856 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7479,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R (R Z7733 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z1041,Z4690,Z1041,Z1041⟩,⟨Z1849,Z5317,Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6786,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z335,Z3830,Z335,Z335⟩,⟨Z1208,(R Z4838 u8 8),Z1208,Z1208⟩,⟨Z2021,(R Z5526 u87 87),Z2021,Z2021⟩,⟨Z2790,(R Z6972 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u80 Z597 80),Z4078,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1398,(R Z4947 u112 112),Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z5721,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),(R (R Z7229 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4402 u87 87) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1610,Z5053,Z1610,Z1610⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6296,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u128 Z3244 128),(R (R Z7534 u30 30) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3617,(R (R Z7771 u30 30) u94 94),(R Z166 u8 8)⟩,⟨Z1096,(R Z4742 u8 8),Z1096,Z1096⟩,⟨Z1878,(R Z5358 u112 112),Z1878,Z1878⟩,⟨(R Z2654 u60 60),Z6822,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z398,Z3882,Z398,Z398⟩,⟨Z1244,(R Z4860 u8 8),Z1244,Z1244⟩,⟨Z2049,(R Z5550 u87 87),Z2049,Z2049⟩,⟨Z2821,(R (R (R Z7001 u30 30) u70 70) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4120,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1425 26),(R Z4971 u87 87),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2235 107),Z5761,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7402 u30 30) u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z985 u87 87),Z4518,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u80 Z1659 80),(R Z5224 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2490 49),Z6456,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,(R (R Z7598 u30 30) u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R (R Z7652 u30 30) u94 94),(R u65 Z28 65)⟩,⟨Z1006,Z4566,Z1006,Z1006⟩,⟨Z1749,Z5264,Z1749,Z1749⟩,⟨(R u113 Z2520 113),(R (R Z6578 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z191,Z3722,Z7798,Z191⟩,⟨Z1149,(R (R Z4785 u8 8) u87 87),Z1149,Z1149⟩,⟨Z1955,(R Z5421 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,(R Z4003 u8 8),Z500,Z500⟩,⟨(R u26 Z1310 26),(R Z4888 u8 8),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2091,(R Z5658 u112 112),Z2091,Z2091⟩,⟨(R Z2861 u64 64),(R (R Z7098 u30 30) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4252,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1513 u94 94),Z5011,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2299 45),Z5801,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3102 124),(R (R Z7455 u30 30) u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,Z7678,(R u1 Z45 1)⟩,⟨Z1028,Z4624,Z1028,Z1028⟩,⟨Z1784,(R Z5287 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R Z6723 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3793,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1165,(R Z4807 u8 8),Z1165,Z1165⟩,⟨(R Z1991 u70 70),(R Z5476 u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2770,(R (R (R Z6937 u30 30) u70 70) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z559,(R (R Z4031 u8 8) u112 112),Z559,Z559⟩,⟨Z1371,(R Z4932 u112 112),Z1371,Z1371⟩,⟨Z2177,(R Z5698 u112 112),Z2177,Z2177⟩,⟨(R u128 Z2881 128),Z7164,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4350 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1582,(R Z5031 u112 112),Z1582,Z1582⟩,⟨(R u109 Z2323 109),Z5984,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R Z7503 u30 30) u94 94),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R (R Z7737 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z1064,(R Z4695 u112 112),Z1064,Z1064⟩,⟨Z1856,(R Z5322 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6794,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3861,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1216,(R Z4842 u8 8),Z1216,Z1216⟩,⟨Z2028,(R Z5532 u87 87),Z2028,Z2028⟩,⟨Z2797,(R Z6978 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u80 Z604 80),Z4086,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1409,Z4954,Z1409,Z1409⟩,⟨(R u43 Z2222 43),(R Z5733 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7246,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z936,Z4470,Z936,Z936⟩,⟨(R Z1619 u87 87),Z5198,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6314 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3255,Z7539,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z174,Z3632,(R (R Z7776 u30 30) u94 94),Z174⟩,⟨Z1102,(R (R Z4746 u8 8) u112 112),Z1102,Z1102⟩,⟨Z1885,Z5369,Z1885,Z1885⟩,⟨(R u124 Z2663 124),(R (R Z6839 u30 30) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1249 u87 87),(R Z4864 u8 8),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2054,(R (R Z5554 u87 87) u112 112),Z2054,Z2054⟩,⟨(R Z2835 u87 87),(R (R (R Z7005 u30 30) u70 70) u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4206,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u124 Z1448 124),(R Z4978 u87 87),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2239 107),Z5767,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),Z7406,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z990,Z4526,Z990,Z990⟩,⟨(R u128 Z1669 128),(R Z5229 u87 87),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2497 49),Z6464,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,(R (R Z7602 u30 30) u94 94),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7608,(R u1 Z8 1)⟩,⟨Z995,(R Z4535 u112 112),Z995,Z995⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5248,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),Z6484,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3672,(R (R Z7782 u30 30) u94 94),Z179⟩,⟨Z1114,(R (R Z4770 u8 8) u87 87),Z1114,Z1114⟩,⟨Z1890,Z5378,Z1890,Z1890⟩,⟨(R u124 Z2671 124),(R (R Z6849 u30 30) u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3955 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1260 26),(R (R Z4871 u8 8) u112 112),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2063,(R (R Z5561 u87 87) u112 112),Z2063,Z2063⟩,⟨Z2840,(R Z7012 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4216,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1477,Z4995,Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R Z5774 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7425 u30 30) u94 94),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R (R Z7657 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z1017,Z4574,Z1017,Z1017⟩,⟨Z1769,Z5271,Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,Z7808,(R u1 Z200 1)⟩,⟨Z1154,(R Z4792 u8 8),Z1154,Z1154⟩,⟨Z1965,Z5448,Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R Z6887 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4011 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1321 26),(R (R Z4897 u8 8) u112 112),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2100 u112 112),(R Z5667 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2867,Z7129,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4280,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1518,(R Z5016 u112 112),Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R Z5823 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3121 45),Z7461,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,Z7695,(R u65 Z70 65)⟩,⟨Z1033,(R Z4656 u112 112),Z1033,Z1033⟩,⟨(R u107 Z1827 107),Z5299,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z6743,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z317,Z3813,Z317,Z317⟩,⟨Z1172,(R (R Z4815 u8 8) u87 87),Z1172,Z1172⟩,⟨Z1996,Z5495,Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R Z6943 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4047 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1388,Z4940,Z1388,Z1388⟩,⟨Z2198,Z5711,Z2198,Z2198⟩,⟨(R u128 Z2886 128),(R (R Z7206 u30 30) u94 94),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4378 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1587,Z5038,Z1587,Z1587⟩,⟨(R u109 Z2328 109),(R (R (R Z6066 u30 30) u70 70) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),Z7523,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7750,Z141⟩,⟨Z1078,(R Z4734 u8 8),Z1078,Z1078⟩,⟨Z1864,(R Z5330 u87 87),Z1864,Z1864⟩,⟨Z2640,Z6803,Z2640,Z2640⟩⟩,⟨⟨Z385,Z3875,Z385,Z385⟩,⟨(R Z1226 u8 8),(R Z4849 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2038,(R Z5541 u87 87),Z2038,Z2038⟩,⟨Z2807,(R (R (R Z6992 u30 30) u70 70) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u80 Z610 80),Z4098,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u26 Z1414 26),(R Z4961 u112 112),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2227 107),(R Z5746 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7259 u30 30) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z960,Z4492,Z960,Z960⟩,⟨(R (R Z1646 u16 16) u30 30),Z5210,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6356,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7569 u30 30) u94 94),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R Z7634 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z999,Z4550,Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5254,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6540,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z184,Z3690,(R (R Z7787 u30 30) u94 94),Z184⟩,⟨Z1128,(R Z4775 u8 8),Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z5386,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R (R Z6853 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z463,(R Z3983 u8 8),Z463,Z463⟩,⟨Z1299,(R Z4877 u8 8),Z1299,Z1299⟩,⟨Z2078,(R Z5573 u87 87),Z2078,Z2078⟩,⟨Z2846,Z7074,Z2846,Z2846⟩⟩,⟨⟨(R Z746 u16 16),Z4230,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1490 u30 30),Z5001,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2251 43),(R Z5782 u112 112),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7442,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7663,(R u1 Z38 1)⟩,⟨Z1021,Z4592,Z1021,Z1021⟩,⟨Z1774,Z5277,Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6620,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7833,(R u65 Z233 65)⟩,⟨Z1158,(R Z4798 u8 8),Z1158,Z1158⟩,⟨Z1972,Z5464,Z1972,Z1972⟩,⟨(R u62 Z2748 62),(R Z6898 u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4019 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z4923 u87 87),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5673,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2874 128),(R (R Z7138 u30 30) u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4312,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1575,Z5022,Z1575,Z1575⟩,⟨(R u109 Z2315 109),(R Z5838 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),Z7471,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R (R Z7701 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z1038,(R Z4675 u112 112),Z1038,Z1038⟩,⟨Z1837,(R Z5313 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6781,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3825,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1203,(R (R (R Z4821 u8 8) u87 87) u112 112),Z1203,Z1203⟩,⟨Z2017,(R Z5521 u87 87),Z2017,Z2017⟩,⟨(R Z2785 u126 126),(R Z6951 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4068 u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1394,Z4944,Z1394,Z1394⟩,⟨Z2204,Z5718,Z2204,Z2204⟩,⟨(R u113 Z2921 113),Z7225,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z921,(R Z4392 u87 87),Z921,Z921⟩,⟨Z1591,Z5046,Z1591,Z1591⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6138,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u128 Z3239 128),(R (R Z7531 u30 30) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3614,Z7763,(R Z162 u8 8)⟩,⟨Z1093,(R Z4739 u8 8),Z1093,Z1093⟩,⟨Z1875,(R (R Z5335 u87 87) u112 112),Z1875,Z1875⟩,⟨Z2651,Z6819,Z2651,Z2651⟩⟩,⟨⟨Z389,Z3879,Z389,Z389⟩,⟨Z1240,(R Z4855 u8 8),Z1240,Z1240⟩,⟨Z2046,(R Z5545 u87 87),Z2046,Z2046⟩,⟨Z2816,(R Z6997 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u45 Z631 45),Z4106,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1419,(R Z4968 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2232 107),(R Z5756 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3018 43),(R (R Z7263 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z982,Z4512,Z982,Z982⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5217 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6384,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3319,(R (R Z7588 u30 30) u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z7647,(R u65 Z25 65)⟩,⟨Z1003,Z4560,Z1003,Z1003⟩,⟨Z1744,Z5260,Z1744,Z1744⟩,⟨(R u113 Z2517 113),(R (R Z6572 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z188,Z3713,(R (R Z7792 u30 30) u94 94),Z188⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4780 u8 8),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1939,(R Z5403 u112 112),Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z6858,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z3994 u8 8) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1305 u90 90),(R Z4883 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2085,Z5653,Z2085,Z2085⟩,⟨Z2853,(R (R Z7086 u30 30) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u80 Z752 80),Z4238,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1507,Z5006,Z1507,Z1507⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5796,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7451,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7673,(R u1 Z42 1)⟩,⟨Z1025,(R Z4604 u112 112),Z1025,Z1025⟩,⟨Z1780,Z5281,Z1780,Z1780⟩,⟨(R u113 Z2549 113),(R Z6716 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3771,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1162,(R Z4803 u8 8),Z1162,Z1162⟩,⟨Z1983,(R Z5468 u112 112),Z1983,Z1983⟩,⟨Z2757,(R Z6915 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z556 107),(R Z4026 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1362,Z4928,Z1362,Z1362⟩,⟨Z2155,Z5692,Z2155,Z2155⟩,⟨Z2878,(R (R Z7142 u30 30) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z4331,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨Z1579,Z5028,Z1579,Z1579⟩,⟨(R u109 Z2320 109),(R Z5865 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),Z7480,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R (R Z7734 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z1042,Z4692,Z1042,Z1042⟩,⟨Z1850,Z5318,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6788,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z3831,Z341,Z341⟩,⟨Z1210,(R Z4839 u8 8),Z1210,Z1210⟩,⟨Z2022,(R (R Z5527 u87 87) u112 112),Z2022,Z2022⟩,⟨Z2793,(R (R (R Z6973 u30 30) u70 70) u94 94),Z2793,Z2793⟩⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,⟨Z1399,Z4948,Z1399,Z1399⟩,⟨(R u43 Z2213 43),Z5724,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),Z7236,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z932,(R (R Z4404 u87 87) u112 112),Z932,Z932⟩,⟨Z1611,Z5193,Z1611,Z1611⟩,⟨(R u109 Z2360 109),Z6302,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3246 128),(R (R Z7535 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3618,(R (R Z7772 u30 30) u94 94),(R Z167 u8 8)⟩,⟨Z1098,(R Z4743 u8 8),Z1098,Z1098⟩,⟨Z1879,Z5363,Z1879,Z1879⟩,⟨(R u124 Z2659 124),Z6823,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u80 Z399 80),Z3883,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1246,(R Z4861 u8 8),Z1246,Z1246⟩,⟨Z2050,(R Z5551 u87 87),Z2050,Z2050⟩,⟨Z2827,(R (R (R Z7002 u30 30) u70 70) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4190,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1427 26),(R Z4973 u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2236 107),Z5762,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7403,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z986,Z4520,Z986,Z986⟩,⟨(R u128 Z1660 128),(R Z5225 u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2491 49),(R (R Z6458 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,(R (R Z7599 u30 30) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z7653 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z1007,Z4567,Z1007,Z1007⟩,⟨Z1754,Z5267,Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (R Z6580 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z192,Z3733,Z7799,Z192⟩,⟨Z1150,(R Z4787 u8 8),Z1150,Z1150⟩,⟨Z1956,(R Z5425 u87 87),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4004 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1311 26),(R (R Z4889 u8 8) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2094,Z5659,Z2094,Z2094⟩,⟨(R Z2862 u64 64),(R (R Z7109 u30 30) u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z764,Z4254,Z764,Z764⟩,⟨(R Z1514 u94 94),Z5012,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2300 45),(R Z5802 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R (R Z7456 u30 30) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,Z7679,(R u65 Z63 65)⟩,⟨Z1029,(R Z4632 u112 112),Z1029,Z1029⟩,⟨(R u43 Z1789 43),Z5288,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R Z6724 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3794,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1166,(R (R Z4808 u8 8) u112 112),Z1166,Z1166⟩,⟨(R Z1992 u70 70),(R Z5483 u112 112),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2772,(R Z6938 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z565,(R (R Z4032 u8 8) u112 112),Z565,Z565⟩,⟨Z1381,Z4933,Z1381,Z1381⟩,⟨Z2178,(R Z5701 u112 112),Z2178,Z2178⟩,⟨Z2882,Z7191,Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4352 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1583,Z5032,Z1583,Z1583⟩,⟨(R u109 Z2324 109),(R (R Z5994 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z7507,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R (R Z7738 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z1065,(R Z4696 u112 112),Z1065,Z1065⟩,⟨Z1858,Z5323,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6796,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3866,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1219,(R Z4843 u8 8),Z1219,Z1219⟩,⟨Z2029,(R Z5533 u87 87),Z2029,Z2029⟩,⟨Z2801,(R Z6979 u70 70),Z2801,Z2801⟩⟩,⟨⟨Z605,Z4088,Z605,Z605⟩,⟨Z1410,Z4955,Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z5734,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7248 u30 30) u94 94),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z941,Z4474,Z941,Z941⟩,⟨(R Z1622 u87 87),Z5200,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6316 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3263,Z7544,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z175,Z3633,(R (R Z7777 u30 30) u94 94),Z175⟩,⟨Z1105,(R Z4747 u8 8),Z1105,Z1105⟩,⟨Z1886,Z5374,Z1886,Z1886⟩,⟨Z2664,Z6840,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),(R Z3895 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u87 87),(R Z4867 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2055,(R Z5555 u87 87),Z2055,Z2055⟩,⟨(R Z2836 u87 87),(R (R (R Z7006 u30 30) u70 70) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4208,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u124 Z1449 124),Z4991,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2240 107),Z5768,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z7408,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z991,Z4528,Z991,Z991⟩,⟨(R u128 (R u80 Z1670 80) 128),(R (R Z5230 u87 87) u112 112),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u49 Z2505 49),Z6466,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R (R Z7603 u30 30) u94 94),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7609,(R u1 Z18 1)⟩,⟨Z996,(R Z4536 u112 112),Z996,Z996⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5249,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3680,(R (R Z7783 u30 30) u94 94),Z180⟩,⟨(R Z1121 u30 30),(R Z4772 u8 8),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u45 Z1892 45),Z5381,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2672 124),(R (R Z6850 u30 30) u94 94),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z455,(R Z3974 u8 8),Z455,Z455⟩,⟨Z1292,(R Z4872 u8 8),Z1292,Z1292⟩,⟨Z2066,(R Z5562 u87 87),Z2066,Z2066⟩,⟨Z2841,(R Z7013 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4220,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1487 u30 30),Z4996,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2246 43),Z5775,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7429,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R Z7658 u30 30) u94 94),Z35⟩,⟨Z1018,Z4576,Z1018,Z1018⟩,⟨Z1770,(R Z5272 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R (R Z6590 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,Z7809,(R u1 Z206 1)⟩,⟨Z1155,(R Z4793 u8 8),Z1155,Z1155⟩,⟨Z1967,(R Z5449 u112 112),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6889 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4012 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1322 26),(R Z4900 u8 8),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2101 u112 112),Z5668,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u128 Z2868 128),Z7132,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 Z808 80),Z4284,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1572,Z5017,Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z5824,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),Z7463,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R (R Z7697 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z1034,Z4672,Z1034,Z1034⟩,⟨(R u107 Z1828 107),Z5302,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z6745,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z318,Z3816,Z318,Z318⟩,⟨Z1173,(R (R Z4816 u8 8) u87 87),Z1173,Z1173⟩,⟨Z2006,Z5498,Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R Z6947 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z589,(R Z4048 u8 8),Z589,Z589⟩,⟨Z1389,Z4941,Z1389,Z1389⟩,⟨Z2201,(R Z5712 u112 112),Z2201,Z2201⟩,⟨Z2889,Z7216,Z2889,Z2889⟩⟩,⟨⟨Z883,(R Z4380 u87 87),Z883,Z883⟩,⟨Z1588,Z5041,Z1588,Z1588⟩,⟨Z2329,(R (R (R Z6068 u30 30) u70 70) u94 94),Z2329,Z2329⟩,⟨(R Z3236 u64 64),Z7525,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z150,Z3595,Z7754,Z150⟩,⟨(R Z1089 u87 87),(R Z4735 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1866,(R Z5331 u87 87),Z1866,Z1866⟩,⟨Z2647,Z6806,Z2647,Z2647⟩⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,⟨(R Z1227 u8 8),(R Z4850 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2041,(R Z5542 u87 87),Z2041,Z2041⟩,⟨Z2809,(R Z6994 u70 70),Z2809,Z2809⟩⟩,⟨⟨Z611,Z4100,Z611,Z611⟩,⟨(R u26 Z1415 26),Z4962,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2228 107),Z5753,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R (R Z7260 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z970,(R Z4494 u112 112),Z970,Z970⟩,⟨(R (R Z1647 u30 30) u64 64),Z5211,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6364,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 (R (R Z3314 u112 112) u126 126) 128),Z7578,(R u128 (R (R Z3314 u112 112) u126 126) 128),(R u128 (R (R Z3314 u112 112) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z7641,(R u65 Z22 65)⟩,⟨Z1000,Z4554,Z1000,Z1000⟩,⟨Z1731,Z5257,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z6560,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3707,(R (R Z7788 u30 30) u94 94),Z185⟩,⟨Z1134,(R Z4776 u8 8),Z1134,Z1134⟩,⟨(R u109 Z1930 109),Z5390,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R (R Z6854 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z474,(R Z3984 u8 8),Z474,Z474⟩,⟨(R Z1301 u90 90),(R (R Z4878 u8 8) u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2079,(R Z5576 u87 87),Z2079,Z2079⟩,⟨Z2847,Z7075,Z2847,Z2847⟩⟩,⟨⟨(R Z747 u16 16),Z4232,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1503,Z5002,Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z5789,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7444 u30 30) u94 94),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7664,(R u1 Z39 1)⟩,⟨Z1022,Z4596,Z1022,Z1022⟩,⟨Z1775,Z5278,Z1775,Z1775⟩,⟨(R u49 Z2530 49),Z6622,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z7834,(R u65 Z237 65)⟩,⟨Z1159,(R (R Z4799 u8 8) u87 87),Z1159,Z1159⟩,⟨Z1975,Z5465,Z1975,Z1975⟩,⟨(R u62 Z2749 62),(R Z6906 u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4020 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u26 Z1330 26) u30 30),Z4925,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5674,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2875 128),(R (R Z7139 u30 30) u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4326,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1576,Z5023,Z1576,Z1576⟩,⟨(R u109 Z2316 109),(R Z5843 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),Z7474,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R (R Z7702 u30 30) u94 94),(R u1 Z100 1)⟩,⟨Z1039,(R Z4676 u112 112),Z1039,Z1039⟩,⟨Z1841,Z5315,Z1841,Z1841⟩,⟨(R u49 Z2588 49),Z6783,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z330,Z3826,Z330,Z330⟩,⟨Z1205,(R (R Z4822 u8 8) u87 87),Z1205,Z1205⟩,⟨Z2018,(R Z5522 u87 87),Z2018,Z2018⟩,⟨(R Z2786 u126 126),(R (R (R Z6962 u30 30) u70 70) u94 94),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z593,Z4074,Z593,Z593⟩,⟨Z1395,Z4945,Z1395,Z1395⟩,⟨Z2205,Z5719,Z2205,Z2205⟩,⟨(R u113 Z2924 113),Z7227,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z922,(R Z4396 u87 87),Z922,Z922⟩,⟨Z1592,(R Z5047 u112 112),Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z6140,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3241 128),(R (R Z7532 u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3615,(R (R Z7769 u30 30) u94 94),(R Z164 u8 8)⟩,⟨(R Z1094 u87 87),(R Z4740 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1876,(R Z5336 u87 87),Z1876,Z1876⟩,⟨(R Z2652 u60 60),(R (R Z6820 u30 30) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u80 Z396 80),Z3880,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1241,(R Z4858 u8 8),Z1241,Z1241⟩,⟨Z2047,(R (R Z5546 u87 87) u112 112),Z2047,Z2047⟩,⟨Z2818,(R Z6998 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u45 Z633 45),Z4108,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1421,(R Z4969 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2233 107),Z5757,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3019 43),Z7399,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z983 u87 87),Z4514,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5221,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6414 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3321,Z7595,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,Z7648,(R u65 Z26 65)⟩,⟨Z1004,Z4564,Z1004,Z1004⟩,⟨Z1745,Z5262,Z1745,Z1745⟩,⟨(R u113 Z2518 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z3715,(R (R Z7794 u30 30) u94 94),Z189⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4783 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1943,(R Z5408 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6859,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z3995 u8 8) u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1306,(R (R Z4884 u8 8) u112 112),Z1306,Z1306⟩,⟨Z2087,Z5654,Z2087,Z2087⟩,⟨Z2856,Z7089,Z2856,Z2856⟩⟩,⟨⟨(R u80 Z753 80),Z4240,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1509,(R Z5007 u112 112),Z1509,Z1509⟩,⟨(R u107 Z2277 107),(R Z5797 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7453 u30 30) u94 94),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7674,(R u1 Z43 1)⟩,⟨Z1026,Z4608,Z1026,Z1026⟩,⟨Z1781,Z5284,Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R Z6719 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3773,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1163,(R Z4804 u8 8),Z1163,Z1163⟩,⟨Z1986,Z5469,Z1986,Z1986⟩,⟨Z2763,(R Z6932 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z557 107),(R Z4028 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1365,Z4929,Z1365,Z1365⟩,⟨Z2175,(R Z5693 u112 112),Z2175,Z2175⟩,⟨Z2879,(R (R Z7143 u30 30) u94 94),Z2879,Z2879⟩⟩,⟨⟨Z830,Z4332,Z830,Z830⟩,⟨Z1580,Z5029,Z1580,Z1580⟩,⟨(R u109 Z2321 109),Z5972,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R Z7492 u30 30) u94 94),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R (R Z7735 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z1044,(R Z4693 u112 112),Z1044,Z1044⟩,⟨Z1853,Z5319,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z6790,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,⟨Z1212,(R Z4840 u8 8),Z1212,Z1212⟩,⟨Z2025,(R Z5528 u87 87),Z2025,Z2025⟩,⟨Z2795,(R Z6975 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u80 Z602 80),Z4082,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1407,Z4951,Z1407,Z1407⟩,⟨(R u43 Z2214 43),(R Z5727 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,Z7238,Z2942,Z2942⟩⟩,⟨⟨(R Z933 u90 90),(R Z4408 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1614,(R Z5194 u87 87),Z1614,Z1614⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6304,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3248,(R (R Z7536 u30 30) u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z172,Z3619,(R (R Z7773 u30 30) u94 94),Z172⟩,⟨Z1099,(R Z4744 u8 8),Z1099,Z1099⟩,⟨Z1882,Z5367,Z1882,Z1882⟩,⟨Z2661,Z6824,Z2661,Z2661⟩⟩,⟨⟨(R Z402 u70 70),Z3884,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1247,(R Z4862 u8 8),Z1247,Z1247⟩,⟨Z2051,(R Z5552 u87 87),Z2051,Z2051⟩,⟨Z2830,(R (R (R Z7003 u30 30) u70 70) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4196,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1430,(R (R Z4974 u87 87) u112 112),Z1430,Z1430⟩,⟨(R u107 Z2237 107),(R Z5763 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7404,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z988 u87 87),Z4522,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5226 u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2493 49),(R (R Z6460 u30 30) u94 94),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3337,(R (R Z7600 u30 30) u94 94),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,(R (R Z7654 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z1008,Z4568,Z1008,Z1008⟩,⟨Z1755,Z5268,Z1755,Z1755⟩,⟨Z2522,(R (R Z6582 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z193,Z3735,Z7800,Z193⟩,⟨Z1151,(R Z4789 u8 8),Z1151,Z1151⟩,⟨Z1959,(R (R Z5426 u87 87) u112 112),Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z6874,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4007 u8 8),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1315 26),(R Z4890 u8 8),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2096 u112 112),Z5664,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2864 u64 64),Z7112,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z776,Z4256,Z776,Z776⟩,⟨(R Z1515 u94 94),Z5013,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2301 45),Z5803,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7457 u30 30) u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,Z7682,(R u65 Z64 65)⟩,⟨Z1030,Z4636,Z1030,Z1030⟩,⟨(R u107 Z1815 107),(R Z5293 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z6733,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3795,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1167,(R Z4809 u8 8),Z1167,Z1167⟩,⟨(R Z1993 u70 70),Z5487,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2773,(R Z6939 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z579,(R Z4035 u8 8),Z579,Z579⟩,⟨Z1382,Z4936,Z1382,Z1382⟩,⟨Z2195,Z5708,Z2195,Z2195⟩,⟨(R u128 Z2883 128),Z7192,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4356,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,Z5035,Z1584,Z1584⟩,⟨(R u109 Z2325 109),(R (R Z5996 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3229,(R (R Z7513 u30 30) u94 94),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R (R Z7739 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1067,(R Z4706 u112 112),Z1067,Z1067⟩,⟨Z1859,Z5326,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3868,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1222 u8 8),(R (R Z4844 u8 8) u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2032,(R Z5536 u87 87),Z2032,Z2032⟩,⟨Z2803,(R Z6982 u70 70),Z2803,Z2803⟩⟩,⟨⟨Z607,Z4090,Z607,Z607⟩,⟨Z1411,Z4956,Z1411,Z1411⟩,⟨(R u43 Z2224 43),(R Z5738 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7255,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z957,Z4476,Z957,Z957⟩,⟨(R Z1623 u87 87),(R Z5203 u112 112),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6320,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7552,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨Z176,Z3635,(R (R Z7778 u30 30) u94 94),Z176⟩,⟨Z1107,(R Z4750 u8 8),Z1107,Z1107⟩,⟨Z1887,Z5375,Z1887,Z1887⟩,⟨(R u124 Z2665 124),Z6843,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3910,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1252 u87 87),(R Z4868 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2057,(R Z5558 u87 87),Z2057,Z2057⟩,⟨(R Z2837 u87 87),(R (R (R Z7007 u30 30) u70 70) u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4210,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u124 Z1459 124),Z4992,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2241 107),(R Z5769 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),(R (R Z7414 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z992,Z4530,Z992,Z992⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5231 u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2506 113),Z6468,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,Z7605,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38179 ok38179)
