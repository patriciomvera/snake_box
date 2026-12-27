import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s20651 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131955220676686) (lf 90117) (lf 90117)) (node (lf 102816619585683) (lf 7231862348601457147924) (lf 102816619585683) (lf 102816619585683)) (lf 1810643) (lf 140204511772910)) (node (node (lf 1207006482449645572) (lf 1117009263874179136) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 499771) (lf 8707718976887310499876) (lf 499771) (lf 499771)) (lf 7449944167) (lf 3293509)) (node (node (lf 100616656707719) (lf 1728696) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 9002812845468741419056) (lf 114912455598217) (lf 114912455598217)) (lf 1080994217999302828) (lf 1335392)) (node (node (lf 59926403964941) (lf 1044925280483049484) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 130857453863016) (lf 53331750395977) (lf 53331750395977)) (lf 958549) (lf 1144050655733727352))) (node (node (node (lf 872488965) (lf 918828888426643500) (lf 872488965) (lf 872488965)) (node (lf 1387172460931465236) (lf 9002803822876323872788) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 794719) (lf 3195149)) (node (node (lf 696341) (lf 1144026463994642508) (lf 696341) (lf 696341)) (node (lf 11732696719070832541742) (lf 8707655927592038826022) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 108807751488355205487820840) (lf 3490145)) (node (node (lf 57727649128457) (lf 765686706262343688) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 134152230699056) (lf 15772278987) (lf 15772278987)) (lf 140203773452495) (lf 900827140072210486)) (node (node (lf 130304812884139) (lf 1062942977795899404) (lf 130304812884139) (lf 130304812884139)) (lf 1990867) (lf 17114800375) (lf 113261241024556))) (node (node (node (lf 882795696851320965) (lf 112156629106734) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 9076653869361651925142) (lf 130851816718356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876131) (lf 3211559)) (node (node (lf 1548437) (lf 116010422517772) (lf 1548437) (lf 1548437)) (node (lf 46734412161093) (lf 6567833617236861780010) (lf 46734412161093) (lf 46734412161093)) (lf 9150666052579048063176) (lf 3342701)) (node (node (lf 101716705222793) (lf 96766150443016) (lf 101716705222793) (lf 101716705222793)) (node (lf 130306960629957) (lf 13154844740) (lf 130306960629957) (lf 130306960629957)) (lf 62129722499121) (lf 112163272884288)) (node (node (lf 26941189316623) (lf 129754720993292) (lf 26941189316623) (lf 26941189316623)) (lf 974871) (lf 1121531563521933528) (lf 12214337590))) (node (node (node (lf 92368171745412) (lf 102261024358458) (lf 92368171745412) (lf 92368171745412)) (node (lf 94905178124558541550600218) (lf 9002776810074652622884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315693637) (lf 3424565)) (node (node (lf 1351717) (lf 1062965521677123622) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 8707718980185845383210) (lf 13490512007) (lf 13490512007)) (lf 1941613) (lf 3441021)) (node (node (lf 129204227498123) (lf 738671705165299724) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405532717255) (lf 9003074061943710777406) (lf 131405532717255) (lf 131405532717255)) (lf 1085497268139327664) (lf 1080976073842098252)) (node (node (lf 62125695688749) (lf 6493992582353198022670) (lf 62125695688749) (lf 62125695688749)) (lf 8120901717) (lf 16846250171) (lf 16107044928)))) (node (node (node (node (lf 1138821) (lf 139652204838996) (lf 1138821) (lf 1138821)) (node (lf 1089971177395601554) (lf 7674593213570546450452) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 2056403) (lf 1148555360443678910)) (node (node (lf 1207006484530044932) (lf 1144046255204073536) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12685099180) (lf 8560226089090658467876) (lf 12685099180) (lf 12685099180)) (lf 16577798375) (lf 3391829)) (node (node (lf 8486322021408760414342) (lf 12617244732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 8707709976285125509168) (lf 128107668971721) (lf 128107668971721)) (lf 62129856700463) (lf 17047249022)) (node (node (lf 33538393350157) (lf 765703198936973324) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858317001) (lf 134156391448686) (lf 114912858317001) (lf 114912858317001)) (lf 136355885498596) (lf 102265856147496))) (node (node (node (lf 1409392645) (lf 100059853537326) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091763) (lf 12349243412) (lf 105015777091763) (lf 105015777091763)) (lf 1585320401457348696) (lf 3162383)) (node (node (lf 1237015) (lf 1144030862041153620) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 8560090982201348735014) (lf 17114325175) (lf 17114325175)) (lf 108807751488355205353373736) (lf 3195235)) (node (node (lf 128104447402149) (lf 6124985639985762959368) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 8707718984583891894322) (lf 59928820162629) (lf 59928820162629)) (lf 1144046262788374734) (lf 107214598307894)) (node (node (lf 130304812884133) (lf 101166881308684) (lf 130304812884133) (lf 130304812884133)) (lf 102762974726248130400632900) (lf 17114783975) (lf 139649520484396))) (node (node (node (lf 2617368583) (lf 1117009263874179118) (lf 2617368583) (lf 2617368583)) (node (lf 12416630952) (lf 7231871364596804927524) (lf 12416630952) (lf 12416630952)) (lf 1990891) (lf 3162411)) (node (node (lf 1237135) (lf 127557509644300) (lf 1237135) (lf 1237135)) (node (lf 117111747322053) (lf 8560081977201117233194) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 3482023)) (node (node (lf 8560081976655523119240) (lf 12349145096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1062970472298815690) (lf 15839199340) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 132507192107217) (lf 13087014976)) (node (node (lf 61026184060943) (lf 1062953972912341004) (lf 61026184060943) (lf 61026184060943)) (lf 2023641) (lf 1121531562716496056) (lf 136351656640566))) (node (node (node (lf 109962438189190) (lf 8855392020763685584954) (lf 109962438189190) (lf 109962438189190)) (node (lf 138001394393267) (lf 7231916400593078714404) (lf 138001394393267) (lf 138001394393267)) (lf 6778560549) (lf 3391803)) (node (node (lf 125905692598437) (lf 14161362986) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 107763548586026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315497005) (lf 3408255)) (node (node (lf 8633913990596238000266) (lf 936830091722391564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071971074416656582) (lf 114362363281476) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16846332147) (lf 113262784675918)) (node (node (lf 62126769446953) (lf 91268994875406) (lf 62126769446953) (lf 62126769446953)) (lf 794713) (lf 1711434936395464764) (lf 113263120072776)))) (node (node (node (node (lf 1204359) (lf 136355548954736) (lf 1204359) (lf 1204359)) (node (lf 4094058517) (lf 6494019607249497178132) (lf 4094058517) (lf 4094058517)) (lf 6510321741) (lf 3293443)) (node (node (lf 113259295359110) (lf 927851480844189768) (lf 113259295359110) (lf 113259295359110)) (node (lf 69823350956091) (lf 129753378816036) (lf 69823350956091) (lf 69823350956091)) (lf 16040911047) (lf 3490135)) (node (node (lf 22542605918217) (lf 14161576004) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 8707746005082144538672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 110620845065368920025317422) (lf 102265520603182)) (node (node (lf 59927477723173) (lf 11140382732) (lf 59927477723173) (lf 59927477723173)) (lf 1080978823360118984) (lf 136355885383892) (lf 131952670539816))) (node (node (node (lf 4630683653) (lf 918836583665713198) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091751) (lf 8560172037099036901396) (lf 105015777091751) (lf 105015777091751)) (lf 876647) (lf 3424537)) (node (node (lf 1237127) (lf 1144050653250650208) (lf 1237127) (lf 1237127)) (node (lf 1441187619047702576) (lf 8560136018197622521894) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 128108608430249) (lf 3178857)) (node (node (lf 101716168335497) (lf 90169080578056) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 114361155321906) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946281) (lf 918841538850160698)) (node (node (lf 1062952877965025450) (lf 1044931877552914444) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 134704470204565) (lf 1693419988264583272) (lf 13422362670))) (node (node (node (lf 13355786375) (lf 837769590544482358) (lf 13355786375) (lf 13355786375)) (node (lf 16644513960) (lf 6494019616045590200356) (lf 16644513960) (lf 16644513960)) (lf 1597603) (lf 3326251)) (node (node (lf 303139) (lf 950356288330924052) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 7231925411090868355114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846266603) (lf 3424633)) (node (node (lf 58827026571307) (lf 107761266884616) (lf 58827026571307) (lf 58827026571307)) (node (lf 61028331806735) (lf 107764756545596) (lf 61028331806735) (lf 61028331806735)) (lf 132507191877809) (lf 139648916504640)) (node (node (lf 34637770743823) (lf 13959299084) (lf 34637770743823) (lf 34637770743823)) (lf 1728663) (lf 1007731) (lf 116560715481146))) (node (node (node (lf 1812045835) (lf 927851479636181056) (lf 1812045835) (lf 1812045835)) (node (lf 855787295844221098) (lf 9002803831672416895012) (lf 855787295844221098) (lf 855787295844221098)) (lf 15638241445) (lf 3408193)) (node (node (lf 1026913085091496068) (lf 1098994319367241776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 9003074050948594499626) (lf 44535120437257) (lf 44535120437257)) (lf 132507057823917) (lf 13087637548)) (node (node (lf 33538393350187) (lf 747687700647411724) (lf 33538393350187) (lf 33538393350187)) (node (lf 1071970524325265550) (lf 130855037943876) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9224480056519836713138) (lf 1080980471888609364)) (node (node (lf 11879678120) (lf 12349194254) (lf 11879678120) (lf 11879678120)) (lf 16711885013) (lf 2089087) (lf 139651399532616)))) (node (node (node (node (lf 1597579) (lf 7822257249148155150376) (lf 1597579) (lf 1597579)) (node (lf 7852154901) (lf 6567833605142233874452) (lf 7852154901) (lf 7852154901)) (lf 761933) (lf 3227913)) (node (node (lf 12013707411) (lf 1144024264971386952) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148527) (lf 6567806593440074252326) (lf 34638576148527) (lf 34638576148527)) (lf 9076870068535266164902) (lf 3375457)) (node (node (lf 57727112241161) (lf 1099008065611399276) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 8707908134668730171440) (lf 1663051) (lf 1663051)) (lf 140203907735783) (lf 136352529055790)) (node (node (lf 103915728511147) (lf 846770192460890124) (lf 103915728511147) (lf 103915728511147)) (lf 131955422757064) (lf 8523800691) (lf 102266124582956))) (node (node (node (lf 13221568645) (lf 109955995140142) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669479) (lf 114359142055956) (lf 135802102669479) (lf 135802102669479)) (lf 1892581) (lf 3227941)) (node (node (lf 153937533648916) (lf 116008409006092) (lf 153937533648916) (lf 153937533648916)) (node (lf 1614019) (lf 127554489745446) (lf 1614019) (lf 1614019)) (lf 136905372803273) (lf 3342697)) (node (node (lf 128104984289445) (lf 6494019600652427411464) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886871749) (lf 130853829984306) (lf 130305886871749) (lf 130305886871749)) (lf 62129856913457) (lf 1080971125435793466)) (node (node (lf 34637904994347) (lf 936846584397053964) (lf 34637904994347) (lf 34637904994347)) (lf 9003002017000365523092) (lf 136905775456441) (lf 16107044910))) (node (node (node (lf 13356032135) (lf 1144014369366474806) (lf 13356032135) (lf 13356032135)) (node (lf 67623924949035) (lf 7231889378995314442276) (lf 67623924949035) (lf 67623924949035)) (lf 7852597349) (lf 3309873)) (node (node (lf 1351843) (lf 950356289404665892) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 1062950678538584106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943819) (lf 3219847)) (node (node (lf 90068884532266470469812234) (lf 130851011411976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967755) (lf 130854501072956) (lf 131405666967755) (lf 131405666967755)) (lf 132506789224625) (lf 1080973874818842696)) (node (node (lf 61027123585063) (lf 15838576652) (lf 61027123585063) (lf 61027123585063)) (lf 1108004269683425430) (lf 17114816755) (lf 13422362688))) (node (node (node (lf 13624270987) (lf 113256140750912) (lf 13624270987) (lf 13624270987)) (node (lf 1548349) (lf 12349374500) (lf 1548349) (lf 1548349)) (lf 16443547845) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 14161428530) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 7231925414389403238448) (lf 110514274869385) (lf 110514274869385)) (lf 1080994218402152620) (lf 1335360)) (node (node (lf 24741897609229) (lf 846766893925957644) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 130855843250256) (lf 62127843434573) (lf 62127843434573)) (lf 7852679253) (lf 131954482479200)) (node (node (lf 131953275011240) (lf 130851414065166) (lf 131953275011240) (lf 131953275011240)) (lf 761883) (lf 14093884494345342271550) (lf 136353133035596))))) (node (node (node (node (node (lf 90119) (lf 14227865684) (lf 90119) (lf 90119)) (node (lf 133603213631667) (lf 8707601874500905631764) (lf 133603213631667) (lf 133603213631667)) (lf 1810635) (lf 140204511772862)) (node (node (lf 9887797121270128132100) (lf 131948912312384) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 532541) (lf 104464611000356) (lf 532541) (lf 532541)) (lf 7047274535) (lf 3342661)) (node (node (lf 819747502366670982) (lf 1507423) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107668906181) (lf 97868346441776) (lf 128107668906181) (lf 128107668906181)) (lf 1957999) (lf 1597536)) (node (node (lf 33538393350181) (lf 1062939679260966924) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 134155988795496) (lf 62127843418185) (lf 62127843418185)) (lf 136905641320661) (lf 1144050657881211000))) (node (node (node (lf 1409359877) (lf 8855355984270085161004) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 96766955749396) (lf 1499191) (lf 1499191)) (lf 778319) (lf 3244301)) (node (node (lf 14295408787) (lf 8855392031758801862734) (lf 14295408787) (lf 14295408787)) (node (lf 12819325111) (lf 96768163708966) (lf 12819325111) (lf 12819325111)) (lf 108807456308923179341512744) (lf 3514795)) (node (node (lf 97318121824421) (lf 792708304429219848) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 1062950679075455026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762366017742) (lf 918841538581725238)) (node (node (lf 103915728511141) (lf 1098971775351734284) (lf 103915728511141) (lf 103915728511141)) (lf 1728659) (lf 16712130791) (lf 11543511084))) (node (node (node (lf 1105927) (lf 954876376337989678) (lf 1105927) (lf 1105927)) (node (lf 9076626847213796245654) (lf 134150351650836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1925351) (lf 3227943)) (node (node (lf 1810581) (lf 14161477644) (lf 1810581) (lf 1810581)) (node (lf 97926681079912863791333380) (lf 828759099868315690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9150666052579048063144) (lf 3162479)) (node (node (lf 128105521225897) (lf 8560090965708674318344) (lf 128105521225897) (lf 128105521225897)) (node (lf 8707854109071898132676) (lf 13960151120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129454063665) (lf 113262784528448)) (node (node (lf 61026184060967) (lf 1507340) (lf 61026184060967) (lf 61026184060967)) (lf 103367511432038938879508502) (lf 1121531563521933496) (lf 116560447045686))) (node (node (node (lf 109960357789828) (lf 1080966172667019322) (lf 109960357789828) (lf 109960357789828)) (node (lf 105016045559987) (lf 93469494558756) (lf 105016045559987) (lf 105016045559987)) (lf 7315693605) (lf 3506485)) (node (node (lf 3020234789) (lf 1098994318696153126) (lf 3020234789) (lf 3020234789)) (node (lf 15503843527) (lf 104465013653546) (lf 15503843527) (lf 15503843527)) (lf 7584194637) (lf 3506557)) (node (node (lf 837764100167843978) (lf 765693303332175884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113813078204559) (lf 129755123646526) (lf 113813078204559) (lf 113813078204559)) (lf 1990771) (lf 1117004870861127756)) (node (node (lf 35737416622121) (lf 7231862345302922264590) (lf 35737416622121) (lf 35737416622121)) (lf 729173) (lf 1144052310303654074) (lf 16643981376)))) (node (node (node (node (lf 1204357) (lf 16107044960) (lf 1204357) (lf 1204357)) (node (lf 1089973376418857106) (lf 8560036929110215540756) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2056395) (lf 3195139)) (node (node (lf 1171471) (lf 7600977402648716738632) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 114360215797796) (lf 1564735) (lf 1564735)) (lf 15638257863) (lf 3424597)) (node (node (lf 1035927981061849222) (lf 14161526846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 103365904662576) (lf 119311039013001) (lf 119311039013001)) (lf 69826438094895) (lf 94561087356963)) (node (node (lf 59927477755949) (lf 792724797103849484) (lf 59927477755949) (lf 59927477755949)) (lf 132505178595533) (lf 136355885498580) (lf 11274813480))) (node (node (node (lf 2483134469) (lf 100062001020974) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957927) (lf 103364025614356) (lf 101717107957927) (lf 101717107957927)) (lf 1585320401457315920) (lf 3293455)) (node (node (lf 450583) (lf 9150666041026793046100) (lf 450583) (lf 450583)) (node (lf 139650796044470) (lf 8707664934791293583398) (lf 139650796044470) (lf 139650796044470)) (lf 136905372803303) (lf 3228003)) (node (node (lf 101716705222823) (lf 8707529810309797806088) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535388872717) (lf 104465550524466) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262788341966) (lf 1116999922186387510)) (node (node (lf 846773498580123812) (lf 846773490995822604) (lf 846773498580123812) (lf 846773498580123812)) (lf 102762089264516544363790356) (lf 17114783927) (lf 12214255662))) (node (node (node (lf 9597689991) (lf 1144030862041055278) (lf 9597689991) (lf 9597689991)) (node (lf 136351858475176) (lf 7674593222366639472676) (lf 136351858475176) (lf 136351858475176)) (lf 1925315) (lf 3195179)) (node (node (lf 1564823) (lf 134154579509260) (lf 1564823) (lf 1564823)) (node (lf 125908377215173) (lf 8707655929791062081578) (lf 125908377215173) (lf 125908377215173)) (lf 7315742763) (lf 3252619)) (node (node (lf 8560118009301034123400) (lf 8560136001704948105224) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1062970472097464516) (lf 15973417070) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192107185) (lf 131954482479168)) (node (node (lf 34637770743847) (lf 12751192076) (lf 34637770743847) (lf 34637770743847)) (lf 1777815) (lf 1121530463204868280) (lf 139650191573046))) (node (node (node (lf 109962438189188) (lf 1116994970223116346) (lf 109962438189188) (lf 109962438189188)) (node (lf 138001394393259) (lf 7674638258362913259556) (lf 138001394393259) (lf 138001394393259)) (lf 15906709733) (lf 3244351)) (node (node (lf 774711505958748292) (lf 950357389721616432) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 114360618450986) (lf 1646665) (lf 1646665)) (lf 110016382146554406048989228) (lf 3441023)) (node (node (lf 1053944578863022218) (lf 1044916484389896204) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 936862535504150670) (lf 127556503011396) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443662515) (lf 1117005970372755534)) (node (node (lf 11216124826914795126824) (lf 93468018163726) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8120901705) (lf 1711434935858593852) (lf 13422559304)))) (node (node (node (node (lf 1597575) (lf 139654620758136) (lf 1597575) (lf 1597575)) (node (lf 7852236851) (lf 8560054943508725055508) (lf 7852236851) (lf 7852236851)) (lf 794717) (lf 3350935)) (node (node (lf 1204243) (lf 8855365006862502707272) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 130852890460196) (lf 35738356211759) (lf 35738356211759)) (lf 16040911015) (lf 3359067)) (node (node (lf 57727112241189) (lf 1062977069569114216) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 107763951239216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110621361578709332567638062) (lf 113262784528430)) (node (node (lf 59926403915789) (lf 792726996127137804) (lf 59926403915789) (lf 59926403915789)) (lf 114912791199944) (lf 8523817079) (lf 139649252048936))) (node (node (node (lf 4630814725) (lf 954865381221548078) (lf 4630814725) (lf 4630814725)) (node (lf 105015777091735) (lf 8707745989688981749780) (lf 105015777091735) (lf 105015777091735)) (lf 843843) (lf 3293467)) (node (node (lf 1499287) (lf 116007603634184) (lf 1499287) (lf 1499287)) (node (lf 175926223028272) (lf 103365233573926) (lf 175926223028272) (lf 175926223028272)) (lf 136905372803301) (lf 3211625)) (node (node (lf 128104447402121) (lf 6567788562548890320904) (lf 128104447402121) (lf 128104447402121)) (node (lf 59929625468941) (lf 8707908135768241799218) (lf 59929625468941) (lf 59929625468941)) (lf 62129856946257) (lf 927848738104918074)) (node (node (lf 1062952877763674276) (lf 1062946276330831884) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9003002018649834406084) (lf 1693419988264583256) (lf 13690830894))) (node (node (node (lf 11208351879) (lf 837769592691966006) (lf 11208351879) (lf 11208351879)) (node (lf 1531963) (lf 6567806592340562624548) (lf 1531963) (lf 1531963)) (lf 8929278100447367282850) (lf 3178801)) (node (node (lf 319523) (lf 950367283447365652) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 8560090984400371990570) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726091) (lf 3449251)) (node (node (lf 90067113590792198824411146) (lf 127552476479496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 114361826410556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057856721) (lf 918844280247222307)) (node (node (lf 61027123585067) (lf 1062977062656868364) (lf 61027123585067) (lf 61027123585067)) (lf 2023623) (lf 1007723) (lf 12483035194))) (node (node (node (lf 2885787659) (lf 109957605818432) (lf 2885787659) (lf 2885787659)) (node (lf 1126004373065261234) (lf 96768029491236) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16443613413) (lf 3440961)) (node (node (lf 1026915284114751620) (lf 14161412144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 129753781469226) (lf 57729259970569) (lf 57729259970569)) (lf 132507057627309) (lf 1597486)) (node (node (lf 26941055131661) (lf 765702099425329164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 134153572876356) (lf 1712209) (lf 1712209)) (lf 2007157) (lf 1117009268907638868)) (node (node (lf 131953275011240) (lf 103363622961166) (lf 131953275011240) (lf 131953275011240)) (lf 16711885001) (lf 14093884496544902529118) (lf 113263388508236)))) (node (node (node (node (lf 1597587) (lf 954855485616947240) (lf 1597587) (lf 1597587)) (node (lf 4093943829) (lf 7674638249566820237332) (lf 4093943829) (lf 4093943829)) (lf 14832804045) (lf 3293449)) (node (node (lf 12013723795) (lf 927853679867445324) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705591) (lf 8707628905994274553894) (lf 69823216705591) (lf 69823216705591)) (lf 1908841) (lf 3408225)) (node (node (lf 26940786647049) (lf 15839420524) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 127555160834096) (lf 13893214411) (lf 13893214411)) (lf 132507192058063) (lf 139651063988270)) (node (node (lf 130304007577771) (lf 855777391849848844) (lf 130304007577771) (lf 130304007577771)) (lf 696403) (lf 8523800679) (lf 11543248940))) (node (node (node (lf 11074183301) (lf 112155286831150) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841255) (lf 8707908119275567382548) (lf 105015642841255) (lf 105015642841255)) (lf 1925349) (lf 3309861)) (node (node (lf 153937533648904) (lf 116009482878988) (lf 153937533648904) (lf 153937533648904)) (node (lf 1630403) (lf 9003074048749571244070) (lf 1630403) (lf 1630403)) (lf 136905372803241) (lf 3178861)) (node (node (lf 101716168319113) (lf 8707628889501600137224) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510062301381) (lf 134152364916786) (lf 121510062301381) (lf 121510062301381)) (lf 62129856716849) (lf 1116999922454822970)) (node (node (lf 26941189349391) (lf 1044932977064558604) (lf 26941189349391) (lf 26941189349391)) (lf 974937) (lf 136905641238713) (lf 16643981358))) (node (node (node (lf 1122313) (lf 954863183003811894) (lf 1122313) (lf 1122313)) (node (lf 94902964506261946789871642) (lf 7674611236765148987428) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7047258181) (lf 3326257)) (node (node (lf 1368227) (lf 950357388916310052) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 12349423658) (lf 5302198343) (lf 5302198343)) (lf 16040943787) (lf 3375485)) (node (node (lf 90068884532267569981440010) (lf 134149546344456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858300559) (lf 134153036005436) (lf 114912858300559) (lf 114912858300559)) (lf 1085498367919587536) (lf 1117002671837872200)) (node (node (lf 61026049777679) (lf 15972810764) (lf 61026049777679) (lf 61026049777679)) (lf 1777753) (lf 17114816747) (lf 13825065024))) (node (node (node (lf 13624500363) (lf 1080977167783411776) (lf 13624500363) (lf 13624500363)) (node (lf 4362575931) (lf 8560136017098110894116) (lf 4362575931) (lf 4362575931)) (lf 16443547813) (lf 3178821)) (node (node (lf 88859811120685952419553314) (lf 129756533555308) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035271) (lf 7674647272159237783600) (lf 128107132035271) (lf 128107132035271)) (lf 8855504637150434525356) (lf 1597504)) (node (node (lf 59926403964965) (lf 855774093314916364) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 134154378182736) (lf 53331750412361) (lf 53331750412361)) (lf 8121131093) (lf 136352529055840)) (node (node (lf 1466419) (lf 134149948997646) (lf 1466419) (lf 1466419)) (lf 1007691) (lf 140204578889919) (lf 139651667968076))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131955623329876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837769598262853778) (lf 90169885884436) (lf 837769598262853778) (lf 837769598262853778)) (lf 2056413) (lf 140204511707326)) (node (node (lf 1207006484530044938) (lf 136347495694400) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 499757) (lf 8560172045895129923620) (lf 499757) (lf 499757)) (lf 7449927719) (lf 3359055)) (node (node (lf 1035927981128999074) (lf 12617146428) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119310502109321) (lf 1062950678941237296) (lf 119310502109321) (lf 119310502109321)) (lf 69826572574799) (lf 16107724912)) (node (node (lf 26941055082509) (lf 1098968476816801804) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 130857722298476) (lf 62128917192781) (lf 62128917192781)) (lf 136905641205973) (lf 94569274638376))) (node (node (node (lf 2483101701) (lf 8855392013067104190508) (lf 2483101701) (lf 2483101701)) (node (lf 34638307680295) (lf 97866467393556) (lf 34638307680295) (lf 34638307680295)) (lf 1040479) (lf 3293453)) (node (node (lf 14295408773) (lf 9371900865823608832078) (lf 14295408773) (lf 14295408773)) (node (lf 140200551866551) (lf 7231925408891845099558) (lf 140200551866551) (lf 140200551866551)) (lf 108807751456828358694338600) (lf 3539297)) (node (node (lf 101716168335525) (lf 1062924286097981448) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 12349489202) (lf 1679437) (lf 1679437)) (lf 1144046262788374758) (lf 927848737836482614)) (node (node (lf 130304007577765) (lf 11408850956) (lf 130304007577765) (lf 130304007577765)) (lf 1744981) (lf 16712130743) (lf 131952938975276))) (node (node (node (lf 1006706695) (lf 116554675683374) (lf 1006706695) (lf 1006706695)) (node (lf 9076653868811560468630) (lf 6272640672762163413028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990887) (lf 3309863)) (node (node (lf 1810621) (lf 116011227922444) (lf 1810621) (lf 1810621)) (node (lf 97926681115941660810297348) (lf 6936768498711723900970) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8855486620552901755048) (lf 3342703)) (node (node (lf 128104984289417) (lf 8707664918298619166728) (lf 128104984289417) (lf 128104984289417)) (node (lf 990906280989769924) (lf 15570763880) (lf 990906280989769924) (lf 990906280989769924)) (lf 13577312605488510795824) (lf 116559171977280)) (node (node (lf 34637904994319) (lf 1062952873400696844) (lf 34637904994319) (lf 34637904994319)) (lf 1777875) (lf 1121531563521802424) (lf 12214599734))) (node (node (node (lf 900812293645844612) (lf 1144016568389730362) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105016045559979) (lf 6567833613938326896676) (lf 105016045559979) (lf 105016045559979)) (lf 7852564549) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 11140751398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 8707746001783609655338) (lf 13893165191) (lf 13893165191)) (lf 7584194605) (lf 3359103)) (node (node (lf 1053944578930204834) (lf 792714901499052044) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405532717199) (lf 130854635290686) (lf 131405532717199) (lf 131405532717199)) (lf 7852679219) (lf 1144026468625399884)) (node (node (lf 62126769446959) (lf 7674584203072756809742) (lf 62126769446959) (lf 62126769446959)) (lf 6510288969) (lf 7852630077) (lf 17046683712)))) (node (node (node (node (lf 1597573) (lf 16643981408) (lf 1597573) (lf 1597573)) (node (lf 8929061901273685835922) (lf 8707610881700160389140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 137453719142602) (lf 3227907)) (node (node (lf 1215997189164187654) (lf 918844281589432392) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 35738356244535) (lf 127554355527716) (lf 35738356244535) (lf 35738356244535)) (lf 15638257831) (lf 3490133)) (node (node (lf 1384489) (lf 1062965523690389572) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 8707718983484380266544) (lf 128107132035209) (lf 128107132035209)) (lf 110621361578709332567834702) (lf 94562496659500)) (node (node (lf 59926672416781) (lf 882796790993436684) (lf 59926672416781) (lf 59926672416781)) (lf 132505178595529) (lf 1117027414004498644) (lf 113260972589096))) (node (node (node (lf 4630618117) (lf 102258876825646) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957911) (lf 8707718968091217477652) (lf 101717107957911) (lf 101717107957911)) (lf 843877) (lf 3326223)) (node (node (lf 1237139) (lf 9372026969911710318676) (lf 1237139) (lf 1237139)) (node (lf 1441187619047702576) (lf 97867675353126) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 132506789404841) (lf 3309923)) (node (node (lf 97318121824393) (lf 81372987424776) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162573) (lf 8707746006181656166450) (lf 59928820162573) (lf 59928820162573)) (lf 1144045712696983758) (lf 102265520652346)) (node (node (lf 8707709976289488486564) (lf 855780690384781324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 102762974726248130400632852) (lf 16577781943) (lf 12482723886))) (node (node (node (lf 10134560903) (lf 136347495694382) (lf 10134560903) (lf 10134560903)) (node (lf 16644513974) (lf 8560036937906308562980) (lf 16644513974) (lf 16644513974)) (lf 1990851) (lf 3244331)) (node (node (lf 1564815) (lf 1728524) (lf 1564815) (lf 1564815)) (node (lf 125908377247941) (lf 9002803834970951778346) (lf 125908377247941) (lf 125908377247941)) (lf 7449960491) (lf 3375481)) (node (node (lf 1400875) (lf 103363220307976) (lf 1400875) (lf 1400875)) (node (lf 1062970472298815684) (lf 16376070260) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 132507192074449) (lf 136350381572160)) (node (node (lf 25841409253391) (lf 1062957271447273484) (lf 25841409253391) (lf 25841409253391)) (lf 1728711) (lf 2056315) (lf 12482773050))) (node (node (node (lf 1138699) (lf 1144016568389992506) (lf 1138699) (lf 1138699)) (node (lf 138001528610987) (lf 8560081973902582349860) (lf 138001528610987) (lf 138001528610987)) (lf 16443580645) (lf 3350935)) (node (node (lf 1026915284316102818) (lf 116010826203184) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259986953) (lf 8707908131370195288106) (lf 57729259986953) (lf 57729259986953)) (lf 132507057873069) (lf 3473791)) (node (node (lf 1417261) (lf 1062930883167813644) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656526) (lf 9003074065242245660740) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16577880243) (lf 1144027568137027662)) (node (node (lf 11216124835161333661736) (lf 96766553096206) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 991321) (lf 14020074998952721350716) (lf 131954818023496)))) (node (node (node (node (lf 1204363) (lf 954855485616799784) (lf 1204363) (lf 1204363)) (node (lf 3422855189) (lf 8707628896098669903892) (lf 3422855189) (lf 3422855189)) (lf 6241820749) (lf 3178761)) (node (node (lf 3422724115) (lf 954873078608461896) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956087) (lf 134151425392676) (lf 69823350956087) (lf 69823350956087)) (lf 16577781927) (lf 3490139)) (node (node (lf 26940786663433) (lf 1099005866588143720) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 9002947953457562779696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 110621361578709332299202606) (lf 116561319460910)) (node (node (lf 59927477723149) (lf 801734195516096524) (lf 59927477723149) (lf 59927477723149)) (lf 131955422773452) (lf 8121147495) (lf 11543101484))) (node (node (node (lf 10000343173) (lf 102261024309294) (lf 10000343173) (lf 10000343173)) (node (lf 135802505339063) (lf 107762072190996) (lf 135802505339063) (lf 135802505339063)) (lf 876611) (lf 3178789)) (node (node (lf 12282159239) (lf 1062965519663857672) (lf 12282159239) (lf 12282159239)) (node (lf 175926223011888) (lf 104464745218086) (lf 175926223011888) (lf 175926223011888)) (lf 132506789388457) (lf 3228009)) (node (node (lf 101716705222821) (lf 6936723444023752441864) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912724082885) (lf 127555295051826) (lf 114912724082885) (lf 114912724082885)) (lf 62129856946225) (lf 954870335869190202)) (node (node (lf 1062952877965025444) (lf 1098975073886666764) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 8117540287063797563540) (lf 1693419988130267224) (lf 14227767342))) (node (node (node (lf 13355835527) (lf 954863182198341686) (lf 13355835527) (lf 13355835527)) (node (lf 34638576115755) (lf 6936741473815424745508) (lf 34638576115755) (lf 34638576115755)) (lf 1876069) (lf 3211569)) (node (node (lf 352291) (lf 1062965520469164052) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 8707664936990316838954) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726059) (lf 3506553)) (node (node (lf 90068884532267570048622626) (lf 9003074032256896827400) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100949364644900102929432590) (lf 127555966140476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057856689) (lf 954873085252239432)) (node (node (lf 61026049810447) (lf 15570108428) (lf 61026049810447) (lf 61026049810447)) (lf 1630359) (lf 1007675) (lf 136351925076026))) (node (node (node (lf 2885804043) (lf 1080973869248479296) (lf 2885804043) (lf 2885804043)) (node (lf 1126004373065261226) (lf 8707664933691781955620) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 15906676933) (lf 3506497)) (node (node (lf 1368103) (lf 950367285460631602) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 130853293113386) (lf 57729796874249) (lf 57729796874249)) (lf 130307497500845) (lf 13087719478)) (node (node (lf 59926672416811) (lf 792723697592205324) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 127557308317776) (lf 44535523156041) (lf 44535523156041)) (lf 8121131123) (lf 1144030864524427348)) (node (node (lf 16107577516) (lf 114358739402766) (lf 16107577516) (lf 16107577516)) (lf 761931) (lf 14093884496544902398014) (lf 13690994764)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822320299542938452008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852236837) (lf 8560081965106489327636) (lf 7852236837) (lf 7852236837)) (lf 1810645) (lf 3326217)) (node (node (lf 945853788350218387) (lf 8855365009061525962828) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 69823216705583) (lf 93469628776486) (lf 69823216705583) (lf 69823216705583)) (lf 66528037642313) (lf 3440993)) (node (node (lf 57727649128485) (lf 15973638254) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 9003074054247129382960) (lf 15772262603) (lf 15772262603)) (lf 140203907735759) (lf 837769597188259894)) (node (node (lf 103915460059301) (lf 882798990016725004) (lf 103915460059301) (lf 103915460059301)) (lf 1745107) (lf 8523800631) (lf 109962706092076))) (node (node (node (lf 13221666949) (lf 6442975278) (lf 13221666949) (lf 13221666949)) (node (lf 105015642841239) (lf 127553281785876) (lf 105015642841239) (lf 105015642841239)) (lf 1990885) (lf 3326245)) (node (node (lf 153937533632520) (lf 116009617113100) (lf 153937533632520) (lf 153937533632520)) (node (lf 1663171) (lf 129753513033766) (lf 1663171) (lf 1663171)) (lf 132506789159081) (lf 3244397)) (node (node (lf 128105521160357) (lf 93467615510536) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323589) (lf 12617973820) (lf 130306155323589) (lf 130306155323589)) (lf 62129722695761) (lf 1144016570873266234)) (node (node (lf 61026184060971) (lf 1062947375842476044) (lf 61026184060971) (lf 61026184060971)) (lf 729111) (lf 136905641107641) (lf 17046683694))) (node (node (node (lf 4899282953) (lf 1144014369366736950) (lf 4899282953) (lf 4899282953)) (node (lf 94905178124558541550665770) (lf 8560054952304818077732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7047258149) (lf 3375413)) (node (node (lf 1400995) (lf 1098994318561935396) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 8707709972986590625834) (lf 13893181639) (lf 13893181639)) (lf 16846250155) (lf 3391869)) (node (node (lf 102815948431499) (lf 738668406630367244) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858267791) (lf 114361960628286) (lf 114912858267791) (lf 114912858267791)) (lf 1085498367919587504) (lf 1144024269602144328)) (node (node (lf 1450033) (lf 16375513100) (lf 1450033) (lf 1450033)) (lf 6510288981) (lf 17114816699) (lf 14227767360))) (node (node (node (lf 111062084075659) (lf 116554675683392) (lf 111062084075659) (lf 111062084075659)) (node (lf 35738222026797) (lf 8707709969688055742500) (lf 35738222026797) (lf 35738222026797)) (lf 15369543845) (lf 3195205)) (node (node (lf 88859811084653856798556166) (lf 134152767570003) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 8560090987698906873904) (lf 114912455614601) (lf 114912455614601)) (lf 1080994218401956012) (lf 13423370312)) (node (node (lf 33538124898317) (lf 882795691481792524) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434569) (lf 9003074085033454960744) (lf 62127843434569) (lf 62127843434569)) (lf 991349) (lf 139651063988320)) (node (node (lf 3959873587) (lf 6272631656766815633428) (lf 3959873587) (lf 3959873587)) (lf 1007643) (lf 140204578824383) (lf 116562057658446))))) (node (node (node (node (node (lf 1106053) (lf 136353669906516) (lf 1106053) (lf 1106053)) (node (lf 1089973376620322978) (lf 6494001592850987663380) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1728715) (lf 140204243271870)) (node (node (lf 9887797121270128132100) (lf 139646433230912) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12685107373) (lf 107763145932836) (lf 12685107373) (lf 12685107373)) (lf 16040927463) (lf 3457359)) (node (node (lf 1035920284480454790) (lf 14161510460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 12349472816) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574767) (lf 16644595832)) (node (node (lf 59926672416805) (lf 11006148620) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192777) (lf 134156257230956) (lf 62128917192777) (lf 62128917192777)) (lf 1117027414004498644) (lf 11274666024))) (node (node (node (lf 4630585349) (lf 1080958476085887020) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 1062950677062189076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12986944728738600517712) (lf 3326221)) (node (node (lf 116558232961156) (lf 1080977167783559246) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325179) (lf 7674647266661679644710) (lf 17114325179) (lf 17114325179)) (lf 108807751488355205487591464) (lf 3162467)) (node (node (lf 92919941079177) (lf 9126903816) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 103366038880306) (lf 59928551710733) (lf 59928551710733)) (lf 1080995317913796814) (lf 954870335600754742)) (node (node (lf 130304812916909) (lf 801737494051029004) (lf 130304812916909) (lf 130304812916909)) (lf 64327135043605) (lf 17114783987) (lf 136350985551916))) (node (node (node (lf 2617319431) (lf 1080980466318344238) (lf 2617319431) (lf 2617319431)) (node (lf 136901614297257) (lf 6936723459416915230756) (lf 136901614297257) (lf 136901614297257)) (lf 1892547) (lf 3326247)) (node (node (lf 14765490324) (lf 116011630624780) (lf 14765490324) (lf 14765490324)) (node (lf 97926681115943859833552900) (lf 7231916403891613597738) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9150634525732254580904) (lf 3457393)) (node (node (lf 128105521160329) (lf 97865662087176) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062963875027697860) (lf 1099008063799459948) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507192107241) (lf 116561319460928)) (node (node (lf 61027123601455) (lf 12616957964) (lf 61027123601455) (lf 61027123601455)) (lf 1777863) (lf 9187586568371679461560) (lf 131953610063926))) (node (node (node (lf 900812293645844612) (lf 954865382027067450) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103916399648939) (lf 6936768495413189017636) (lf 103916399648939) (lf 103916399648939)) (lf 7852564517) (lf 3359035)) (node (node (lf 95119098552453) (lf 11140849702) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503777927) (lf 8781532978078582079530) (lf 15503777927) (lf 15503777927)) (lf 62129722466349) (lf 3383707)) (node (node (lf 1053936882281627786) (lf 882786895388639244) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 134153170223166) (lf 131405532684431) (lf 131405532684431)) (lf 16577896691) (lf 954876383787122766)) (node (node (lf 35737416605737) (lf 90169483231246) (lf 35737416605737) (lf 35737416605737)) (lf 8120967257) (lf 1711434936395595836) (lf 112163608428616)))) (node (node (node (node (lf 1138823) (lf 17046683744) (lf 1138823) (lf 1138823)) (node (lf 4094058533) (lf 91269397528596) (lf 4094058533) (lf 4094058533)) (lf 6510321749) (lf 3252619)) (node (node (lf 9961593105863866925062) (lf 8855355999663247949896) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35738356244527) (lf 9003074047650059616292) (lf 35738356244527) (lf 35738356244527)) (lf 16577847527) (lf 3424599)) (node (node (lf 26940786663461) (lf 1098994320709419076) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 104465416306736) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 110621361578709332567834670) (lf 100066497314862)) (node (node (lf 33538124849165) (lf 1062940778772611084) (lf 33538124849165) (lf 33538124849165)) (lf 132505178579145) (lf 134706416615636) (lf 11275075624))) (node (node (node (lf 2483200005) (lf 900822184887795758) (lf 2483200005) (lf 2483200005)) (node (lf 135802102669491) (lf 104463537258516) (lf 135802102669491) (lf 135802102669491)) (lf 876645) (lf 3408153)) (node (node (lf 12282159251) (lf 1117024657037197408) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 12349390886) (lf 175926223028284) (lf 175926223028284)) (lf 136904835915945) (lf 3342691)) (node (node (lf 128104984289447) (lf 6936714436824497684488) (lf 128104984289447) (lf 128104984289447)) (node (lf 59929625468997) (lf 8560226096787239862322) (lf 59929625468997) (lf 59929625468997)) (lf 1974385) (lf 900827140340645946)) (node (node (lf 1062946280693907620) (lf 882802288551657484) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 134704738771141) (lf 2039929) (lf 524334))) (node (node (node (lf 11208302727) (lf 139646433230894) (lf 11208302727) (lf 11208302727)) (node (lf 136351858475176) (lf 91270471270436) (lf 136351858475176) (lf 136351858475176)) (lf 1990819) (lf 3309867)) (node (node (lf 12751913102) (lf 950349691261059092) (lf 12751913102) (lf 12751913102)) (node (lf 117111747289221) (lf 96768432144426) (lf 117111747289221) (lf 117111747289221)) (lf 16040960235) (lf 3408249)) (node (node (lf 25841543503883) (lf 104462731952136) (lf 25841543503883) (lf 25841543503883)) (node (lf 1695823) (lf 104466221613116) (lf 1695823) (lf 1695823)) (lf 132507192074417) (lf 136352529055808)) (node (node (lf 61026049810471) (lf 13153894412) (lf 61026049810471) (lf 61026049810471)) (lf 2023635) (lf 1040507) (lf 109963645616186))) (node (node (node (lf 1006739467) (lf 9372026955618059157562) (lf 1006739467) (lf 1006739467)) (node (lf 138001260109995) (lf 8707655926492527198244) (lf 138001260109995) (lf 138001260109995)) (lf 15638241477) (lf 3375425)) (node (node (lf 8412490009117514285188) (lf 950367285326413872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 127554758180906) (lf 57729796874309) (lf 57729796874309)) (lf 130307900154029) (lf 11544059948)) (node (node (lf 26941055131685) (lf 9932275724) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071971074416623758) (lf 129755526299716) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16846315699) (lf 116561319559252)) (node (node (lf 132503030833321) (lf 97866064740366) (lf 132503030833321) (lf 132503030833321)) (lf 14564368585) (lf 1711431637323710524) (lf 136352864600136)))) (node (node (node (node (lf 1335435) (lf 1144006672784932904) (lf 1335435) (lf 1335435)) (node (lf 7852154917) (lf 93468420816916) (lf 7852154917) (lf 7852154917)) (lf 761941) (lf 3211529)) (node (node (lf 1812127763) (lf 1080973869248675912) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956079) (lf 6494019617145101828134) (lf 69823350956079) (lf 69823350956079)) (lf 15503777959) (lf 3318163)) (node (node (lf 57727649128487) (lf 15570985064) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 114361021104176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203907735787) (lf 13087014958)) (node (node (lf 97318390292645) (lf 101166478606348) (lf 97318390292645) (lf 97318390292645)) (lf 131955422773448) (lf 8121147447) (lf 100067101294636))) (node (node (node (lf 11074084997) (lf 1080966172666970158) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 8560226080294565445652) (lf 101717107859607) (lf 101717107859607)) (lf 106994141370981130044981282) (lf 3195173)) (node (node (lf 153933104447496) (lf 1098994316682887176) (lf 153933104447496) (lf 153933104447496)) (node (lf 565315) (lf 107763280150566) (lf 565315) (lf 565315)) (lf 128108474212521) (lf 3309929)) (node (node (lf 97318121808009) (lf 91268592222216) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 129754318340146) (lf 130306155323595) (lf 130306155323595)) (lf 62129856913489) (lf 107214866743354)) (node (node (lf 26941189349415) (lf 11811553292) (lf 26941189349415) (lf 26941189349415)) (lf 9003002018649834406036) (lf 136905775554745) (lf 786478))) (node (node (node (lf 11208417415) (lf 100062001102902) (lf 11208417415) (lf 11208417415)) (node (lf 32439015923739) (lf 7010528450110397169700) (lf 32439015923739) (lf 32439015923739)) (lf 7315726437) (lf 3244337)) (node (node (lf 417827) (lf 14161182740) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 97867943788586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846282987) (lf 3187075)) (node (node (lf 90068884478223274941366282) (lf 129751499767816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644899552838074382) (lf 129754989428796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507057660081) (lf 109964249792584)) (node (node (lf 34637770711055) (lf 1099008059235991564) (lf 34637770711055) (lf 34637770711055)) (lf 2023575) (lf 8523833403) (lf 139650460008506))) (node (node (node (lf 11476787339) (lf 112156629106752) (lf 11476787339) (lf 11476787339)) (node (lf 1126004372998078634) (lf 97867541135396) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15906676901) (lf 3522881)) (node (node (lf 30239724216359) (lf 1062965522482430002) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 134151828045866) (lf 128106595147973) (lf 128106595147973)) (lf 1080994218402152652) (lf 13087752250)) (node (node (lf 33538124898341) (lf 801730896981164044) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 129756331606096) (lf 53331750412365) (lf 53331750412365)) (lf 66528306159701) (lf 1144030866671910996)) (node (node (lf 16107577512) (lf 129751902421006) (lf 16107577512) (lf 16107577512)) (lf 1007709) (lf 14093884496544365527102) (lf 131955086458956)))) (node (node (node (node (lf 1089541) (lf 9371900844932887904296) (lf 1089541) (lf 1089541)) (node (lf 7852040213) (lf 8707655917696434176020) (lf 7852040213) (lf 7852040213)) (lf 1810637) (lf 3178765)) (node (node (lf 1220629) (lf 1080976068271931468) (lf 1220629) (lf 1220629)) (node (lf 69823216672815) (lf 6567833615037838524454) (lf 69823216672815) (lf 69823216672815)) (lf 108807751488355205487820872) (lf 3473761)) (node (node (lf 57727112224777) (lf 16376291444) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 129754184122416) (lf 13758980235) (lf 13758980235)) (lf 140203773485263) (lf 100066497396790)) (node (node (lf 130303739125925) (lf 1044928579017981964) (lf 130303739125925) (lf 130303739125925)) (lf 1728707) (lf 16712130803) (lf 112161729380396))) (node (node (node (lf 13221798021) (lf 109957605818414) (lf 13221798021) (lf 13221798021)) (node (lf 105015642742935) (lf 129752305074196) (lf 105015642742935) (lf 105015642742935)) (lf 1876163) (lf 3162407)) (node (node (lf 1270046982567772170) (lf 116010288283660) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1613893) (lf 134151559610406) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 3309933)) (node (node (lf 128104447385737) (lf 8707655911099364409352) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960662733) (lf 12752191550) (lf 130306960662733) (lf 130306960662733)) (lf 62129722695729) (lf 109964249595968)) (node (node (lf 34637904994343) (lf 11945787404) (lf 34637904994343) (lf 34637904994343)) (lf 974919) (lf 136904835801273) (lf 102266795671606))) (node (node (node (lf 9740205152082650513412) (lf 954865381221597242) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 94905178124558541550665754) (lf 8707628904894762926116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852630117) (lf 3391797)) (node (node (lf 1466531) (lf 14161313828) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 103365502009386) (lf 15503794375) (lf 15503794375)) (lf 15772246187) (lf 3416479)) (node (node (lf 129205167038635) (lf 9529573388) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967695) (lf 127556100358206) (lf 131405666967695) (lf 131405666967695)) (lf 1085498367650955440) (lf 112163273048140)) (node (node (lf 35737416622125) (lf 81373390077966) (lf 35737416622125) (lf 35737416622125)) (lf 5973385289) (lf 16846315707) (lf 786496))) (node (node (node (lf 1206988890263601156) (lf 1080980466318344256) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362575931) (lf 103365099356196) (lf 4362575931) (lf 4362575931)) (lf 1892455) (lf 3227973)) (node (node (lf 88859811120682653817520134) (lf 1507411) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 8707664940288851722288) (lf 128107132035269) (lf 128107132035269)) (lf 1067481769849749676) (lf 13691805772)) (node (node (lf 59927477723179) (lf 936838887815544844) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 129757942218856) (lf 62128917192783) (lf 62128917192783)) (lf 8121131093) (lf 1117024662070427760)) (node (node (lf 7717969971) (lf 6493992585651732906004) (lf 7717969971) (lf 7717969971)) (lf 104576584825608356753915930) (lf 140204310388927) (lf 13825212494))))))
set_option maxRecDepth 524288 in
private def p20651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59e06e81668417037c105420d81be0832104c0df0411081606f8204840f037c1034b8d81be2e3265ec2a31941309e06d8c26869b065c1a64cbb814202e265cc2df07b132de00880a6996b1b342d94bd581422f52659c2dd07b132c61d388f0995f1a143714cad88e2131207bc0f7156510a6210842899570f9c36e85e899530bf403440b7990602da318c6310da619cc1574c93884a175c64946e58dce109437285f498f7175c212829b0b3a17d22e5c2a90b950eae1cd83aa97ab15fc3174611800a1a5c3084bb581ba2ed2346c2dd18f51a16351868c877b1b9c34240bd81ba2f5205bc0bd077a02da2b8c5c10ae23112653c0b9190219ca1d9c39d076518fe1ce863e99331a94364c67705691b1e36486c6976f16ac5db8c748567078c14b82b28dbb16cc64c86dc994b2e5464b8ca398a219c25dbc5dd054a2edc6504c91992216ca62bc42518ad328605980ce993f0c6c2064c9b8b9e326a64ec27f0baa326e2be8c4699331b7c3674c978baa15f46334c95873615ec1d64ba9854a2ea2649c5930522315a61fcc3f0561324625486ce988f10841f38413188d2f161ce8bc48cd31b7c33446cd98ba1b32647c5a70b52114a5e1c57d172519e61ce8bc28cef19e433b46ed8afe16ca343c6ed0d921a1a646c57d0b652ede5db827499170e842064c89891a1312643c3a3073a029a10ec21d14ed19963698664990b02e4641c69d19031b4c3184c7f89c62e1a63ec5a30b3e114a62ac29518aa316a61fcc3f0dc931ee28e836898f30d7c2934c778bb617642294571874217642b84c758bba0a9c30446898b021a221dbc39d076d0ece16483b298e711ac27c4c71873a0eca350c6a30d4131be04c820480d702c417083d880d301a4003806a988b12cc6224c07890e11ac6034c6d83ca0aca635c5d504fe17a2634c5170a32114a625c2831895319e14085e88c5f0f8c1cd862e98cb2e44631c2af0d421a8c33a4c61850630f262fc69918bb1b9c3724c5b884a167414a85f498b30fe42f44c578bea315637286e70cde0aba629cba30bd1314636f86dc8d130f8c1cd840f01421a22627c1fd0441313634686a30dc617a2625c5e917462e42345c6d30d1531261cd83dd0d130eb45d28b908c5f0eb405c86890dbe18ba623c5e908522e8e5d186dc988b168425584530bb6145c3004c43873a161426b845298831a8435186d4987f1b9c3374c3d8b9e17a261dc3f10b89039601980e48c7f106c16483b48c2b017c31f86d70c29125624b849507b1308626d8524975317742e5c5ab0c05092e06d8497175108e606d824b04720f6424b8c208497036c082824b0b46172a602c479180930e623584fa986f0c942754c3588e613fa619c3f307b130c626a8164985f112427c4c2d8aaa11ac246812f09851b0606f86c09857133c0d94c29899a075403a8156984f12340978bec984b121c2924c2380ea07340ab45c787e612fc2e34c2180b2041a60fc07702cd0b1e15b8331058d307632786258d2e189403f4c1b8c9218d2340c6970d0130665f28634982f037c21e8208982b069c23985890b1e16f420e83b5081a2fdc26984fe98270b8400e4c1180e6021a607c2b7074e0b12606c0df00220822605c06f00fd30261f783d8980f151c2624c05876216425d4c0590211172e24b83d88b8700f45d443c98b860f242e546b58d961ad2601c4cf09f13006175832517a1188636c862097ff19343078bb08c17182c0024bfd88ee13e25fdc4dd08192fe615b8465074e0b1a5c7c0d9171d2fde1a08339081903c606c847101e12fd623b8bf381b203c216cc2b905b12fc602c83d897df121c2614bb389960354039833117652fb6029810697d7188436c865497d311ec076c0d901d92ece5d9815697cf2f2c27546c181322efa309c6130d812f9636b863e97c701cc1988bb302b12f8606c803f08fa03c2321c45f056e00b41988581058d183e30786428d5f10dc30986ae86cf0d9420642e9857601541b3849105d10556265815497bf13dc5eec4d109a610325edc63f0dae194a0aec01502ba082a5ecc56b0b11054e039817302a52f5e320864b8db2192a1a6c12301b22f5c077843908760d325ebc0070012041c221816697ab13540b340f381b203ca5e9c6490c3d2f4615c803f08fa0b525e7c2b9007e11f416b4bcd81b211c407646498dae19221a6c107001e059a1a3c34d08060d1a5e5c08717931afc5e3c6970c492f161f78bc3883a0eda5e0c6230cff1b2c33f4bbf8ad6082a5dec0730302021a075c0d901d52eee06c803f08fa03ba5dcc6bd0c731b2c31c46ab8c1e1aac21b4bb780ee2ed626d8166976713ac280c6490dae1aea27ec4fd087614025d8c0d50092073407e4baf8b02201a5d6c047090603f25d5c07b081929161e280790819231603b84d502d50c0e06980d101aa291217bc30305ee0f622f0c4db0a4d177e46283d8862f17842ef845286230c5c1e3831097530ae41d8847905b12e9e06c847d01e5135e26c84d708192e9634d84a98dbe1a22253c4a9085a129a5d1c6df0d352e8616e831b07120daa1b7c2dd06dd2e7e2ee8604973b17742b7820a8a57136c0b545298a56110c2944b9b82ce137426f840c973302b40674b9788da13025cac27b055d089e0fe822697270fb42d94b9188420f742078428971f00ec0794b8d813208225c5c0d101c9) (ReplayFast.packedGroup 6 0xe14445488d86f20df4446488b86fe0e1c445489386ee0e044494d7f899e13da6bec30708de00e416b4d7b88d611cc2e04d7987ca0dec2134d7787ca0eb2680c5d71a0135d64d58a6703262c226b9c1b502c935c601c846f060e0b526b7c4d508ee067c27d4d6d833e35726b5cd6b161629cc0c789b69ad735ac53f8185138d35ae0c18189130d2aa628e83930ac1250e17582c29267250c08f81131265250e5548111128535a63bd849d0ead259e01780330056259a6b3c9c702f22b7a547ca61151e05d45384d65842e290a6b1ca73130e06345484d6189b6059253ac13701d5294e5298d6115fe05bc53a4d6182ea05ec5324a5395aa2b040c38a5292ef35844bb816f134d35860bc817314c9357e4ca8ac1030a294a6aec47701d933762498cdc9ab734a45c54d598c0a181c2d48c769aaf10442134d5588220e142134d538ac20d7c2ae4d5180760ee26a7c03b007e0ed26a6c41d18e1352e2b58d4988e616226a3c58908f20ed26a2c40504e918fe1f7863e9a87134c1914d41991e181a69fc5d50bd134f62518d3b8d2a18f2679ccf3058534e6251805f114b186c35b484b86be0e52056c0b1015914264528509109534de27185d50bd534d61ba8b528c1b0b6c306462f814218ba699c323081934c62be85d50502311a36ec4130db90ffe1ff86e2989b31341cd4d2f936a05e45664d298c72188a345c3e3082e1604668868b0dc2319a331c663189d1b762be86dc82ef34a46978177158a063c4c94d2f82de06140c1899882ef05dc0bc89aa9a5334a4533897502fa2942694cd2912e6062452a4d2d82de061c0c18adc9a5705dc0bd8b089a5305cc0b889789a4f05bc0c289a2996f001c65b4d258076343e23d80f298bf002400a80a68917343c05c430998be109a17dc30905f60f62244c48b09120f62691c40f0735346e0fe87c4843b0e241a242139a36084c10e8b268427084c10b8a7e9a372a5468d8b5a8dcb1b942134d21815602e265ac413085132462bf841519210eae16083aa884b15f42e78cb50849347e2d98c41084d2e4e1f68b92971b15b45c64d1d8012059a317c4170c5d346e1078b3a9a33057c2294d1787c234562bd84171921198e3428662989f0a0462746dd8dba325a689c64b0ca92e4e209857d172610a2688c61309d51b9637286989a1f320434e8b908c5f02ac2c0862e8bf3141c2fc4d0d80ee00725fec4d517f9342e15e840c9a130afc1a24d07881e109a682c58118cd340e2438c769a030a746634cff98ee180225bc4df00f6059a258c4b1096e114a5c9cc411725319e2ea8c6699fb1a4434082c284e717741394cfb883e031a67ccbc1058533de25f85c899eb107c2064cf38d0618f2678cb13074e288a677c4bb0791147e290851f08a526ee23a82d48dab08544dd460d8c1a1b525cbc46d172e33b6222858899d711e41684ce98d4210a2673c5690b1133962ee860899c70b741b44ce188f20b5a66fc2d708ea0d2266ec0530215336e2d085c899b316843004cd788fa0b6266ac2dd07293246648839a99a3105c0508cd099a716942e442cb87de16141658c7099a316041cd4ccf8b560aa43044ccd8096018a665c2a70bba180a664c0a10c5d331e28385f6995702e41e085b28be70fec2f94c4b8b9e164c2f94c4980ee2ed2621c59308490d9626b836506451a3e250868f0d650b4e01c82d2974b11cc27c4687974a0ea21aac3550d0e17da056c0ad003930c62c98c238b9e10925f1c47905a9164604582db06a9162e2c8843d0b152ece22e8b8a975b02b404e4ba78926042a5cdc4d70a4d1b9e30886908dbf00fc5d346d9807a0b5236bc3370819001600286228da718ec368cbc701111b2e01a803907691b1605a805180a20f62166c2cd18e11b0e2c18c428d7311845f146ad882632aa354c41318951a9e06e8b9a8d47103c624468d83022eca2fac38d0d19039623480e48857037461842c781a6308a0aec461058d005e00b815c884304645d6415381aa054a0aac0d502a903e606980f8875b108421540fd81a603f207dc0d301f5055e06a815682b303540ac415b81aa056a161c2b705850b1615b82c487370e6c1d643a987360ea2212c4250be917de21285f68be710942f9435788460d5a1aac42306a90d4e211835287ff1a8c1ff460d8d461832002c6cb0009186636586188d1f1b64347460b8db2182a33ec6d90cf918de36c863687871b4c1e146978da61b42330c6d30cc1197e36f865e8c671b9c31946678dce199a336c66d0d891a5633686b88d0719b434140bf8d2e02fa315c6970c55186e34b861a886f1b5c21b46938dae1b0a314c6d70c5110de35384368d231ab421b468f8d5210da1ffc69507fd18ce34983fe87871a3c1e1460d8d220f0a05fc633017d00163068004998b120c07fc0d301fd330e1f484278842109a660c56b013608b410443b387de106c1d945f9884a17e25c9c597172531be06f8c6e97f300c45fc4c2981aa30a260fc0dd183d2fb606d8bec918b03744624bbf81be2efa65fc4930bc12e7606f8b9c8a57037429542d185720b4216bc2b905ad02761d1809c81df0364077410981b60422085c0db0215058e06e8162820f036c083410581b60412081c0db02050ee61ce83b8876b0e741da4323857a0c8a169c2b905a50b5615c82d482d703740b5416581ba05920b4c0dd02d1)) (q (ReplayFast.packedGroup 6 0x163a751c4f306953a86279838f06913a7e1438cfa9d3b0e8c0534e9b88f6163a74cc5cf050631524bcc18d12f13a5e2d185c89d2b11cc2c74e7f8b9e17aa43dc6a1196921d673f887b10e939fe1c38e7e9d270fa465a4c9587ce3252747c31f00f90c762798349068e0c7403d81b3036207bc5f0427d84fa3a3a685c39f1a153a460be8ace9d1f077c1584e8d882617aa745c09f1ca50e5e1a5834706360e5a744ca63152206044c347db86f61f6a743c47906950db618d836c992b103c64a4e85849a0a0c59e4ba38baa104c65a8ba30bd5326664c8cb4859f0b3c1da46c1967a2d240bf8ada876718fc36083b29d07128c1618e818cfa1aca64bc413192d322e18d838919c500f62058349071e102c01e80c68403114c18b8c8a813b080404e487b870e21ea73fc37f10e139f617183d88b5316a43014e7b881e02842bf8e0490f70dec43d4839870220e273cc47505b109760758be1014a0ee201ec34b007a09725f1c38707592f6e0f58bdb01f10ede1da8be3076d33a667486749cef00ec0754e7586c21032739c0df01b60912738c1151b6939be06f80dd04e139b601d8e0e9a13077415a468588ea11cc63843a98d421a1421383a906e63422561c4e1132e06040c68ac2989b105c6264cdf99be0d12735c4170af631aa734cbc909d5399e1f38cb49ccb105c6354e6383ca0ac21fdc4f306910fd61fd83f50bd1347e1f38d1e9cc3173c62b4e5f8a3a0a92672c5ad19710a962d582a519c9397623a82d09827304c1894e5b883231aa72ccb2b145e08545414e578c1e188a72ac2830bcd394e14380c698270aec6094e5198a2179a727c0c10cf1393631086169c97328c3674c4d81423132724c5cf0baa2192723cbab0d4d391621080470c29390e20280c6889f01ec20644418882113c2c44a43952a290c10a8b3a9c83004408080b5177e0912676c43919d938fe21f844d0b1138f608582e309260dc2714c4391c5138ee21f8447098138e60cd84fc99af00fc66b4e378a92180271ac03b17e538ce21d843d0bc538c604c820a9c5f040c0828057092938b618086cb05a901ee03d816a85c30b846044e2b81b203740d544d388ea134c27b4e29888613da713c03b014d38962ea8c4c9c4715a42f14e21887611242c44e1f87d6352270ec5690bc610ec6734e1b8096018270cc1a509f9385e22281069c2b16ac303489588e611d41dc43eb887a112427b43e187c20fac44a4d5786ee355a709c47701e5384627482850bcd383e23d8bf2884b164c2124dff883a2f165e28dfe9c1b10742064e0b883a351e6a3867898cf2e8c6334e098a5a157a372c29d0dc9381e276845295532aa42ae4e0587ce10a434e8697190232aa66ac31319aa0c422d9c5970b651a1e1c082c10d0e109a701c47b0b11380620e86a69bff2f441dc4c9387021fb213dc27b1925328e62885e9850615f42f442ad855a324665185e6882b32441e0841497ab328c1584415882a2f526fec0a3014a00726fdc4e30bcd12d625684b518ed37e65378cd1159537de0b4843b01e537d615d839f07b134ce00a83a31a6537ce09e82ff008137c65a08b490662270a547ca8f1be2061c0b78af09be32c740bd8acc958f26d41d389648ddb1bb40c6817315c91bb65888181158d16d61f086ec86f30e141bc87fe8b6316c41dd85b49b0f16ac2d3820899230fb40508c90875710541d54bb983262ee269bc1171b0d34ae20c8d3686cb100c1b246a98b021aa22f7c4d50bdd22760b9889c911f222c447488d86fe2232668c16f1a55097623c825c98b7173c62d4a75806e29d20b1c07702c5310e1f18cd081cb0344072415d805a0572304c56d08921114293856f0c1118162eb8291188516a62d485a718ee31a43024c09873a30221a9c37b05b60d4a6f7c39d083a37b6206836580f20d926f0c2b9089a10fc20e8de09bd709fc69b4de987d20f8c3b74c4d8b0231326f3c3f11a99379620f8dde9bc715ec5c14de18b1231c26efc2b9057a0d2a6eec13701dd35a66b48778938335cc0d64997935227040ba89969bb70fc46ecc41d0769375e1f883b48bdf066c27d44d18eca1d74160877687fb35fc27b84d10c0109761d882d684b709741fe825a8bcf179c1fb85ee9bab058c0b280091ba936160248d848843034c2104dd5887603ba6e9c48d02093746238813f006e03ba6e5c1331b95373e30d863a9b1b05cc6c641f98aaa07e26e6c49302111a36230868c9b97123402781089b9301cc6e3c4cb02ad371624981049b87014c0814dc1899213aa6dfc04f020d36f602781029b77013c6dcc48d020d36de312863a9b6b011c6d04db3825a36c60278493020d07460e8807502ad36be02380fe9b5b0bd425140fb8c6a2f9407d4dab899a055a6d4c5391b4f12042514da58092076c6d04d838006360a6d1c60f01f9368624280fc9b3f13bc2294d9d80ee14aa683c3dd1a0d366e2518d998d2a191a6cbc49317d9019e1f980669b2b00b41618bc10101364e0128b8a9b230164029836a9b1f13540cd8c1e9773118c6c58bb909d534f62408d3c9b1b01cc6894d3d88ba34f46c54c79899e124c2a48c789b1700ac5c54d13899a06f40f58d1302ad361e0248d869b1307ac5f580829b0f120c6c2c1c103d6360e5ed80fc9b0310b421884ea913b01cc0db81569127142c2fb488f9126223c1bd889c9117) (q (ReplayFast.packedGroup 6 0x12a42e78413188617a43b3876b07e23d4a389c7431eae1dac3b483e9196a1a9433b8eed0e261cca776c5dd1a16107473d87668e273bb43894f578ed23d5c61187329eaf1d0c00c8013172a1c9405982a91eab02440674e6598a23992354c5cf0d5135d609f8d7489170284055848a9ea716947a8c0b31be91456427828f10d9144e28984310a293d3e0d18be89c0f13c47034f4d8cda1942299c4c90a6534165ee8c72981f11641798c0e98f7065c6ee4b758276383a375c4cb11391b2e2098b751a091abe04f8d208ccb069471744df8b02137a242c0d3090a1aba2cec1e5187d089e63d86eb0cca0a6c2ce82268d8b1b1436580609e97169425d82470b913d260318148844f02ac1134f4787e219e27a2c5cf04fe0a4461fcc3f0bed3d0e1548e149a9f353c687479d8f3e0e043ce4f41826636ea1cdc41707353cfe2d184ab0b913ab60138eac8cc71604050866318850f7e1f885c887370f7c1cd4d038b423b8468186029e7b08c46e24f3b806a029a671c38d19c532560508c9484bb2fa412e4c839906348279cc46b0a8e13e279bc263040d18ae267854b174913ee267854b09f5056e03a81d506a218ac0ad462d8902128c3588be5039e1082299c533090a0d4404785110cda18b2273c11909cd366e008820a89cf120c179802708c23ae421084e71b353cd60b680ea981f00c46074f3382da1b7a07fc0470906046407f4f3182da00dc0754f2f82da29d2796c04d00c13cae0978c889e53050c793c5bb04a13c9613482889873155461c4f2389063662790c14104a1377601b8ddc9e3f00e44dd4f1d889211cc2c7841d17b907e60a181f89e3711242c74f19826a0f2278bc32b0fcd3c5674084a69e27112427f4f11971e343c2c78eb5075e353a785c2691af315bc1054d5187c6313267bc3f30b4a091c67b45f9807e3542056c0ad07b10d5628583548ae316842b845f38b2617e21a9cd790a161a641de8c5d0be60d4a25fc4bf1e15308e2d08cca89b30f04611432389b20c8a787c439090e163c2e04f0d87e632ca785c3f3062935161af852884e311ec71a82711a8a15ac5f08eb49d5b116c7564f098bba0a9c13a4ed3890a13340e78ed2858f2f943248bb108620b1a783c1430989366607e8d9909413c16774855a9e072d6456f81cf15653c0613f8ee484fb0a3c13e40b7816e10a2655c57d19553bfe18f80909dfb132c03980871df72f4c0ab4ef98742082a77bc1e50f75299e2be8a669deb01e40484ef39782021a778c2f31b2933461988d94986706045284baf975e29f62bf87dc910315f42c0888094cf16043b948ab8afa160445545b58b2616d2261c4c5098616946194a5594aa34b46688ac494ab299c53e817514a93bbe2a78ee89c5f04e45e64db99d8e1e1a663c54d1dd130660128daf18322e2a64cc26b1c8d092e09a824a9217068c53a487b806a050470d4239847238ba412c2670415202623181931b15201e27484e31049201643d86e2900704bc6dc47dd87ea1f723fec90b1c5e2ad23dac5cf198d0fd61fa88090f6a200c14182970fa3104c3e143f58f6a0a0c1fa880503ca200c1f48c9887eb200c20983f50b42332c3da87d1051e09fc3e1c3e918c610a21fac8071006399c352867707ea1f4477687b487eb201c4018e670d3a1a5c34d8c510d320ef41f38eef0f8632f4152808b0a0614743fe8c8d07ea0efc1ab4eef9726200a776c27f051e0aba775c059020d3ba662285d919b12e5620983e919d22e52773c5970db93b960f2828f05610ede36583b69dc711ac1e44cfd856e33f25ffcbff058d3b862d086069dbf12345f641d189960742168c2ff05a104261e58237021108e611b82388497068c076415980e6132c0ac41098496042402b83d89b0b12140878d8483f3069c0fc4edd833e374276dc00f0012018276cc5351b813b5e2998dc09b9f009c6e7805e8c57023c315864e9dab191c3288ed381fa000c0ab4ed18a3a323c67f4e25882e3892767c22904093b3651482151649346e088811b1545335666a83988437346c3e942119d9a083e1078a05042229da107c21b041e2892766ca7f145608545934ecb929a0bcc5a84ec987e60e62763c7b903d21eba762c011002a02426e7cdcf01c93b0e5fa81b101d52dd637186a11a0d2c5e5ba8b1b0a6e2c5a5bac53b0a722dd2760c56b040d0fee20f831b07160fea75fc0451d7b008402f4ebb88ae120c17a853d09453ae622d8421058619f43204eb7828201824bcc07702d5060e0c189789d6b163c6eb85889bef06741338169041600546fb4d75806e03c2368c4eb0da21afa500c11d1b15259e02481c101f9063e4b3818f12c200c44be418f805200b450041839d6a063c0c181851389063e75a89b3031e35d275ac1910326061c4d549799d6a25e44ba81951ae925e60c589789d6b29bc4c1818914f9059626e81649c6715a4719858e9d670e741d0858e8bf30a5c2fc4c6d852631b2758cba90b5605ac26e860082d3002c0048267033a05a4224820a9d5f008422b83311d5b0bcc1614eab833e384a754c205040e0044222810a972b0a345ca4d2389aa307a36ec3e70db91b363668c5a859b16141f882cc89bf0f7469143e187ce0f82269c33909a50eae1ef83aa80f7137c03d4cab87da32aa35cc0d50d7137ae20c8dea9d4f0b8c1b84c678826319c65a4ea58ad6) (ReplayFast.packedGroup 6 0x847224dd79d6617026eac41b193d36ee1f883d89b5711c409c84c49acb04a46cb4b8f88ee06a45c74d41969e35945934c698bb2176c6348d409acb095456f4a479cda359249aca4712692f561f88bd50b0a17025eac46f08da31c22f5cbd50bd5366624a87248093012424181c11b31291e5238ab09ad333745594d6597c211ec75a4a47823e291a6abc3a31df10b4623782d085a70c041694d4d839207aa5f5cbeb03d5345e46a8919074e243268ac53509920cc42754d0b880e0e742008cd7179e0bfc1a44c4d822e3132683c1251e7933d608b8e57189933c60ce8cf099e7003c2954cf184ca3582661c5e5123d306e60d8dc69947115c2754c9d824e36fa64bc431113910d621a81568a1f1334631853909021944336850e990b3074631c1bd1b5531661d0839d1d35313e3418627011103c609e80f0989b120c4b34c4b807239e2623c45d0226120c2514c2b88d6154c2624c21838639c2584c04f1d6d1d7e179875e958b152c26785269587011402f49c5825a36ea4d5c3c5081906560b889c482fb05f40ca899302fe26aa0cac19503022b120bec9b3159605f458449979586265c0b98ad893072b0c582497392e606140c6817314bd25ce4b9898302de26824b9c175030e25ca5fec4731d652fc621c843b0a492f8e1ce8e0c97af2afc5c1811912b52dd61c0880c96d31f9c1c287ea95cf031420645ff87a617fc1b449d193a2273c5b4832d16dd2b1e1788f1686c70f341b1840c93a327445bb832b13b12746194833113a11ae656d8b4116921ae44e14a0198861f7247ec31b083e0d22449c525184230aa3dac401018d1df603989c68ef71dbc6ce415581f22f5c0aa4779899a073c6da8bd702ad1dbe136840c8a6701240ed806f0a6508ee11d8ea88edb1edc0f2880a8ed72b1c4d7430988260f9c1848c4a8ed30bcc16247678aa2212a084c3d702111d7e0138eb88e2b00cc38a4757833a37523aac18514010d5620883548d73060435c46f782ea1bda3a4c19f17f91d0e2678f388e6f08a479b4365880e0d92395c03716e90b3620d82cc87530f741d4444f89b6113a01ec4050079051e0a38df28d73132c35c472987ca2f8a392c10b00ae2fc238dc1331b7d1c6621c84450b4612bc1efc3df0b1d1c5e508817912c90b6620f841d05b11c562348cf301c91c4e2318b8a8def06ec03a8dc68de3020c6948808810700ac19680828d9b085410c8a94859f106c167460d99e22c822dac949022229e22cbc43b1e3510b66b28a0488470ddc40043f5947e085459b43e188c6364a1cfcb8b085a259a1a9c2970f6902a6054839f06a61cda1cfc353073e0fb4389874907ea1ca42cb83e108461dbc0508d1488470ae420e83b91a1615cc2ee85b30d9a1df21f0c7290156165c2d783ed08460ae4226843f013e162468b876f07c209342be8757191a23f430643f58032004c343435381521bdc2da839f0b5e37841f783f50e120e7c389859308261bcc1a986fc8b6b1bc43ee839f082616d2378c3f50e1116d61f384290d3a1a5c2da43f587ea0f5c66543f5854e00640098f54873f1c0c1cf83f50e0d1b962d08c7487eb1bfc05486f70e26308c38486fb06ee1044661869918ba0fd435487dc87eb0fc47a98c5b0de90e7e38386e50df60fa465a86990d36317425483f50dea316c1cf870887eb02cc3928c4307e91b9605486f68dc3106c6eb439f8bba0af41cf8cf48d0f024465e465d8b260f9c2eb86e48b2315ec3bb427d8af61dc2054c6fb04fa02a438182b90baa09fc62385730af61f741f0c3ef1a9902a605486fb0ef61c4c13e86e10ee62e4434c8c5d07c21e0c2eb829111261c621f0c0a90df61dec5ca85910e5509f6054827d0df61c4c34386f107c21dec3b9837f0d950f86226843f01521bec13e86870b0e38ec1f08d691bc61dba1f0c71301521bec13e86870de20dfc1f0827f0826109c34d86a518a219dc635857b0cb91bc63ac877f0ef21dc41bd8d070af6399434d468781521c4c34387590efe1de41bd85d5082635dc651869a8d0f02a438986870ef61d6c1bf8d770baa09fc209869b18a237ac2f5876309c2106c6ef46878152175413f8e3b0afa38fc5c18c471ad10eb654889d902f22bca13ec6fb04fa1d5c0548c9d0eb509f6381827d0e2602a41f28d570d36314464b870684fb1bfc381871306f60f9437d86870de20eb4352867704fa1bca370c3ef1bc11a1e20f82b9057a3a8a330c2a919410d561ee8686815302a437d42db97a6371a054c44d0152094c22585e304fe342c20e82db0efa1ddc3308c6485b71c4c054844d04a6112c2f18d0b083a107c13f85d50dc21dbc3af8c550e523d4c1f9875705b60b041ba87170522175412987130572112c00c84470a160d54296816b1e8a06ec57346e185221134129844b0bc6342c20e8de904fe318c65a4661851e1c6a1a1c2b9057a107c1a145918552006400980b31ea902a638980a90baa1cca054c0a90ede37a42d08b95196a1c9c34c80b31ea20aa41de83f31c2a1d54067850306f6164232ecee50e2902a62d083f11bea02a47a88743013e0ae415e839f1bce107420685730b9a197439483e9190a32d232ec27f051a313c0fe865d0cc2199c3708c5904bd1d0e15c8dd88e670f8c1418c4c8e4b0fc42d28df48e271c4c3b687430ed20fa465a869918ba316c392869b18a2)))) (q (q (ReplayFast.packedGroup 6 0xac60e18ab2846b22344488383113502c642e880b046a2d4c20a84bf05ba1f7c058876d0a2a2c2c5a781f719ee0ac4066866f13e60dbc1b58c5d064201ec290852515be124c7b74415882a1fd225fc0b107ad10561c18b6884870e0c3fa4235873202c448383d7016608d42d28ec9196508d61eb839905ba12fc3b6851505622d3c3378c5d0a42090c2f98b3d046a302445484150ff5090e121886a8a43213c41a8605109912fe43b8861107a221c68086e918a234aa1ebc2ab169e14543e78ef7107902c640583d701621fd45a983830fbe2da43b682dd16162cf40fb8141097d02c61eb85a1120e0e647648cb30166032c06480b087af3dc4106c2a9169e1f7c3e9828f0f6d02c65a780cf1dea27cc5cc83d701621484301810b0bb22acc10681d71e262c9a42ec80b072a2d4c1bc87f48f9f21b442e8299109d1e263e7805d0f111ec63d8805d0f0d093e1278b3c9eeb094459e489991520b0444c4f7380d225343f5805d0f1d3dc61268b3c9edf07345594edb9b662aca335c1b7037606f43354eb980f61032272c4fd09ca2d5a6bfc39916a532165ab8e5d16a12fee03d8bfa985f13f40b68d6f08ee2b7c6bf8073190a2d62413cbd318c5208629f84571e451396272882709c62082501c43d185d137626e85e289d3280c75c816f1db507d60b681f489cb1394274889e8d0b1a147ae4d518b9e35427b6c115149d3c4e112882a9e2310f47894f058f1601743ec4829853a20a213ac31704e93bde14e829f10a535a61b083d8915f35d44a648ad8b2a0a3c4294837906e1f1a335cb591ad227ca2e9cb03042a29ca2e8c8af11591656146829310690a862e985d1054216542d885e70cd6115c35541e38f6e078c3c74ec7852e0a443d64d1983c63b1a13acd1904e900f6279803c902320443f14c19822230622c6c4390b19370622b8dc0983705ec60d476988b61da2378c06f0de1020e0c9808282130f440844ebb82323aea748c5dd1d2137ce0128df29c2b0cc470a475588ba1d5260ac5190a2e147405484528c2b008430a440f97fa30521d4c40f075118b608c862c9cfb05fc7824c99850e3262041c06f0105145677b851498ab11ec78848b19c0e06ca457c28d05261eb22d6c5ad1cf90d761ae83d885770aec15e8c548a0f327c5cd4243915e141c45840b5816a04041214f6b9d32203a362c39d0d893da67628b989ecf0a3c3de4f658a3a3362284c5a50a1109062d283f1073a3d7c1204f638b4a091c61d4ca798ae0abc1e083bb194d3d861ce868517bd3d7e12282470471151627185449ebb2f7427c4f5b852e1eea283c5d70a0d3d662d1859f1c0d3d5e14b82950f553d5614b87b69ea3077c3db4cef848e33ba77bc2971ded14262848cbc8f7f0a5414887be9dd70f6424a8eea9def0a4441a4a4188d63caa2ceca39148214ec51145078a0e0a5c2ce4d9f89ea367a408cef710213d163dd81df0f4d3ce63ea828f0f753cde0ca8b0a854f0a9c5cf4ef59dea181a665cccb054e3bd61eb80ce9d230a9c13b4c5398a632d2423c445108d398663b8cd8906f0a3441b48ad8f7e0a3c3d541e983d21e3a41bc293106d228e0f287aa908f1124293484385ea29ba2a2c3850a8918c63188d208bd7079427185ea8a17164c14b8e608a130d8c1ec45058a12141445185071085142628488ac8a0b142c282884698d316846bd83fc8b5331a42d4416582ca33626fcc27f0fa11dde3bb87750039357e1548c690b9533a614887d0988331042d94c5586e202a21fbc29507d20abc62a83f719d1353e3508e9286c701541e6840d06c63bd2580c94d14fe047c5aa40b787d202da46ecd4f1649236e10f8b00919f233c46d821911b9353e53c8217169925de4bb8d5e93af275c10c89bc9a7305cc0c08aff04322c72696c02514df011c2418d3894ab06545858e91136d06560ca8adf031226920c8c191156a06e454e4191836e06fc571417f85760af41b480a882e329540c8817f02e2062c52f417f94de05fc528419194aa34b40c88df88b1b1114255858c95bb34740774acd8b76131a4ccc0091c1d056e266815a832b05cc0b889c682fb05f44cc8acd02e60652566c99915ba06244d04999831606340ba89989407280c4ff4a61806e384a4b9c97314c1268e508818d12c5265e56689a3031a2bc24b6c96d02e6060450f496d92ca05d44b64983932e260a638cd4f18e130ce0b781851349309679b8a729503133c2a38c2494c32a045308193186529864ba817b132526164c2817314c1280e75c81751405306e0398c1b10113b367668a789e6f2b3c0bc89b69e372c7c0c989b69e2f261c539817314c523b60c688ec9df32d34776ca29043e29e2772cb0715b605cc4e14edb82f6287a75cca151422061c4fe4ea982e625ba751c1dd1ac6061c0c289d88123012c76d80909cf3102c2fe837095c3177413b4a8192e629bc56581791365295e4df8a7702f22b5a378c1930de125ee5408ae114ae06044bd4ae1832605ec4cd4a8193922a040bc8ae09ce337b40674e658ad61cda722c3cf09ae31f2139c2a704e538ee025835f1c1937062988dc09c2b118401682c29c1b01dc0484df588ee06946ee833d1be9185e30b8621010137d60d28bcf177604e418a4df388ba047c5c54de9808e044402f4de3899a073c0ab4de18232073c6ef477980e604440bc87789bbf) (ReplayFast.packedGroup 6 0x4fc17d82c10aae3862160c1a505810bee09f894d138e00b403882eb16ae11841988e150d021a0c35b86270c3a02240b6818115be0d3455982c105f62d5408c84831d7e128c4f9853118922d6217dc559027207ca160c2bf1c5e0c4209fc94d138e00b403882eb14fe11a409f8b570642050c5a9855709ca0c841608b551be618d431d8649178e302c4f987671b1e2d6456f80cd099a2d3c0e9815685830c84483807f0c4618e46c9810d02222acc59e8c2d091a04242dc82fa82870cac6ca413f94fe253401683311c2a064c38a8683160204443138ab31816309c4f94071938e01c45858143027e2d445e880391ae229fc6b58b5500561d5431d8bc71816072666689f2827f050c0388b0b138e04fc20a82c1006e0724158c16d1c25072601b852f07062d4c2a9854916aa2d6427e861f178e192432c81c913e6012c032810d024e0ac40f541c988ee30a40e48adf03d6067c08680ee89fb120401b802d181627cc0258065021a049c55981c300fe360c0f54383805a0e0c27e86230c3e19fc324850d16aa116c17782c28a1b151c76e8b59098f2b7c0398c6285831054297813f138e00b40a180711616241c53f8d6b08d2084c31d863d0c6e2f1c34a8655181613f44f98b530aa615241c98b5516b20d6c08e8da9011207ac6c682c1038e2b7c3ee88c5169e10743b7421394fe03943aa810d021e2d5459e8ab308d6372c24684c7045616ec1094415827e271c0a18071161610546b78adf032a35fc039802d09fa0dac30f8b550c920f946318b58882b271c0168b0b14fe35ac20a863b178e35fc27ec383011110560728755021a043c5aa8ab308d6322209fc9c7028601c420a8b5309fa14342978b5708c22c2c0c6802d072604fc4f98c0b0c4e184c68a8b590a9a146c5aa8c9d01ed04fe01b804b1aa604fc032450d938e01c40da8b5706622c2c0c6879e89fb10546bf44bf824e36c21f2c48707c910564e38b57066211840388b0b031a00b40a180bf01122d6431186390cfe38541778b55090e35d44e38b0b16ae063453f80e5021a043c6df8ab287cb04fc65643d78aa615245aa83c316b10e164e38021161629fc6b5811b08d2356c044414380e22c2c4e3894d00d6050c1c28b530732154c2a4852f16aa2d641e18b511cba11d420e86d9018d0f0e0908d8d15be1354179845b1b521acc35b86370c361d5475f8a7f13e6067c60f4385938e241c5638b5117a2397423a8d6b083a1b643ce8e531c863ae40d542d1870a0f5a0a1c9c7129a00840388b0b00d6241c5ab818d082a050c5a9839307862d445e88a7f036a046c1f0863b178e302c03f89f300da01cc6a98adf1c020b421e1c06b129a10540c68021057e0cc423087e701123b2c3138b550c26153468a8b588287271c5858b57031a0cb43ce87e7036a0bc40a1407180e201a40a08b3c86d70bbc1b540bf81122f2476b4071938e12fc03880bf16ad0dae19582ed88b6365205fc94d0aae2d4c2aa8b5505ea152c5ac852f120e1f9c195836b16a210745e889bb14fe2c040048d3d02da05e43538ade80e314bc4a684fd16a615642a88b5900e20d3c1c9409788ae0cc4778407189922d542408457129a01ac48289090a422d445e88a7f1602064c1f08bb91a7a18d431d863d08220c9c6bb83e505da1a4c34a86990d3a143428884a10b26173c32e83c30c66025c03880be8a431324240845700420cc41798eaf0ea619ec3408cfd0d261adc286849f0b26104c2ba8d1e89fb0cb43f3832d0a5e008417a82f116aa2d442a78bd116b229fc264819308c61b42272c16d09f90c86039806f06422b7a25fcd7f00d612fc1c2c385192512fe1eb806a882b0e645a9832d07af1fdc1c387e687070cb41958b571e3e2d42172c32d06622d4c16ec30116a109c64a68a7f160204442358f2b1565078e5ac8e3b13e5076e115821282872f445a840b195be06044e3406b828602c41c187df03b63dcc1518e6f197a02cc48381e3161607c47ba85a509720fcc77585c100d63d4c6598ce5048a383410182711161076e15187df169e2ea40ed8f4b19de33dc1f88ceb16a20b7414b82e483b72ea40ed8841109e213420c85cf0b26392c5e143838fbe02c47b88c231ed61f120edc80f0a1620320a1c3830fbe076c11184e502da1db45858b3d028204d40a1812b129a29fc5aa8ab308ba120c60c438389ca05b40ed8f710b5e1f7c3b68b0b167a04340a08135028604ac4a68a7f16aa2acc6f9845d090618f434a84a505d60bd46bf41db83ee076c585436b865a0cac64243219b1e27ca172c8991141093e0cf80bc83d30d7c2f041db901607a43ef40f79a6e2aca058c0b103b62c2c07b82e5049e03de1eb80b313e6033c3db81c101ed076e05881db049e0b9628a820c849f1edc4438861053a08360668b4e83b702c40ee87b707ae02cc4f980cf05161f7c3e9880f0bae30fc0ed80f7956608c459e40b1841a02c43ef80f7019a2d3c2ca88ad105503de12787df01ee2c2c7a881e313e614bc25e8b550f6e34dc33581c915662b7c5ac8cf3174d03de07b824f8fea1edc3f5824f072634d43ff424f93e614745ac81d503b62b7c559807b06e20b9471e40f78a5e0bac59e80f7021a12f40958141026a2d54559894d14fe117469640f78f6e241c12780f70b420fcc03542dd908220fc160884481ef1f143c7810301ed)) (q (ReplayFast.packedGroup 6 0x35ac53f811b1c5606ac1728b59090e367c2b58211180a16ec59e42e5920e14ec6a681eb13e6071c462876f169d0b664a68b0b14fe046c0128043064a2d5c0c387130c762f1c04489c6849f348c0ca42018a720f0a0dec54d07c904261188b4e80e3108c3fb406b836e120c25186951da9014e2988da68087271c03882eb00d62d44021847500a60c0401c8d7116a62d540848eab15be01cc1ca8b0b0a86093c79b8d1316b206ec0f586570ca61ad43248157085e10c425141bb837606dc4f98ab3024e365a084c06b16a2010c23a89c714fe04240b6817915be135427f410980d62d440298d7116aa11744e3802b00e20c045a980431896107401c847505720bac0848b0b023a150c3aa8d3d0c7618f45ac8bc70d2a133c605807f188e128c4f9806d00e62acc23f836515be036c100852a821311744e3802b064201fc31186391716044c59e8b091565014e0358b510086014c01f810916163aac0ca8043129a014c0358b51007e093c4e3807100420bac0de86230c323af45fa8047167a0494559424f821a2fd20dec07f00da01cc1278ade821301ac5a880530086069436f4053938e2534010806b16a2010c23a807105d629fc0298b0b1ad6046c0848a7f1716119c5ad85c3042215ac063841d0b1d04fe0108c0b1c9a2b0a029c9c7129a11d415c82eb00a629fc4a6816d02f213ec56f8b5909aa363c2f78c3913e614bc5aa8b0108ba120475f88a50945014e4e3832114fe008403f86230c3e18e430c86491be62d5402989f3184e37a455940538aaa17bc56f8a7f138e3afc614810d02222d645598b3d17de121c27d80db1e7a340c449404380d62d4403882eb138e2d5c0218301007235c41728b5316aa14f4029813f0ac21fda09fc13717c1034603984cb145613ac0148bca80a72d545ab8b530a7a271c53f819301a22acc02981b50ac2208a029c05313e604b470d40d18226311c69d880880a7064c01584570de202fc0898edb16b1010e5ab806b16a20ae403882eb138e253401080d101b200fc23e8cd705b204fc585818d037a27cc0218b5305fe2d54090853f08ae29bc5598053018e37f403b81b10dbd010e4a689c700e201ac5a88b5701a204fc585818d037a27cc23e803f05b2335c06c802105720bac19680890c4618645f986df021a06c475e8077008637f4063413f80e201ac5a889c701a23ccc0358b51138e01c4068847d007e0b644a682eb120e04fc5a982ff16aa115c0de89f30ece2d64298823f15be18b4559812317c108fe0cb80770d4d06f60358b5108fa00fc4e3802100e20bac60586230c323afc0868bf2827f01ac5a889c700e2034423e803f129a0084175832d0112188c30c8bf3021a048c75e8047156503464a6802105d629fc0c980d11616046c1f081098c762f1c30d807f0006017a068ca7f0326253401082eb01a22d4c17f8b55160237cc31d8bc7181627cc3b38b590a6234f2068ca7f0326118c4a68021120e0cb405f808916b2188c31c8b8b021a2c040888b3d08de153c5f78487156604242dc82f680d701c44e3813f01a200dc17e8b0b05f62d5c1588071027e0bac06882fd138e2c2c17d8b5708060c345aa845b06e600b415b806b082a2b7c06a80730582104427e89f3047e2d6429c81bd099a1204631850f0c9a1ad433f86ab093e0b142cc85771a3d13f6039802d1816188c30f860f0c9231346318ab3097e2d6220ac0371d55100e58589c716a6100c0b68f371ba235bc5aa855f06d6312403789f288070cac0168237011210bc22d861f16aa192476e838315bd0bee17582fa85fb034409f82fd16ae0f5e23b8395834a377217ec0d1027e01c417589c705ca0bf45a9830d16aa3cbc70a86810d7e11841608dc100de2d643b389f285fb0bf40b681811bba374456f843b16aa307c4f9830b80de0daa17ece150d021afc23082c11dae01cc0378b5915be27cc15fc1971891034609f89c7005a01c41758a7f08d20afc5ab80d1161635ac11b8b53061a2d543aa811d0c7618f45e38695181636a44f98b59047f15244254237805a0cac67c808881a3271c038813f057e2d5c53f832101a205b40bc8adf09aa30e45aa836b16a6155c71c40d1938e01c409f82bf16ae0c8453f846905d601ac160832b16a6155c17e830d06160e545aa8e3915be0f5c5ac848101a2241c025823f021a044c59e8ab317da040c11b8494847f133448380e50c6a2f943248ed302ae2acc0e9812d17da370c5a7823f092903465ac84cd08d203444e3802d056e27cc1b88c2908061934063867f0d56027c16285790d450f5e3b38db313e62acc08982c70c6a0392160c02d1de60b0a15fca7f005a0bac1728e150326313a09fc2bf00e20bac4e3894d027e2c2c16082fb16ae13f479b8d6f0a5e0f5c20a831089fb271c03882eb027e2c2c4a682fb16ae0b0401684fd0a1a2d54090845b0a22188c605807f13e6000c039805f15be18740cf8c490d2a36a45ac451182421ad430c8da900be2b0c5ac804713e631e4559450d938e01c409f8b0b05d6253416084fd05f62d5c0168553185d13f617582fb16ae00b415f8b5306220cac04486230c3e19fc32482c3085e0e0c56f8d6f082b12f46b6438380e622740ab8ab3037612340948bed13e50bee016818d0662313c70a42c1938e2c2c0168a7f1ad6046c0728dcf0c76000c312413f80e2) (q (ReplayFast.packedGroup 6 0x2fc5a9855909862cf423681da800702340478121006e11dc001816d0379000e585800316a604cc5aa85430242046c047808d00860c944e380ef15be06ec03980850c3e2f1c324865902a607ac086811715662cf40278dcd1a0e08ac6a040ef88ee00dc0cf8c4901de27cc09380f6826707a4090cd6b14fe2c2c0908b5500860c9409f412194fe023c08d812102da1d0a090cb0b0086023408d81331566043c192812115be271c01580890c46187c31c8649171610bc44e41218236023c0468b0b00860c944e3802b0112188c31c860f024227cc0998ab3021e0e7a099c4870e3504864838d9d02662a0455985dd021e03945fb8b508237023c046811b02da29846b5411b96162d64021832502362b7c4e380730242318a08dc11b011e1054046412185ca193a08dcb0b00860c9453f81e314fe000c5a98b0b16b214ec09089f302363614559412180062d4c5858b590a76010c19281211566043c0e189c700562fac044412182660232001c08f011a2c2c0218325067a2d444e3802d000600dc23b812102da06546e880ef16aa049c55981c916b231244f9806f040231320e4c08d0006023c23b8037024205b407781271566043402189c7067a2d4401683250392093e4f9806f04273694100ce5701010726047812102da093c5854121811e000c04680370086271c19e8b51005a2c2c192812116b2061c5aa845b04022b7c03980870582188c175860f097e2acc62681c884030234001812116b2061c5aa808f08ee00dc02189c7067a2d440168b0b033e38ec07789f3024e302c67a8ab28243023c0018477011a00dc02189c7067a2d440168b0b064a048456f819f037b03bc09d8b3c824301cc41380868007023c02189c7067a2d44016808d16160c9453f8d6b08d2000c31186390cfe250c109400380062d6404780431ad6271c19e8b51005a02341928c0b010e27cc0398e3b15bd000e04780431ad629fc4e3833d16a200b45858325000604845aa4003811e010c6b58a7f138e0cf45a8802d011a2c2c192830d042618d431d8be5178e302c04389f3000603345a781c702662acc0878da0826704cc76f408f811a2c2c021832516ae023c1008b550a7e115c0de8b53138e063417d8b59097e2acc08b84831a6e04744f98adf009623f470642fb88ae370405f86bf00020b965e3808485b32f845a841bd96ae08045aa8457161614fc047808d00860c944e3818d037a2d6425f8ab3022e120c08e8adf1c7634dc4f941bd96ae010c046808f0402271c16c8b0b031a2d5429f83251b821afc3098bc70cb606f45598117038607aa0dec03700860c9409381bd13e601bc04242d9811a2c2c17d82dc8403023c0f4cd75011906f60258064830f0c340de408f96ae2c2c021832514fe061c04781e396aa04fe4e3802b02431b4c3aa411d899606dc6888ed4811f2d5c585808f16a6150453f818708c602340218325138e06d41a3802b1afa022405f841b0c4e2d641a48613063e13ac2658bb515bd023e5ab8b0b14fe061c0218325138e06d4015808f1566046c5aa853f023a1d545dc863b0992132c5e38b5915be021c0368bb4811f00ac585818708c602340218325021e1c4c31a863b0c7a19245e386130dd6023a08dcf410119023e6058ed903c62b7a046cb0b00860c944a6811b03d202340b6808f16a6271c0ca84d5027e2d5409082f50382307c4f941c1804201bc30b8ebe827f2534585811b03d202340b68195027e2acc17f8043138e00841928c210c821884040806d017904fe26a847702522b72047c16d00860c9419e8b51138e065401384d5027e2d642a48c4913e6011403780810c46187c33f86291d5a2d5419c848715660704047834f0a4d04fe26a8043138e0cf45a8820116aa154c639408d83d2046c4a68b0b00860c940468b53138e008404486230c3e186432482d905ca2d5409082f51d7a04fc02389f3167a2acc1b2c1251b2d0b96021811b03d22c2c4a6808d138e008419280890c46183c30f864905b20b9456f838308620ce45598047022a06dc07e43398a8e121c2678d650252301c17ecba10a4d0b960f4804302362c2c4a6808d138e008419280890c3e192416c85470e910b664e38b0b16b2131c5ac8b53033e348c4f9836d06a21e82046c043064a0cf45a889c7004e0224311861f0c1e19fc3248ead16aa0b645598047022a30845ac808d15be0e0c0db843101f90b664e3833d16a20c94246812918560bac161842f070635b456f41e9823625345858043064a2d5c4e38021031a0224311861f0c4e2f1c35a860f0cfe1924309865905b22b7c0f48b53068e15046c082e516aa115c0908dac85cb00fc0788b3c85b30634265838316aa14fc65141e9864a063416c8b59120e02345aa853f02423ab46c081eb16a20cd419d81e91566259c0df89f30ef62d3a0f4c1e913e607145a78d07167907a624984db06be367466e8ba90a590236314854d090e07a44f9804500de0b9455981c101190b962438471197e04a45d084c485b33b646108dc108c2117c5598b5516a22d6c094803f1c1d058e3b7816280a73b2c7568e8100a5046e4a68b0b00860c9453f802502360b644e38d6b070a2d440448341067a0ce43118bc716a618e432c87551b262d542338b5b05fa0b9417fc74316b10b9629d8d8d05ca2b7a17ec33d16a60ce41a082b91616) (ReplayFast.packedGroup 6 0xc0278053006606942a58477180500ce027800300a6010c1928a7f00ae043402d894d1b662acc0898b55180e0bac186830716a62d44037803308d20b0c56f86830c4e271c0bc80ee80b729fc267854b00b6044458082711566121c61382fc80af29fc029804f0006010c1928057129a02045a9806f15be271c015817901de188c31c8b8b01ca11745a88b55028a0c1c603406f80a6013c0018043120e066c05e806f138e01b41a0874316a20dac5aa408180a6013c0018043064a241c19e833f16a2271c0378adf02f201d60778d2901c901be267854b033610ac72385dd17e213e202bca7f009e000c029854b00860c9402d80571566011c0378adf138e05e407780bf0c462d5430c846b090e3af41758f07167901be029804f0006066c6c789f3138e1d0c084405780b6013c02980030086124c562831b00ae3644083812b1679015e0018053009e124c562854b008631e41c489c713e6290408440538006010c1928b5700a62d5422b89c700ae01d408680f7129a01bc5a983470a7a11f45dd8c7b1c6a05b40688ade80df013c00180f7129a36cc559805700ea04340218b57138e0c942a8808101c627cc56f806f039a06046e3864f178e2ef401682dd00d103de03a810d00ae010c001804f16ae014c5aa89c7064a008408c8ab3167a365c1a68d0713e62b7c5a78181177a2f4c0e8407580ae010c001804f16ae014c5aa89c708ae0c9403a894d1b6604dc01b8ab3090603dc5a983470a7a11f45dd8c7b02da2b7c2658bff09d627cc35e804b0d6a019417584a281ef36cc55981370aa202044f980e315be132c0c08bfe81c7065c0f9408186be024203acb5700a62d544e38457004201d4559808116a614f4421408180a62d5403a8ab30906010c001804f16ae271c0108057064a241c07189f300de025c0408b510c460cd419d860f08422ec40eb8adf169e065c3b78d6081c7000c027855100862d5c0298b55138e008402b8325120e351415f8adf177a188c307867f08423ab40e58b51169e0cd419d85fd081901d6001804f16ae014c5aa89c700ae048c6cb834d13e62b7c03a809705b1015e0298b55009e000c53f80571602044c76d405380a6000c027810d0163153c0fb40538086000c02780531566271c243854f16ae015c53f8471027236ac0718adf016225340c38307068d02c60218325008e008405886231779038e0cb84db15b902c617586191d79015e02189c716ae0c940c9802b0da62022029c04f090e000c2a78907025e3714083800f00b2015c261847117e22ea429581b303e5013e0018043064a2d64027805307ae25340588b5501c62acc08c89c70642008407b89f31b1e3c0c1008db481ef008410940e381622d54001804f00a60f5c0d28043064a048c5dd89c716a23b2c19082ec8163000c027866500a7013c0018a7f01ee014c4f98d8f1acd014e53f80b116aa014c5598113009e2d640018043064a36943208621138e0c84015808080a729fc07b8d67016203dc53f8053009e2d640018d8f13e612dc4e38109025a36fc24b837102362d4c1a880e30f19046e2ab81f282132d540218325129a2c040e082f51d960cf45a940b181ee29fc0588d6681ef29fc021832501ee2d5422e811b15be04245598113138e04860778d291b15042602780bf129a2d64266800300860c940968b3d138e0c84077861f0c9230a40ab89f303a604246e140bf80860c946f980bf0c75046e53f80f700a6013c53f8b5508ba000c0218325017a271c007800900da00ac04386230c722e2c5808eb7167903de53f804f16b2000c021832501622b7c26680f71e06271c1908efb01dd03de0018b5900860c9461389f31852193c05fcbc701ed02c6001804f0aaa29fc02984d518e5014e0278b590006010c192816d033613cc4e38adf0642133407786230c3e18e4324815718523c0c4f98c2716aa11746c5810d03ed013e001804f00a605b453a8b57017e29fa029c04f02da2d645ab811b016225345ab800300860c941a68ab302422d5422b85310232014c4e38021027e04cc127413f8042046420d8bcf05d629ba099c003120e08fa090ce2f0005046e53f8b57009e02fe0c989c680a725340298b50809f2d645ab800300860c940278b551b821aec35e86490cfe02fc08d894d02422acc0998adf0efa378a099c13718f6065c23d847d16b62d445fc8e771455048601b8137069a2b7c6148e1b13e5046e05f8b5900860c946e086bf178e1af433f86b50d762f9400189071d5a2d4408d8ab302323aec2108da516a63c0c0ec89f3066a0cec0cb8163169d046e0018043064a0d3456f89c700e6008404340bf817e2d6207bc9c701df00ac60840bf80860c946e086bd0c7229fc35f8bc7017e2acc0898809138d02fe53f8df3129a000c0218325025a36f44e3802b010e01bc59e89f3045621ec108404f96ae013c4578003138e2d640218325004202fc09c81971799013e5ab8b590006010c1928a7f138e00ac02780bf95be01cc043861f0c9230a46e389f3184e3c0a027c04300062d645ab804f129a271c0a289c5156602fc4f9853316a60c3403440bf828a012c7068c8b00d1023e2808ed6809f29fc2318b59138e023c0278ab2811f04446c9863517ca36d46d281d9011b08344f9404f94fe0094231800300860c94483812f091a041c6e9805900ae))))) (q (q (q (ReplayFast.packedGroup 6 0x314472d85b300260d5439a82a50e4d004e39782a50e410036381800d0036006400987770b220d543ae4309852e30c2159c27d043a02a4281851d14fa0a9e0ef87030576113421f858701520ae45b982a716f60c241c684d0854f0ae415d844d087e161c5b9832b13b909f62258447054e149428182bb087e077c27b8703043a0f9c209844d0b0e02a415c82b30ee209f43b08b73170e0ca42138b7b0d360d7c6288ccb1cd61ce2159c1e507ce32d4352869f0cee1b1c7808c6d0a8a1cc45d48722854f0aec3818413043a10fc0ef844b09ee11342c387dd07ce05fc1b984270d36314434c8c5d0af639ac5c382b30ec21cc41a982a70ec90ace2718704843b077c38182bb0ee61d8c1ee821d0efe35540f286990d361a7c62e8c510d8e0d4c6f585450f061cec28182a6843b1c0c15d877307ba077c3b180a9057a32d434c8c5d043a338c3ad8a6706a9087615d80a90a0614743c185cf052e17da0efc21d0de602a41fd82890566077c37d42b3815208741c583430576299c159421d889610fc6f284f909c21c0c15d800d057a107c10e8cdf06e60eac1cd87730e9e0ea43718e548737113415d843f0b0e111c2608b830e06104c1f384270d3612a462883bd0e961dc43ac8e6b07363a2c39c43bd893a1bf2159c2bb089a10fc2c382b316410eae15d8a6684fb0aec13e877e86ef18343ee430589d2294c10c8a8e85771c0c1f482bb0df632d434c869b18ba12a462d86f507863d4a15dc709060a1134228843f182a0aec1abc0cd1dc10c6635282830d910c1618287050e060fa418c821d0dfe0ddc6aa87dd0d363144271835686ef0fa45c8869d19020ddc7a986f4843b02a415c82bd083e087218cc7030e0a1bf4394869b0952314418c8de509c228041abc6fb0572379c2b98e5486331c0c38286fb0dfa1ca434d8c5109520ae437f83190fba379c2b982831bf50c6605083aa860b0fcc37e87050e061ca434d84a907850ace2ab854b02fd05f60be81b183620a22150ca6514e208644ff428987be0a24182841507be09e43cd87a307d232d43528677056a0abc34e86970d3612a434c83bd0bba094c62187dd17c60c647a282a11786071c0e281e5077e1e941ab87a11726397c3cb42a187be09e43d183e9196a1a9433b82b505663d14386870b05411056611830485430fa465a86a50cee0abc34e86970d3631442098bc30afa17a45c982a088070f9c6208e6687bf100c1ef82b30dde2edc3d44411813e0e7a201c79b0f32100c6fc87a288071e64147879487cb1074361867887bf1e5c1ef879b0f462e543cc43df8f2e0c143d183e90bba3c2425b8be309161f721bbc0ab19750c163d482b38f360acc3d181d787d2104c0eb42b38f4e1e6c3d183e9082632d434d8c51060a1e8c1f48cb50d4a19dc1bb87dd0f360f7c7b1878505661e521efc7a307d232d434c8c5d18b61e5a1ebc57d0d590dde3cd86a90f450c162b98c6085f30be418283d8832b0ddc0ca43d383022b3a168c6df18e1090e16887eb0486202a083c461020d0f0e1f88a00873f320434b8caa872b2fec0b54389895e3a5a1bac3f306e90e16345885a85e310ec07482f0821f06c40b589991ae5041608781051a363db2087c1051262043c49b41059282346c5394103820a040c2228c0c80a33cb402880608707164c5e143778fb61f621bac5a319710dc65cc820a86830e746ea42f189e22702097c113025d050e178814285a70f3c1a041bd9c5a0b4a0b1c11102c506ce0d981bc86db0084605419b8b3e066a07bc59f01ed0dae0598508869f10642f5434d823229ba1a0c3c51bad0cee5fe8f1c867304646ef43359bea335a190cd271309012608b804886371c64676430d9d463c6c6b142ff984a30cc78b4193934a064c53142fd98ca21a217dca1f16220e9c58e42ed81be0374748872c85cb037468680ce85c7104c62942bf88260afa16ec39d07e23baa096cd6102590b661f885c08583107c28342bf900a34fa138c17315e509b64ef89ef042a279a127c9b7049e2c7a130c951124e0cc44ab424f86622c4a11fc5ed195e310a11ac5d704c1084e46888eb043223c2106c8bf02f22362100c5cd04ed07ce1ce868483d325a410a89b883c7085459741db82da0a220ecc7330fb9075e2e785931c96323209bc073026d056e04f8ca6808b01140ad407180e2202a0e9c7ef16ea1fe20cac877032a0e041bb887083a3009c3b441c9878e0f4c6bd41c3907620e441e41c1874217640688602837b223c44b889f06ea229a068c5fd01a106ee3ee87ad0cc61eaa04dc09b040906ce4458234833f00dc5f9419b87e2160c2e0419786d217fc1718cfe832b21cc1ba887880a7323c029418788e63b8a02bc03500ad059e0b6816682c705ec0b1416585e63c547564163858e18d41f04157808e3af2075c0ed01d610ec68e415387e20fcc5e7413f87e601a209bcbcb1b8104ce11482aa825f120c22e84a11a76362a08dc11b126904b637281648237046c0898119125d046e53d894b02222ac2084c39d1b75041e19882c081ef160c61d40ef888a123c78740e38f2234643f040d18ede113a05fc62f0f8102262b4826d09b902161238cd280030214000808881031694124406f8c5e21fa02dc3cf0812180202bccb700c1014e24c8cfe809f0f2466c85a10bb20f7a021c2eb05a900ce2368acc8007) (ReplayFast.packedGroup 6 0x2ff474a84450ad20cfa11fc5d5047d0cfe1608426847f09e42c08417047d0cde0168ef317f101d619e8325034206a40d383370b160cfc1da843f16e62bdc54a807513b910fe455888103ca15f42c08848876b29cc4db8acf00ea2c4a19fc10d04a10cde19b833f067a10fc06083b9076a339c4d54527867e1b5a292c56b1d691486218801b1d4a15ac5ec83f10511147e2e98a22809f006c1be8601009e339a28dca6b15f6085450d45119c3e16f4634450f883a0e74060889517bd140e060817e830f16ac122417f82fe29dc2818b3a815f3be40c38ea507e202ba286cb671506087c5174509951628e410a8b308a0f2a2c5bd821f1471140e10f8a24870f10741f78f60870b0e14429437f90c2215c331887c86f7140c223837b0fda0dfc3f4437b870e0dec40045038fe60dec3f34501873a0fc416780ac89ff1a2c3e944fd94ba284c10a8ad289f7072c27344f995ae085450b44f595ae085c57b43d784520f5a279c2791c4913c61f88e4e89df2f7423a844089db14747a142cf814a0b3a274c45709060464251442f88ee10ba271cb0d1542072c56542fb932e2c740c089b484232b041088181134d0aee15d82fa8823104408444d988b60bbc2408e8289ab116c179834c89a326fc4b7821913b913365118b0304322c82263ca5b12fe05cc535416d95d2273c0bc8a86803305b400c42ed82da3c42144c2ed051109760b6825c821f043c14442d182da0b42262cea105110bc61788288825b05b409640eb82da03aa261c16d140509d613a82888847108c144441b88360a22260c16d1eb902f60b680bc897f05b440344b782da34121f3c3e7051112d60b68e76896305b45e644af82da315224fc16d1e4912760b68c34893305b4315403d807a0a22249c16d1c5d123e0b68be8891b05b425b448b82da343a244c16d17490c7618e8288890f3a7c144447f9ca60a22237c16d1c8d11ae0b68c4888d305b46ae445382da3492228c16d1775005e00b8288889b13bc14441a983520a220d2c1a50511039e073828881e705b407941a7834e0a220d1c1a3051106860d08288833b0674144415f82be0a220ccc199051105860b0828881db05b407641f182da07c2225c4ed051107be0f78288888f13cc144444182da13fa0dac1b5051106be0d78288887f13d414440e981d20a22218c4f1051106ae0d58288885f05b427c442d816633921f1c3e3014218c2215cb151436087c53543e5837e139a00cc0eb0031003600683e485cb00341724053801a014a0cbc00d032d10a60068d58815b00340564427801a398213ac00d04e9108e0068f58883700346cf4415801a357a208c00d18f9100e0068e4487f700342d443e7801a381a1efc00d1a050f5e00685708787003477743bf801a3ba21dec00d198d0eb60068ed08757003425a43a9801a12c21cdc00d0a3d0e3600686c287170034622437d801a323a1bcc00d18ed0c5e006831683270034229401d801a00720bdc3ad1d1205ec0c9435f8b26173c14283d6850f2d1453c811f129107ce43a887310f20df444140af9d9a160c20e801b03e60a1c7608bbf0b4a02bc2e48f61001a0e742448d9e80fb00341ec80ad019201f21aac4731d490d4e4778cb111a10d0e0608ef886732bdc50b83a715d10ca647488f302e62332190ca9502f22772184c9d5151a05e457743058b6a2aba176c00d1e7e381a15ec9fd02e6258215dc2bb132e05c41d389a2857705d40c0876a85730bcc19c42b3889238846ed858e854f289c5918219168d084657f89bd02e62b52107c1bf067108064b68a1480e301c41bc820106fe1fd2100c3790fe5077e54b818d131105c6376899c81b32b6c5a48181138502e61908d2f14e1006e00d870107d2104c0b8874d01b2037c0ef8cb501721a6c0508c510e8a0fc433c857318ce0bb43a8820f1879077e00d870102e21d3404f80b987d232d434c869d18ba320405c8d210e3d02e62d280db01661d44739828b09b202e20b8c5af0e0211042be84131c0a027c0b8401b8422006a0b8c0d901be290a06ec12f1559006e00d82790e02077c153828b01ba0a4414b85cf082609e41f4842905c61a6c352857318a219dc73f82b509c207740b88289050e1c4206ec41307d210a434d84a918861dd406e85730afa19e41f8878081bb037406f82bf05c6080439e42a7854e1c020efc70103be0a9e00d821d84f21f420efc5f105160a9c10e81df05261c4210ec28d051e0872153c0dd01be2b82108c0c100371c04108828307d232d435286771a12006a108c0d901be0842152cd4f0ce909f655e81cf1709087606d870e83bf1cf438e80db8b56036c06f82a9016609120d6c5731e8d05fe366842c82e3037406c80df0609006e06080dd01b238ac00d40a9835a05c4144401b82ee0a2200ccd5d02f9004e1438288801b1c0c00682bb083a004c15c80190d3a38fc20883b88033399c009c2bb0e0d003615d80a9057a1c0c0ef800d0e9e1d1c3a0857b06aa1cfc00985f519c6140c1534013801a0aec3a787470af6077c3a0844d087e161c22584f718fe1d2a006c6f304fa08740ef8703001a1f742bd83e7015232d420186990d361c8c62e8c51061239ac3b28e5f0e61003613e8703043a0f9c20982bb01520af4159817f19c60dcc213869918ba0c240068a670e06104c1f3817f06e6109c34e86970d36)) (q (ReplayFast.packedGroup 6 0x2a0c0248b5e815b0104057807504c63b3c22587370ade02b4223801b086211141d680c51a6502be03a80410a4206a41a140ad8352010413182ab045201d4290834280b3010402c80af015a098c09940ad815e01d400d80ad07ce01642a385530082111c29781a10352069c27080c901ca038c12484bb0499038e2b7856b0ada0e84116822b0406038a072cb0f16ca272c6c68ae281c709e406080cf0a0e109c062836303220f641ed85bf04a212f40e18515174620c41c0882e819304341288249097208ac0348104815f06a403a8041003602b41f3856b068502b603a8041086206a422284ad095616240098e3104a23be202cc0750a8e0104218844b0352006c1be83bf07f601643008d4b0ade38c439b8ef880b30df463a4049956a04bc4e54041818201d4218852f0352006c0578bfd008216bc21180c91d2a11142b480e307f638dc30085471d9a01640de8049015a07a4072812f03c628da072ca09042a2a9a056ca4b151234dc06689e4809306f403a8447019206a400d80410846038c0578e950ad218042a381a717fa11140d0843107f63b3402c810b0292312c08685af0a5e02b407281b312fa25c422d8049019a25720d9c1b3149234dc06689e283670bbc0d940e5831e13f45428a4d130201cc19581b71b1102b60d48075088e032400d80410846038c0578e950ad218042a381a717fa1114766805902160524625818f021a16bc29780ad01ca1b544b540e588ba2e2c31e86950942129c24182ef131902b60de81a900ea111c064801b0082108c07180af1d2a15a43008547034e2ff422281a10862172c6118ecd00b2042c0a48c4b031e043422583ad018a10340dd8d4300da01fc311863901ca1d545188215015906f603a8447019206a400d80410846038c0578e950ad218042a381a717fa111421883fb1d9a01640858149189638dc2d7852f0a3603340f981bd03ca04bc0e941f394d229b44ba830b13c107964b28215134d074e50e821515f906f654f8215140d06ce22d82368217038c05780c91d2a15a42e581a904923b32050c0a109e502b65528af9036e2b4202cc01b0b7a08e4123810b000e003c02c80ac81c7004c0578075019201042d78bfd0a5e06840d481a704f23b3428f85bb0b7a038c7a5823901ba298c5468a4f022e06dc40b8d511029037606e896f147a04bc50740dd842a26fc06e8b3481c70aac0718e590a8a298c53b82550372028441940e3940a285c4b78a3d00e600ac2a040c98026069c03a844b088e10c40578bfd0082006c2c183e701c60fc41448249035206cc60a82ab019106ce03a80411bb610740d3844b088e10c40578bfd0036160c1f380e309560fc40d4855f037a052424a80cb07f60322080c299053e2192064ce590ba20322071c4ab07e2006c059842d082216b424883930abd010605780750862111c22581a9034e004c0d98ecd04a202cc2c58d490ace339c5d68bfd0ae6138400d82790b960104122828b01c6052424d8553097a14240e985b11ca21b3a071c41d01c6376417c83b681c709e41ed80e31c920b8c4428425110d038e13c8c91055d0106059841d0262040411880e3019e0ebc5228041003906ce1268ecc81931f343f2829d0f5d02fe73c8392815f06a40bf407d854201f450c8217144101f610a88da80eb079406081a902fe2ff4239807507d62f7c20e8e9480eb02bc0d481e5018205fc03e80751cb2004c12685bd0b6e11cc5fe81a70a3e0684270801b089a107c07183d501923a3c28080bf106e08fa071c0cf07b20d8c7118379092210a203ec07503520794060817f17fa004c057807d083e02cc06780e30b6e16f47af40e388e63524673858b04a2159c20683411c823bfa03ec17f07d6143c74a407583520794060817f17fa069c28f80af00ea16dc03e82330462091c0718f0d00d2041420b407d834e06a405780c10026079403a817f0b7a16ec2db847317fa068400d82ab067e14446ed85830c7e0b3c269841b049201f424b82e71e91038e0d480c1002607940bf847317fa0aa407181b309ee388c29341b3835203040f2817f0892113474a83870721038e15480af00ea091c0d381a90182004c0f2817f0b760a2c28480e30892113474a83870365038e0bf8bfd03e614a4239851f09c2006c0c9858307fa153407141f3888611147148e231d2a2fdc6ed4075818206a40f2817f1c3e162c31f841f064a01d4284847319ce2ff40d3851f193e07cc1bd876c83cb004c06080af034206a40d38d5703ca352c1d982290e6e0aac222856d0ade0fac16086008767109c282850d037220441d98d310f590ece3b6883c83cb004c05781a90182069c0d081e5048e08bc11582291aae03142a78acf084e2c3c551847306aa16f40e58bdf07661b143d889408a9f06446dc41e59aae0814103856f07d6107c64f884719b20aac7b440bf8fba06ec0f280be8a9b2a4c2ce821516711516017821515ae26fc59a80730a8336dc3aa453b951a28f410f8b828a7336dc5c5450594c6285c10f8af6820708ac081442794e6288c10f8b2080eb02bc03a8e1e876b355c1da441781c61e1c0f2878a87fb09e42828b171016319411f43b591f2237c10b891e815f0ed40d480c1015e3b321dac1a9076a069c2c58b07087e2d321dac41d01823be4766889517b108fe43f823f10c50cfe2d083fd0036) (q (ReplayFast.packedGroup 6 0x3d8c6f3805105ba1e2c5f982f7023508de10987dd04221f7c1f48235013e32d434e8c811a421f0420e82cb07e20e7437c842d062e0daa11ac2130fba10740a380c684271a243ef42118fc60fb43ef8cb50d3a1a5c1c187e48407027409487dd0d961f5a02ec7f100ba1e4a0f1c9d5130e044c4c841d7893e103a0d6ca8d149e046449841a787e202062e080810791069659b8219147d052e56b8a1704322bda0a3c09d0fc904ce20e825c825302744074107813a1e4a05dca9315ea05e44ed40b585e61adc30d81568153078c26d84cf0151027605d809d0026030408385cf06be02d43f14107813a02ec06080c507d2004c13c85cf1d263544171869b0d4a1f742b98c510cee0ee474682b51e66138475140bb820e173c05d4107820e1f54083809d03ae1f32083c09d020e04a42c986dc825309e404e8ce90fc5041e2eb80bb818202d604e827907d2354417181ad0fb902762e7801b04f2030404e80130fbe1f4c74c829104f61f1440684ff016616943ee82af18ae0fc46ed8f470cde19c433983c1077615cc3338c51190202ec6358e5b07f21fd412f8235059e0b240fd814d0fd62eb402e878f0482091c05a80cd003902763ef809d101a069c3db409d84f2041c3e98d510fba1f7c74c87c5018202cc04e82a3197a16941f881091e8e01542b98f55018a0b4413c82af0ce2314470885e70fea138416782e512f5041e12981da81cb246c1988910814f240409a839d014e2f3c083820303463d3c48584b5096204a40a381330812101c1d083a3079a0f3c1e88401078a231c13880e5119220941318209045623a42ef84fb1179051e1ce80a7179e0e841d1890d04de22d468b8913041208ac17988e102322072099c203026a068c79a8009049610ec0c0816711d104a625a83a10746082c3ab826f04e20604474410788d20692053c129014e04d409940a7873a041c66b83cd078a04a45f0813b007e03c418a833d0802101c79984c5024a11f41d0858f04220e8c0538487033a082c474826f028e16bc109839d0fba160445b88e3122a06dc0238116828f0e740a3843f11e504a6083812917c104ce0838451073a335c20384010265051e1d0839d0b0e247a094c107073a11f41d083cd078a04a419a81470b1e000c661891a828f3ccc0d1412982520e740838cd7046e3ccc02081471a16052a0a3c4070802051a11bc0a7020d04a61ce810719ae0f341e28129024e0c541c7812308fa0e841d183cf04223ccc2c784870b8e082c266843f123d08461ce8107007e3a72053c03f073a335c1d180a719f5051e1808348826713140fb41078422051c01b81070562038c0994107846e0bac1d083a30802080c62c8041033a23a423f820b047e09c4083826e840708dc3da4147878a0f341898471061e08dc108820304ea03cc2588147097a04cc6b7832884eb100411b80c7078a0f34189847105d60e841ce83a308fe01040ce820b0b1e23a411f826f08c209c40398cd084e322e44658219118109be46a8919043223da11fc90f11a6086447a4237873a0e8c7134211873a0e8c71383cd078a0844189830f0ab204e40fb410780e6041a108c4011216031a101c21104060e3c20383cd08020f141a582b1006e0c4c24982338e920ca2108c40708020d2c0208cfb0076321c67d4203880e10041a240d5857207840e940d381a6035406b8a9883ff237c206407186e601c41b78242803b3a3c00e40ed9e6a03b40058c16817b02f40048eaa8393320c74941979eca102c28e8e7d06d207240cb4117822e208202cc5db00b107ce29b84d8824305e409041e988760aca0f2c1ef05e105de761817683c735cc0544101852604020e9c02709a9036e06d8414836715bc0d941c392e606ba0d5c49d008105de0bb81aa838308bc5c640df81be15ac0c9411d82ea0472035c11700d506f62d381c0832f065c21441b59cde09d20c1c183036906ce13784dc835325344ad85e512ad069e141850a829f122c004814e815f122c0048f3308a611ec159816708a63ccc0b8856b015d05c674d8ddb1c05017e21086450c36011c179805e82a32a8415c8b18820b139c4c840e591661032057c0e5034e02bc10883d301ca3ccc05786ed056e035c2478171027a0494086848b006e007c2298201159624fc5508b19012a01cc17980470906116c08286110c2a07fc21081510d21069e0d0818d04e106864d2817513b105c6245800901ca260c0a7cf3308a611ec15981668267230c47688fa81cb031425785691e66039423d84530a4a122c00480bd026609dc0ed413383b60a8c1268ee481cb2ff406284af0ad20bb464f8449088a114c79980e5091e12ec0ed85270abe308c29640e581ca139426186e11d29042e0ba81df02e2266c4cf83e512410416247810d091600dc79980af127e2c445508b19008e3314179861481cb388424440af891600dc491845312ca007c004848f1e6626bc15b89b308c2039422485630ad6269c06b8095135204f409289b1131602bc023848302ce264c265814f0dcd0396257841d1d35038e09d8f30815f1cac799892309ce26ba056c359064501e607a87fc80eb072c60d405989ae3362020c0ad008201d4218801b0026038c06780c507f601046ab805900ea111c22581a7015e37b420680791a860d6c2af40e38166026a064c0c506c502be2b785e28093) (ReplayFast.packedGroup 6 0x23a448e84790056039409b407183b6099402e8079034601042dd80b30b4a006c1ce841d02121b1416e80710ab602241ae818706c5022605980cf018208a4089810680f301042dd80b30b4a006c2ae8175083a0424038c4910719017613285bb0b4a16bc02e81db0082022403c8be108f639b40b881e91d6611142d280b307b22f846ed80c501d60d8c03882028113010405980c1018a04bc137824503ee070c06e808903a207fa06ec1f70a3e010406e824b042a2cdc29f8b3484df02cc775424b947a010451f80dd03ee14fc28f412f91f2237c10a88d681af092c4ea405d8166088c2b582291aae035c1158bbf0016383c0058e1b04f200c4020805d19663b1202ec0b9025e3c1402e87890bae0a4462b8a83156a2d7c2cd845d183104be4938959126e24c44a989570a6204ba132c4f102e9097e114817e84bb0a8c120406f80de1f1a09cc1391e3106b60f88012808b094c4f38a8b12622a4c64c804514c501e62028569148d012603c8048822706b4499825d042a044c51e425d92660854505811f125108fe0208e3301d908f60608ecc846714ec0d68bd7043e047c4964227949e087c55f420f93b214fc4ea420d95e614fc577420196de14fc5b541e796ce2cac10c8a2e817302e41ec41df8b063d1a0e8cc9900f506fe2cb816a836b008477e41b3883e13920d0cd57036506365f08e6d1c1e05c40038e168317005c0b54189839a306a038c373068e01c20c3c0b31d8a03346bc8244830b06fc5ed414781463d1a094c147025202743eb8b950f9505d63ee809d0d161f5a0b7c1b510c905a65fb84ee801b0fc4248800c82a30d84296411990c6089c444410b81823be4766846d17b10416710897881e7112400a816a81ab0aa406a40ed975606ba055c073015503ae2918d690819026e11e809a81c3008403f40d7997a0dc206ac0b3030d02e617480ce816b107c1a540ab86620cda013c4570a7e120c01382f309d21ac43598be50cfa36bc16182c501560cbc664407d83ba3a8c01d81a113b202e40c589db138e11ac67880af12be272c79980b500fa07144e780f308e227544e180e3024a0414493403b83ba06340c4817316ae2bcc0578b8701aa00ec0b481a481ab06347998b6f01e63cd42388b7f1692038c092895701aa2af205ccea303ba06844ec85350992062c4e380af1e6627744e7845f056e02d4086807d01e610f42388df713aa26fc24080d70aca270c3478437027615fc33d81d1124d01f601d807c816b3cd425a807d82d2134202fc41d089d00c6018807d03ea0c32018cf3303ea02bc03e81db018203141dc803104ce13440ed81f500fa030405780c51e660ee4018826b00be06340578f3307721f741a9846e80bf076c0fa807d018202bc0628f33077200c41338265054e038c07580b5054e043409e812501c200a405c895516fa2aec5b6805f16c1038651d8a33145a24ac50682f3041d02e60148219165a2ccc5558b29128a017e0df805e816b2c7450f821915fd00c60ed8f33015e038401880b90dda02d410081191a72098c58280e302de24fc271818502a102d679986ed015e076c01882fb057606040ae8a110cf608645f28ac11306038c0b7893903be02d425880ed1592088c07f40b581c624e479986ed08ca043409e8ac90afa02d205cc0af00620bec79982bb1366264c4b289af097e08644d3898304c6038c0b789ad1246262c0e5875f030a26c2018cf33015e02e4085896d02ea275c4e68263006227244c181b901c624940b7898f022a017c4e98185827a12c20b7c22b024a03b2085c0af01723ccc4d0899712c608644ca898304c6038c0b784b101da08ac085416f827a049408540b982e6063412e407d83ea01f4062842f04662f7203ec4e5064a07d40ed80c1018a08fc12f80b9041a12dc260845508ea225403e82690a4e05bc215818512ea29b45288a6900e60bbc6ca4185843e1c5a0b7c0c103ce06140b7821f12c5079e060818f03ea131c137896112fa26041d382ef0586150c340887f0afa1adc0f384a684df05cc4fe8a59074e1f7203ec0b900fa25dc10b82190579097e0fa81db018a08fc060826700fa097c467818504e1097e0ed80c504d611ba11fc4e5047e11cc26041e1881a07fc10f88d6816b0bcc24180b5094904665788a5f1e662b942328119142a097425a81e10d8109765788119018228520f0cf3315ca038c0f0893a82333ccc572846504322b6456a80e31276078425880ed15da088c1158c0f153619ec241811917ca36ba0f0c02d021a04f4092813515da2a6c56582f30906017c05a81e10945092e577895317022ae43bc8a8c847f101c7598bfd1d0d08de66a834b072e0c7c609420d91d208340b78173117508d600d85830b0a10441738192836706cc206421386422bda108c7df0f8208445c987e2842308443e68c2300a108463e087df1dce198c3f181b50fb9072660a855c836b0a041f482bf196a15cc34e8f4719021aba08dcf3f032502de5cf8603099e0df2028c7df07d208d404f805103921f02028c7df07d2084c3ee821107e21f940a385cf082601447b185730b0a160c63382e30f9a0a1405b82a3036902de123838880a3014411a809f0fbe3c1405b405184261f74108841d059608d4052809f0fbe0fa41f8839d028e32d434e8c811a421f042d282370f9a319c14085730166)))) (q (q (ReplayFast.packedGroup 6 0x156403e89c5011e020c57a8aeb0a662a72047c00f13d6279c4fa89f913d201cc231832d011e378a041c00f008201640d7814503ee15642978073013a020c5458b7900563074614408389960cb40508a9308c639a404140a183aa30a41a88f4d0a2501f6020800f15e62e144fb8b7703aa30a41a88651013a19b42894079808206ba03bc00f14c613d4282809915b63cec79081c105b101c6198807680b301c401b8e0f1aea016402fc13f01010166485805900bd01de26580410002188c313867f0c2613ac100853f0c862e0a038c90b0276017a037c2b10075017e0078b0715b605cc02081af169200dc6ba8b450a7e017c5f98be108722d0434681b71b7e2aba02fcb4908ae14fc265810d024e2abc241806b023a0bac1928bd11be1016609d825080a704ec0cf403b801e01f458f83d3136d005e0a584d102e6133200ac09d0fba203c73d8812801f00ec0098017001e3b0400a803b033a093411e400f80a6003c05980cf020a005e01d819d076a03040bf80c5002d014e01d819d0332030406280591aae005a00ac0c100a5003e00787dd001e017c00a862f06fe215442883dd01410056145800f00be005410e8384802b0054145800f00be01bc0a6827900e201dc43381fd04b619a442286711cc501de145827907c501c6145821c80df09e440587c700de2e5417e405f801e00ec0ce80c100da165c02f804d1d9a10f40c5405f80760674060805f033208a402c405f80760674007858b00be0304036c25f1df1017e007858b0076067403c80c102fe0814079873680a700ec0ce819900b1003e20e839d0076067403d805f001e01240608be3002e0372007c05f007601ec20e839d074a066400d80d11e860e545f1800f001201b40b085d90bf601c41f88bd50b920de4124801d00c604c416f805280e300ec0ce8041049a01e45a489c30b1211e407b8b4080bf00ec20e839d033a066402f80170182016202fc03b033a042c03d8251049a08a4072803b033a042c00a824d045201ec20e839d003603447588ccf02c217641d48b970a05005601d819d0082066400d807101920e7420e805f002a035c07680770bfa15741d5825080ef005401d80c9073a1074038805f01ae005c03b806d0a5e006c07583fa81ef00b40ae8bc100fd03ae06080ea81df00ac29c40eb88aa00ec0ce819902fe147c02b8e5908f209440c7810d00fe188c5e386390cb2362c0f581c513cd005602f80c9083a0e7403880eb072a09340078009002a02cc17240eb807601c402f80c900f60674155822901cb03045f180dd9c3a05fa02fc0c9073a01c401d819d00820664085855d00be00ec038819d019210741ce801701ba387446e40dd807606640208071033a042c2ae8d9d019210741ce807b037a03440608d470796033a06bc52b1d62093206acd871d9e180a064c0710b160324062803b033a0ed400bc07b03420e5420685d9002d032601d819d00e2162c2814071818200ec0ce8041033203241ce841d1e8e077c2c280d51d9a16ec038804881ab00ec00b8394819300ec0ce8041033203542ae80c9096601342dd826481ab14ac03d803b033a06640ba80c500b206f400b40c9807601040cc801b077e157201dc1db0076053c24681db04d6099c5f1859702ce317c09780c508dd02f600d80f707e2046a056c247035900ee06080ad04ce067405e80c90076133405380c51931032613384d0815b099c281407991ba3be41338c6e80bb06640ee8ecd02fe16dc2dd85bd0ae604bc009805d049207bc0a0812b00f2004c72c80898ba2084203cc0c500260a2c15580cb07b201e42488b9b0bfa39d203cc01301ae09e410882b50cea1a84749880b04360ab42988b3880b30314766817f0b7604bc009804104f2147c0d78079011201640b580ed0422174472c82af0bfa19d42ae86a11d261db2044c041035e0314766817f0b7604bc0098049047e06fa03cc12f00263b340bf85bd0b6e0176123826f01aa017202bc9bf130e08544b7404d9d9a3a9477c4035806a01840348057009a0b842d08048803b007412640718036072200ec41d00e216845ea83f10b82004c0cd820700360e74044819d00f201640c980c1019603346ed8bad046a0dd400e82d4811310742d08bd50336010400d81c30292022460a839b197d02260a485a107e20e7430380cb1b3101e60d1813d00e2006c07483fb024a004c0ce8041042217445b18b5f161e14fc0c887b880e30934024c01300920aac00983f100e1012600983f1009201c62d2808500ba1722024c013083a0fc40cd80410036081c03c8b6316be2cac024852f0a7a14fc5ae8b0f03462a0c59f8e59042e092405180a516ce05041d882368093004c13c804910161f1c08c83f7172a21ba024c07907e216bc03881ef0346012203cc01300f202243df87ca811301e442c882910a101e6080807901120a6c416408982de221a03cc295051a1f5a038c041033601e42ae8013083a0e740388089148e070a044c3f11e96004c0944079808215742b08013083a0fc40cd839d003617040d384d70806178c07482cd17c603b4056407189ba113a02ec05d04ca16ec05985a503b601e40d1819900e2165c719808901de03241ec8d57018204ba064c3cd02a22b9a044ce3303b60104059855b01ba0f647758ca90192022206ec0411d66246c48b88df119a) (q (ReplayFast.packedGroup 6 0xce41148f0b01aa206440d881f05222b8a025c047003a088c06280c1002e00540d180410ae6001c02280f90c82191c310867d00762334268896f13b2273c11682291e16082c22f84cb056e2fe42b18485064a39c44ed4045839606dc2668229161d00c6020800f153a2af4507899101562ada009c1a3008215cc0078013178a0c940188a9d15462af44c88ab908be132c01d853f1cd100c611185730062008c02286410452188401d84d08063011c1118041001e2b3c106814b0452061457140138446068c020800f0062011c0098229008a2b3c106819117b50116023804100461904310864b006e06dc01d89d913aa15f408b403b80e6038201bc9b7163e2c3c03981cb1b8d008e02380f901fe06dc58d40138062068c0208573001e052c0d284d1099a008400981b7064a3bf200ec0c1002e00540d180410ae600bc0078249021a039c074813d024a007401880230296069426884cd00e61bac3278bc701c200ce017892d0432251a011c0c1006203140d18041000e00bc0078d57040a081c2b78023127a2504496892712ae06dc01480331dfa335c1304023818200c40d18041001e00dc5798a17159e0834577845f00460d340e982eb05ae2ba201bc0c10062011c0d18041006e27644ea89b7041e117c0db857d1e4500de0608031008e03140d18041004201cc00983250066021c5bf8b1f0c46120c0db8da28027068c2b98cd700260dda019c325193e3bf40db81cd1d8a27b2018c1a3008200bc0078a9d154624dc55e8a0f13222ae422f84cb0a7e008c039807f0026189c66b8613186d00562b980c102fe00d400a802d8256040a00ac573002e010401a80c102fe003c2828033000e0ed40178015005a00c42868037044608b4117803b046604444c38a9100423bf41928331065a2a1c28382f70ab20e6201dc04701f2190431b864b0076119c6c9403b930e37245484037800e0222018c035018205fc0628007076a01b439b809b049211142b6856f03de00dc1558601108e0b0412683591e1a090c283402d801e15cc06085050396073428680cd13be087c4f34017800e076a00ac227141d000600e83250446014c0004013808215cc017801308ca0054493899113aa083c0e94015808200bc039802d00fe188c30c807112ae2dfc55e82f302ad004e4a88ab7139e2dbc004c0210dd601cc60e40078182001c009800f142e0024502817912dd00260048007002600bc0078f330926030450b892d146a28f422d896f014e06040398a3f028611dc51c855703661302004c013006a00245c7803a8013001c009800f142e3aa451140078026001c00480af0069002602280070b1616bc009800f03e204340048f331d36124c09a8b4516820054297801702ca0c9417680d8802f00bc4a4401583ea004a004c01303e2043402280070b2e027c007800906aa3a545fe81ab091212642b483250a4e2fdc2aa850902da063c18481f301750026009800f02f5001e0038045002607c4004813502722ebc5a64009800e004c0f8810d0012012c04f800f02fe00cc77c8505009a098c0fc812b049a143429d82270b5e116402381cb1e4614bc0184009800e01140098ba9006207c46778014800f012c04f8013001e0ca417f801700de11dc1348007001203145ee8441193e1a1c0258013013e005c134800f06520bfc23b806f001603145ee84410a4e327c018801b04c602dc2348209088a382402284bb0029012e009803b001e05ec7998253006214bc0f881350d71011604f8013001e0e7420e804507723ccc0bf826900b1011620e839d013e004c017800f006201140ef8ddb0b0a12bc01a817b0aaa2f742ab849902d2012c18480bb04d202b452b80570a12092410a812b14c624c452782f51bc1011600980310a5e00bc0228f33026602bc0918135092625245578b4103a62d12022c013083a00c41ce802f001e00d40bd854b1a9635242ab8a570ad2085413b80cd008901660b4817a80a7395c07f403980e6008460e8158806f10340f0891e802f003c00b4033805e24c4496821f12b500be0178033138500be0608033007200bc01b8d7501c6014c395843d09a2094404080131b36019a017c033018225bc007898700ae087c4ee856b006a00bc0eb817a805f00cc060805712de261c10f89dd005e00e401a856b0e6e272c4c3800f134a09247948223045627544c881e309062ecc0e580fa806b003c01a4039801e050409d803585fe01e2019c00f0072010402c81af00c6050402f8033006a018402e8250806b050401a8f2080c7016411e805f007201862b580c100262efc7608011001601840318cf70b160fbc705405f801e00e40208059035e00cc032814100be0942032c0590685013600782128097013476680bd1a9500e602c800f02f60bfc0f8814100720cec239831b01be08f201cc059001e0bfc0f88141006601dc0bc8a7880670164007803305fe05140f8403380b2003c02081af028a02c4007804100b206bc0a2807d009600cc01c830700c900ce007804100b206bc04185590a5e01f4613814513a2023c5798af515d62ba42308ed70d7a19fc56d8e1502ba21ec17583a50a0a1634019408f808227441a387b30082027413e80730996023a04ecb71039e2ada047c461005a2f9a041c00f008201640d7814503ed01f6007804100b206bc0a281f70a5e) (ReplayFast.packedGroup 6 0xd460a8583010a009c01981ba801300740044005801a168400084bb0b82007400d86e51dc2336402d855d0abe17642ed8d7b03260014004c12d00250016205802d019a032c1ba8004800300241248f43001a168400d80090492002c2e08ba9003a145c0008d7b0012036c12440018002123c01b400b8b7612cc1eb83de8013006c0068cdb077e151c00e800b0036003466d83bf071611242a385a10b8a3cfc00e80190062002401b401d803a003400d83c31e9616842e080b30552172c7a184ed01b6198420480b90aa211e40488310803f0a0c108401d801a168400d83c30b92092401281ee801b003414183f1003e16f400e85810fb90036611800d004b0a14001400d801a009420f803a804b006c006819707e60654012400d80360ef41f983f1078e00f42cb85bd007e00342a88ee119b200b41ab80be807f10c42a4804e807b006c1de83f30b4200f40068431088e38dc1fd837908160334002400d87e61574554800102a602d403d800c807b0fcc2ab81ef1e0a01a401e4025804a16f45a1402587e200945bd85810502217a000c001015100f600081a88077000418e40198002006201cc001011900de000810e806b00040f24033800219aa018c001036100be0008176805b000401e402b80022d62014c001018d009e0008ade804b00045a9402380022d52010c0011565007e0008b3c803b00045ad4017800227ca00ac001169d004e0008a548023000467d400f80022c2a001c00100050026000815f001209ca006c00102f9002e0008182801311b406f400780023a12002c5491d4e0e4a000c0c1005e003c00b8041000e068c00980150002255c5798b1f157a00ec0db8115008e188c30f860f0c92325c07e4001802a004c0058011002e001c00681a3001e00045f08023000a2a7455b8f2700e6025c55c4005802e010400381a300260054005801100022f84011800d1c1e007c0b8856b000a04547938008800b003c0698acf1446093c5898aa3160601cc5de82b7008e02540024001801a068c020800f021a04f4000802300420094567824f154600745de4025801e002454e8ab9156e01cc04b4009801e0024574802715dd008e020802f001e24f44968941126e09840db80291df9000609e80e7001a11ec0d1802f001e000449e892d128224dc4a984cb036e00a422b853f1dfa01ac19280428003003409e810d0346003c0108001159e2a8c039807f003b003c56780410c46187c3078649004600dc0ac81fd1cca2c0a000c13d001e000455c800915dd0006086800d001e115c29f8001153a23944738073099600ec01c861f0c4e2f1c32486130cb2371c27581ed03220c9c19985d51cb6399436d8aad04ae18ca000c021027a039c0d1802f069a0bac5e8800119c100560098017000e068c0208011001600bc0078927134a27644db89910996045400a813d041e275422b8483004e01ac08e8c01139d005600b8007034626dc01789270026264408a804113b2002c008800d17c23c9c4e7802713a9004e0058011002e001c0068125031900360d18041005e003c57b895b13ba2c845c380730076187c32486f70dd6318c4fd8abf06ca2e22003c01700820044005802f001e00d40038af712b62a544ee817f170e00b455f8163022201d44fd80cd0a19001e01a8011000e04bc0068013002a293a009c00d006a001c09780110026005609582390b7a0942009caad042a283a006c017000e015c02080f50026005472c80cd04da0074006818907e90076017800f14c624c4163861f06d90056020802f001e00545318931152229dc0e5804704aa08940aa4015801a01d41fa4013800e0044017810d1e4e044a006c00f09f1001e00b80410022001c017800f1cca3b04115822f0026298c4c3893115222a0c5278021001a072c23c8efd06622a1a009c011000e3b04117822b1cca005c020802f001e004c49e892712ae253c49b800d0056072c23c82611df9004e0078011000e3b041158303177e024c11782231cca005c01a804100262a7455e899108c60034236847915722adc08f8331024100362b58cc11cca006c5ec858f0b760124084800d1dc1004e01280170082003c023811100262bcc4ec8b6300e6072c07c86410c9610d430540138222011c01280170022118c1f08c190c7610cc24186111e52003c577807313a900460058007005e003c5a6894915b623fc481801700822d2426589c300e600440d18b07007600e430f8627178e192430986590dd61bdc6318dc7155e27c45a581b91b2e359459f810d168a08ec29f8457164a07b4275825704b2396c20c832707fd00464e18041169200bc0078adb000e3b3453c8bbf002200d4231807301de0c1440182868017001c0ed800b001e2b6c005802f1292002c06089c3002601cc77681a30082001c5838b49145200ec10c861f164a19246e381b904762cfa009ceed034601045838b4900122aba005c017002a068c0208573001e030400e800b045608c40a581a509a2133401981e700e600ec0dc82da801700740608017002a068c0208573005e003c005893d125a249c49b8957008a00a477e832504c237fc66b400b803a030400b8015034601042b9800f001604345f08031022a2b3c4db8b1f049e01140da400b803a03140608017002a15cc003800f002603c409e800b0bf200fc018804b0296))) (q (ReplayFast.packedGroup 4 0x241f8810904820d8c5ce85db1d8a051c2d6858501bd0026006800f00a200245d48d310f99003e00684131d261a6c62882830f860a2c650800f001217a42e685cb1d261a9433b82b50d363144254869d0826326c64a85e9073e1ef43ee85cd013e071c0088def0055003e0068e930d3612a4007841d1401003e014800d08260a0c3e1828b1d261a6c25480c3001e027c2d28ca11d261a6c254865f0166001426f81dd0fba097408480a3014a07ec02a82e5005e08842b98f62801f004c763800e802702cc15486610002004c1208a0080270aa404c820b1aae2e743048367199d003e7b387d6801b1f7c141800d0fa61edc0078ba9101d003e15187df052e0052006c7b70fbe175413f828f001a003c330880f0fbe056c008400f8fbe09fc3db828f011600e2006c7df04fe1edc14785d50fea10641a7880b001a203c0008ca5001100363ef827f0baa1edc14781d90fbe10740ad80288017088c10840098fc60a0c3f180090f92002c3ea8ba90546204c7ad80148017094c4068413101a1f8c79c87c280131f8c40687bb054a0a4c157400586323a4a000cc23001a000425d8085003e001428c800d000212ec04285a1001200d416987250a2e0074297800f0046008400589791a6e005a005c01d001e00342d080010976170400d80050012) (q (ReplayFast.packedGroup 1 0x600280090f820004003400580121f1c3e087c511460012001c2830005002600683e9001e01441548cb50d3612a42d586610166310c3ee839d083a) (ReplayFast.packedGroup 0 0x1800b00121f0414187c5082600043e58f570f85))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20651 : (runProg 6 (evenMask 217) (s20651,get4 s20651 0) p20651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h62 h64 h70 h76 h78 h79 h80 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s20651 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4885 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1292,Z7195,Z1292,Z1292⟩,(R u109 Z2314 109),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z5776 u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z7464,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,(R u49 Z2576 49),Z3639⟩,⟨⟨Z970,(R (R (R Z6566 u28 28) u64 64) u128 128),Z970,Z970⟩,⟨Z1876,Z7641,Z1876,Z1876⟩,(R Z2786 u126 126),(R (R (R Z4030 u8 8) u72 72) u112 112)⟩,⟨⟨Z1105,(R Z6941 u70 70),Z1105,Z1105⟩,⟨Z2060,(R (R Z7847 u64 64) u128 128),Z2060,Z2060⟩,(R u62 (R u26 Z2965 26) 62),Z4726⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5483 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u26 Z1330 26) u28 28),Z7236,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,(R u45 (R u43 Z2383 43) 45),Z3373⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z5831 u112 112),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R Z1598 u15 15),Z7508,(R Z1598 u15 15),(R Z1598 u15 15)⟩,Z2650,Z3762⟩,⟨⟨Z1008,(R Z6718 u70 70),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R (R Z7687 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2830,Z4480⟩,⟨⟨Z1130,(R Z6967 u70 70),Z1130,Z1130⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3031 107),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5561 u87 87) u112 112),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1409,(R (R Z7291 u64 64) u128 128),Z1409,Z1409⟩,(R u113 Z2510 113),Z3500⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z6058 u70 70),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1742,Z7567,Z1742,Z1742⟩,Z2675,Z3817⟩,⟨⟨Z1032,(R (R Z6828 u64 64) u128 128),Z1032,Z1032⟩,⟨Z1986,(R (R (R Z7753 u28 28) u64 64) u128 128),Z1986,Z1986⟩,Z2856,(R Z4560 u96 96)⟩,⟨⟨Z1154,(R (R Z6997 u28 28) u70 70),Z1154,Z1154⟩,(R u43 Z2224 43),(R Z3099 u128 128),(R (R (R Z4839 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5712 u96 96) u112 112),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1490,Z7421,Z1490,Z1490⟩,(R u49 Z2528 49),Z3566⟩,⟨⟨Z883,Z6386,Z883,Z883⟩,⟨(R u107 Z1819 107),Z7608,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2734,Z3876⟩,⟨⟨Z1078,(R Z6902 u70 70),Z1078,Z1078⟩,⟨Z2034,Z7813,Z2034,Z2034⟩,(R Z2892 u128 128),Z4636⟩,⟨⟨Z1205,Z7070,Z1205,Z1205⟩,(R u43 Z2245 43),(R u109 Z3151 109),(R (R (R Z4864 u8 8) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4893 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1304 u90 90),Z7209,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u109 Z2323 109),(R Z3263 u111 111)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z5785 u96 96),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z7474,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,(R u113 Z2603 113),Z3708⟩,⟨⟨Z986,(R (R Z6599 u64 64) u128 128),Z986,Z986⟩,⟨Z1880,Z7656,Z1880,Z1880⟩,Z2797,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1109,(R Z6946 u70 70),Z1109,Z1109⟩,⟨Z2076,(R (R Z7852 u64 64) u128 128),Z2076,Z2076⟩,(R (R Z2994 u90 90) u126 126),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5522 u87 87) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1387,(R (R (R Z7256 u28 28) u64 64) u128 128),Z1387,Z1387⟩,(R (R Z2458 u16 16) u64 64),Z3382⟩,⟨⟨Z512,(R Z5856 u112 112),Z512,Z512⟩,⟨(R u79 Z1617 79),Z7517,(R u79 Z1617 79),(R u79 Z1617 79)⟩,Z2654,Z3767⟩,⟨⟨Z1019,Z6750,Z1019,Z1019⟩,⟨Z1955,Z7708,Z1955,Z1955⟩,(R Z2837 u87 87),(R Z4496 u112 112)⟩,⟨⟨Z1139,(R (R Z6972 u28 28) u70 70),Z1139,Z1139⟩,Z2176,(R u107 Z3042 107),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5574 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),Z7404,(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,(R u113 Z2515 113),Z3517⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z6082 u70 70),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1768,Z7573,Z1768,Z1768⟩,(R u49 Z2682 49),Z3830⟩,⟨⟨Z1038,(R (R (R Z6847 u28 28) u64 64) u128 128),Z1038,Z1038⟩,⟨(R Z1993 u70 70),(R (R (R Z7765 u28 28) u64 64) u128 128),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2869,(R (R Z4572 u96 96) u112 112)⟩,⟨⟨Z1158,(R Z7012 u70 70),Z1158,Z1158⟩,(R u107 Z2229 107),(R Z3103 u128 128),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5739,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1499,Z7427,Z1499,Z1499⟩,(R u49 Z2532 49),Z3591⟩,⟨⟨Z922,(R (R Z6446 u64 64) u128 128),Z922,Z922⟩,⟨Z1833,(R (R Z7617 u64 64) u128 128),Z1833,Z1833⟩,(R u62 Z2754 62),Z3882⟩,⟨⟨Z1093,(R Z6911 u70 70),Z1093,Z1093⟩,⟨(R Z2043 u111 111),(R (R Z7822 u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u113 Z2924 113),(R Z4656 u112 112)⟩,⟨⟨Z1219,(R (R Z7094 u64 64) u128 128),Z1219,Z1219⟩,(R u43 (R u12 Z2249 12) 43),(R (R u62 Z3181 62) u64 64),(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4898 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1313 26),Z7215,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u45 Z2331 45),Z3325⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5797 u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1576,(R (R Z7485 u64 64) u128 128),Z1576,Z1576⟩,(R u113 Z2613 113),Z3722⟩,⟨⟨Z992,(R (R Z6650 u64 64) u128 128),Z992,Z992⟩,⟨Z1886,Z7669,Z1886,Z1886⟩,Z2810,(R Z4378 u87 87)⟩,⟨⟨Z1113,(R (R (R Z6958 u64 64) u70 70) u128 128),Z1113,Z1113⟩,(R Z2096 u112 112),(R (R Z2998 u90 90) u126 126),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5534 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1391,Z7273,Z1391,Z1391⟩,(R u49 Z2495 49),Z3434⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z5867 u112 112),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R (R Z1649 u16 16) u64 64),Z7534,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2664,Z3793⟩,⟨⟨Z1023,(R (R Z6792 u64 64) u128 128),Z1023,Z1023⟩,⟨Z1962,(R (R Z7722 u64 64) u128 128),Z1962,Z1962⟩,Z2841,Z4524⟩,⟨⟨(R Z1145 u70 70),(R Z6977 u70 70),(R Z1145 u70 70),(R Z1145 u70 70)⟩,Z2201,(R (R Z3074 u28 28) u64 64),(R (R (R Z4817 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5653 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z7411,(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,(R u113 Z2520 113),Z3525⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6186,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z7581,Z1778,Z1778⟩,(R u113 Z2712 113),Z3860⟩,⟨⟨Z1046,(R (R Z6868 u64 64) u128 128),Z1046,Z1046⟩,⟨Z2006,(R (R Z7781 u64 64) u128 128),Z2006,Z2006⟩,Z2876,(R Z4586 u96 96)⟩,⟨⟨Z1162,(R (R (R Z7026 u64 64) u70 70) u128 128),Z1162,Z1162⟩,(R u107 Z2234 107),(R u62 (R u45 Z3111 45) 62),(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5754 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1513 u77 77),Z7432,(R Z1513 u77 77),(R Z1513 u77 77)⟩,(R u113 Z2552 113),Z3615⟩,⟨⟨(R Z933 u90 90),Z6486,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1850,Z7628,Z1850,Z1850⟩,Z2773,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z1097,(R Z6932 u70 70),Z1097,Z1097⟩,⟨(R Z2048 u111 111),(R (R Z7831 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2942,Z4680⟩,⟨⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z7136 u28 28) u64 64) u128 128),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,(R u107 Z2271 107),Z3211,(R (R Z4875 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5367,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1317 26),Z7227,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u62 (R u45 Z2337 45) 62),Z3353⟩,⟨⟨(R u65 Z440 65),(R Z5810 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1583,Z7490,Z1583,Z1583⟩,Z2626,Z3758⟩,⟨⟨Z999,Z6694,Z999,Z999⟩,⟨Z1890,Z7678,Z1890,Z1890⟩,Z2818,(R Z4412 u87 87)⟩,⟨⟨Z1123,(R Z6962 u70 70),Z1123,Z1123⟩,(R (R Z2101 u72 72) u112 112),(R u43 Z3011 43),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5542 u87 87) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1395,(R (R Z7282 u64 64) u128 128),Z1395,Z1395⟩,(R u113 Z2506 113),Z3491⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z6034 u70 70),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7560 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2671,Z3800⟩,⟨⟨Z1028,Z6806,Z1028,Z1028⟩,⟨Z1975,(R (R Z7731 u64 64) u128 128),Z1975,Z1975⟩,Z2847,Z4540⟩,⟨⟨Z1150,(R Z6986 u70 70),Z1150,Z1150⟩,Z2206,Z3087,(R (R (R Z4822 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5671 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1484,Z7416,Z1484,Z1484⟩,(R u49 Z2524 49),Z3550⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6302,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R Z7593 u28 28),Z1782,Z1782⟩,(R u113 Z2719 113),Z3868⟩,⟨⟨Z1067,(R (R Z6882 u64 64) u128 128),Z1067,Z1067⟩,⟨Z2025,(R (R Z7795 u64 64) u128 128),Z2025,Z2025⟩,Z2885,Z4608⟩,⟨⟨Z1166,(R (R (R Z7033 u64 64) u70 70) u128 128),Z1166,Z1166⟩,(R (R u107 Z2241 107) u111 111),(R u109 Z3143 109),(R (R (R Z4859 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5769 u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1519,(R (R (R Z7452 u28 28) u64 64) u128 128),Z1519,Z1519⟩,(R u113 Z2556 113),Z3620⟩,⟨⟨Z957,(R (R Z6530 u64 64) u128 128),Z957,Z957⟩,⟨Z1867,Z7636,Z1867,Z1867⟩,(R Z2782 u126 126),(R (R (R Z4010 u8 8) u72 72) u96 96)⟩,⟨⟨Z1101,(R Z6937 u70 70),Z1101,Z1101⟩,⟨Z2052,(R (R Z7841 u64 64) u128 128),Z2052,Z2052⟩,(R u26 Z2956 26),(R Z4696 u112 112)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R (R Z7171 u64 64) u128 128),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,(R u45 Z2301 45),(R Z3236 u64 64),(R (R Z4880 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4889 u8 8) u72 72) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1293,Z7198,Z1293,Z1293⟩,(R u109 Z2315 109),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z270 u8 8),(R (R Z5779 u96 96) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (R Z7467 u64 64) u128 128),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,(R u49 Z2579 49),Z3641⟩,⟨⟨(R Z983 u87 87),(R (R (R Z6567 u28 28) u64 64) u128 128),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1877,(R (R Z7642 u64 64) u128 128),Z1877,Z1877⟩,Z2787,(R (R (R Z4032 u8 8) u72 72) u112 112)⟩,⟨⟨Z1106,(R Z6942 u70 70),Z1106,Z1106⟩,⟨Z2061,(R (R Z7848 u64 64) u128 128),Z2061,Z2061⟩,Z2975,Z4728⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5484,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,(R (R Z7237 u64 64) u128 128),Z1360,Z1360⟩,(R u45 (R u43 Z2393 43) 45),Z3375⟩,⟨⟨(R u78 Z492 78),Z5839,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u79 Z1610 79),(R (R Z7511 u64 64) u128 128),(R u79 Z1610 79),(R u79 Z1610 79)⟩,Z2651,Z3763⟩,⟨⟨Z1016,(R Z6719 u70 70),Z1016,Z1016⟩,⟨Z1939,(R Z7693 u28 28),Z1939,Z1939⟩,Z2834,Z4484⟩,⟨⟨Z1132,(R Z6969 u70 70),Z1132,Z1132⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3033 107),(R (R (R Z4808 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5566 u87 87),Z88,Z88⟩,⟨Z1410,(R (R Z7292 u64 64) u128 128),Z1410,Z1410⟩,(R u113 Z2511 113),Z3501⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z6062 u28 28) u70 70),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1754,(R Z7568 u28 28),Z1754,Z1754⟩,Z2676,Z3818⟩,⟨⟨Z1033,Z6834,Z1033,Z1033⟩,⟨Z1990,(R (R (R Z7758 u28 28) u64 64) u128 128),Z1990,Z1990⟩,Z2859,(R Z4564 u96 96)⟩,⟨⟨Z1155,(R (R (R (R Z7000 u28 28) u64 64) u70 70) u128 128),Z1155,Z1155⟩,(R u43 Z2225 43),(R Z3100 u128 128),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5713 u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1493,(R (R Z7422 u64 64) u128 128),Z1493,Z1493⟩,(R u49 Z2529 49),Z3569⟩,⟨⟨(R u26 Z894 26),Z6394,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1827 107),(R (R Z7611 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u62 Z2748 62),Z3878⟩,⟨⟨(R Z1089 u87 87),(R Z6904 u70 70),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2035,(R (R Z7814 u64 64) u128 128),Z2035,Z2035⟩,Z2893,Z4640⟩,⟨⟨Z1206,Z7075,Z1206,Z1206⟩,(R u43 (R u12 Z2246 12) 43),(R Z3153 u126 126),(R (R (R Z4865 u8 8) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4894 u8 8) u72 72) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1305 u90 90),Z7210,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u109 Z2325 109),Z3319⟩,⟨⟨Z300,Z5789,Z300,Z300⟩,⟨Z1572,(R (R Z7478 u64 64) u128 128),Z1572,Z1572⟩,(R u113 Z2604 113),Z3710⟩,⟨⟨(R Z988 u87 87),(R (R Z6626 u64 64) u128 128),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1881,(R (R Z7659 u64 64) u128 128),Z1881,Z1881⟩,Z2807,(R Z4313 u87 87)⟩,⟨⟨Z1110,(R Z6947 u70 70),Z1110,Z1110⟩,Z2078,(R (R Z2995 u90 90) u126 126),(R (R (R Z4789 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5527 u87 87) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,(R (R Z7264 u64 64) u128 128),Z1388,Z1388⟩,(R (R Z2460 u16 16) u64 64),Z3388⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z5857,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1620 u87 87) u96 96),Z7518,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,Z2659,Z3769⟩,⟨⟨Z1020,Z6760,Z1020,Z1020⟩,⟨Z1956,(R (R Z7711 u64 64) u128 128),Z1956,Z1956⟩,(R Z2838 u87 87),Z4504⟩,⟨⟨(R Z1142 u70 70),(R Z6973 u70 70),(R Z1142 u70 70),(R Z1142 u70 70)⟩,Z2177,(R u107 Z3044 107),(R (R (R Z4814 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5576 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1461 u90 90) u96 96),Z7405,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,(R u113 Z2516 113),Z3519⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z6094 u70 70),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1771,Z7574,Z1771,Z1771⟩,(R u49 Z2688 49),Z3854⟩,⟨⟨Z1040,Z6851,Z1040,Z1040⟩,⟨(R Z1994 u70 70),(R (R (R Z7767 u28 28) u64 64) u128 128),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2870,(R Z4576 u96 96)⟩,⟨⟨Z1159,(R (R (R Z7015 u64 64) u70 70) u128 128),Z1159,Z1159⟩,(R u107 Z2230 107),(R Z3104 u128 128),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z5744 u112 112),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1501,Z7428,Z1501,Z1501⟩,(R u113 Z2549 113),Z3609⟩,⟨⟨(R Z930 u90 90),Z6450,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,(R (R Z7622 u64 64) u128 128),Z1837,Z1837⟩,Z2757,Z3883⟩,⟨⟨(R Z1094 u87 87),(R Z6912 u70 70),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z2044 u111 111),(R (R Z7826 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u113 Z2928 113),Z4664⟩,⟨⟨(R Z1224 u8 8),(R (R Z7106 u64 64) u128 128),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u43 Z2250 43),(R (R u62 Z3182 62) u64 64),(R (R (R Z4871 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4902 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1314 26),Z7222,(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u62 (R u45 Z2332 45) 62),Z3328⟩,⟨⟨Z406,Z5798,Z406,Z406⟩,⟨Z1577,(R (R Z7487 u64 64) u128 128),Z1577,Z1577⟩,(R u113 Z2614 113),Z3733⟩,⟨⟨Z993,Z6674,Z993,Z993⟩,⟨Z1887,(R (R Z7672 u64 64) u128 128),Z1887,Z1887⟩,Z2811,(R Z4396 u87 87)⟩,⟨⟨Z1114,(R Z6959 u70 70),Z1114,Z1114⟩,(R (R Z2097 u72 72) u112 112),(R u43 Z3005 43),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5536 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1392,Z7274,Z1392,Z1392⟩,(R u49 Z2497 49),Z3447⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z5954 u70 70),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7538 u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2665,Z3794⟩,⟨⟨Z1025,Z6795,Z1025,Z1025⟩,⟨Z1963,Z7723,Z1963,Z1963⟩,Z2843,Z4528⟩,⟨⟨(R Z1146 u70 70),(R Z6978 u70 70),(R Z1146 u70 70),(R Z1146 u70 70)⟩,Z2202,(R (R Z3075 u28 28) u64 64),(R (R (R Z4818 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5658 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1466,Z7412,Z1466,Z1466⟩,(R u113 Z2521 113),Z3545⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6206,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z7583,Z1779,Z1779⟩,(R u113 Z2713 113),Z3861⟩,⟨⟨Z1063,(R (R Z6877 u64 64) u128 128),Z1063,Z1063⟩,⟨Z2017,(R (R Z7786 u64 64) u128 128),Z2017,Z2017⟩,Z2878,Z4589⟩,⟨⟨Z1163,(R Z7027 u70 70),Z1163,Z1163⟩,(R u107 Z2238 107),(R u62 (R u45 Z3113 45) 62),(R (R (R Z4854 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5756 u96 96) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1515 u77 77),(R (R Z7433 u64 64) u128 128),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u113 Z2553 113),Z3616⟩,⟨⟨(R Z934 u90 90),(R (R Z6490 u64 64) u128 128),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1853,(R (R Z7629 u64 64) u128 128),Z1853,Z1853⟩,Z2776,(R (R (R Z3996 u8 8) u72 72) u87 87)⟩,⟨⟨Z1098,(R Z6933 u70 70),Z1098,Z1098⟩,⟨Z2049,(R (R Z7832 u64 64) u128 128),Z2049,Z2049⟩,Z2946,Z4684⟩,⟨⟨(R (R Z1250 u72 72) u87 87),(R (R Z7144 u64 64) u128 128),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,(R u107 Z2276 107),(R Z3232 u64 64),(R (R Z4876 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5376 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1324 26),Z7232,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u109 Z2360 109),Z3357⟩,⟨⟨(R u65 Z446 65),(R Z5818 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1585,Z7497,Z1585,Z1585⟩,Z2628,Z3759⟩,⟨⟨Z1001,(R (R Z6698 u64 64) u128 128),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R (R Z7681 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2819,(R Z4420 u87 87)⟩,⟨⟨Z1125,(R Z6963 u70 70),Z1125,Z1125⟩,(R u45 (R u43 Z2103 43) 45),(R u43 Z3016 43),(R (R (R Z4803 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5543 u87 87) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1397,Z7283,Z1397,Z1397⟩,(R u113 Z2507 113),Z3495⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z6042 u70 70),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7562,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2672,Z3810⟩,⟨⟨Z1029,Z6814,Z1029,Z1029⟩,⟨Z1980,(R (R Z7732 u64 64) u128 128),Z1980,Z1980⟩,Z2850,Z4544⟩,⟨⟨Z1151,(R Z6987 u70 70),Z1151,Z1151⟩,(R u43 Z2213 43),Z3093,(R (R (R Z4823 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨Z141,(R Z5693 u112 112),Z141,Z141⟩,⟨Z1487,Z7417,Z1487,Z1487⟩,(R u49 Z2525 49),Z3551⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6306,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2720 113),Z3873⟩,⟨⟨Z1068,(R (R Z6883 u64 64) u128 128),Z1068,Z1068⟩,⟨Z2026,(R (R Z7796 u64 64) u128 128),Z2026,Z2026⟩,(R Z2887 u128 128),Z4612⟩,⟨⟨Z1167,(R (R (R Z7035 u64 64) u70 70) u128 128),Z1167,Z1167⟩,Z2242,(R u109 Z3145 109),(R (R (R Z4861 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5770 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1520 26),Z7456,(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2557 113),Z3632⟩,⟨⟨Z958,(R Z6554 u28 28),Z958,Z958⟩,⟨Z1869,Z7637,Z1869,Z1869⟩,Z2783,(R (R (R Z4012 u8 8) u72 72) u96 96)⟩,⟨⟨Z1102,(R Z6938 u70 70),Z1102,Z1102⟩,⟨Z2054,(R (R Z7842 u64 64) u128 128),Z2054,Z2054⟩,(R u62 Z2958 62),(R Z4700 u112 112)⟩,⟨⟨Z1254,(R (R Z7172 u64 64) u128 128),Z1254,Z1254⟩,(R u45 Z2309 45),Z3250,(R (R Z4882 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4890 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1301 u90 90),(R (R Z7201 u64 64) u128 128),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u109 Z2316 109),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5780 u96 96) u112 112),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z7469,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,(R u49 Z2588 49),Z3680⟩,⟨⟨(R Z984 u87 87),(R (R Z6597 u64 64) u128 128),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1878,(R Z7648 u28 28),Z1878,Z1878⟩,Z2795,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z1107,(R Z6944 u70 70),Z1107,Z1107⟩,⟨Z2063,(R (R Z7850 u64 64) u128 128),Z2063,Z2063⟩,Z2986,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1371,(R (R Z7247 u64 64) u128 128),Z1371,Z1371⟩,(R u45 (R u43 Z2394 43) 45),Z3378⟩,⟨⟨(R u78 Z503 78),Z5842,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1611,Z7515,Z1611,Z1611⟩,Z2652,Z3764⟩,⟨⟨Z1017,(R Z6727 u70 70),Z1017,Z1017⟩,⟨Z1943,(R (R (R Z7696 u28 28) u64 64) u128 128),Z1943,Z1943⟩,(R Z2835 u87 87),Z4488⟩,⟨⟨Z1134,(R (R (R Z6970 u64 64) u70 70) u128 128),Z1134,Z1134⟩,Z2155,(R u107 Z3035 107),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5572 u87 87) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1412,Z7398,Z1412,Z1412⟩,(R u113 Z2512 113),Z3505⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z6070 u70 70),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1755,Z7569,Z1755,Z1755⟩,Z2677,Z3825⟩,⟨⟨Z1034,Z6835,Z1034,Z1034⟩,⟨(R Z1991 u70 70),(R (R (R Z7762 u28 28) u64 64) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R Z2864 u64 64),(R Z4566 u96 96)⟩,⟨⟨Z1156,(R Z7005 u70 70),Z1156,Z1156⟩,(R u107 Z2226 107),(R Z3101 u128 128),(R (R (R Z4844 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5716 u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1494,Z7423,Z1494,Z1494⟩,(R u49 Z2530 49),Z3575⟩,⟨⟨Z906,(R (R Z6397 u64 64) u128 128),Z906,Z906⟩,⟨(R u107 Z1828 107),Z7614,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u62 Z2749 62),Z3880⟩,⟨⟨(R Z1090 u87 87),(R Z6905 u70 70),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2038,(R (R Z7816 u64 64) u128 128),Z2038,Z2038⟩,(R u49 Z2902 49),Z4648⟩,⟨⟨Z1210,Z7076,Z1210,Z1210⟩,(R u43 Z2247 43),(R u62 Z3176 62),(R (R (R Z4867 u8 8) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4895 u8 8) u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1306,Z7211,Z1306,Z1306⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3321⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z5791 u112 112),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1573,(R (R Z7482 u64 64) u128 128),Z1573,Z1573⟩,(R u113 Z2605 113),Z3713⟩,⟨⟨Z989,Z6638,Z989,Z989⟩,⟨Z1882,Z7663,Z1882,Z1882⟩,Z2808,(R Z4315 u87 87)⟩,⟨⟨Z1111,(R Z6952 u70 70),Z1111,Z1111⟩,Z2081,(R Z2996 u90 90),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5532 u87 87) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,Z7268,Z1389,Z1389⟩,(R u49 Z2490 49),Z3390⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z5859,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z7521 u64 64) u128 128),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,Z2661,Z3773⟩,⟨⟨Z1021,(R (R Z6763 u64 64) u128 128),Z1021,Z1021⟩,⟨Z1959,Z7714,Z1959,Z1959⟩,(R Z2839 u87 87),(R Z4514 u96 96)⟩,⟨⟨Z1143,(R Z6974 u70 70),Z1143,Z1143⟩,Z2178,(R u107 Z3045 107),(R (R (R Z4815 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5578 u87 87) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),Z7406,(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,(R u113 Z2518 113),Z3521⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R (R Z6098 u64 64) u70 70) u128 128),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1774,Z7576,Z1774,Z1774⟩,(R u49 Z2694 49),Z3858⟩,⟨⟨Z1042,(R (R Z6855 u64 64) u128 128),Z1042,Z1042⟩,⟨(R Z1995 u70 70),(R (R (R Z7768 u28 28) u64 64) u128 128),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2872,(R Z4578 u96 96)⟩,⟨⟨Z1160,(R Z7018 u70 70),Z1160,Z1160⟩,(R u107 Z2232 107),Z3105,(R (R (R Z4849 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5746 u112 112),Z194,Z194⟩,⟨Z1507,Z7429,Z1507,Z1507⟩,(R u113 Z2550 113),Z3613⟩,⟨⟨(R Z931 u90 90),(R Z6454 u28 28),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1847,Z7623,Z1847,Z1847⟩,Z2764,Z3884⟩,⟨⟨Z1095,(R Z6913 u70 70),Z1095,Z1095⟩,⟨(R Z2046 u111 111),Z7828,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u113 Z2934 113),Z4672⟩,⟨⟨(R Z1227 u8 8),(R (R Z7117 u64 64) u128 128),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u43 (R u12 Z2252 12) 43),(R u62 Z3183 62),(R (R Z4872 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5334 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1315 26),Z7223,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u45 Z2334 45),Z3351⟩,⟨⟨(R u1 Z414 1),(R Z5802 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1579,(R (R Z7488 u64 64) u128 128),Z1579,Z1579⟩,(R u113 Z2616 113),Z3739⟩,⟨⟨Z995,Z6682,Z995,Z995⟩,⟨Z1888,Z7676,Z1888,Z1888⟩,Z2812,(R Z4400 u87 87)⟩,⟨⟨Z1115,(R Z6960 u70 70),Z1115,Z1115⟩,(R (R Z2099 u72 72) u112 112),(R u43 Z3007 43),(R (R (R Z4799 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5537 u87 87) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,(R (R Z7277 u64 64) u128 128),Z1393,Z1393⟩,(R u49 Z2500 49),Z3488⟩,⟨⟨(R u107 Z558 107),Z6014,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z7545 u64 64) u128 128),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2667,Z3795⟩,⟨⟨Z1026,Z6797,Z1026,Z1026⟩,⟨Z1970,(R (R Z7726 u64 64) u128 128),Z1970,Z1970⟩,Z2844,Z4532⟩,⟨⟨(R Z1147 u70 70),(R Z6980 u70 70),(R Z1147 u70 70),(R Z1147 u70 70)⟩,Z2203,(R (R Z3078 u28 28) u64 64),(R (R (R Z4820 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5666 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1477,Z7414,Z1477,Z1477⟩,Z2522,Z3546⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6218,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z7584,Z1780,Z1780⟩,(R u113 Z2714 113),Z3863⟩,⟨⟨Z1064,Z6879,Z1064,Z1064⟩,⟨Z2021,(R (R Z7790 u64 64) u128 128),Z2021,Z2021⟩,Z2879,Z4600⟩,⟨⟨Z1164,(R (R (R Z7030 u64 64) u70 70) u128 128),Z1164,Z1164⟩,(R u107 Z2239 107),(R u62 (R u45 Z3115 45) 62),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5757 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1516 u77 77),Z7440,(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u113 Z2554 113),Z3618⟩,⟨⟨Z936,Z6506,Z936,Z936⟩,⟨Z1856,(R (R Z7631 u64 64) u128 128),Z1856,Z1856⟩,Z2779,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1099,(R Z6934 u70 70),Z1099,Z1099⟩,⟨Z2050,(R (R Z7836 u64 64) u128 128),Z2050,Z2050⟩,(R u62 Z2947 62),Z4690⟩,⟨⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R Z7162 u64 64) u128 128),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,(R u45 Z2299 45),(R Z3234 u64 64),(R (R (R Z4878 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5384,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1325 26),Z7233,(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u109 (R u78 Z2362 78) 109),Z3359⟩,⟨⟨(R Z455 u77 77),Z5819,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1587,(R (R Z7500 u64 64) u128 128),Z1587,Z1587⟩,Z2645,Z3760⟩,⟨⟨Z1002,(R (R Z6706 u64 64) u128 128),Z1002,Z1002⟩,⟨(R u109 Z1924 109),Z7683,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2821,Z4470⟩,⟨⟨Z1126,(R Z6964 u70 70),Z1126,Z1126⟩,(R u109 (R u107 Z2129 107) 109),(R u43 Z3018 43),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5546 u87 87) u96 96) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1398,(R (R Z7286 u64 64) u128 128),Z1398,Z1398⟩,(R u113 Z2508 113),Z3496⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z6046 u70 70),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7563 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2673,Z3813⟩,⟨⟨Z1030,(R (R Z6817 u64 64) u128 128),Z1030,Z1030⟩,⟨Z1981,(R (R (R Z7740 u28 28) u64 64) u128 128),Z1981,Z1981⟩,Z2852,Z4550⟩,⟨⟨Z1152,(R Z6988 u70 70),Z1152,Z1152⟩,(R u43 Z2214 43),Z3094,(R (R (R Z4825 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5701 u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1488,Z7418,Z1488,Z1488⟩,(R u49 Z2526 49),Z3563⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),Z7601,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2725 113),Z3874⟩,⟨⟨Z1076,(R Z6886 u70 70),Z1076,Z1076⟩,⟨Z2029,(R (R Z7807 u64 64) u128 128),Z2029,Z2029⟩,(R Z2888 u128 128),Z4620⟩,⟨⟨Z1201,(R (R (R Z7036 u64 64) u70 70) u128 128),Z1201,Z1201⟩,(R u43 Z2243 43),(R u109 Z3147 109),(R (R (R Z4862 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),(R (R Z5774 u96 96) u112 112),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1521,Z7457,Z1521,Z1521⟩,(R u113 Z2558 113),Z3633⟩,⟨⟨Z959,(R Z6561 u28 28),Z959,Z959⟩,⟨Z1870,Z7638,Z1870,Z1870⟩,(R Z2784 u126 126),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z1103,(R Z6939 u70 70),Z1103,Z1103⟩,⟨Z2055,Z7844,Z2055,Z2055⟩,(R u62 (R u26 Z2959 26) 62),(R Z4708 u112 112)⟩,⟨⟨(R u26 Z1255 26),Z7189,(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u45 Z2311 45),Z3252,(R (R Z4883 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4891 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1302 u90 90),Z7203,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u109 Z2322 109),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z272 u14 14),(R (R Z5782 u96 96) u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u78 Z1553 78),(R (R Z7473 u64 64) u128 128),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2602 113),Z3684⟩,⟨⟨(R Z985 u87 87),(R (R Z6598 u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1879,(R (R (R Z7651 u28 28) u64 64) u128 128),Z1879,Z1879⟩,Z2796,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z1108,(R (R (R Z6945 u64 64) u70 70) u128 128),Z1108,Z1108⟩,⟨Z2066,(R (R Z7851 u64 64) u128 128),Z2066,Z2066⟩,(R Z2993 u126 126),(R (R (R Z4785 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5499 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1383 u28 28),(R Z7253 u28 28),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R Z2457 u16 16),Z3380⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5843 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u79 Z1614 79),Z7516,(R u79 Z1614 79),(R u79 Z1614 79)⟩,Z2653,Z3765⟩,⟨⟨Z1018,(R (R (R Z6730 u64 64) u70 70) u128 128),Z1018,Z1018⟩,⟨Z1953,(R (R Z7704 u64 64) u128 128),Z1953,Z1953⟩,(R Z2836 u87 87),Z4492⟩,⟨⟨Z1136,(R Z6971 u70 70),Z1136,Z1136⟩,Z2175,(R u107 Z3037 107),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5573 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1448,Z7402,Z1448,Z1448⟩,(R u113 Z2513 113),Z3506⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R Z6074 u70 70),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1756,Z7571,Z1756,Z1756⟩,Z2678,Z3829⟩,⟨⟨Z1035,(R (R Z6838 u64 64) u128 128),Z1035,Z1035⟩,⟨(R Z1992 u70 70),(R Z7764 u28 28),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2867,(R Z4568 u96 96)⟩,⟨⟨Z1157,(R (R (R Z7008 u64 64) u70 70) u128 128),Z1157,Z1157⟩,(R u107 Z2228 107),Z3102,(R (R Z4845 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5738 u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1497,Z7425,Z1497,Z1497⟩,(R u49 Z2531 49),Z3589⟩,⟨⟨Z921,(R (R Z6399 u64 64) u128 128),Z921,Z921⟩,⟨(R u107 Z1830 107),Z7615,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2750,Z3881⟩,⟨⟨(R Z1091 u87 87),(R Z6910 u70 70),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2041,(R (R Z7817 u64 64) u128 128),Z2041,Z2041⟩,(R u113 Z2921 113),Z4652⟩,⟨⟨Z1212,(R (R Z7081 u64 64) u128 128),Z1212,Z1212⟩,(R u43 Z2248 43),(R (R u62 Z3180 62) u64 64),(R (R Z4868 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4897 u8 8) u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1312 26),(R (R Z7214 u64 64) u128 128),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u45 Z2330 45),Z3322⟩,⟨⟨(R Z323 u8 8),Z5792,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1574,Z7484,Z1574,Z1574⟩,(R u113 Z2612 113),Z3719⟩,⟨⟨Z990,Z6646,Z990,Z990⟩,⟨Z1885,(R (R Z7666 u64 64) u128 128),Z1885,Z1885⟩,Z2809,(R Z4374 u87 87)⟩,⟨⟨Z1112,(R Z6955 u70 70),Z1112,Z1112⟩,Z2087,(R (R Z2997 u90 90) u126 126),(R (R (R Z4794 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5533 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1390,(R (R Z7271 u64 64) u128 128),Z1390,Z1390⟩,(R u49 Z2491 49),Z3433⟩,⟨⟨(R u107 Z554 107),(R Z5863 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z7530 u28 28) u64 64) u128 128),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2663,Z3774⟩,⟨⟨Z1022,Z6784,Z1022,Z1022⟩,⟨Z1960,Z7718,Z1960,Z1960⟩,Z2840,Z4520⟩,⟨⟨(R Z1144 u70 70),(R Z6975 u70 70),(R Z1144 u70 70),(R Z1144 u70 70)⟩,Z2195,Z3052,(R (R (R (R Z4816 u8 8) u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5580 u87 87) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z7410 u64 64) u128 128),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,(R u113 Z2519 113),Z3524⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z6174,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1775,(R (R Z7577 u64 64) u128 128),Z1775,Z1775⟩,(R u113 Z2708 113),Z3859⟩,⟨⟨Z1045,(R (R Z6862 u64 64) u128 128),Z1045,Z1045⟩,⟨Z1996,(R (R Z7775 u64 64) u128 128),Z1996,Z1996⟩,Z2873,(R Z4580 u96 96)⟩,⟨⟨Z1161,(R (R (R Z7021 u64 64) u70 70) u128 128),Z1161,Z1161⟩,(R u107 Z2233 107),(R u62 (R u45 Z3108 45) 62),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5749,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1510,Z7430,Z1510,Z1510⟩,(R u113 Z2551 113),Z3614⟩,⟨⟨Z932,Z6466,Z932,Z932⟩,⟨Z1849,(R (R Z7626 u64 64) u128 128),Z1849,Z1849⟩,Z2770,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z1096,(R (R (R Z6916 u64 64) u70 70) u128 128),Z1096,Z1096⟩,⟨(R Z2047 u111 111),(R (R Z7829 u64 64) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u113 Z2937 113),(R Z4676 u112 112)⟩,⟨⟨Z1240,(R (R Z7127 u64 64) u128 128),Z1240,Z1240⟩,(R u107 Z2270 107),(R (R u62 Z3184 62) u64 64),(R (R Z4873 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5339 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1316 26),(R (R Z7226 u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u62 (R u45 Z2335 45) 62),Z3352⟩,⟨⟨(R u1 Z417 1),(R Z5807 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1581,Z7489,Z1581,Z1581⟩,(R u113 Z2617 113),Z3756⟩,⟨⟨Z996,(R (R Z6686 u64 64) u128 128),Z996,Z996⟩,⟨Z1889,(R (R Z7677 u64 64) u128 128),Z1889,Z1889⟩,Z2815,(R (R Z4404 u87 87) u112 112)⟩,⟨⟨Z1122,(R (R Z6961 u28 28) u70 70),Z1122,Z1122⟩,(R (R Z2100 u72 72) u112 112),(R u43 Z3009 43),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5538 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1394,Z7278,Z1394,Z1394⟩,(R u49 Z2505 49),Z3489⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z6022,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7551 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2670,Z3799⟩,⟨⟨Z1027,(R (R Z6805 u64 64) u128 128),Z1027,Z1027⟩,⟨Z1972,(R (R Z7729 u64 64) u128 128),Z1972,Z1972⟩,Z2846,(R Z4536 u112 112)⟩,⟨⟨Z1149,(R (R (R Z6981 u64 64) u70 70) u128 128),Z1149,Z1149⟩,Z2204,Z3082,(R (R (R (R Z4821 u8 8) u72 72) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5667 u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1483,Z7415,Z1483,Z1483⟩,(R u49 Z2523 49),Z3547⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6230 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R (R Z7587 u64 64) u128 128),Z1781,Z1781⟩,(R u113 Z2718 113),Z3866⟩,⟨⟨Z1065,(R (R Z6880 u64 64) u128 128),Z1065,Z1065⟩,⟨Z2022,(R (R Z7793 u64 64) u128 128),Z2022,Z2022⟩,Z2882,(R Z4604 u112 112)⟩,⟨⟨Z1165,(R Z7032 u70 70),Z1165,Z1165⟩,(R u107 Z2240 107),(R u45 Z3121 45),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5763 u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1518 u77 77),(R (R Z7443 u64 64) u128 128),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u113 Z2555 113),Z3619⟩,⟨⟨Z941,Z6518,Z941,Z941⟩,⟨Z1866,(R (R Z7632 u64 64) u128 128),Z1866,Z1866⟩,(R Z2781 u126 126),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z1100,(R Z6935 u70 70),Z1100,Z1100⟩,⟨Z2051,(R (R Z7839 u64 64) u128 128),Z2051,Z2051⟩,Z2949,Z4692⟩,⟨⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R Z7169 u64 64) u128 128),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,(R u45 Z2300 45),(R Z3235 u64 64),(R (R Z4879 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5407,Z35,Z35⟩,⟨(R u26 Z1327 26),Z7234,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u109 (R u78 Z2364 78) 109),Z3372⟩,⟨⟨Z459,(R Z5828 u112 112),Z459,Z459⟩,⟨Z1590,Z7501,Z1590,Z1590⟩,Z2649,Z3761⟩,⟨⟨Z1005,(R (R Z6710 u64 64) u128 128),Z1005,Z1005⟩,⟨(R u109 Z1925 109),(R (R Z7684 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2827,(R Z4474 u96 96)⟩,⟨⟨Z1128,(R Z6966 u70 70),Z1128,Z1128⟩,(R u109 (R u107 Z2139 107) 109),(R u107 Z3028 107),(R (R Z4805 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5554 u87 87) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1403,(R (R Z7289 u64 64) u128 128),Z1403,Z1403⟩,(R u113 Z2509 113),Z3498⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R Z6054 u70 70),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨Z1731,(R (R Z7566 u64 64) u128 128),Z1731,Z1731⟩,Z2674,Z3816⟩,⟨⟨Z1031,Z6825,Z1031,Z1031⟩,⟨Z1983,(R (R (R Z7747 u28 28) u64 64) u128 128),Z1983,Z1983⟩,Z2853,(R Z4556 u96 96)⟩,⟨⟨Z1153,(R (R (R Z6991 u64 64) u70 70) u128 128),Z1153,Z1153⟩,(R u43 Z2222 43),Z3098,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5711 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1489,Z7419,Z1489,Z1489⟩,(R u49 Z2527 49),Z3564⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6346 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R (R Z7604 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2726 113),Z3875⟩,⟨⟨Z1077,(R (R (R Z6900 u64 64) u70 70) u128 128),Z1077,Z1077⟩,⟨Z2032,(R (R Z7811 u64 64) u128 128),Z2032,Z2032⟩,(R Z2891 u128 128),(R Z4632 u112 112)⟩,⟨⟨Z1203,(R (R Z7052 u64 64) u128 128),Z1203,Z1203⟩,(R u43 Z2244 43),(R u109 Z3150 109),(R (R (R (R Z4863 u8 8) u72 72) u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z5775 u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u62 Z1523 62),(R (R Z7460 u64 64) u128 128),(R u62 Z1523 62),(R u62 Z1523 62)⟩,Z2575,Z3635⟩,⟨⟨Z960,(R (R (R Z6565 u28 28) u64 64) u128 128),Z960,Z960⟩,⟨Z1875,Z7639,Z1875,Z1875⟩,(R Z2785 u126 126),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z1104,(R Z6940 u70 70),Z1104,Z1104⟩,⟨Z2057,(R (R Z7845 u64 64) u128 128),Z2057,Z2057⟩,(R u26 Z2962 26),Z4712⟩,⟨⟨(R u26 Z1258 26),Z7190,(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u45 Z2312 45),Z3255,(R (R (R Z4884 u8 8) u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20651 ok20651)
