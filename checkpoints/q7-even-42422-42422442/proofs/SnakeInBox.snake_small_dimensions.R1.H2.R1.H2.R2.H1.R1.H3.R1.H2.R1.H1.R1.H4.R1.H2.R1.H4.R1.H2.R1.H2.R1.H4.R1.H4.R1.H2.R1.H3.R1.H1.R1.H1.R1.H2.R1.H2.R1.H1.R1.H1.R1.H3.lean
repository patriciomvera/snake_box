import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s13999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 93467883945996) (lf 57349) (lf 57349)) (lf 1369121227708629008) (lf 16040943819) (lf 1135014321366990912)) (node (node (lf 15944059559941) (lf 458800) (lf 15944059559941) (lf 15944059559941)) (lf 35738356211743) (lf 14093884496544365527102) (lf 100062001020952)) (node (lf 29139004497941) (lf 100344237589254090412032012) (lf 3547567) (lf 7600896314765679738910)) (node (lf 125905692598437) (lf 2056347) (lf 286748) (lf 16912449632))) (node (node (node (lf 2483101701) (lf 10738630676) (lf 2483101701) (lf 2483101701)) (lf 64325255864371) (lf 9298240007368015970476) (lf 139651063988308)) (node (node (lf 774698310208405636) (lf 114361960628286) (lf 774698310208405636) (lf 774698310208405636)) (lf 1144019871287656606) (lf 3293449) (lf 1144052852273938456)) (node (lf 1261038683667218452) (lf 8707800064226900869260) (lf 3375457) (lf 1134999473396383784)) (node (lf 31339370061863) (lf 1040479) (lf 878300893987373086) (lf 9371810780636921724982))) (node (node (node (lf 2617319431) (lf 15839002732) (lf 2617319431) (lf 2617319431)) (lf 93696104730989123407855638) (lf 68727329415253) (lf 9664364560)) (node (lf 9346855575561) (lf 46734412161093) (lf 3359007) (lf 17046683676)) (node (lf 10478164980977407000588) (lf 53331750412361) (lf 3309933) (lf 112162400469046)) (node (lf 11342758052) (lf 1990851) (lf 12214255651) (lf 9372081002112122585152))) (node (node (node (lf 92918464454791) (lf 129753378816036) (lf 92918464454791) (lf 92918464454791)) (lf 11585104751532957909018) (lf 8523833403) (lf 1144006672784883736)) (node (lf 114909770817679) (lf 12101532530700077023240) (lf 3162419) (lf 98966650126366)) (node (lf 105563922088080) (lf 581655) (lf 3408255) (lf 113262583201856)) (node (lf 59926403964941) (lf 16040911015) (lf 16912769148) (lf 91268592222216)))) (node (node (node (node (lf 1138821) (lf 114358605185036) (lf 1138821) (lf 1138821)) (lf 92487031301390908245950482) (lf 1941613) (lf 13086916680)) (node (node (lf 42334217805837) (lf 13959299120) (lf 42334217805837) (lf 42334217805837)) (lf 69823216705567) (lf 2089213) (lf 131953878056984)) (node (lf 46732801187861) (lf 112713566560397) (lf 3424585) (lf 9371783745845017919518)) (node (lf 8412490009117514285188) (lf 8389402717) (lf 107214866432028) (lf 139654889193596))) (node (node (node (lf 9463472261) (lf 9932570644) (lf 9463472261) (lf 9463472261)) (lf 64325255864357) (lf 69826438324303) (lf 139651063988320)) (node (node (lf 918828891447050372) (lf 129755526299716) (lf 918828891447050372) (lf 918828891447050372)) (lf 1441187619047669808) (lf 3293453) (lf 11543085084)) (node (lf 2080612379) (lf 61028197556239) (lf 3490145) (lf 16107536428)) (node (lf 57727112241161) (lf 193520556818524) (lf 878301993499017246) (lf 1080969476167958586))) (node (node (node (lf 11208351879) (lf 747687701855387684) (lf 11208351879) (lf 11208351879)) (lf 12282380454) (lf 64328208916533) (lf 229400)) (node (lf 44531361898505) (lf 1026932878448541828) (lf 3522847) (lf 112155286896668)) (node (lf 10551960965571011592206) (lf 53331750395921) (lf 3178869) (lf 16107618358)) (node (lf 10994736873683535806474) (lf 7047258181) (lf 13087801408) (lf 139654083887188))) (node (node (node (lf 92368171745412) (lf 11140464678) (lf 92368171745412) (lf 92368171745412)) (lf 105015911276715) (lf 17114816747) (lf 12214255640)) (node (lf 114909770817673) (lf 5302214667) (lf 3359031) (lf 10603888670)) (node (lf 12886220944) (lf 1007709) (lf 13087408144) (lf 138551351017536)) (node (lf 59926403915789) (lf 1621353597059530792) (lf 1135006070465912884) (lf 9127264264)))) (node (node (node (node (lf 1204359) (lf 10738581518) (lf 1204359) (lf 1204359)) (lf 102816485367955) (lf 132507057873101) (lf 139651063988296)) (node (node (lf 81000834017453136398098442) (lf 129754318340146) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 106115691372703) (lf 2072769) (lf 6443040792)) (node (lf 98966046916740) (lf 130306960662733) (lf 3375445) (lf 1134993975838244894)) (node (lf 10847144904496058220550) (lf 6241820701) (lf 13086916636) (lf 9371864822732938641460))) (node (node (node (lf 10000375941) (lf 7674728321559367811092) (lf 10000375941) (lf 10000375941)) (lf 99517749035156) (lf 1080995317913796814) (lf 79171279847440)) (node (node (lf 43432789794827) (lf 15838576744) (lf 43432789794827) (lf 43432789794827)) (lf 175926222979120) (lf 3424537) (lf 12885426204)) (node (lf 2080595987) (lf 100949364644899552838074382) (lf 3195235) (lf 112162266251316)) (node (lf 57728185999397) (lf 1892581) (lf 107212987498526) (lf 1144016568389992506))) (node (node (node (lf 40133852209157) (lf 11006246948) (lf 40133852209157) (lf 40133852209157)) (lf 31339772813337) (lf 8523800679) (lf 819741997224149016)) (node (lf 44533509398541) (lf 40136939708425) (lf 3211559) (lf 6715371534432717832222)) (node (lf 88521357615247) (lf 132505178579089) (lf 3219847) (lf 112162668904506)) (node (lf 1053936882281627786) (lf 7852564549) (lf 688163) (lf 76974940848136))) (node (node (node (lf 9597722763) (lf 11140923430) (lf 9597722763) (lf 9597722763)) (lf 1126004372998078618) (lf 1711436586065756252) (lf 786456)) (node (lf 936836693155233928) (lf 1679437) (lf 3391803) (lf 6715425577628246376478)) (node (lf 417827) (lf 614427) (lf 548888) (lf 13825114190)) (node (lf 130303739076749) (lf 7315742763) (lf 100062001127478) (lf 129751499767816)))) (node (node (node (node (lf 1597587) (lf 114358739402766) (lf 1597587) (lf 1597587)) (lf 8929061901273685835922) (lf 132507057627309) (lf 6443139139)) (node (node (lf 95117487743109) (lf 852024) (lf 95117487743109) (lf 95117487743109)) (lf 140200551866527) (lf 3227907) (lf 138546787385368)) (node (lf 1677910023) (lf 130305886822541) (lf 3359063) (lf 16107503656)) (node (lf 1384489) (lf 16980353229) (lf 139651063988252) (lf 1144046258828066868))) (node (node (node (lf 13221666949) (lf 1310776) (lf 13221666949) (lf 13221666949)) (lf 99517749035156) (lf 16175177937) (lf 6862900443329807499280)) (node (lf 113810124972175) (lf 614467) (lf 3440925) (lf 688156)) (node (lf 12550660251) (lf 1712209) (lf 3211625) (lf 138550545711156)) (node (lf 57727649128457) (lf 1990887) (lf 107213658587176) (lf 1144019866924679232))) (node (node (node (lf 40134926082057) (lf 90166933258276) (lf 40134926082057) (lf 40134926082057)) (lf 35737953542169) (lf 8389615723) (lf 131951998779416)) (node (lf 88520417992845) (lf 57729796874249) (lf 3244331) (lf 9371702681051725103134)) (node (lf 855771900802187406) (lf 12544308438262509879316) (lf 3506557) (lf 138550948364346)) (node (lf 26941055131661) (lf 7449944167) (lf 1966115) (lf 87970057420808))) (node (node (node (lf 11476885643) (lf 107763548586026) (lf 11476885643) (lf 11476885643)) (lf 1564735) (lf 139105000063196) (lf 98961684070424)) (node (lf 1220629) (lf 59928551710733) (lf 3408193) (lf 9297978755151535980574)) (node (lf 1466531) (lf 2056413) (lf 13086818328) (lf 1966164)) (node (lf 129753983303820) (lf 16846266603) (lf 107214866645050) (lf 87970325856268))))) (node (node (node (node (node (lf 90117) (lf 9395634188) (lf 90117) (lf 90117)) (lf 1369129474381381648) (lf 16040943787) (lf 1144021520621748288)) (node (node (lf 24740957921293) (lf 6979780656) (lf 24740957921293) (lf 24740957921293)) (lf 69823350956087) (lf 14093884494345342271550) (lf 1135007169977434136)) (node (lf 46731190542357) (lf 100344827939109294114947084) (lf 3195205) (lf 837756398552432670)) (node (lf 99517145063557) (lf 137453719077018) (lf 1597468) (lf 17046683744))) (node (node (node (lf 4630585349) (lf 936836693356052500) (lf 4630585349) (lf 4630585349)) (lf 29140480991253) (lf 9298226494919463764140) (lf 138546787385379)) (node (node (lf 918813498284261508) (lf 12751536190) (lf 918813498284261508) (lf 918813498284261508)) (lf 1144019321196298398) (lf 3178765) (lf 10603446300)) (node (lf 1261038683667218440) (lf 8707854109071898132620) (lf 3408225) (lf 1144006672785342504)) (node (lf 26940786663433) (lf 778271) (lf 819741997224189982) (lf 100062001266742))) (node (node (node (lf 2617368583) (lf 15973220462) (lf 2617368583) (lf 2617368583)) (lf 93696104730989123407757334) (lf 64329148440629) (lf 16107307024)) (node (lf 26939175854093) (lf 55530505183301) (lf 3408159) (lf 1144013269854748700)) (node (lf 1279072873654468628) (lf 44535523123217) (lf 3285391) (lf 113261912113206)) (node (lf 11342758024) (lf 8929278100447367282850) (lf 13087719478) (lf 16106913876))) (node (node (node (lf 92918464454789) (lf 11006804004) (lf 92918464454789) (lf 92918464454789)) (lf 11585104751532957843482) (lf 17114833147) (lf 94563637493784)) (node (lf 88520417976457) (lf 12101532530700077006856) (lf 3195187) (lf 100066161770526)) (node (lf 10805821584) (lf 974871) (lf 3506559) (lf 12885590080)) (node (lf 26941055082509) (lf 15973802150) (lf 16913031292) (lf 93467615510536)))) (node (node (node (node (lf 1204357) (lf 9396092940) (lf 1204357) (lf 1204357)) (lf 92487031319405306755432466) (lf 68726792429613) (lf 13087014984)) (node (node (lf 80999653353768227677749252) (lf 852016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 69823216672799) (lf 2089201) (lf 1135009369000722456)) (node (lf 98966046916740) (lf 130305886871693) (lf 3391821) (lf 86867861635102)) (node (lf 8412526037914533249156) (lf 6510321693) (lf 107215269134364) (lf 9371765743541136310324))) (node (node (node (lf 10000343173) (lf 114359142055956) (lf 10000343173) (lf 10000343173)) (lf 64325255864341) (lf 69826438291535) (lf 1144052856904466556)) (node (node (lf 918828891648401540) (lf 130855037943876) (lf 918828891648401540) (lf 918828891648401540)) (lf 175926223028280) (lf 3457297) (lf 12080021532)) (node (lf 1946378259) (lf 61028197523471) (lf 3514795) (lf 94564443127852)) (node (lf 31339370061861) (lf 193520556818512) (lf 837756396002107422) (lf 131953878270010))) (node (node (node (lf 1122313) (lf 747687705076613156) (lf 1122313) (lf 1122313)) (lf 12752183462) (lf 13724936101522781798452) (lf 756691601501437976)) (node (lf 44533509398543) (lf 125357547602052) (lf 3195173) (lf 16106815516)) (node (lf 10551960982613777399830) (lf 53331750363153) (lf 3252619) (lf 138550679928886)) (node (lf 102815948431499) (lf 7047258149) (lf 1597512) (lf 1144052852273938516))) (node (node (node (lf 1006739467) (lf 91266444820518) (lf 1006739467) (lf 1006739467)) (lf 105015911211163) (lf 17114816699) (lf 12482723864)) (node (lf 720655664502898824) (lf 15772262603) (lf 3178809) (lf 10603986974)) (node (lf 303139) (lf 761883) (lf 86863767650328) (lf 139650862661696)) (node (lf 95119232770189) (lf 1621353596925313064) (lf 107214598111286) (lf 107761266884616)))) (node (node (node (node (lf 1597575) (lf 93468018163726) (lf 1597575) (lf 1597575)) (lf 133602810945683) (lf 132507057823949) (lf 927853686511222860)) (node (node (lf 81000834017453136398098436) (lf 11946328114) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 140200686117023) (lf 1974465) (lf 6443139096)) (node (lf 12080816260) (lf 130306155323533) (lf 3391829) (lf 1144001175227203614)) (node (lf 100616656707719) (lf 8389369933) (lf 13087014940) (lf 98962489638964))) (node (node (node (lf 11074117765) (lf 11007164452) (lf 11074117765) (lf 11074117765)) (lf 12148162724) (lf 1144045712696983758) (lf 1143993478645219344)) (node (node (lf 43432789794823) (lf 15972810856) (lf 43432789794823) (lf 43432789794823)) (lf 12953567392) (lf 3522841) (lf 589852)) (node (lf 3959676955) (lf 131405532717199) (lf 3260771) (lf 12080283700)) (node (lf 57727112224777) (lf 1925349) (lf 107212987596830) (lf 1135039059975962682))) (node (node (node (lf 22541666230281) (lf 90166933192740) (lf 22541666230281) (lf 22541666230281)) (lf 35737953558569) (lf 8523800631) (lf 837756396002066456)) (node (lf 44533509398537) (lf 57729796874309) (lf 3326247) (lf 6862945487022662680606)) (node (lf 105014166282383) (lf 696403) (lf 3391869) (lf 12482936890)) (node (lf 1053944578863022218) (lf 15906676933) (lf 688195) (lf 720654014831771656))) (node (node (node (lf 11476770955) (lf 129753513033766) (lf 11476770955) (lf 11476770955)) (lf 1126004372998013082) (lf 1711436586065690716) (lf 1966104)) (node (lf 936836693155217544) (lf 44535388921869) (lf 3506491) (lf 9371756724247253647390)) (node (lf 1351843) (lf 1007643) (lf 1597464) (lf 16107814990)) (node (lf 95119165653132) (lf 7449960491) (lf 1135014320695902262) (lf 130851011411976)))) (node (node (node (node (lf 7158066364012550996100) (lf 129751902421006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1482805) (lf 139104127393965) (lf 13087014996)) (node (node (lf 112709673787525) (lf 15838576696) (lf 112709673787525) (lf 112709673787525)) (lf 140200551833759) (lf 3293443) (lf 139646433230872)) (node (lf 3691192343) (lf 130306960629901) (lf 3359067) (lf 864783492264230952)) (node (lf 26940786663461) (lf 16913244364) (lf 756691601501478942) (lf 9372080995515052818484))) (node (node (node (lf 13221798021) (lf 13154648132) (lf 13221798021) (lf 13221798021)) (lf 12148048020) (lf 132507124990160) (lf 711647912404434960)) (node (lf 927820697673220230) (lf 1614019) (lf 3473693) (lf 786460)) (node (lf 12550627475) (lf 44535523156041) (lf 3228009) (lf 102266795671606)) (node (lf 57728185999369) (lf 1892547) (lf 918841537642201128) (lf 9371864829330008408128))) (node (node (node (lf 79791760605864921497911300) (lf 107763145932836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737953443865) (lf 8389615675) (lf 1134993975837704216)) (node (lf 114908697059469) (lf 12101532530700077023300) (lf 3178801) (lf 6715389548831227346974)) (node (lf 104464343359630) (lf 974931) (lf 3539325) (lf 139650460008506)) (node (lf 59926672416811) (lf 7047274535) (lf 1966147) (lf 87970057486344))) (node (node (node (lf 13624500363) (lf 114360618450986) (lf 13624500363) (lf 13624500363)) (lf 35738356244535) (lf 2089087) (lf 98962489376792)) (node (lf 15944596496403) (lf 44535388872717) (lf 3440961) (lf 9371765731446508404766)) (node (lf 88255274378863047984037892) (lf 1810587) (lf 138551552344088) (lf 16912449620)) (node (lf 129753983254668) (lf 15906726091) (lf 107215269199936) (lf 10738565132))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 104463000387596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11215908654132547092496) (lf 16846250155) (lf 112163272884296)) (node (node (lf 42333143965709) (lf 12751192112) (lf 42333143965709) (lf 42333143965709)) (lf 69823350956063) (lf 17114718399) (lf 1144014369366392856)) (node (lf 46732801155093) (lf 130306155323595) (lf 3227973) (lf 1080966175753977886)) (node (lf 99517413499013) (lf 6510321749) (lf 100066497314844) (lf 16913399932))) (node (node (node (lf 1409392645) (lf 90169885884436) (lf 1409392645) (lf 1409392645)) (lf 64324987412517) (lf 9298240007367613317292) (lf 138546787385411)) (node (node (lf 7527046280383705464964) (lf 114362363281476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1581121) (lf 3195149) (lf 11274616860)) (node (lf 1261038683667202056) (lf 8707854107422429315212) (lf 3440993) (lf 105564659515436)) (node (lf 57727649128487) (lf 1585320401457348688) (lf 819744752982736926) (lf 1135007169977778230))) (node (node (node (lf 9597689991) (lf 1310836) (lf 9597689991) (lf 9597689991)) (lf 105015642841255) (lf 68727329300565) (lf 819734303461523472)) (node (lf 44531361898509) (lf 42336097181701) (lf 3473695) (lf 131953878056988)) (node (lf 1279072873654468620) (lf 53331750412305) (lf 3342703) (lf 12214501430)) (node (lf 11342741640) (lf 7315726437) (lf 13087752250) (lf 138546787385428))) (node (node (node (lf 79174032212100) (lf 93469628776486) (lf 79174032212100) (lf 79174032212100)) (lf 11585104749883086422042) (lf 16980598971) (lf 1144008871808172056)) (node (lf 114908697043081) (lf 5302231115) (lf 3227955) (lf 102265185058846)) (node (lf 12886220958) (lf 12618104422855913029654) (lf 107213658325027) (lf 12885688384)) (node (lf 59926672416805) (lf 1621353597059760168) (lf 17047249022) (lf 9127198728)))) (node (node (node (node (lf 1597573) (lf 129751768203276) (lf 1597573) (lf 1597573)) (lf 102816619602099) (lf 68726792233005) (lf 16107724872)) (node (node (lf 81000833945388945089052676) (lf 15838576688) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 106115691405495) (lf 2089153) (lf 1144016568389681176)) (node (lf 10000416900) (lf 130306155323589) (lf 3359055) (lf 1134993975838048286)) (node (lf 8412526040113556504708) (lf 6241820749) (lf 13086818332) (lf 1080966177230372916))) (node (node (node (lf 11074084997) (lf 129752305074196) (lf 11074084997) (lf 11074084997)) (lf 64324987297813) (lf 1648378493627318350) (lf 711647907975200784)) (node (node (lf 1171471) (lf 13959495760) (lf 1171471) (lf 1171471)) (lf 175926223028272) (lf 3375385) (lf 12214255644)) (node (lf 1946378251) (lf 100949364644900102929465414) (lf 3539297) (lf 100067638165556)) (node (lf 57727649128485) (lf 843877) (lf 837756396606275614) (lf 1144016568389894202))) (node (node (node (lf 13745036271623) (lf 93469494558756) (lf 13745036271623) (lf 13745036271623)) (lf 104465887019174) (lf 13724904574675183108148) (lf 10603446296)) (node (lf 26939175837705) (lf 1026932878448541828) (lf 3227941) (lf 16106913820)) (node (lf 10551960982613777399822) (lf 132505178595533) (lf 3449251) (lf 139650191573046)) (node (lf 837764100167843978) (lf 7852630117) (lf 13691805772) (lf 1144052852273938528))) (node (node (node (lf 2885787659) (lf 11140530214) (lf 2885787659) (lf 2885787659)) (lf 138001528610987) (lf 2072701) (lf 12885426200)) (node (lf 936828446616682632) (lf 13758980235) (lf 3277113) (lf 16107421726)) (node (lf 319523) (lf 1007699) (lf 86865915133976) (lf 13690896460)) (node (lf 130303739125925) (lf 7449976939) (lf 107214598209590) (lf 114358336749576)))) (node (node (node (node (lf 1204363) (lf 9529851918) (lf 1204363) (lf 1204363)) (lf 102816619585683) (lf 132507057823917) (lf 1144026468625399884)) (node (node (lf 95117487743115) (lf 13153894456) (lf 95117487743115) (lf 95117487743115)) (lf 105015911309471) (lf 139654890127552) (lf 16106815512)) (node (lf 1677910035) (lf 130306960629957) (lf 3424597) (lf 9372080983420424912926)) (node (lf 1035920284480454790) (lf 6241755165) (lf 16107724828) (lf 1135006070466052148))) (node (node (node (lf 13221601413) (lf 11409817642) (lf 13221601413) (lf 13221601413)) (lf 12148162708) (lf 16175194349) (lf 9663905808)) (node (node (lf 87420906365067) (lf 130857722298476) (lf 87420906365067) (lf 87420906365067)) (lf 1597507) (lf 3375389) (lf 13690830876)) (node (lf 10671579283) (lf 130855844045002) (lf 3309923) (lf 12080382004)) (node (lf 31339370061833) (lf 1876163) (lf 131954482855966) (lf 9372080998813587701818))) (node (node (node (lf 40133852274697) (lf 97867541135396) (lf 40133852274697) (lf 40133852274697)) (lf 35737953558553) (lf 2056315) (lf 86866250678296)) (node (lf 10035389073414974177288) (lf 44535120437257) (lf 3162411) (lf 756691605259616286)) (node (lf 87971601793166) (lf 64327135043605) (lf 3416479) (lf 12483035194)) (node (lf 1417261) (lf 15906676901) (lf 1597524) (lf 78074452492296))) (node (node (node (lf 11476787339) (lf 11408900138) (lf 11476787339) (lf 11476787339)) (lf 1126002723126591642) (lf 16980599021) (lf 16912449560)) (node (lf 12013707411) (lf 59928551710789) (lf 3350935) (lf 6863008537417445982238)) (node (lf 1368227) (lf 104576584825608356753915930) (lf 107214597963800) (lf 138552290541646)) (node (lf 129753983303844) (lf 7181262891) (lf 1144021519950659638) (lf 720654015100207116)))) (node (node (node (node (lf 872488965) (lf 87970862727188) (lf 872488965) (lf 872488965)) (lf 31339638579237) (lf 9298240007368016167084) (lf 16107724884)) (node (node (lf 112711552868493) (lf 950328) (lf 112711552868493) (lf 112711552868493)) (lf 1144019871287689398) (lf 3547567) (lf 138554572242968)) (node (lf 3691241495) (lf 8707854109071898132676) (lf 3391835) (lf 7527136365566029725736)) (node (lf 31338833174565) (lf 794719) (lf 774706000279396382) (lf 837769592691966006))) (node (node (node (lf 1105927) (lf 13959954512) (lf 1105927) (lf 1105927)) (lf 1499191) (lf 7852679219) (lf 100065222246416)) (node (lf 927828394254614662) (lf 1663171) (lf 3490077) (lf 1966108)) (node (lf 12550627467) (lf 53331750412365) (lf 3309929) (lf 105565330604086)) (node (lf 92919941079177) (lf 1990891) (lf 1144021519011135528) (lf 1135012667535818816))) (node (node (node (lf 79791760605869320014209030) (lf 114360215797796) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 11511025036863824265240) (lf 8523833459) (lf 1144001175226662936)) (node (lf 88520417992841) (lf 12101424440460528091144) (lf 3211569) (lf 774706003769131038)) (node (lf 104464276209806) (lf 778263) (lf 3359103) (lf 12885491776)) (node (lf 24741897609229) (lf 7449927719) (lf 1966275) (lf 10738532360))) (node (node (node (lf 1155085) (lf 11409358890) (lf 1155085) (lf 1155085)) (lf 35738356244511) (lf 14093884496544902529118) (lf 1135006070465789976)) (node (lf 46731190509587) (lf 59928551661581) (lf 3506497) (lf 837756396941819934)) (node (lf 99517413531813) (lf 2056395) (lf 139651063988248) (lf 17046683732)) (node (lf 35737416605713) (lf 15906726059) (lf 107215269298240) (lf 90169349013516))))) (node (node (node (node (node (lf 1106053) (lf 107761535320076) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 15772246187) (lf 113262784528456)) (node (node (lf 42334217707533) (lf 13153894448) (lf 42334217707533) (lf 42334217707533)) (lf 69823216705591) (lf 140204511707326) (lf 102261024309272)) (node (lf 46731190509573) (lf 130305886871749) (lf 3375433) (lf 9297996769550045495326)) (node (lf 125906229502117) (lf 6510321741) (lf 107214597963804) (lf 17047617662))) (node (node (node (lf 4630618117) (lf 97866467393556) (lf 4630618117) (lf 4630618117)) (lf 31339638464533) (lf 1957999) (lf 138551552344160)) (node (node (lf 918828891648401546) (lf 13154189380) (lf 918828891648401546) (lf 918828891648401546)) (lf 35738356228145) (lf 3244301) (lf 92363808899100)) (node (lf 1269787) (lf 8707854109071898083468) (lf 3473761) (lf 11543511084)) (node (lf 57728185999399) (lf 1585320401457348688) (lf 819741998096760862) (lf 1144014369366736950))) (node (node (node (lf 11208302727) (lf 747687701318516772) (lf 11208302727) (lf 11208302727)) (lf 12752183474) (lf 68727329169461) (lf 9371810759746200797200)) (node (lf 26939175854089) (lf 97926681079912863791333380) (lf 3490079) (lf 131954280759324)) (node (lf 1279072873654419468) (lf 53331750395977) (lf 3482023) (lf 12214599734)) (node (lf 1400875) (lf 7852597349) (lf 12885426211) (lf 139646433230932))) (node (node (node (lf 756683911430455428) (lf 91263223595046) (lf 756683911430455428) (lf 756683911430455428)) (lf 94905178124557991190806554) (lf 17114816755) (lf 12080021528)) (node (lf 114909770817677) (lf 7181295691) (lf 3309875) (lf 105563719991326)) (node (lf 105563922088080) (lf 761931) (lf 1597475) (lf 16107700288)) (node (lf 59926672416781) (lf 13282128667113555558440) (lf 1135006070465789987) (lf 882780298319101960)))) (node (node (node (node (lf 1138823) (lf 87970460073998) (lf 1138823) (lf 1138823)) (lf 100617462112403) (lf 13429720636300764741676) (lf 138551552344136)) (node (node (lf 81000834017446539126980612) (lf 11945836594) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115691405471) (lf 2072817) (lf 131954280759320)) (node (lf 12080816274) (lf 114912724033677) (lf 3457359) (lf 86867861733406)) (node (lf 10846928731713944436742) (lf 8389369941) (lf 10939432988) (lf 1080969475765305396))) (node (node (node (lf 13221568645) (lf 9933062164) (lf 13221568645) (lf 13221568645)) (lf 99517816152213) (lf 140203907735759) (lf 819734300642705424)) (node (node (lf 43432789811215) (lf 129756331606096) (lf 43432789811215) (lf 43432789811215)) (lf 1441187619047669808) (lf 3408153) (lf 12482723868)) (node (lf 3959660571) (lf 100948774286038799349235726) (lf 3162467) (lf 105565196386356)) (node (lf 31338833158153) (lf 106994141370981130044981282) (lf 878307491057238046) (lf 1135009369001033786))) (node (node (node (lf 22541666164743) (lf 90163711967268) (lf 22541666164743) (lf 22541666164743)) (lf 35737953558581) (lf 8523800691) (lf 810734797835190296)) (node (lf 44531361882121) (lf 5302198343) (lf 3162407) (lf 6641584558137745408030)) (node (lf 10551960982613777367054) (lf 132505178595473) (lf 3187075) (lf 105565599039546)) (node (lf 1053944578930204834) (lf 7315693637) (lf 13826023502) (lf 720652915320127496))) (node (node (node (lf 5033271307) (lf 91266444886054) (lf 5033271307) (lf 5033271307)) (lf 138001260109995) (lf 68727732084845) (lf 688152)) (node (lf 936836693155233932) (lf 8634004080183119200394) (lf 3359035) (lf 138549069316126)) (node (lf 352291) (lf 1007691) (lf 107212987154456) (lf 13690994764)) (node (lf 130303739125901) (lf 7315742795) (lf 100062001020963) (lf 9127657480)))) (node (node (node (node (lf 1597579) (lf 107761669537806) (lf 1597579) (lf 1597579)) (lf 8929061900174174208146) (lf 139104396091597) (lf 6443139107)) (node (node (lf 112709673787531) (lf 13959299128) (lf 112709673787531) (lf 112709673787531)) (lf 140200551866551) (lf 3187075) (lf 138546787287064)) (node (lf 2080579607) (lf 121509793800333) (lf 3490133) (lf 105564391079976)) (node (lf 1035927981061849222) (lf 8389369885) (lf 138551552344092) (lf 1144013269855109172))) (node (node (node (lf 11074183301) (lf 1310768) (lf 11074183301) (lf 11074183301)) (lf 99517749035156) (lf 16175194321) (lf 6715326490739862650896)) (node (node (lf 87420906365063) (lf 15838642284) (lf 87420906365063) (lf 87420906365063)) (lf 565315) (lf 3391773) (lf 13825064988)) (node (lf 10671579275) (lf 114363102478478) (lf 3178857) (lf 16107601972)) (node (lf 57728186064937) (lf 1925351) (lf 1135014319085289502) (lf 918839882200711232))) (node (node (node (lf 40134926016521) (lf 11006312484) (lf 40134926016521) (lf 40134926016521)) (lf 31339772715033) (lf 8523849851) (lf 86867861291032)) (node (lf 79724190736521) (lf 57729259970569) (lf 3195179) (lf 9297915704756752678942)) (node (lf 104464343359642) (lf 12544200348022960848916) (lf 3441021) (lf 16107651130)) (node (lf 26941055131685) (lf 15369543845) (lf 1597536) (lf 720657313366704136))) (node (node (node (lf 13624270987) (lf 104465013653546) (lf 13624270987) (lf 13624270987)) (lf 9224227823600260169882) (lf 16980484317) (lf 17046683672)) (node (lf 97866870849683) (lf 42336231399437) (lf 3375425) (lf 819742000042917918)) (node (lf 1400995) (lf 1810635) (lf 107215269134360) (lf 786516)) (node (lf 1062944631225090188) (lf 16040960235) (lf 918841538850160698) (lf 78074720927756)))) (node (node (node (node (lf 1409359877) (lf 87970862792724) (lf 1409359877) (lf 1409359877)) (lf 31339638579221) (lf 8855504637150434525356) (lf 138551552344148)) (node (node (lf 112711552835717) (lf 107764890763326) (lf 112711552835717) (lf 112711552835717)) (lf 1144019871287689374) (lf 3227913) (lf 139654083887128)) (node (lf 1261021641035644936) (lf 8117504253868195217548) (lf 3318163) (lf 9371810772940340330536)) (node (lf 57727112241189) (lf 778319) (lf 13087522846) (lf 9297996782744185028662))) (node (node (node (lf 1006706695) (lf 1310824) (lf 1006706695) (lf 1006706695)) (lf 31339772796967) (lf 16779206834) (lf 105562780467216)) (node (lf 1187857) (lf 1613893) (lf 3522845) (lf 16912449564)) (node (lf 1279038238836817932) (lf 44535523155985) (lf 3178861) (lf 12214403126)) (node (lf 92919873962120) (lf 1925315) (lf 13087703092) (lf 1144019866924777536))) (node (node (node (lf 79791760605869320014209028) (lf 11006705700) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 1531963) (lf 8523833451) (lf 92364614205464)) (node (lf 114908697059465) (lf 12101532526851584983048) (lf 3244337) (lf 9371720695450234617886)) (node (lf 106113677910161) (lf 974919) (lf 3383707) (lf 112163071557696)) (node (lf 59926403964965) (lf 6912794663) (lf 16912449571) (lf 90169080578056))) (node (node (node (lf 42333143932939) (lf 129753781469226) (lf 42333143932939) (lf 42333143932939)) (lf 69823350956091) (lf 14093884496544902398014) (lf 1144013269854748696)) (node (lf 15944596496389) (lf 100344827939109294114947140) (lf 3522881) (lf 7527109338470707314718)) (node (lf 95119098552453) (lf 1663131) (lf 107212987154460) (lf 1966176)) (node (lf 35737416572945) (lf 16846282987) (lf 107215269396544) (lf 91268860657676))))))
set_option maxRecDepth 524288 in
private def p13999 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x55409c829c91e7155c23848e18096047a107c20f01ed20c6160883091bf0b94197455f86e20cba2aac3cb02d5154624d851c87af00ec1eb818c8a9f0b94196454b87160e9a002c005011d0c161828382894f04c44644005800a129a2a3c39f124115161c488f28a6f0e5c46f4535873a2492299c3a311c114c61c8891887d70e141f5452f872e14ca24bc1e1092d14ae1ce89288a3f0e5c47143bd82ee14da0c7c177077905361d1814c82db05b40c743ab873a0eaa104c1710411082e0b8820a832305b40c841c982de0722163c2b7058d0cbe1cf832e86b30d4c1ac447f874211fa0a4c3a30291053e1d1814e89030e84240447d874211f2198c39f06610cb61cf832c897b14ac25e40058a96001224fc54b093d146e2a8851a8a07154428144ab8a8e12aa24cc5550931142e2aa850a86eb157c1ba44ef8abe13ba27ac4f50a89128628f84a0875f153c29783ae8a3b14d41d7451b8a620eba1bac51b06e9126628e8374800b12640024955823a052e1d1814a874f0e741d344838742120a185c177061513860bb84e091a305dc468495387c2233a466c1771199230e0bb88c2831b05cc0c6418982e606220e6c177039906560ba819485df0af417741d382ee074a0e7c177039d07460bb81d0842f05e410b4951852a24da490c14906e20cba1d2c39d024624841d244b3917212cc296422d845608b442b48f7888e23da49dc39d04ae24ea4a7c397123d239622388e4929b04a445f48f786a60e5c238810911ed249e1ce892691db02d405b801a91cb0e5c47643a9873a0ea2464c3a3022e052a2a6c3910206247a284c34105c10aa647282a88a031534284435786a6040c48f88c906ad13ee4908124896312c42a684fb055512fe28084be8abb157c1d0855d08fd0a1e23083a1050e114c23f494b8716118409782891225026e04d801a92930d4c1ab4947810a0512289c1030a25251625b84f885c30b3c1704933872a24ca476c10911d9250e08481428937001428f849a92830e2c09484c987461322212c177084924fe08b812082f70e8c145817a8a2f14ac28b450d8abe1432138c46504e113560bb84d4927b0dcc1b481429277046c49248d791ae248a49cc1030285239e1d188e691af11ac14b813911ae24da47fc3a111fd24de09c815c926b04bc2994933810a0502496c39d0712115c49644f18aaa13c2274c55f09d1146616783658abe14641b2490386e6240a27fc50109fd143e2a3850e92630154091492f8206048245fc3a3051622fa496c47f12160ea246bc8d704e524ae14c88ba8a87083411a45338202050a276c4ed075e150c29948ef80aa047a46fc12908ae0a240a188df11dd22fe22b88bf02f524a61a583a6924f0e2c1d444c98752045c296814b0a021322492c38b07520484490c525122b1534258490d8abe23ba45fc8bf1205239e473814a91fb0a0c47e890491cb23942ae44c187420e2c4904469922a1302233c46908ce0f0a263c4c7121a0ab2491c46b0532121a294c52b0a51248648783a8923f04bc0a1491d8286246e25b84ae91c304a408b88e10295230646081209233040c476c35311d9245e22d847084e3083413849138742244a48ac55f0a4123be1d088ee92270ea4290855f11df13042ae88ee8aa70e842a948f1872e23c2289c3530a25244645c890f855614a4486c52b09f9242e29089098abe1572483c20d048d24161d08453050611fa481c3a108a60a2c23f4901852a22ea478c28511e123fe23f88fd8aba157c27b82aa8aa70e2447185530aaa148c1d448fb8aaa154a47cc3a304fa04cc0a548f78aae14541ac48f58a2e14ac2ac847091e711c446288b88a2b153428a43eb86a60d641f588b88a270d6409085130aaa12ba478c3a108ae238c2a9855509861584477c14b06c611fa476c3590a2a153425c8142918b23142a948eb8a56131a474c8c7028512de2aa84b691cf0aac26088e58abe13da471c45708e123860a184c111bf157c25a44e180e61092265c073014102ae27084ca80f301e41c140a7814e002405543bd87fa073a185c07503a10866185831b0705065e0bc83b7077a065c008821891b705e40078015032e0ee410c453b8a9614ea29fc3f7083904ee09e813b003500f601e801a8a6f01240e883b7032d13ae09d827089cb0f5420e431589b6080a183c315060e0e0a259c123093b127425944e386fa0c8a26cc4e50a961362166c2bb0599125e1f8816f092d129625284e18aa2137224bc06d05fa103c29f849711b5062e0b9803b07ae062a267c53f081d0fee27084ce87f30fe41fd838289b7133c2a784da89c3125c29b83e489af154426b44d587fa0742251c4e10a9e13aa1bbc37709450b2615d803b07ae0b22165c2bb00760f5c16543778a9e1352193c55109c50c86193837706410bb6176832291bb1504254c51f09511416253854b0a09236e26a81c891b305cc01d83d7031113362a584cc91af01d4212c40303a1108621083b3084923562af84c091a701ec1c148d180ea0ff40e948cf880610c2466c40503a1232e20083ff07050fae29183e98aaa144a1d6c3eb075a0fa2464c5150a9a12e2463c4b7118b1554291430185ca0c021aec36306ba11fa461c40303a52306260855f095922fe263852b0ac522f60978260917704e40ab48b9873a0e141d4417b823a052a0b5c16b02f5) (q (ReplayFast.packedGroup 6 0x90e2298242880b10140e7454f870e0d241d34547924e14b427f8523096e148448484ef0716118413f812f0902098c4da82ad028a096c4e042c785ae0b1a185c3fd06150cbe081898484d3040c299414d850a242446a814c848b153c290832e832f091413488db032e074a295c38912250a261c484c4826704cc48488d508c20a22197c3450755053e142890c829b05340a7837306b902be1a280af0a560b3c290832f0a1a151a2aec55d09ed27e622b824f11f91ff60f387fc93cb115c239496984a60aba225c3af0895157e256891511aa14942af425780a6095a492c52911d6157e1d4836b1191095e12b81228a9f143446a80af029e05341b0855e8a7302c421585508a1f00cc4f2426784ce1482281c45b09eb0e2420684c5918a11ca1b3c5030a710cbe26288d50a1e14841b3832e89b30d0426c89b686b3040c1ac44db82062492088c8ff13f20aaa01bc0f5006e04420b6c20109b605b2269c4f509a5093616783ab0a4214342a7417992d213f20bac17902ea09324fcc4f9096e24f24fbc1a3138d27d6153883692cb12dc4924953883207ea13bc29712ca09344a9827693e70b3c19d82dc93e325dc3fa43b7876e107247ac38f11e915261a880f2875f0ebc2a449ef872a02240a249ed840e0982279c13309e527ae1a8832093d30d4407744c783fa0ab20a5c4c70295256e1c7891689b3256c292440d87120ea20e4c20909b207221b7c2f908e5021e206808706de26224f3c1030ccd237e19e88de93cb07ac05249898726262219fc33f0601278e10689ce91eb041447a44d1850a1e0a193c4d1064e082a4f0c2810e8d088e42b888f044620a24efc3e10385099e484848282df05bc0b8826693bb03e4469c17d047516a60b9817703e516461fe81d28b1f0f540c640a580e602922c3c46b11a609ca2c2c4c908fd0dbe1b4836e837f05f40df438d86a60e3424c405f8b1e164400d405d8b0e161400d400180ba000402f45a58b4a16a400d49bd834a26f24a3c38b02f515161ca894684a3046c1284505888e15120efc22b0a09075e0eb81de91e304a447849db88ae24124d6c0731359275603a81cc84e30a5413841c7840e09940e381f892db04244b6491388ae0a1448944f384c213cc27888eb0ac22752177c341059e0cb203bc38300ee0bba4ecc8e506e623da4ebc13908ca0e641c149b985ca26e247ac44711e927560998289851211fc4e9c3630295044e1a8811284d709ac1c149d1936207d2309c34d0225181e19c81130c0b181419e83470c0d181630983410c09044e15d82bd022510be15e842e939f05f4119490b924e242c14344c986d20dcc26449cd861a0b222f0c5e10bc60f0a4e5c17902ee09d20f7c07303dd26ee02189ba939300b40c449c183b2270224bc3cf092d0fc61f881c8832b011c0ca429f853e091a4e3c041138d0f9e1f0819487b30f641f340a3817e028a4e3c3dd0321271602183db0321270e03a88c2893f127c26f40bd80ea012405e4505844e218a046c027058e141404649c180da135e1f9820109ae07224dec043137926fe10084a5011d26f61ed89bb8402136c0c849b9859e0d04197499f8052035c4cf49b786820e9a4dac38b121f243c1d449b3900621440f4888c9363073c0e9807303f526be1fe83d503da107a4d6c1eb006602a24d5c85f1016078c44549a9805601a24d3c11b1305004600380110219269642e880903c622224d1c403039d051e4bb8934827f04fc1b5814686cf0d9c1d349a1870e0e9a4cfc071014526761dd83bf086105ee0bd83a893370e241d348ed921211f2407c99711da056a203c06300c2006a0f8c03303e10a2e1a5880e823b0474094828b080e052a0acc13902b1255620389549333114c4964997826a055a4cac44707d503de09a80f68a7b0f9c02d84a1894214f24c9c11b130d264609a8382931f046c29a48c1820604a44604519873e1462289c3910236144a4c6c1291191230608e88c112a923d647a83589313103423941dd931226340ee8874931b075c0f1880083bb0774401498990a22624426498b83ae079443f41df83be22324c4c1d90ff9261608b88c11191203e02a83a489bb26141d341f187aa07c40c64121823604820f7c1ef09a9135e26b84dc8feb04bc1cb81448fa71fd43e980cd101d24961c58924930f040429a4251820209424c2c55d0a4112f625e84f282270e6420b831c821f044c005810e9307040c29a451d885614724c0c375096925fe01980a0877b01d41de497d88ae23da272c3fd09c925ee081896d872225b24bcc94f12ef231c493425184a204820bdc17b0a4111a61c283a6885f10bc19a440788d222e203dc40700f60742146c28d120d09c609c827092eb00cc0c649738a0a0b1a0a4c0af029125c61e982cc92df04a40a5496d924a25ae46383a892d314a41d4496780e202824b2c46b090d0dbe1b78302924b04a40a14479870a0d1c1608924864b0c9423c44cf875e133a4b1c3ef06e9149e28785268a9f0cf42a749618536055a4afc0350599257603880a492b7140416e432586fa0c92481c29b090d1096008810a805f00bc014832082f72354484890302f50cce03a842485df232c19982ee8a370b3c19743e587ca146c29c495980e202a24abc409087524a61c583a90252148446a8148924b25241f48523074d248622b847e9233) (ReplayFast.packedGroup 6 0x354089c48b0bc903561a2859f048a0a14057c4930b9101762ee848f002e017425d406d87ca0f241e282fe80bf0f241f2405d8bba124c2e4846d0b9e03542b4805d07120d1424583a70aba149448a838f00be17d408d82551262184202fc34507120e9c290890913b6170a02ec3890bee0b9c29184b70a1623ec2c48085067e151409f837308e20d542fc4017822615a42b98113002605ec05780170a96173c089800d003204340098065002e017c3a485eb00ba17b402a81030fae124c0b4405f868a01b41d38525122a14841cf800d0032005c009811b0292017c2c6859506a60b3c245836508a616620a4c11b0292040c304861d1262095424985fc8293046c47781210c1a124c2fd40af8226173c0368345074e148446a800d003204340b1801300ca0d0408b8149015e04a42c643418b6215fc2d9805506810b9e1a282e68683040c3eb42e788d217e2089c11302f703542e241138226160c4938523096e04a42ea84d70ae5044e17385cf001a00642bf81130ade16cc08681030b6a0d442d883411045044e173816505ce15fc089800d00320fc42d9810d13b2150c2d0411386ea003400c8017002615d4089859900ba01b40bd41138aea0dd42bb857b128e17cc08985788af704a42fa862b0c42255414084910c0515e64a387488aef15d409483750bca22fc2e1457585ce003400c8017002616942ba85af092616d22bac57f0ade046c12a89830b650dd624585dc85cf173c173892f06ea023c2e443759202170c15e89d709760dd448685e486eb0af44eb890100da0e3a173c3bf07760b9c1ba84311245131612a898286ef040c090437585ce057c15e89d709290b9e24582bb02be01b415e89d705ce180c2c585770c02115c4938523096e23ec239840913d601f409f81030bf90b9e2458351057601b415e89d70b9e15d44f5840906ea249c29184b711f60b9c4f284730afa0ddc49e42e7801a0064086857b05ce187c081882a86eb01b42cb83750b32266c22b84c48aeb122c03682bd13ae003400c8017002601f406c8951071e15e42cb805d121a16621c7c57b071e15d42be85211212276a2bcc9270a4612dc09f810306ee187c48685ec8abb005c009854b8176254226bc38b127112ee1df83c107760ed42f044ab92ee153224bc91b0a450fce1a8809d11250fc624885b686ef040c31043758682163206ac0d50b9e023c2bb85ff0bf60d042c585fd070a04bc08188e90a950896112855c811f124c2ee406d86ea164c1c8861a804b116c1cb87f5129e11cc012806d011e0ddc1f8438f936e15e21bac38b070a24fa06ac0d50ae50b9e2e783410c0e183a06ac62701aa173a0e4c2cf0682142409182dd0792096c1f240d58b06035409782e70c42118430d8533124e0e2c12c8523096e247c0a280fb0a5a13fc290890909de04bc13f88db04c2098c240847f055a01b41f9844f03b20722173c2b50a9a12dc29189270c5211841cf854d096a0e441a9812f06ea0b9c25b84f90972145448484ef04fe12040b7847f055610ac22782e984b2112a06ac5d50b06116c1c78353073e04bc2a68357096a12ec25b84bf09de24241ba84ab09f2148c2ad82e9124e11cc314827f0902098c15582ad0652076c12d849709ae0354305493f801a006400b801300bd189e2ea895b127e153425b852311721224313495b8baa160c2a684b70a4610342eb493f8912165a48ec91d127d24be491848b1339246e47d895a85270a0c4cc428f89261dfc24982930f0e0a4414784930eae1d2448586bc8f9f030c3e748ff8a4612dc3fa488389261dfa0cec19d1105112e1ac885107a2112a47cc37f0639231e463854e820b0964082893e8a27095428948c7918e1512437c2550236219e2a6891b125d0b1e01182c6835b21bc0d68866865f04a419742578236095a134c39104d120d625b854c832320d40ed883680870f6c021819091e7029c473c8370ff6076441a436786ce0eb2053c1d5014d23060ff8968913b09644c344a98952023a447c561098611841ae88f88a6709fc4da434385020954460427d8722040c13e853281ab01541a180d490a3040c4a4484d850a2502133c267124d1fe60af82b28a5727bc1b9898886b30e441ac44a38a2a0dcc47941418722040c0a0433f872a021419f441b87420e441a9812f0a9a11844c043fb825214aa1ccc129050a051425a88d5121225bc1b18920864b0e6420d8324858f0f241634299827211ac14c827283230fec0c842218442128a27dc4fb07511f663fc80c10fb10ede1d883b690530a14094845711fe0d8c4734295852a241a0ebc8291316075c43a482990a221840ed884c826f04dc0aa422d845a20a2112c225044208a442a422590ae0894447422d845a2272472c12911c9250e1c88942894709742518208923304044bc48bd88b622f2489c24f055511360bc82ac875f09641d7844c846f03e41038236921b115c46d48fd88a60a0c08848db84aa23f2209c4130785136616784d8908b27d441c422b904221141158838883f075420f489388320c82150c9190541082621e820890c70a14299412184aa04823fec13502a9074e03a81d283d307a43fe455d9126218c10e889c8297115c142812902960ab41b1855c90b30e3c134484f909e21640d2884883d307a44d981e3101907a60f481e510051ff643087fd1365))) (q (ReplayFast.packedGroup 6 0x149425b89150a9a048439d40538f5e21bc3d240258e8e046c12a88670ea9004e08180130efe249c292891502421d2200bc1030722048425784b711f6014a009c0bf07220a6c2448013002e052403b83a90a42148c27784b711f61a74344812f067e116c2398247040e09940f080248293005c0098489072201dc1ce83a90a4612dc47d869d0d12116c3fa812f06de0e3203bc67100271224009801700ee1dfc49381490a4620d43d941498722249c29183e910a20afc47d84b702060a6c49e84d7027e11cc093807d081225840ae80e1064101de3b789270a4612dc2a68750802f0a6c2448175027211ac49b88bb1246235c06c80b9016e02d407080170292085400d8077049610c446783f703ee00ec190424b87c2092a03bc39b00ed004e081848907220bc41cd82970efe249c29184b707d2153442887b300260bec09f429785e20a6c09c846b126e01dc491410589120412140c28112a904163398105052e0d021b4c11b09890d0608186eb124e149448a81210dc50a5e152816502060a5c0878820852f041437589270a4612dc2a68297068104164bd810506d20d0c3d289e110b1041609481030722050c25c891502090dae39a84470f010da613e8755052f0a5c483435b8e0e21bc37c434584aa12c40904013927a04fc17e8012868319ac26d86e4846f22f411b894e867f04bc0a24339928a04fa19bc7a3121a1f1a19ac2b50ec50cae2b185290a9d0ca6006880e864f23ec25b852a8523057c1484323825e27ba148c29105650bfe1bc837d063d0b7625484e6855327b411a42a38ef20aa4249848b0cde123c3b185d10ba61df43bd827f05450b6e208841285831d144fc877a857b1df41fd877a85531ae43a982b50cde0af415482c1120205a405f8779052a122c3b1877d124e14b427f8525122a148c47d84b707161ccc3bd85d10ba6040412c852f02f60ac409f84fb025a079c00e82dc858319bc15a82db05810b9e245877c85bb00144df42db8ec6213437442bd85520ad43a282bd0d71026e04b809a857b1dec493852112120af4160c77d09161de215ec9db0ec50aee18781fa856b124c3bc4179850609540bc42a9891e1de2145c45d03460c9c4e3417985160abc1b481788547115c1c48553081a24b429085230a5a113c228890911f613fc24089e505560f341f683ae8517241412a82a8836706cc3f4410b868e0eaa078c10b080e03c2144c1a5062a271213bc04107b614f2136c46504e9042e15e810a84d7076443e424d842213aa014c0730051042e08580168227044c126826b03b22032135c87f049b079c0ed8800805300a4054410b869e0cda015c02b021509161e684ce833f0a14490844f08a20d6c22b83a1072e04a4478814b033e0e6426188fb093205ec1f783cd03ce0be4267419f8252067a029c93d08e5013e22c896308e5001609f8143024a0074096812b00a6013c002422d855a08a627e81cf8a52103209ec1d100f6073c09e83828263073c09881d0842701d405d416b879606cc0b541df842610fa082c1050e69001e00384248393106404e8322828f0e2c0a341ab891606ac39b41ad929e12f445e41ab835611ac22a848b035a141447b86cc835b1b2c3e187ab12321a520d5c46309161e120cfc28513a624820cec15301c2059a0cdc25f11a10656252820082b30fb417e840e829f030c4de405b837a065201fc03f018e016a089c88d1006078443a410d845a077c4128229105d02be136826a811f03d4086401385120eaa006c5dd091e177408985e30bba02bc2eb85dd002e023c2e58339069a17344d085250a02115c1c3834f0ad20aec00680130ae6019402a85d505820b741b0835f0516137415387e6811f175c2ee83bf07820eec1da808f0b960d2c1a385690b9a066c0a785e0811f17741e083b5077e0eec047848f0bc1023e2ee81590bca175c04785c9002e0af419a842708ae266c290890913b612042e1827904fe171448385730b7e23d42ea419b802e0af419b80b90b3e17740ac85e5066a109c05685d708ae160c49389290a420d8c476417b872e27920b1c1ed09c905662178016829f184c00b414d885214e20a4c46b04ed04c609e8586822f02744a940d58052259a058c67f02061b0a036c02900e60394050405d853a0a3c151405180ba014442781a1034e214a02ec05d035a06ac0d8886a80bb212442381b7109501460cd819f0339006608183ea802f175c028801702f624bc2f2401782f6005c02e80510b9a173c00c845300da0cf41c3839f0ae6046c1d384dd0a420db41b282cf0b95006619e80190b8501b619e801904f202c42e1828300d902c619e838702b202b41d385210a1a26e42e5406d82be172200cc2bb001a0064480829512a203842df810b0ae6160c2ea85cb020220c2028c5dd0b3e173c00b860501aa124c24582b50ae6045c2e480b1033217942158429050a13241d589250abe148429185250ac605340a7850b0a021614059832b06520dac098844f0b96159c2e681c900da014416d82c30a7102c608b80b10c2a18442de838700b2096c1d240b1822e0ad42158429050a13241d589250abe148429185250ac605340a7850b0a02161405980b106560ca41b58131089e05242dd85b90aca01b40e480510aa20b0c16d414984b6048c02c85ca81ab172c12685cc80bb173c2b4805d0bba) (q (ReplayFast.packedGroup 6 0x5c60ae820d02de0e44174844d139e19dc45c852311f612dc1c8810312f604fc49e82150dbd05be13c890682af004c00b8157010105660ac865711e21a620acc3590a22145446a8557131a147c388415782421bac096c2690ce1048614286ea822b005c08a81270dee048434041278026099415c411585060a1437b40818e26134438987cd10b21a6a02fc5090856017c26c401b801a006a000c3ad0942000200bc109091e005a03bc2530d41013e03e89ea802f004c00b811507420e441a980811172148429184ef096e23ec03b867511c6115c0bd84410cd604bc13f826302de1fd424c804f125a15c40f082f906b501de0098109002e0454040807700320e4445c852307d221441e882bf096e15340818525122a23ec290890908ae05ec26b813f08120bf4093812d00fa009c0ab844d06ba12040f3811f02b20334254854082af0a9413c81570ea227ac0b440818026005c08a80810d321ebc312862304c10206338845707420e441a981030102110417a8755025e05c42a6412b84fe06b208cc0810882115c1d0839106a61e742f885ef025e09fc2a6841b06ae12d425b84bf09de242427c855b050d04561b786770f06103429184b70a9a1d6a026c23d009a014c1c8890d13b615842b184b709e214a445c82a90d0d013602687b510de1a82026c39105021a3434d812f08b609ec2068911089a1484291812b09de12dc13187f5046e07640be8664802f04240098209002e091c026867502060e441528781117200642908523121212dc1f48851056e0f443a58951120205a405c873904b2261c2218943127a04fc1b18119022a04b401385df0eea0dd423e404d809a19c40128666809b091c22b8391054a040c04088f5088a0dac20685210a4614b428684b707d223ec0a1813f10a205ec1b8807d056e0afc17e8409052e05a4480804c852f27ac39842478f120a9412382538cfe009434d424781620e444ec87970f1610344a889010a4605a425b83e911f60364070893d027e214423982bf08120bf41908790802f0824009801706d2091c2f485e7052e19f2123c01706d20a0c229890d125a19ea00bc0170d421f343cd82591325005e00b8025048e046c33f40178f2e1a6c00b88f4841304240098253052a1d2c14a874d068208243348445052a0e440818331081a1484291852d0a1a12dc1f488fb09ae04fc428817b06e20adc15f82fd009b102403e85c10c7a1d040268083064215041a6840f0e861cfc21482ee86830a5433482950e96040c14a83910662103429184b707d223ec09f885102f601f417e82bf081227ac3a04331852a1d1a129c0130686094c33a89db0ac614a445c8670811f05f44e781c50476018c04742538236243412a89830f0104ae12a82530cc1042600983910f0e1dfc45c85210a46143425b83e906821cdc084836907d6252448f896d028604fc3a4844908861d5c3768371025a04ac013890112a202b43bf85d90bb60a94339816904b202e44c3877306c204641988375893610a428e43419172148c25b83410dda25ec3394341868219cc2ec85db00261e1c23682970a9a1d241388756855304bc230827f0552247a1a1c6770206095408d85350f050aa607c82a882bb0dd40ae42ad8e2609f43d84261825e153420d827f08c214c425a84b9096e13bc484851509f2098c15682608503046c12a828110ce260c14187b0823b0d0c318811d0c650d0e1a1863712f619121a1c11b068609544c1863a82bb1a6c32e815d0d090dd61ba87a712f61bea1bac34304aa1c4c4d386fa823b18bc08e862c844309fc110435b88a20912110c8f11052088429b42df86aa140416f40818722020214bc3a106a6046c2298377095a0d94141825509d2090c1ef8513048210f425783e912120e441b482971209020629884a306b1013624e84bf028604fc096812b0102126c08c804d023d0bd613f875485d31a843e6897b0e2902c608480b085730a0c1ad81290686255434c4265921a253413242ad87ea10f41c8847f05561144174422189e603f4110417188360d5c25a84b7097e06b415c84ef121213e42ad8171050f098c49082ad02f6013c0ed845105ea091203bc8b90a4612dc2a6875880a7014c45c85210a46242425b80770d060a1c34540778a9a01da1b7c7b50f9a12ac350436d825209a44a1867c86d30424127435b85060a0432d43458de22434327434180260a9424a42dd8cb6096c36b429788be112a127c24f11f90a4e1fd868284cb195c32e865b05261942123c2470cfe19f4149867a848f0954140898305061e5a104c391041209942ac8373048d0a06081834484cb0e4429882090d061a142ac88e2802f115c34d801708de144a123c4710f4a006434142098a52145c45c83590d0101be22d812907460e441a984f111f6126445e8263122e11cc037820903c20b7210ac1e708e5004e245801283ef07dc32b865b0ca6125c20641f78a620d6409783e90e061c1c291840c80a7014c34c417586b6196a0aec1290501052637086ef004b04244ca40138ce6004c012410582060412012c0250efe25ec376412190b21e92082c92712f6148c29284b7122a153409086f4804b040c1528169072204140128961024e050c25b8523124e1dfa012c103004904161528169125501de3d783690f3d004e08280130ce5009601289270a46) (ReplayFast.packedGroup 6 0x1fa208cc1e51161031616b80c4822b034c06388188157039c420408d81560232088c1eb09c1043e0248212818b008c1e4803f09420f62037c9f709a601ba046c0c7040101ae035808c804f009c06882fb12e6024a046c0c505a60bec1e4808c81830f4c4af408b80d60304045410987920f62083c6b10d5e09fc3604105823623bc3dc41018322210207fc1e3106503f60af890081f702744f440b182060ad2034c883016100be01780b700d103de002876881ab00143b340b3800a1cba058c0050ec9023e002866c810b1f940608814810325c40fd407f886e03b203bc09d0a9101be1ee842c8033025c00c405f804205aa02cc0d701a901561c8885080a702cc0a6404d8fa61f6406387ce807b084407b401986a20bb2008c2e500210016002848f0099005e19589da80270d440e440118676146a002c011000a01342458013057a1ba2009c70f0f8a186430b87c70252067c142856311d6232434940118022004c00286410eee0a8c463812f0ea500460088013000a006415281691202005c2478748802f0a0c12f86410eee0a8c2a785210a4614b448484b709fe24144608913098e0dcc00b86790cc624cc4ee865e8033004400980050c82097c23d82a502d2240400c82a30a9e1484296890909fe1d1414189db1226005c34b401980aa1f12008c013000a00f400c8641091200443e387ad025e231a00cc03d00260014320801900221f1c3e587ad010a0d2447f899a8033001400986410032122c15180850716153c29184b7067e1eaa01ec013000a0b9c152816912561f22009c053000a004a00bc9270a4a2454290890909d2114c1418255023605e400b8243120a099c120812301f60a2a009c66f0eee004c05f85470ea5004e3378059007a004c03b876c80b319bc01e82550506130402f403d80b200f41388744807b19bc02c80130eda095414184c10c2e186430d811b08a6119409c89cb04360e5412f88db055604441b9845d09ee13e407c80ff01f613a425b824113de0514103820b0e5601fc11c80f704da139c0c281cb007a126a02cc0130eda0164037866f00ef1d144a880ad01721ddc49385210a1a1ccc3b8889d06c2237a037c059047a01bc03b82c10f2901de4fc867880df0a0c12a890d09821f1202cc2950e8a01bc34b828308f6266402c406f921a1dea02fc7930202093a02cc29500ab0cdc349405380a600143be4053891601360028778803300143bb401784aa263a009c2f105461dda008c2a30f8d0016084848f002608f4002801700220064026828502520e8c1c8835302f61a1c34c815900a61184472814b03fe0e6441485370266223c0db81b5020e03f41aa850709321a4417182f300dd014e343869908c20882009c017000a004400c804d0026014c1fd82650d0101361c8810310c500660088005002619dc13e875a8023001400b80130032013402a865304fe0164325865304fe196c1c881f7002222e4299896b045a24b4292894f036a06dc1af82df0ca9016600b865b12fa08f40cc81710cad015600b800500aa040c1c880111172148c25b854d0dfa1b4c02c825b09f5015608180130212005c0028019009a0e44152819903ee0a7c10380771172148429185250a1a12dc1f488fb0a0215344a485ad0b561c1c37e82bf0882279423c8143027e102437f837100fa0c844f5834d0c721c0402a82ef07da017a03bc71102561c0a026c7090e2a19742a684b70a4610341564019800a005c0098175003225f41a28077009a194203bc005002e05d40098019020a243408c40198e12197443786fa800b04242478017002601dc040808f000a047432688b90a4a2454081801905ba1c3436b8059024900661c888b90a460fa442882b70032040c47d84b70a422424012845713ca110409f82fd016209e4260822d125a120412d81e708a20fb42cd824481630a940b2810f04b602c2087c103103e241c08740b1920e1b3a002c8b90a5a13fc29289150a4623ec1f484b70722049c0d686f90ca2168c2d386d113ca040c428825b056204fc17e81e70009023e009801700ee020400882850ce22164197825b0e41004615281650cae1b54081825b103e004438589a900b21f6a040c15d0102023c4bd8676811f1c5432e86d9004a096c379816f136902061c887230e261a6c12d81290206247203bc0170026023c03b8081016204540a4811d87f6213433a4115811e004c00b8077010202c411e819904360472058c12102b202c44f1836a816304b432b86dd0206020c19c84c68103004c00b808f00ee020409381ad0dc502060098017011e045403bc2a5017e058403b8080811f005c0098157016222e429184b7011e07840a483fb06d9052600b814883c30a140a441ad87f62134341408f82ae004c00b80b10332086c047823d023b08340b7811d02e205ee1fd867482e322e429188fb0a4224241c8865b0ada15ac488892d08ae238c4f28441088a0974228848107da13b208ec8b90a4623ec1f484b70a4224241c88103109a006442889cf089a04fc49e848108fe1144227811d02f61bba08ec2b707da0bf40f3859d0489023e0ab8013002e02c408e812702e2023c1498650811f22e429188fb096e0e44081884d0df208b44f2808f027e079c36d4171854a059442240b1854a059403bc171021e02c403b881f04b2207437982a71281)))) (q (q (ReplayFast.packedGroup 6 0x4c082408981120412040c081020908460ea895c816302c4082402f805e0412106c1d5076d00a60ea8028829707540a5420b83aa2722104c8d30209081e0ea84d4840307544ac41fb83aa25fa09ec1d5027901660ea805882630754098406d83aa01b20fcc1d5061507de1f9810483eb07541eb41f383aa25d20f6c1d5080901ee0ea807a822f045c08241eb83aa163a0c7c1d5031d02960ea80a4837f06fc08241e183aa268a0ebc1d5066507460ea8966839f07544ea41cd83aa0ef20e5c1d509c107260ea88d8838f0754466417f82fe04120c6c1d50319027e04f8104837707b4082417d82fa04120c4c1d5031106d60ea81cc8367106408241b183aa10820d7c1d5084502a60ea80a8835707ec0824181830204120d0c4150209067e0f981048323075420e4095812a041204cc0990209027604e8104826f04dc00d4187841a08ca0c2c8af10ba0794444409b908220cc0f28836801b003404d417b801a0b6a0b7c00d080d04ee006813a82b300341e1411990be0464445414783b621920a0c3e7087504fe12c890e825f05dc0b985a903ba041208dc1f503ae0412059c0b30d5501be1c283a90a5a13fc290890909d20d4c08d825508a60a0c482824309660abc241851908be01ba089c11303f2041208fc2eb07f20c72082c7270d52001404587248207115c28240fd82b21c5a07dc04f024503e60f484cb03ad03d607a8248804b00943bf408f89261dfc045c493004a1af2034c04f00d1022618682ba80ef01a435d405583ce2222012c025056a25b415a802500aa22e429189e712c9009624882b500aa022402780250dc10156249807700aa0a3415a88b90a4612dc246808b09b619da045c8b90a4612dc4a384db0cd1015624980548113013c3774055891a015203bc04f0dd9015624882b500aa013c04488b90a4612dc03b804f034102260cf869f033e013c4a5865880ef1c5426d86a080ab0ad445c8523096e013c0c88688809f0014027808b011e249c0448055009e05a4480808b011e001403b408f809e023a045c0fb009f12442498785009e276415a404f8926013c39b405581fa03e402780550206249c29289150916022a07ec0fd12a202e402780550356240c14d848b0496233c14c40fd80aa03f407c80050916040c0a387a88207015407c8005030903f602780b301f3123402a40898a4a2454044405581f2015402780b3091e00143b489d90ec503ee02780b281f3124c02a408b800a1e3c12887488113094439e405580aa035203bc1470e9d01560278673124e149448a805501fa1d24128873680ab19cc14889270a4a2454027805504a21e64485878c80ab249c29184b7009e0e2c39689350e75013e044804f00aa0a540c3808b02de03e44938525122a148c1f48521073a01da07cc11b124e149448a80050f7e040c49d811f01f61c7a040c2c90101015607c808b000a1d3c0278489030e022c002876b000a1d8c23089270a460fa425b812f07160e7400283530282015424c807d057e0bdc192875e81f3022c002874f009e022c0028769025e249c29188fb0a4213bc1c5845b13e225e403e847301f210240e3823481f7012c0d8404f809e022624581b2809f06cc24789270a460014045872502f600140458725030e249c292891501f60a540d98103009e1e843e081af020a191a027c103000a022c39289270a4612dc0d9813f01121d7c493852311f60fa425b838b000a013c4f28768809f040c09f80050e4a10240f3804f02d220da07dc08b000a1c940c3874f124e148c25b80fa80ef001439e87630236114c03b875c8367022c06a41878116023a058c3b3030e10544e8408b892602c200ec01d011503160dc80c481830c640604179835209da021c1a5008502c62488785016219cc4938525122a0a3c39487f90c8605e43a4811b04ae1c640be81b111c203e411d4179852a05e43ab41b182fa07120bcc19f056902c60bc815f016105e614782b2816319cc4938523096e190c04180b1027d03ee191817880ef0d4c081805506ca0b4408f402f883201dc07d8351005d06be0818389124e148c25b83e911f60c9c49e87bb08e61024027c10300aa04fc15f804e835b073c2ac41a192961bba0cfc10312f1064636284db0e090616245868e82f71ef419382a282f305e41514171891a05c20bcc12f09ad05d6006846682e3122c06a40878a9e23142a783490a46142c043416f800a1cf20b5c0050d5d058600286b482bb0a143514159800a1a920abc0050d65045608a88ad0fda0b5c452414d83b220220a5c3fd031e119409e40cf8342069444c409381261f9440180cf1111047612f821681930474445888103761f92048c09101921f920a4c165108104860ea81d0810b048404241459036076c4094143862a27da099c07303d625fa064c0c9111104b616b8367058d04ae31f80050c69035606a86bc8253038c42040a183aa0282093c37b11f104961bc84e282471d9400286ba822b045445382d90fd5045616982d50fdd03460688855043e2092068c21d044e209a065c0cb10be1f7c0dd88568197032c0d781b10fdd032e0d98898810b021440140c981922052049c0d101a603344044091822a1fb406587d480070244001809281a31f4406887ec824304843e880c30fa9048606380cd0fed047608e87ef036a226208ec1b9036e) (q (ReplayFast.packedGroup 6 0x1ac201fc2fd03ce221a019c00100aa2022014c80b03ce222a011c1050626046a010c08f0339007e18780350421003e047812a801700d40e840018002023c0b488408003023c06a8001001622a401187f1116210dc44688b5018a206c07088408003008c446800b0002023c3f888a9115e0b5445881b902ed002e00f8001001600cc0a0400b80461fc4458888d037200a400f800b0092206c16488610236008401f895f0766003c0904033815600a600582c901fd008e01180e91081008e21d801f008e00041f3401f90e6007c3f8812910e6007c3f88023115222c444681a507b6000405f80ff039226ec019402390e622c400f87f10002002c44681a50046206c06b80dd01be2034089806f115e009c17d808f000a1c72011c3c90085007e00f81a31119007e000800b017e007c014802311520b2445882d9115e02ac07f4023817e047c458401f8082008c010801f11522184416818b039208bc44d8891111a08fc0b64029817e22c40bc83c7116d0006458800101fe04a4014881b000203fc08d8073111a002c3f8805f039622d406288a912be0ecc090405f8052206c0008861004222340cc803f811a1552014c00101b203fa000c8b100be1fc400080290226223400581c300d6206c164807f007d01ae0eb81cd039e045c21d8901069e02f202fc0010052044c406888d001602fc0de82c910e622c4454805f0512206c0eb80df0875017e002884101ba03a440d806b115d0006014880d111a00043f881bd10e622c40a78033903603744204001830203cc4468199001602fc000820509be14ec04088b0800303cc00580bf113605f4045818103320964458805f000100a601481290fe100a60198029115100ce00582c88053008c45882d7021222340cc80bf006600a440d41099162001442080e7115e0b643594081875a017e16b82cd115100fe45480c5116900ce101849f007d00a64468199001602fc014820509be1334019886101fe267c3f8805f116100ce0148033011e002c4d6888d017e066410284df0a7603cc00580811152050c21b80df116222d43f882d70211050e40688af05f61edc16988b0806703640894029801600a4089811b00660802014c88d0332002c05f81d7116a052443981430fe200a406e80df00dd05260eb81cd039e045c4808148822f038421d40d981b22102005c00b01fe002c08b835102de046a005c00b0293023c0a441778d4e001438d4145828a20520b7c1cb0875057e293810a801b05940068168814b0c3c01a80a482bb0ff40c8407f83ae01fa0aac80b04d6222a0a9c841106e079c3fd4037845e00da037c06f0875053601681ea80070f3c17e840f11ba000a079c09901e5051e41d88430fba20fc41b80c5102104ee0b98177023503460688231011502a603980a881a3034411141238246100c1fb811a825b21ec0a68888815f0894057410d8476043404540af8466022a03dc07b015e01e2093c3fd07aa06ba03cc07b03da01e40da40a1817e0282059c313014d022e059808b0e69048e4d8811a823f008c0ea410583ba067a07fc1e9035503ee002815d0d8103ce0bf81aa81e31fc43f281e50fbd02de41b80ff0ff5025e09d827480df075c077406983f203b202cc175090d009e16983c9004d00f618883048077123c012402f87aa0412009c03d041e0a72006c025001707c4247800d02be002a006c0fb0025002e1a8800b005e05cc0068155039200ec09340138d7e002c245801312a201ba009c01300b20f8402d81e105e2032404b806911161f9409682cb110d01a60ed8068812f0bc443e87e3025a0b2c43c40698d5e140c35d40598016004c2458059020e078435886c10d760e2411681ad13ca102c0a381db1026010c43e405980162544245806e8027002c0b98351005e004c006815f00b225442458122801b0d440778097001901661a880fb0d761afc35789570a0500be019802d01d9004e01d843a801b1ff4078400b816a00340d982070016004c0af837b06f2054c139831b00d1004e05a800d0366002c18d841107aa0de41a88173002603cc01681bd02de063421a81df07c60562009c00b001a0c6c0d983d506a2082c079400d801a036416589ea801b0d440f8843b03ae0402005c059001a002c01d80b7002607dc04e837d05d6062c08981d3049a054c01740b780b20034005803b026a02e41a8817303920624190811f0762036421d817b065100ee1ea8189036500361a88173016e003405a801b007600b40fb8321040e084c1bf80f302be122c10a417b890a10ca02cc17b01720d4421d848b00b2060c21983b103e207d40f9832083e30b2c0fb4183816a02dc20083ff042d016605c80b5016e05cc0be818303ae006c089813500b2232c4ef843282f702d405b835102e606cc10382cb03e2060c249801b026a122c21a821502f6086422a821a824703ec037c6b10d5a1b0432481230d7201bc359421b882e102407d86bf09ea048a0bdc35102e60c7c079837d037a05ea10ac0d902a60c7c1be827301f6041c10d41f1816a06cc103835103e207ac18f802d042a0dfc079815f02a609cc034c21b091601a4083421b910a20140ec887682f70f8c0ef817a842f2644109c17300360034109421586fa0de4019821380760c7a0eac3c905ae05e2012c6bd004a0352082c1d50a7d03e60ea80f88027) (ReplayFast.packedGroup 6 0x3c006809f02fa019402381c0806b003c01a406d830e02aa033c25f0b21017612f8122804b009412f80b0809f097c06e404984be270a022c2950155010e4a880aa806f097c461402d886e0092011c435004900860d080248033019c01e401380260064007800d004a06cc089808300ea204441b80c30ff50066040800c80270d34012400f8016004c016800d0102003a009c03b004601b407f831107fa01ec075400f801e008c03680b6801f004c007843902a5004e00680a100e60c4c080400f82a601bc473400d809e00940b8809b025e0234010808900860064190800b00920114016814d019e01840de800d001e024c0fc801b002600dc07a809700b9011604d80890032010c097808d001601240168045001a003a022c04500f2024c4cb801a804f04ac40288a31142009c44f40438136022400c83210212010c0fc800e811306cc044409b804a027400c800b010a04e4046408981360c82024c9a500920b4c4d54039920202aa01ac2cb021a00e405d8035007202ec16580ff013200ba01ac2cb011200d205dc3d3019900d607f811b006a030203ac075008a02ea063c17d018d00160ff8040800700043fb881707da00140014027800a009a00ec00500390376002810681b7001435640d9800a192206bc0050d81034e00286b8816b001435140a3810220f2027c0b5004901060028040806300c40514005809e001406c404f80ee249c29184b7009e001406b84db0669033e1ea820a80df0f5403781ba819b0c341664083906e020c3ee40cb869601da063c0bf00fd030603980a2816702cc01240bf906e20e40db883e817b10e40124021824a00840d94067808e019a029c44f00a5019605f806480cf02fc03340bb817e02ea05cc0bf0229020605f8080801f03bc007409d813a003a05ac351001d02ce1a7800e8153038400740a781ce003a052c0e9001d0266072800e80c7018c007406180c2003a04ac0b9001d024e05a800e81230254007408f8132003a042c0e3001d01e606e800e802704d40094071824e06ea037c03b02b901a608880050b01017e21d802480a303b40074049900e216c0f18886807f03dc35f403d8282050c067888a805f0714065807e80530704028402180320bfa00fc6b7000a037a005c02100160304012800b017a0232005c01f001604f4046400b801600a4010830f014d007e010800b0052003c059801f061e02940a280c70231002e0108029001e0244038808d001607ec0c2400b8052002c0078021012201c406981fb01e1002e00780910042002c0374029804a00a400c802e805300840148035059202a2017c0250053008406a80db01ce10dc0a34021804200a40008157005e023401e802513d600fc02f8806807b023401780290002055c019806f05aa079c403402f805203fc01782c8805300a4082803d139a02340148155027a012416b87d103b21f8a024c80703b221e201ec029020a035416480d5005f00640124029804201a4014802f062200f40a58162807b00a4017803d01f20ff4188807a807b0c4408f402f805206c44d78477023d00a60108439011d00860078093005201e404281f911ce008423a8049007900860078079012610e404281f9020a0f54473812f005e03e410681750042121a041c0cd0ff501e601281130052003c0428093069a043c07e402980f203fc000800f010604cc01440fd829e00040418131035200a203cc00f010a01e400780fd02ca06c207ec00f07aa021407e8165083e11dc1fc88f30093054402441658872024a099c08d059204f416b80cd100d03f60078093087226ba041c0930fca1f440ab81fd0106000421c80fc8233000407881db0a1e1f8a059c0bf01aa02cc000808d03ca076c099811882c31f7441f82d7107504f63f2813d111504ce0b081330fc50586099887d05ae21e20abc7e503ce1f420a7c7e110d203343ff408f81da07e40474131838601fa03dc07b026103ae21c80f8809b03ac026800e829303cc1a38076823303c408c82d710b5033e0678870815302a408d4143836e069c4344141913222040d2886c827b0b5c4434139907a20ec169883e826f225444b82d3113104ae444888b05a6221a094c7f311560b5c45941218ffa04da08fc14b020903ce0b080f2811f10ec0eb8112801b023c00640f7811e03da009c08f0025041e0478106822f023c1504115811e059a088c08f0b8d0426047816481fb023c36340f9811e1252079c08f0ebd0366047866c81af023c373407983f2041200cc01906f60e0403c831908220b2c09e810480f301e404dc2cb01fd01e600c837b01ae046c03c808f013501e609c807881af023c187843b02220034080409b82ca026a00cc2cb01e6006406b80d881e70b2c00c80fe81b30c1c07f40d7820a063c13780ae8033036418b83190032035c16581c70235036616580d881bf023c3b040d9863200d407c40d786120c5c1c140d5822a0232062c17d00fd0146028807e817b10e408a40ab811e05ac3a7408d82ae023c3ae4081811e05a203fc08f01f901be44487e505aa221a035c2fd00bf0b5c40540558fd60bf43e8403f83ce222c07f82c9110e00fc02f800500aa1b2202fc08f007e079c44580ff0592221c3db805585ae1f940748152807f03fc17882c9007d010e04780428093023c0b388e6808705944734041811e))) (q (q (ReplayFast.packedGroup 4 0x1c00081090086025400f4007807600fc20685211212001a004c077007600fc206852112121434000810902e2023400880ad0086001e06d89db01ad0006000800b010a0294003808d000a0522001c17101ad00060008003010a03fc01180050002000c04280ff020a019c0048021059a000c052800d000202140078028801b0004001808501fe04140338015025e003408e802b01a1003e07f8105004204bc1dc808d001e01640278026801f065c0574003805e000600082cb01aa0234001808b014a0b2c09b804104b20362001c173001a05f41dc807f00b600f2000c2cb014a023405380a9017a00b4002812901e604f4000800300aa01ac45388070372065400e400d800a00340428113081200ec01f817101e6035c1c9800f13c90036012800d080605641f0801302fa00f403f401380460172006c005001a029402f8409007600fc22d80f3072611cc007c5590a52103403b400d801a032403f817d001e017c05380fe801f066c0f780bd00a1003601b8049012200b40284007800a00ec09689a500e200ca002c005001a032c0464005800a028c0064005801a001c03f808d00ae00143f2800d0026003c04f8007003201fa003c013001e011c04f800d006a019400380810456022a01ac00d0102023401a8160808f003c0be81c50026) (ReplayFast.packedGroup 3 0x441e83470119001e00f8001001a02b4003812f009a002405f807f00c601840904009801a02b40008007011a0134025810b0a4a14044f982c5056e0cf417083c9059e0b94290850d065a242446a80090081001e006833d05ca0e1c020807d011a042c16785210a46235428689090a160cb418082b705860b14003800981f6035c06c80b500d216142538052800f0b941c3833d00fa0004020800d015a0024046810b0a46142c18184090276026406c800b0072001a005c001008202fc03f87fd009e002c047809102b6006c08b8193037e04fc045400d811a057c0084009867a20f2000c041000a03cc03b81710012)) (q (ReplayFast.packedGroup 2 0xe06d803b007e000c003808b0206034a003c005000600ec01f80010012002c003808701e5002e01d803f000209fc114822d098e07fc0624009800a000c01d803f07120004036827f035a08a411689e5098e07fc20480ff023601fc10480730061001e00080450172031a000c17100ee001407980070166) (ReplayFast.packedGroup 0 0x208077000a000c01d803f000205c4079801701ad)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13999 : (runProg 6 (evenMask 217) (s13999,get4 s13999 0) p13999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h78 h87 h88 h92 h94 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have good : Claims4 f s13999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6962 u30 30) u94 94),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1224 u23 23) u56 56),(R u113 Z2719 113),Z4584⟩,⟨⟨Z258,(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),Z258,Z258⟩,Z1578,(R Z3235 u64 64),(R (R Z4997 u76 76) u112 112)⟩,⟨Z471,Z1965,Z3620,Z5261⟩,⟨Z922,(R u109 Z2327 109),(R (R (R Z4133 u23 23) u78 78) u87 87),(R (R (R Z5579 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1311,Z2784,(R Z4692 u106 106)⟩,⟨⟨(R Z294 u78 78),(R (R Z7770 u30 30) u94 94),(R Z294 u78 78),(R Z294 u78 78)⟩,(R Z1623 u87 87),Z3357,(R Z5056 u76 76)⟩,⟨(R (R Z588 u16 16) u44 44),Z1992,Z3758,(R Z5410 u112 112)⟩,⟨Z994,(R u45 (R u43 Z2394 43) 45),Z4204,Z5671⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1383,Z2952,(R (R (R Z4820 u23 23) u87 87) u106 106)⟩,⟨Z354,Z1742,Z3460,(R (R (R Z5114 u23 23) u78 78) u87 87)⟩,⟨(R Z693 u16 16),Z2054,Z3816,(R (R Z5524 u23 23) u87 87)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R u113 Z2518 113),(R (R Z4373 u23 23) u87 87),Z5788⟩⟩,⟨⟨⟨Z173,(R (R Z7457 u30 30) u94 94),Z173,Z173⟩,(R Z1489 u30 30),(R u45 Z3121 45),(R Z4951 u76 76)⟩,⟨Z388,(R Z1862 u44 44),Z3553,(R (R Z5222 u23 23) u87 87)⟩,⟨(R (R Z824 u76 76) u78 78),(R u43 Z2223 43),Z3882,(R (R Z5544 u23 23) u87 87)⟩,⟨Z1105,(R u113 Z2614 113),(R (R Z4414 u23 23) u87 87),(R (R Z6797 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7003 u30 30) u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1278,Z2734,(R (R Z4600 u100 100) u106 106)⟩,⟨⟨Z267,(R (R (R Z7654 u30 30) u88 88) u94 94),Z267,Z267⟩,Z1588,(R u128 (R u124 Z3291 124) 128),(R (R Z5008 u56 56) u76 76)⟩,⟨Z478,Z1976,Z3654,Z5267⟩,⟨Z932,(R u45 Z2332 45),(R Z4148 u78 78),(R (R Z5586 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1322,Z2801,(R Z4708 u112 112)⟩,⟨⟨(R Z298 u78 78),(R (R Z7778 u30 30) u94 94),(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R Z1647 u30 30) u64 64),Z3378,(R (R (R Z5088 u23 23) u78 78) u87 87)⟩,⟨(R u45 Z622 45),Z2012,Z3762,(R (R (R Z5427 u23 23) u56 56) u87 87)⟩,⟨Z999,(R (R (R Z2458 u16 16) u44 44) u64 64),Z4208,(R Z5713 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7401 u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1410 u75 75) u92 92) u123 123),Z2966,(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87)⟩,⟨Z360,(R Z1780 u100 100),Z3467,(R (R Z5157 u78 78) u100 100)⟩,⟨(R Z746 u16 16),Z2064,Z3842,(R (R (R Z5528 u23 23) u56 56) u87 87)⟩,⟨(R Z1065 u23 23),(R u49 Z2525 49),(R (R Z4384 u23 23) u87 87),(R (R Z5859 u56 56) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z7503 u30 30) u88 88) u94 94),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1503,(R u109 Z3145 109),(R (R (R Z4967 u23 23) u76 76) u87 87)⟩,⟨Z397,(R u45 Z1905 45),Z3572,(R (R (R Z5229 u23 23) u87 87) u106 106)⟩,⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R u45 Z2300 45),(R (R Z3996 u23 23) u87 87),(R (R Z5549 u23 23) u87 87)⟩,⟨Z1114,(R (R Z2653 u56 56) u60 60),Z4463,(R (R (R Z6839 u30 30) u92 92) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1286,Z2763,(R Z4620 u100 100)⟩,⟨⟨Z271,(R (R Z7701 u30 30) u94 94),Z271,Z271⟩,Z1604,(R u128 (R u124 Z3303 124) 128),(R (R (R Z5024 u76 76) u100 100) u112 112)⟩,⟨(R (R Z510 u78 78) u106 106),Z1983,Z3707,(R Z5305 u112 112)⟩,⟨(R Z959 u23 23),(R u45 Z2336 45),(R (R Z4168 u78 78) u106 106),Z5631⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7272,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1354 u92 92) u94 94),(R Z2836 u87 87),(R (R Z4746 u76 76) u112 112)⟩,⟨⟨Z315,(R (R (R Z7787 u30 30) u94 94) u116 116),Z315,Z315⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z3434,(R (R (R Z5105 u23 23) u78 78) u87 87)⟩,⟨(R u45 Z631 45),Z2022,Z3767,(R (R Z5513 u23 23) u87 87)⟩,⟨Z1004,(R u113 Z2506 113),(R Z4220 u100 100),(R Z5746 u112 112)⟩⟩,⟨⟨⟨Z156,(R (R (R Z7425 u30 30) u88 88) u94 94),Z156,Z156⟩,Z1416,(R u43 Z3016 43),(R Z4925 u76 76)⟩,⟨Z369,Z1841,Z3500,Z5196⟩,⟨Z752,Z2091,Z3868,(R (R Z5534 u23 23) u87 87)⟩,⟨(R Z1091 u87 87),(R u49 Z2530 49),(R (R (R Z4397 u23 23) u87 87) u106 106),(R (R Z6722 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7534 u30 30) u94 94) u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1515 u94 94),(R (R Z3181 u30 30) u64 64),(R (R (R (R Z4974 u23 23) u76 76) u87 87) u112 112)⟩,⟨(R Z404 u88 88),Z1943,Z3591,Z5235⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2310 45),(R (R (R Z4067 u23 23) u76 76) u87 87),(R (R (R Z5566 u23 23) u87 87) u106 106)⟩,⟨Z1140,(R u49 Z2688 49),(R Z4495 u112 112),(R (R Z6852 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7139 u30 30) u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1306,Z2776,(R (R Z4675 u106 106) u112 112)⟩,⟨⟨Z285,(R (R (R (R Z7736 u30 30) u92 92) u94 94) u116 116),Z285,Z285⟩,Z1614,Z3321,(R (R Z5049 u76 76) u112 112)⟩,⟨(R u43 Z521 43),Z1988,Z3716,(R (R (R Z5336 u23 23) u56 56) u87 87)⟩,⟨Z989,(R u109 Z2363 109),(R Z4188 u78 78),(R Z5649 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1358 u94 94) u122 122),(R u128 Z2880 128),Z4773⟩,⟨Z335,(R u49 (R u1 Z1697 1) 49),Z3454,(R (R (R (R Z5109 u23 23) u78 78) u87 87) u106 106)⟩,⟨(R u109 Z660 109),Z2049,Z3794,(R (R Z5519 u23 23) u87 87)⟩,⟨Z1008,(R u113 Z2512 113),(R Z4280 u100 100),(R Z5760 u100 100)⟩⟩,⟨⟨⟨Z161,(R (R Z7448 u92 92) u116 116),Z161,Z161⟩,Z1425,(R u45 Z3113 45),(R (R Z4933 u56 56) u76 76)⟩,⟨Z381,Z1856,Z3521,Z5207⟩,⟨(R Z774 u111 111),(R Z2178 u44 44),Z3878,(R (R Z5540 u23 23) u87 87)⟩,⟨Z1098,(R u49 Z2576 49),(R (R (R Z4405 u23 23) u56 56) u87 87),(R (R Z6767 u16 16) u88 88)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7598 u30 30) u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1572,(R (R Z3209 u94 94) u122 122),(R (R Z4985 u76 76) u106 106)⟩,⟨Z459,Z1953,Z3615,Z5256⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2316 109),(R (R Z4088 u76 76) u100 100),(R (R (R (R Z5573 u23 23) u56 56) u87 87) u106 106)⟩,⟨(R (R Z1145 u88 88) u94 94),(R u113 Z2712 113),(R Z4532 u106 106),(R (R Z6920 u16 16) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1226 u23 23) u56 56),(R u113 Z2720 113),Z4588⟩,⟨⟨Z261,(R (R (R Z7647 u88 88) u92 92) u116 116),Z261,Z261⟩,Z1579,(R Z3236 u64 64),(R Z5000 u76 76)⟩,⟨Z472,Z1967,Z3633,(R Z5263 u112 112)⟩,⟨Z923,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R (R Z5580 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7182 u16 16),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1315,Z2785,(R Z4701 u112 112)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z7771 u30 30) u94 94) u116 116),(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1624 u87 87),Z3372,(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨(R (R Z590 u16 16) u44 44),Z1993,Z3759,(R Z5411 u112 112)⟩,⟨Z995,(R u45 (R u43 Z2395 43) 45),Z4205,(R (R Z5693 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1385,Z2956,(R (R (R Z4822 u23 23) u56 56) u87 87)⟩,⟨Z356,Z1743,Z3462,(R Z5126 u78 78)⟩,⟨(R (R Z694 u16 16) u30 30),Z2056,Z3823,(R (R Z5525 u23 23) u87 87)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R u113 Z2521 113),(R (R Z4376 u23 23) u87 87),(R (R (R Z5853 u56 56) u106 106) u112 112)⟩⟩,⟨⟨⟨Z179,(R (R (R Z7459 u30 30) u94 94) u122 122),Z179,Z179⟩,(R Z1490 u30 30),(R u109 Z3134 109),(R (R Z4960 u76 76) u106 106)⟩,⟨Z390,(R Z1863 u44 44),Z3555,(R (R Z5223 u23 23) u87 87)⟩,⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R u43 Z2224 43),Z3885,(R (R (R Z5545 u23 23) u87 87) u106 106)⟩,⟨Z1107,(R (R (R Z2626 u99 99) u116 116) u123 123),(R (R Z4416 u23 23) u87 87),(R (R Z6809 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7004 u30 30) u94 94) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1279,Z2752,(R (R Z4604 u100 100) u112 112)⟩,⟨⟨Z268,(R (R (R (R Z7655 u30 30) u88 88) u94 94) u116 116),Z268,Z268⟩,Z1591,(R u128 (R u124 Z3295 124) 128),(R Z5010 u76 76)⟩,⟨(R (R Z506 u76 76) u78 78),Z1979,Z3672,(R (R Z5280 u100 100) u112 112)⟩,⟨Z933,(R u45 Z2333 45),(R Z4152 u78 78),Z5597⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7259 u30 30) u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1323,Z2804,Z4732⟩,⟨⟨(R Z299 u78 78),(R (R Z7779 u30 30) u94 94),(R Z299 u78 78),(R Z299 u78 78)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z3395,(R (R (R Z5102 u23 23) u78 78) u87 87)⟩,⟨(R u45 Z625 45),Z2015,Z3763,(R (R Z5494 u106 106) u112 112)⟩,⟨Z1000,(R (R (R Z2460 u16 16) u44 44) u64 64),Z4209,(R (R Z5739 u56 56) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z7406 u116 116),Z141,Z141⟩,(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z2968 u60 60),(R Z4921 u76 76)⟩,⟨Z363,(R (R Z1781 u100 100) u106 106),Z3489,(R (R (R Z5179 u56 56) u78 78) u106 106)⟩,⟨(R Z747 u16 16),Z2067,Z3854,(R (R Z5530 u23 23) u87 87)⟩,⟨Z1076,(R u49 Z2526 49),(R (R (R Z4388 u23 23) u87 87) u100 100),(R Z5862 u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7507 u88 88) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1506,(R u109 Z3147 109),(R (R (R Z4968 u23 23) u76 76) u87 87)⟩,⟨(R Z400 u88 88),(R u109 Z1924 109),Z3581,(R (R (R Z5230 u23 23) u87 87) u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2301 45),(R Z4053 u76 76),(R (R Z5550 u23 23) u87 87)⟩,⟨Z1127,(R (R Z2654 u56 56) u60 60),(R Z4480 u100 100),(R (R Z6849 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7098 u30 30) u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1290,Z2772,Z4624⟩,⟨⟨Z273,(R (R (R Z7703 u30 30) u94 94) u122 122),Z273,Z273⟩,Z1608,(R u128 (R u124 Z3308 124) 128),(R (R (R Z5042 u76 76) u106 106) u112 112)⟩,⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z1985,Z3708,(R Z5306 u112 112)⟩,⟨Z970,(R u45 Z2337 45),(R (R Z4172 u78 78) u112 112),(R (R Z5638 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1355 u92 92) u94 94) u122 122),(R Z2839 u87 87),(R Z4750 u76 76)⟩,⟨⟨Z318,(R (R (R Z7788 u30 30) u94 94) u116 116),Z318,Z318⟩,(R (R (R Z1672 u88 88) u92 92) u94 94),Z3439,(R (R (R (R Z5106 u23 23) u78 78) u87 87) u100 100)⟩,⟨(R u45 Z634 45),Z2038,Z3771,(R (R (R Z5515 u23 23) u87 87) u106 106)⟩,⟨Z1005,(R u113 Z2507 113),(R Z4232 u106 106),(R Z5748 u56 56)⟩⟩,⟨⟨⟨Z158,(R (R Z7429 u88 88) u116 116),Z158,Z158⟩,Z1418,(R u43 Z3018 43),(R Z4926 u76 76)⟩,⟨Z372,Z1849,Z3506,Z5197⟩,⟨Z758,(R u45 (R u43 Z2103 43) 45),Z3874,(R (R (R Z5536 u23 23) u87 87) u106 106)⟩,⟨(R Z1094 u87 87),(R u113 Z2554 113),(R (R (R Z4399 u23 23) u87 87) u106 106),(R Z6732 u16 16)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7535 u30 30) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1516 u94 94),(R (R Z3182 u30 30) u64 64),(R (R (R (R Z4975 u23 23) u56 56) u76 76) u87 87)⟩,⟨(R Z405 u88 88),Z1947,Z3595,Z5246⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2311 45),(R (R (R Z4068 u23 23) u76 76) u87 87),(R (R (R Z5568 u23 23) u56 56) u87 87)⟩,⟨(R (R Z1142 u88 88) u94 94),(R u49 Z2694 49),Z4508,(R (R Z6853 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7141 u30 30) u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1307,Z2780,(R (R Z4676 u106 106) u112 112)⟩,⟨⟨Z286,(R (R (R Z7737 u30 30) u92 92) u94 94),Z286,Z286⟩,Z1617,Z3325,(R (R Z5050 u76 76) u112 112)⟩,⟨(R u43 Z522 43),Z1989,Z3733,(R Z5373 u100 100)⟩,⟨Z990,(R (R (R Z2381 u78 78) u106 106) u112 112),Z4189,Z5652⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1359 u92 92) u94 94) u122 122),(R (R Z2889 u88 88) u116 116),(R Z4779 u112 112)⟩,⟨(R Z349 u87 87),(R u113 (R u65 Z1714 65) 113),Z3455,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112)⟩,⟨(R u109 Z663 109),Z2050,Z3795,(R (R Z5521 u23 23) u87 87)⟩,⟨Z1009,(R u113 Z2513 113),Z4284,Z5767⟩⟩,⟨⟨⟨Z164,(R (R Z7454 u30 30) u94 94),Z164,Z164⟩,Z1430,(R u45 Z3115 45),(R Z4935 u76 76)⟩,⟨Z383,(R Z1858 u44 44),Z3545,Z5210⟩,⟨(R (R Z775 u75 75) u111 111),(R u43 Z2217 43),Z3879,(R (R Z5541 u23 23) u87 87)⟩,⟨Z1099,(R u49 Z2579 49),(R (R (R Z4407 u23 23) u56 56) u87 87),(R (R Z6769 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7599 u30 30) u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1573,Z3211,(R (R Z4986 u76 76) u112 112)⟩,⟨Z460,Z1956,Z3616,Z5257⟩,⟨Z906,(R u109 Z2317 109),(R Z4116 u76 76),(R (R (R Z5575 u23 23) u87 87) u106 106)⟩,⟨(R (R Z1147 u88 88) u94 94),(R u113 Z2713 113),(R Z4556 u100 100),(R (R (R Z6923 u16 16) u30 30) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7001 u30 30) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1227 u56 56),(R u113 Z2725 113),(R Z4592 u100 100)⟩,⟨⟨Z262,(R (R (R Z7652 u30 30) u88 88) u94 94),Z262,Z262⟩,Z1582,(R u128 Z3246 128),(R Z5001 u76 76)⟩,⟨Z475,Z1972,Z3635,(R Z5264 u56 56)⟩,⟨Z926,(R u45 Z2330 45),(R Z4142 u78 78),(R (R (R Z5582 u23 23) u56 56) u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7193 u30 30) u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1316,Z2786,(R Z4703 u112 112)⟩,⟨⟨Z296,(R (R Z7776 u30 30) u94 94),Z296,Z296⟩,Z1625,Z3373,(R (R (R Z5074 u23 23) u78 78) u87 87)⟩,⟨(R (R Z591 u16 16) u44 44),Z1994,Z3760,(R (R Z5421 u23 23) u87 87)⟩,⟨Z996,(R (R Z2456 u44 44) u64 64),Z4206,(R Z5700 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z7368 u16 16) u30 30) u94 94) u122 122),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1397,Z2963,(R Z4844 u112 112)⟩,⟨Z357,Z1744,Z3464,(R (R Z5144 u56 56) u78 78)⟩,⟨(R (R Z695 u16 16) u30 30),Z2058,Z3825,(R (R (R Z5526 u23 23) u87 87) u106 106)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R u49 Z2523 49),(R (R Z4380 u23 23) u87 87),(R (R Z5855 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z7492 u30 30) u94 94),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1491 u30 30),(R u109 Z3141 109),(R Z4965 u76 76)⟩,⟨Z392,(R u45 Z1892 45),Z3557,(R (R Z5224 u23 23) u87 87)⟩,⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R (R u43 Z2225 43) u44 44),Z3910,(R (R (R Z5546 u23 23) u87 87) u112 112)⟩,⟨Z1108,(R (R Z2650 u56 56) u60 60),(R (R Z4420 u23 23) u87 87),(R (R (R Z6820 u30 30) u88 88) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7005 u30 30) u94 94),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1281,Z2754,(R (R Z4608 u56 56) u100 100)⟩,⟨⟨Z269,(R (R (R Z7656 u30 30) u88 88) u94 94),Z269,Z269⟩,Z1599,(R u128 (R u124 Z3297 124) 128),(R Z5011 u76 76)⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z1981,Z3680,(R Z5283 u100 100)⟩,⟨Z934,(R u45 Z2334 45),(R (R Z4156 u78 78) u100 100),(R Z5604 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7261 u30 30) u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1327,(R (R Z2810 u23 23) u56 56),(R Z4734 u76 76)⟩,⟨⟨Z300,(R (R (R Z7782 u30 30) u94 94) u116 116),Z300,Z300⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z3432,(R (R (R Z5103 u23 23) u78 78) u87 87)⟩,⟨(R u45 Z627 45),Z2017,Z3764,(R (R Z5509 u23 23) u87 87)⟩,⟨Z1002,(R u49 Z2490 49),Z4211,(R Z5742 u106 106)⟩⟩,⟨⟨⟨Z146,(R (R Z7414 u30 30) u94 94),Z146,Z146⟩,(R (R Z1412 u75 75) u123 123),(R Z2970 u60 60),(R (R (R Z4923 u23 23) u76 76) u87 87)⟩,⟨Z365,(R Z1782 u106 106),Z3491,(R (R (R Z5183 u56 56) u78 78) u112 112)⟩,⟨(R Z748 u16 16),Z2078,Z3861,(R (R Z5531 u23 23) u87 87)⟩,⟨(R Z1089 u87 87),(R u49 Z2527 49),(R (R Z4392 u23 23) u87 87),(R Z5868 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1507,Z3158,(R (R (R Z4969 u23 23) u76 76) u87 87)⟩,⟨(R Z402 u88 88),(R u109 Z1925 109),Z3585,(R (R (R Z5231 u23 23) u56 56) u87 87)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2307 45),(R Z4055 u76 76),(R (R (R Z5560 u23 23) u87 87) u106 106)⟩,⟨Z1128,(R u49 Z2682 49),(R Z4492 u106 106),(R (R Z6850 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1292,Z2773,Z4648⟩,⟨⟨Z276,(R (R (R Z7734 u30 30) u92 92) u94 94),Z276,Z276⟩,Z1610,(R u128 (R Z3314 u112 112) 128),(R (R (R Z5043 u56 56) u76 76) u106 106)⟩,⟨(R u43 Z516 43),Z1986,Z3710,Z5312⟩,⟨(R Z985 u87 87),(R u45 Z2338 45),(R (R Z4176 u56 56) u78 78),(R Z5641 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1356 u92 92) u94 94) u122 122),(R u128 Z2868 128),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨Z328,(R (R Z7791 u30 30) u94 94),Z328,Z328⟩,Z1678,Z3451,(R (R (R Z5107 u23 23) u78 78) u87 87)⟩,⟨(R u109 Z657 109),(R (R Z2043 u99 99) u111 111),Z3773,(R (R (R Z5516 u23 23) u87 87) u112 112)⟩,⟨Z1006,(R u113 Z2509 113),(R Z4240 u56 56),Z5752⟩⟩,⟨⟨⟨Z159,(R (R Z7435 u30 30) u94 94),Z159,Z159⟩,Z1419,Z3105,(R (R Z4928 u76 76) u100 100)⟩,⟨(R Z375 u16 16),Z1850,Z3517,(R Z5203 u112 112)⟩,⟨(R (R Z772 u75 75) u111 111),Z2175,Z3875,(R (R (R Z5537 u23 23) u87 87) u112 112)⟩,⟨Z1095,(R u113 Z2555 113),(R (R (R Z4400 u23 23) u87 87) u106 106),(R (R Z6739 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1517 u94 94),(R u128 Z3186 128),(R (R (R Z4977 u23 23) u76 76) u87 87)⟩,⟨(R u65 Z440 65),Z1949,Z3613,Z5247⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2312 45),(R Z4076 u76 76),(R (R Z5570 u23 23) u87 87)⟩,⟨(R (R Z1143 u88 88) u94 94),(R u49 Z2700 49),Z4512,(R Z6885 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7176 u16 16) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1309,Z2782,(R (R Z4680 u56 56) u106 106)⟩,⟨⟨Z289,(R (R (R (R Z7739 u30 30) u92 92) u94 94) u122 122),Z289,Z289⟩,(R Z1620 u87 87),Z3339,(R (R Z5052 u56 56) u76 76)⟩,⟨(R u43 Z531 43),Z1990,Z3735,Z5374⟩,⟨Z991,(R u45 (R u43 Z2383 43) 45),Z4193,(R Z5658 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z7364 u16 16) u30 30) u94 94),Z88,Z88⟩,Z1360,(R u49 Z2902 49),(R (R Z4814 u23 23) u87 87)⟩,⟨(R Z352 u87 87),(R u113 (R u65 Z1723 65) 113),Z3456,(R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87)⟩,⟨(R u109 Z664 109),Z2051,Z3799,(R (R Z5522 u23 23) u87 87)⟩,⟨Z1018,(R u113 Z2515 113),Z4312,(R Z5777 u106 106)⟩⟩,⟨⟨⟨Z166,(R (R Z7455 u30 30) u94 94),Z166,Z166⟩,(R Z1437 u60 60),(R u45 Z3117 45),(R Z4936 u76 76)⟩,⟨Z384,(R Z1859 u44 44),Z3546,(R Z5217 u112 112)⟩,⟨(R (R Z776 u75 75) u111 111),(R u43 Z2221 43),Z3880,(R (R (R Z5542 u23 23) u87 87) u100 100)⟩,⟨Z1101,(R u49 Z2588 49),(R (R (R Z4408 u23 23) u56 56) u87 87),(R (R (R Z6770 u16 16) u30 30) u94 94)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7600 u30 30) u94 94) u116 116),Z247,Z247⟩,Z1575,(R Z3232 u64 64),(R Z4989 u76 76)⟩,⟨Z466,Z1962,Z3618,(R Z5259 u100 100)⟩,⟨Z920,(R u109 Z2325 109),(R Z4120 u76 76),(R (R (R Z5576 u23 23) u87 87) u106 106)⟩,⟨Z1215,(R u113 Z2714 113),(R Z4568 u106 106),(R (R Z6937 u30 30) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7002 u30 30) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1254,(R u113 Z2726 113),(R Z4596 u100 100)⟩,⟨⟨Z263,(R (R (R Z7653 u30 30) u88 88) u94 94),Z263,Z263⟩,Z1585,(R (R Z3263 u111 111) u123 123),(R (R Z5007 u76 76) u112 112)⟩,⟨Z477,Z1975,Z3652,Z5266⟩,⟨Z927,(R u45 Z2331 45),(R Z4144 u78 78),(R (R (R Z5583 u23 23) u56 56) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7239 u30 30) u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1321,Z2787,(R Z4704 u112 112)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z7777 u30 30) u94 94) u116 116),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1630,Z3375,(R (R Z5079 u78 78) u100 100)⟩,⟨Z618,Z1995,Z3761,(R (R (R Z5426 u23 23) u87 87) u112 112)⟩,⟨Z998,(R (R Z2457 u16 16) u44 44),Z4207,(R Z5701 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7399 u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1409 u75 75) u92 92) u123 123),Z2965,Z4867⟩,⟨Z359,Z1754,Z3465,(R (R Z5153 u56 56) u78 78)⟩,⟨(R (R Z697 u16 16) u30 30),Z2060,Z3830,(R (R (R Z5527 u23 23) u87 87) u112 112)⟩,⟨Z1042,(R u49 Z2524 49),(R (R Z4381 u23 23) u87 87),(R (R Z5856 u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z7502 u88 88) u92 92),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1492,(R u109 Z3143 109),(R (R (R Z4966 u23 23) u76 76) u87 87)⟩,⟨Z394,(R u45 Z1904 45),Z3560,(R (R Z5225 u23 23) u87 87)⟩,⟨(R (R Z827 u78 78) u112 112),(R u45 Z2299 45),(R (R Z3918 u23 23) u87 87),(R (R (R Z5547 u23 23) u56 56) u87 87)⟩,⟨Z1111,(R Z2651 u56 56),Z4461,(R Z6822 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7056 u16 16) u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1283,(R Z2757 u56 56),(R Z4616 u100 100)⟩,⟨⟨Z270,(R (R (R Z7688 u30 30) u92 92) u94 94),Z270,Z270⟩,Z1601,(R u128 (R u124 Z3301 124) 128),(R (R Z5017 u56 56) u76 76)⟩,⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z1982,Z3684,(R (R Z5298 u106 106) u112 112)⟩,⟨(R Z957 u23 23),(R u45 Z2335 45),(R (R Z4166 u78 78) u106 106),(R Z5613 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7263 u30 30) u94 94) u122 122),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,Z2821,(R Z4739 u76 76)⟩,⟨⟨Z309,(R (R Z7783 u30 30) u94 94),Z309,Z309⟩,(R (R Z1650 u16 16) u64 64),Z3433,(R (R (R Z5104 u23 23) u78 78) u87 87)⟩,⟨(R u45 Z628 45),Z2018,Z3765,(R (R Z5511 u23 23) u87 87)⟩,⟨Z1003,(R u49 Z2505 49),Z4216,(R Z5745 u112 112)⟩⟩,⟨⟨⟨Z149,(R (R Z7424 u88 88) u92 92),Z149,Z149⟩,Z1414,(R u43 Z3011 43),(R Z4924 u76 76)⟩,⟨Z366,(R u43 Z1789 43),Z3498,Z5195⟩,⟨(R Z749 u16 16),Z2085,Z3866,(R (R Z5532 u23 23) u87 87)⟩,⟨(R Z1090 u87 87),(R u49 Z2528 49),(R (R Z4396 u23 23) u87 87),(R Z6715 u16 16)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7526 u92 92) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1510,Z3163,(R (R (R (R Z4973 u23 23) u76 76) u87 87) u106 106)⟩,⟨(R Z403 u88 88),Z1939,Z3589,(R (R Z5233 u23 23) u87 87)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2309 45),(R Z4056 u76 76),(R (R (R Z5561 u23 23) u87 87) u112 112)⟩,⟨Z1131,(R u49 Z2687 49),(R Z4493 u112 112),(R (R (R Z6851 u30 30) u94 94) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7138 u30 30) u94 94),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1305,Z2774,(R (R Z4673 u106 106) u112 112)⟩,⟨⟨Z277,(R (R (R Z7735 u30 30) u92 92) u94 94),Z277,Z277⟩,Z1611,Z3318,(R (R Z5045 u76 76) u106 106)⟩,⟨(R u43 Z519 43),Z1987,Z3713,(R (R Z5330 u23 23) u87 87)⟩,⟨(R Z988 u87 87),(R u45 Z2339 45),(R Z4184 u78 78),(R Z5646 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1357 u92 92) u122 122),(R u128 Z2874 128),Z4772⟩,⟨⟨Z331,(R (R (R Z7792 u30 30) u94 94) u122 122),Z331,Z331⟩,(R u49 (R u1 Z1688 1) 49),Z3452,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩,⟨(R u109 Z659 109),(R (R Z2044 u99 99) u111 111),Z3793,(R (R (R Z5517 u23 23) u56 56) u87 87)⟩,⟨Z1007,(R u113 Z2511 113),Z4248,(R Z5753 u100 100)⟩⟩,⟨⟨⟨Z160,(R (R (R Z7444 u30 30) u92 92) u94 94),Z160,Z160⟩,Z1421,(R u45 Z3108 45),(R (R Z4932 u76 76) u112 112)⟩,⟨Z380,Z1853,Z3519,Z5206⟩,⟨(R (R Z773 u75 75) u111 111),(R Z2177 u44 44),Z3876,(R (R (R Z5538 u23 23) u56 56) u87 87)⟩,⟨Z1096,(R u113 Z2558 113),(R (R (R Z4404 u23 23) u87 87) u112 112),(R Z6748 u16 16)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7597 u30 30) u94 94),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1518,(R u128 Z3198 128),(R (R (R Z4978 u23 23) u76 76) u87 87)⟩,⟨(R (R Z455 u75 75) u105 105),Z1950,Z3614,(R Z5253 u112 112)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2315 109),(R Z4084 u76 76),(R (R (R (R Z5572 u23 23) u87 87) u106 106) u112 112)⟩,⟨(R Z1144 u88 88),(R u113 Z2708 113),Z4524,(R (R Z6892 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7178 u16 16) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1310,Z2783,(R Z4688 u106 106)⟩,⟨⟨Z292,(R (R Z7769 u30 30) u94 94),Z292,Z292⟩,(R Z1622 u87 87),Z3353,(R (R Z5053 u56 56) u76 76)⟩,⟨(R (R Z587 u16 16) u44 44),Z1991,Z3756,Z5381⟩,⟨Z993,(R u45 (R u43 Z2393 43) 45),(R (R Z4200 u23 23) u87 87),Z5661⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1362,(R (R (R Z2942 u105 105) u122 122) u123 123),(R (R Z4816 u23 23) u87 87)⟩,⟨Z353,Z1731,Z3458,(R (R (R Z5113 u23 23) u78 78) u87 87)⟩,⟨(R (R Z692 u16 16) u30 30),Z2053,Z3810,(R (R (R Z5523 u23 23) u87 87) u100 100)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u113 Z2516 113),(R (R Z4372 u23 23) u87 87),(R Z5778 u106 106)⟩⟩,⟨⟨⟨Z167,(R (R (R Z7456 u30 30) u94 94) u116 116),Z167,Z167⟩,Z1466,(R u45 Z3119 45),(R (R Z4946 u76 76) u106 106)⟩,⟨Z386,(R Z1861 u44 44),Z3547,Z5221⟩,⟨Z811,(R u43 Z2222 43),Z3881,(R (R Z5543 u23 23) u87 87)⟩,⟨Z1102,(R u49 Z2591 49),(R (R Z4413 u23 23) u87 87),(R (R Z6784 u30 30) u94 94)⟩⟩,⟨⟨⟨Z256,(R (R Z7601 u30 30) u94 94),Z256,Z256⟩,Z1576,(R Z3234 u64 64),(R Z4990 u76 76)⟩,⟨Z470,Z1964,Z3619,Z5260⟩,⟨Z921,(R u109 Z2326 109),(R Z4124 u78 78),(R (R (R (R Z5577 u23 23) u56 56) u87 87) u112 112)⟩,⟨Z1218,(R u113 Z2718 113),(R Z4572 u112 112),(R (R Z6950 u30 30) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13999 ok13999)
