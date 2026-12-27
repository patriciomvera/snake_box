import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 1288063580369010710) (lf 684626310076760080) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1581121) (lf 837764092583575592) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 116011630624824) (lf 6241755165) (lf 6241755165))) (node (node (lf 40133852209157) (lf 3244397) (lf 40133852209157) (lf 40133852209157)) (node (lf 57728185999397) (lf 864774695634042904) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 1135030262943186988) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 130851010969608) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 100060054863900) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 1135030261601009688) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 8265096210403906191418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724904574675183108148) (lf 8560226076996030562318) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190542357) (lf 927848737702264884) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 918844280247222300) (lf 1531963) (lf 1531963)) (node (lf 680007) (lf 122607358820366) (lf 680007) (lf 680007)) (node (lf 3227907) (lf 130853696225318) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 15101075615) (lf 711647908646338576) (lf 15101075615) (lf 15101075615)) (node (lf 97926681079912863791333380) (lf 864793387331960872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843421) (lf 130856850686032) (lf 1843421) (lf 1843421))) (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020251173) (lf 819738698689347608) (lf 3020251173) (lf 3020251173)) (node (lf 15772246155) (lf 8265006135112823734324) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 792714907673067532) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955783) (lf 16913031196) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639461) (lf 102258474024988) (lf 3825639461) (lf 3825639461)) (node (lf 5436448841) (lf 1135023667215499328) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 801722101290909716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087250813074) (lf 138550679355427) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078618) (lf 810734797835272222) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023623) (lf 122607359000612) (lf 2023623) (lf 2023623)) (node (lf 3178765) (lf 936846590839750706) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3490121) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 7822230214356251344912) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 138552692867112) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 7674512142180183867400) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 878300893047848976) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 1135001674298261528) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 1135009372893036598) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 882802293383659532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 1008900880973791260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912724066449) (lf 116010289004552) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007257) (lf 8707610890496253411364) (lf 2007257) (lf 2007257))) (node (node (lf 12282224791) (lf 1008913531397734458) (lf 12282224791) (lf 12282224791)) (node (lf 1423169371576303644) (lf 1135001674700914718) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1843417) (lf 950357389318963242) (lf 1843417) (lf 1843417)) (node (lf 3375385) (lf 1062957276011003972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 7379535393577343860780) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 7674611221371986198536) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136398098442) (lf 878304192119652376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 106114751766673) (lf 7527109335172172431384) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 1135030263614275638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726417) (lf 9002947933666353479692) (lf 7315726417) (lf 7315726417))) (node (node (lf 14026940553) (lf 810742501865848876) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 954863182198259740) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48933972254741) (lf 950340894631034892) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549853) (lf 9002812838871671652388) (lf 16980549853) (lf 16980549853))) (node (node (lf 2080612379) (lf 138551350550592) (lf 2080612379) (lf 2080612379)) (node (lf 516155) (lf 7822257243650597011486) (lf 516155) (lf 516155)) (node (lf 1827019) (lf 116011631509572) (lf 1827019) (lf 1827019)) (node (lf 3195173) (lf 130854634897464) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 79167521783824) (lf 10671579287) (lf 10671579287)) (node (lf 12953575601) (lf 1008900880973791272) (lf 12953575601) (lf 12953575601)) (node (lf 14832804045) (lf 134154579509304) (lf 14832804045) (lf 14832804045))) (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 954846689523630104) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 7822239241346715402292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 8707745983091911983112) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 102259078152220) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061901273753084066) (lf 819741997224149020) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092016033906830) (lf 7600959383852160712768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662549) (lf 792723704303091732) (lf 16443662549) (lf 16443662549))) (node (node (lf 83417800140907063963435012) (lf 138550545244212) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840811) (lf 138551887462428) (lf 3959840811) (lf 3959840811)) (node (lf 12618104419557378146326) (lf 950352989795991572) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3293443) (lf 1071961176059396134) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15101075601) (lf 774698303698042896) (lf 15101075601) (lf 15101075601)) (node (lf 112713432342661) (lf 138550947823656) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 1099008065611399276) (lf 942187) (lf 942187))) (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403964941) (lf 918817891967893528) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 7822338320538517733428) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 792723703766220812) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394321764490) (lf 810737553727979550) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325255864357) (lf 113254932480028) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 8265069196502723313736) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 1044916484390191124) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 4362559533) (lf 900806791724859422) (lf 4362559533) (lf 4362559533)) (node (lf 1777753) (lf 1044957720103157796) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 104465416306744) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 7822239221555506102288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503794375) (lf 7084360466799689891884) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 738665109437841416) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 878307490117713936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 7822230218754297856024) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 7822284278442500816950) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 130853696012300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731956873) (lf 1008913529518686238) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796967) (lf 864790088797028380) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322190992) (lf 116007603994632) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007731) (lf 1071950180808736804) (lf 1007731) (lf 1007731))) (node (node (lf 10330428896601853558792) (lf 138551552852026) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244511) (lf 7527082316872943042590) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 950373881993625642) (lf 761931) (lf 761931)) (node (lf 3375389) (lf 130855843790928) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 100066766635142) (lf 8265060158517142978576) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912455614661) (lf 1135009372221947948) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 882802293115224072) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 138548665933848) (lf 112709673787531) (lf 112709673787531)) (node (lf 105564995944592) (lf 7379562404179991855128) (lf 105564995944592) (lf 105564995944592)) (node (lf 1504246261309063238) (lf 7822284280641524072506) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 24696914000) (lf 8707601871202370748430) (lf 24696914000) (lf 24696914000))) (node (node (lf 1204243) (lf 878307491996762156) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 900822184887795740) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762089264516544363790356) (lf 116010289037324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 210014909153342) (lf 1098968476816965668) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 3959676955) (lf 138551888470088) (lf 3959676955) (lf 3959676955)) (node (lf 4228309023) (lf 7527136360068471586846) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 127558315540584) (lf 2056403) (lf 2056403)) (node (lf 3326245) (lf 1062963868517138488) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 1204357) (lf 1204357)) (node (lf 12819095695) (lf 837748699420655632) (lf 12819095695) (lf 12819095695)) (node (lf 581699) (lf 1008905279020367912) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 1062965523287736382) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 6346391613663047041048) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 7527109350565335220276) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 9002947931467330224136) (lf 15638257865) (lf 15638257865))) (node (node (lf 5301854223) (lf 109962102112284) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 918821190502694940) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 7600977398250670227520) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706483601589) (lf 9002749779680795328532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235091) (lf 864791188510081078) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 138552155930652) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023641) (lf 116008409301012) (lf 2023641) (lf 2023641)) (node (lf 3514795) (lf 882802295396925482) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 123158188507280) (lf 1008885487810969616) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747289221) (lf 954868679756480552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 7674476113383164837896) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 6641602569237720039448) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 1135020367875260468) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 792724803277864972) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 878301993499017246) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 810742494416699420) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 1135023668020805708) (lf 6510223377) (lf 6510223377)) (node (lf 2023667) (lf 1071964473386369044) (lf 2023667) (lf 2023667))) (node (node (lf 3691241495) (lf 918841538850160698) (lf 3691241495) (lf 3691241495)) (node (lf 3959791645) (lf 138549068627998) (lf 3959791645) (lf 3959791645)) (node (lf 6510288969) (lf 122607359016998) (lf 6510288969) (lf 6510288969)) (node (lf 3440913) (lf 129754184122424) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 7527109330774125920272) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 8264952087519248678956) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 792724803009429512) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674763) (lf 107212584484888) (lf 42334217674763) (lf 42334217674763)) (node (lf 2886000655) (lf 7084369463003828371480) (lf 2886000655) (lf 2886000655)) (node (lf 130306960629957) (lf 1135017069474545718) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1062926485121597452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026940559) (lf 138551552622622) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 954862082686615580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 936823494854443016) (lf 696403) (lf 696403)) (node (lf 16980599019) (lf 936845490522816548) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573028832560971784) (lf 927847087293972544) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592311) (lf 6863008537417445982238) (lf 4362592311) (lf 4362592311)) (node (lf 614427) (lf 130856850374698) (lf 614427) (lf 614427)) (node (lf 3522845) (lf 1099005864239333480) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 1135023663994273808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 7822284272944942678060) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 130853695979528) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 89620801110044) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031319406406334308386) (lf 8265006119719660945432) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1504245711217672206) (lf 7822320309438543102010) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 8255332403) (lf 936845489046421518) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 819754091852234787) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 1008908577555300380) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406084) (lf 950367282910494732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072801) (lf 1071971071529975844) (lf 2072801) (lf 2072801))) (node (node (lf 12550627475) (lf 138552156905548) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372703) (lf 1135012669817356318) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 15973736624) (lf 2056347) (lf 2056347)) (node (lf 3162411) (lf 8560226103384309628990) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 12953313433) (lf 927820693310242832) (lf 12953313433) (lf 12953313433)) (node (lf 1613893) (lf 918834384642424872) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 1098994320709419076) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110510650499207) (lf 3195253) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053936882281627786) (lf 7526983234382605828120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 7379562419573154644020) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 1071986462813945864) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365063) (lf 116561319460892) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557187621) (lf 138549068546076) (lf 3557187621) (lf 3557187621)) (node (lf 6510223439) (lf 7822347334334842257472) (lf 6510223439) (lf 6510223439)) (node (lf 16443547861) (lf 936845489449074708) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136316053) (lf 954870335600754742) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816351084699) (lf 1008922871206674460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 130856044888084) (lf 1728663) (lf 1728663)) (node (lf 3211529) (lf 130853696258090) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 1135001673761390608) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 1008918473160097832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 878285499884830736) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125925) (lf 7379472332187444281368) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 7084387493895012302902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 8707628891700623392780) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389073414974177288) (lf 864777994168983582) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 900814488306286620) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085573321) (lf 950336496316022792) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 792724804888477732) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 954870335869190202) (lf 12282175639) (lf 12282175639)) (node (lf 3557138461) (lf 7379472335485979164702) (lf 3557138461) (lf 3557138461)) (node (lf 14564368585) (lf 1062965521677123622) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 1062953977476120638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682631049378) (lf 7379562399781945344016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 7822239236948668891180) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 819744752580083736) (lf 42334217805837) (lf 42334217805837)) (node (lf 166029074677774) (lf 8264961083723387158552) (lf 166029074677774) (lf 166029074677774)) (node (lf 8707854109071898132676) (lf 8265069186607118663734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877774) (lf 8707745985290935238668) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11879456909) (lf 107215269134376) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322675) (lf 864791188308672540) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 1062965519663857672) (lf 1990867) (lf 1990867)) (node (lf 1135045111048913082) (lf 1098975077108449316) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 10268876937) (lf 1008911880586788928) (lf 10268876937) (lf 10268876937)) (node (lf 4228341815) (lf 8264961087021922041886) (lf 4228341815) (lf 4228341815)) (node (lf 1810643) (lf 14161412152) (lf 1810643) (lf 1810643)) (node (lf 3473695) (lf 130853829541938) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 774702701744455704) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 1135019267826745388) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 882780298319167496) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 94568939094044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617462112403) (lf 1135019266484568088) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967695) (lf 7822338323837052616762) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 130851413622798) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 837768491234181172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 927847081589604380) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 130856850128908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16913268928) (lf 855780697364217894) (lf 16913268928) (lf 16913268928))) (node (node (lf 1946329101) (lf 1008922877850550356) (lf 1946329101) (lf 1946329101)) (node (lf 864796144299327646) (lf 1135023664933797918) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321741) (lf 1044957721042681906) (lf 6510321741) (lf 6510321741)) (node (lf 3359023) (lf 1099009166532313192) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 90117) (lf 90117)) (node (lf 1288063580369010702) (lf 7084234350616960499728) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4362592313) (lf 864785690750451752) (lf 4362592313) (lf 4362592313)) (node (lf 15101305045) (lf 122609505796152) (lf 15101305045) (lf 15101305045))) (node (node (lf 22541666230281) (lf 3309933) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 900803493189877784) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 6863008549512073887796) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1098953083654176776) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973579) (lf 107214597963804) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 86864103194652) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 1135023666812846138) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724904574675183108148) (lf 1071971070053580814) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 1008905283517022260) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341811) (lf 927851479636181020) (lf 4228341811) (lf 4228341811)) (node (lf 974919) (lf 1004407180038225934) (lf 974919) (lf 974919)) (node (lf 3252619) (lf 855775192826708006) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 12953264273) (lf 7084261372214724771856) (lf 12953264273) (lf 12953264273)) (node (lf 97926681115941660810297348) (lf 927843783054671912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843409) (lf 1062977069569114216) (lf 1843409) (lf 1843409))) (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 24741897609229) (lf 837753097467265048) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 1135012671293751348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 7674512144379207122956) (lf 15906726059) (lf 15906726059))) (node (node (lf 711647915559436422) (lf 774708756708950046) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825639445) (lf 105557411561500) (lf 3825639445) (lf 3825639445)) (node (lf 44535388905489) (lf 1135030264285364288) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664330421) (lf 9002812830075578630164) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230218758660702340) (lf 138550679461942) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998013082) (lf 819741997224230942) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1630359) (lf 116009483042852) (lf 1630359) (lf 1630359)) (node (lf 3244301) (lf 1044932981896839218) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 1135006071807967248) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 138553498271784) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 8559955857719852957704) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 6715425574329711493144) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 936845488912203788) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956877) (lf 918841536971112478) (lf 9731956877) (lf 9731956877)) (node (lf 134152566636692) (lf 138550008184860) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709085556881) (lf 122607358771208) (lf 123709085556881) (lf 123709085556881)) (node (lf 1908953) (lf 792727003911766052) (lf 1908953) (lf 1908953))) (node (node (lf 12282159239) (lf 138550947823651) (lf 12282159239) (lf 12282159239)) (node (lf 1423172670111186972) (lf 6715425577628246376478) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1777865) (lf 116009885696042) (lf 1777865) (lf 1777865)) (node (lf 3408153) (lf 130855038484548) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 3691323431) (lf 1135012668877832208) (lf 3691323431) (lf 3691323431)) (node (lf 99135754491495030974873608) (lf 7527109346167288709164) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241477) (lf 801737499822407688) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136196747268) (lf 878307490654584856) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105564995944592) (lf 7822257240352062128152) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854109071898083468) (lf 7379562422871689527354) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317388120144) (lf 1071986463082381324) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 114910844559497) (lf 837764099630121004) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107989974220062870) (lf 1008906378532012060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51132995510293) (lf 950349690724188172) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980484317) (lf 936838887815708708) (lf 16980484317) (lf 16980484317))) (node (node (lf 1946378259) (lf 138551552901184) (lf 1946378259) (lf 1946378259)) (node (lf 4228341791) (lf 8264979101420431556638) (lf 4228341791) (lf 4228341791)) (node (lf 2056415) (lf 122608701276228) (lf 2056415) (lf 2056415)) (node (lf 3227941) (lf 936856480001851448) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579279) (lf 774698303697944592) (lf 10671579279) (lf 10671579279)) (node (lf 1581247) (lf 138550008184872) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 950373883335802942) (lf 16980353237) (lf 16980353237))) (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959791659) (lf 1008889885857382424) (lf 3959791659) (lf 3959791659)) (node (lf 8560262138234951729288) (lf 8264961099116549947444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258185) (lf 8560226073697495678984) (lf 7047258185) (lf 7047258185))) (node (node (lf 5301739535) (lf 107214866432028) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 837756396002066460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7822320312737077985344) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 6567779561946705330196) (lf 16443662517) (lf 16443662517))) (node (node (lf 83418980840616371454885892) (lf 878304194132918326) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959775259) (lf 927853678659469340) (lf 3959775259) (lf 3959775259)) (node (lf 1777875) (lf 116010289102868) (lf 1777875) (lf 1777875)) (node (lf 3318163) (lf 8707745999584586399782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 105563720712336) (lf 864770297587630096) (lf 105563720712336) (lf 105563720712336)) (node (lf 125908377215173) (lf 900825483422728232) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 792710509358055432) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803498022609030) (lf 3359103) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3020201997) (lf 954846689523728408) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 8265060178308352278580) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 7674584201973245181964) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394321764486) (lf 810734798842003486) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3557072917) (lf 116553870016540) (lf 3557072917) (lf 3557072917)) (node (lf 6510223433) (lf 1135030264822235208) (lf 6510223433) (lf 6510223433)) (node (lf 974963) (lf 130851816275988) (lf 974963) (lf 974963))) (node (node (lf 2080579607) (lf 864793387533336634) (lf 2080579607) (lf 2080579607)) (node (lf 4362559517) (lf 927828389891735582) (lf 4362559517) (lf 4362559517)) (node (lf 6510288981) (lf 130856850325540) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 107763951239224) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 8264961079325340647440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 7379508371979579588652) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 7674584199774221926408) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 918841536031588368) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 8264952076524132401176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960662733) (lf 8265006136212335362102) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930598572) (lf 1098975075497836556) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 97316511015049) (lf 138549068587038) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508531) (lf 900818886352863260) (lf 65424767508531) (lf 65424767508531)) (node (lf 1008921229322158224) (lf 122604673761288) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007723) (lf 96768029556772) (lf 1007723) (lf 1007723))) (node (node (lf 10330573011789929414664) (lf 900825489529700416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592315) (lf 7822230222052832739358) (lf 4362592315) (lf 4362592315)) (node (lf 1007709) (lf 1044951123436044330) (lf 1007709) (lf 1007709)) (node (lf 3391773) (lf 1098992670099800144) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 126456052375714) (lf 8265069165716397735952) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595147973) (lf 7379562415175108132908) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 936845488643768328) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 138549405089816) (lf 112711552835723) (lf 112711552835723)) (node (lf 12886352016) (lf 7527136356769936703512) (lf 12886352016) (lf 12886352016)) (node (lf 12322785372643846045710) (lf 8265006138411358617658) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 202317388120144) (lf 1071947980309053454) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 3422724115) (lf 1008900885470511148) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 918836583665713180) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632852) (lf 122607358803980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25636585534) (lf 9002866882067200196644) (lf 25636585534) (lf 25636585534))) (node (node (lf 10671579283) (lf 954875282128011340) (lf 10671579283) (lf 10671579283)) (node (lf 516127) (lf 7600923336363444011038) (lf 516127) (lf 516127)) (node (lf 1728667) (lf 129756533489772) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 130855843004472) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 105014032031887) (lf 864770297587531792) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 138550545121320) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 130856850538558) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869320014209030) (lf 3506545) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204227498123) (lf 6715326495137909162008) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302231115) (lf 7822257255745224917044) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 8707908112678497615880) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370651179753903570950) (lf 109964249595932) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3825639475) (lf 927828389891653660) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412361) (lf 7822338327135587500096) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549861) (lf 792727002838024212) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136283283) (lf 878307492667850806) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001528610995) (lf 954876376337989660) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777815) (lf 950363984912433172) (lf 1777815) (lf 1777815)) (node (lf 3547567) (lf 936845490925469738) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 123158188458128) (lf 138548129103888) (lf 123158188458128) (lf 123158188458128)) (node (lf 125908377182341) (lf 1008911876090232872) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 6715389545532692463640) (lf 97318390292621) (lf 97318390292621)) (node (lf 59929625468941) (lf 8265096207105371308084) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742797) (lf 8707610877302113878028) (lf 7315742797) (lf 7315742797))) (node (node (lf 44531361898509) (lf 837756396002107422) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 819749693805658140) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 1135030265090670668) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023655) (lf 1071971070456234004) (lf 2023655) (lf 2023655))) (node (node (lf 10268893331) (lf 927848738104918074) (lf 10268893331) (lf 10268893331)) (node (lf 4362510381) (lf 6641602572536254922782) (lf 4362510381) (lf 4362510381)) (node (lf 6510288921) (lf 1004407181648838694) (lf 6510288921) (lf 6510288921)) (node (lf 3457297) (lf 15973351480) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 7822257235954015617040) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1135006073687015468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 747672308692598792) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 878288798956634136) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228210703) (lf 7379517368183718068248) (lf 4228210703) (lf 4228210703)) (node (lf 121509793800333) (lf 7822338321638029361206) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 7674701295563557027852) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114910844559503) (lf 94568939094056) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407757334) (lf 1008905279020367900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679955) (lf 950373879711924232) (lf 679955) (lf 679955)) (node (lf 16980598971) (lf 1044931881579905060) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893333) (lf 927848738507571264) (lf 10268893333) (lf 10268893333)) (node (lf 4362592287) (lf 7084369466302363254814) (lf 4362592287) (lf 4362592287)) (node (lf 1007643) (lf 1098994318964588586) (lf 1007643) (lf 1007643)) (node (lf 3359007) (lf 130857722839148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 1135030261064138768) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 8265006130714777223212) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 1098975075229401096) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 107212987154460) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 1135012669414703128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858300559) (lf 8265042167208377647162) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 1062946278613024782) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 819754092724666420) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 138550947823644) (lf 35737953542185) (lf 35737953542185)) (node (lf 8117540287063797563540) (lf 950373879980359692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072769) (lf 8707908128071660404772) (lf 2072769) (lf 2072769))) (node (node (lf 12550627467) (lf 954876383787122766) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 7822338308443889827870) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956932425629850) (lf 134154580000884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244331) (lf 1071971073274806334) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3309885) (lf 1335431) (lf 1335431)) (node (lf 15100797081) (lf 954842291477118992) (lf 15100797081) (lf 15100797081)) (node (lf 46734412161093) (lf 954863182198259752) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556802136) (lf 1044951125986181200) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 110511187370119) (lf 3228021) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 7822131139562495524888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980235) (lf 7527136372163099492404) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 792711609138135052) (lf 7181262891) (lf 7181262891))) (node (node (lf 113809185431687) (lf 123156241842204) (lf 113809185431687) (lf 113809185431687)) (node (lf 3557187605) (lf 94560953106460) (lf 3557187605) (lf 3557187605)) (node (lf 53331750412305) (lf 8265069192104676802624) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443547829) (lf 1062946279015677972) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136283269) (lf 1008906378532012067) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001260109995) (lf 138552692867100) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 1098994317488193556) (lf 1827015) (lf 1827015)) (node (lf 3227913) (lf 1098975077511102506) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 6715425569931664982032) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 138552155930664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 8707502788712033533960) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 89619861569552) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 7527046284777389129752) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 7527109351664846848054) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 1071950179198124044) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225023080250851340) (lf 864780749256523806) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 99517749035156) (lf 918828887084204060) (lf 99517749035156) (lf 99517749035156)) (node (lf 114912858284177) (lf 1004379691844468744) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023669) (lf 747687701855387684) (lf 2023669) (lf 2023669))) (node (node (lf 10671546515) (lf 1008908577555300387) (lf 10671546515) (lf 10671546515)) (node (lf 11658630516849915559964) (lf 7527046288075924013086) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1777877) (lf 130856850341926) (lf 1777877) (lf 1777877)) (node (lf 3227925) (lf 130854635831358) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 1026915284114751620) (lf 7527136352371890192400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 8264961094718503436332) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 792727002032717832) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 878301993096364056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 166030416887822) (lf 1135007171856482328) (lf 166030416887822) (lf 166030416887822)) (node (lf 8117504253868195217548) (lf 1135020368009478198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040935630) (lf 8560226075896518934540) (lf 16040935630) (lf 16040935630))) (node (node (lf 14026940557) (lf 16911761443) (lf 14026940557) (lf 14026940557)) (node (lf 855784546461073558) (lf 900819985864507420) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728659) (lf 1062972116733624328) (lf 1728659) (lf 1728659)) (node (lf 16980599029) (lf 801730897383931940) (lf 16980599029) (lf 16980599029))) (node (node (lf 14563877013) (lf 1008913531800387648) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148511) (lf 1135007172259135518) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 14966718520) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 1098976173398360114) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999399) (lf 810731499300290584) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 1135020367338389548) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 936823494652919816) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401546) (lf 107213926793244) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602945179827) (lf 7822347312344609701912) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 8265060181606887161914) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 7674701296663068655630) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 878304193998700596) (lf 1220629) (lf 1220629)) (node (lf 94298575369917379513745432) (lf 954868679756480540) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 729159) (lf 1098994316951322636) (lf 729159) (lf 729159)) (node (lf 3162371) (lf 936845490657034278) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 138552692867107) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565935583390) (lf 1135030262003662878) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321693) (lf 1062965522482430002) (lf 6510321693) (lf 6510321693)) (node (lf 3457327) (lf 1099009166800748652) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 90119) (lf 90119)) (node (lf 1288063580368977934) (lf 1134990678644949008) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028280) (lf 918828887084204072) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305037) (lf 129756532932664) (lf 15101305037) (lf 15101305037))) (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999369) (lf 918817891967795224) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 7084369478396991160372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 7674701293364533772296) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973575) (lf 102258473984028) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 774706000279355420) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125297806) (lf 1135030263882711098) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675403389523623988) (lf 1071986463216599054) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 46731190509573) (lf 1008913530995081268) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228341803) (lf 954873077803057180) (lf 4228341803) (lf 4228341803)) (node (lf 581655) (lf 130856850145294) (lf 581655) (lf 581655)) (node (lf 3260675) (lf 1044926379994841126) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 15100747921) (lf 7822131135164449013776) (lf 15100747921) (lf 15100747921)) (node (lf 97926681115943859833552900) (lf 954865381221548072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1062977070374420584) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251149) (lf 864774695634141208) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 7527172400960118521908) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1071938084570038284) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600770206283894702214) (lf 878296495940796446) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852204085) (lf 109955994943516) (lf 7852204085) (lf 7852204085)) (node (lf 6510223437) (lf 7600977402648716738632) (lf 6510223437) (lf 6510223437)) (node (lf 134705544077493) (lf 855765297222058004) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 138551552819254) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126002723126591642) (lf 837756396002148382) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023575) (lf 1004407181514620964) (lf 2023575) (lf 2023575)) (node (lf 3260685) (lf 1062947380406353970) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 7084369458605781860368) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 6715425585324827770924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 878304191582781456) (lf 11476885643) (lf 11476885643)) (node (lf 792728653582860428) (lf 6862999526919656341528) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871693) (lf 7527136373262611120182) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1044931879969292300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316511015053) (lf 927848736225869854) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 819754091852234780) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 950357387037261832) (lf 123709085524113) (lf 123709085524113)) (node (lf 135256306680024) (lf 7674611236765148987428) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1253401) (lf 138550948683834) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 6862999530218191224862) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 950363986388828202) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 1044949474571255888) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 1135017066924408848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 7822257251347178405932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 96766150508552) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136398098436) (lf 927848735823216664) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12886352044) (lf 8264979098121896673304) (lf 12886352044) (lf 12886352044)) (node (lf 1695823) (lf 7527136375461634375738) (lf 1695823) (lf 1695823)) (node (lf 24696946792) (lf 8707529813608332689422) (lf 24696946792) (lf 24696946792))) (node (node (lf 14027202705) (lf 878304193461829676) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 138550679355420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 950350790235832332) (lf 64327135043605) (lf 64327135043605)) (node (lf 1139548161054703836) (lf 1044925280483213348) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946378251) (lf 1008916274136809507) (lf 1946378251) (lf 1946378251)) (node (lf 4228309023) (lf 1135009371282423838) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 116012436815952) (lf 1826971) (lf 1826971)) (node (lf 3260709) (lf 1062957271447273528) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 810727101253779472) (lf 12819095707) (lf 12819095707)) (node (lf 1581233) (lf 837768490630152232) (lf 1581233) (lf 1581233)) (node (lf 16980353229) (lf 1004417078864248894) (lf 16980353229) (lf 16980353229))) (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532266470469812234) (lf 138548665876504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 1135007173735530548) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 8707800026287440527368) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080497675) (lf 105564055535644) (lf 2080497675) (lf 2080497675)) (node (lf 8929061900174174208146) (lf 864777994168942620) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412365) (lf 8265042170506912530496) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576213) (lf 738671706507608084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371656237060) (lf 864791188308672547) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8254873643) (lf 954875276826345500) (lf 8254873643) (lf 8254873643)) (node (lf 1827033) (lf 122607358869524) (lf 1827033) (lf 1827033)) (node (lf 3326211) (lf 96768432209962) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 123155906756752) (lf 918813493921382416) (lf 123155906756752) (lf 123155906756752)) (node (lf 117111478853765) (lf 918839882200645672) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 630578718380752904) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609028) (lf 3383707) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7315234853) (lf 1008889885857480728) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 1135019268363616308) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 8707601870102859120652) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394254614662) (lf 878300893987373086) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852171301) (lf 123151745089564) (lf 7852171301) (lf 7852171301)) (node (lf 53331750363153) (lf 8265069198701746569292) (lf 53331750363153) (lf 53331750363153)) (node (lf 974951) (lf 1098959680723943444) (lf 974951) (lf 974951))) (node (node (lf 3691192343) (lf 878307492936286266) (lf 3691192343) (lf 3691192343)) (node (lf 3959857197) (lf 954849988058611742) (lf 3959857197) (lf 3959857197)) (node (lf 5973385289) (lf 950352991003951142) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 114361021104184) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 1135007171319611408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503843527) (lf 7527082324569524437036) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888523) (lf 1008913528579162128) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062946280693858444) (lf 1135006072344838168) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 1135012671427969078) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 882782497342423052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697059465) (lf 138549405138974) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930791) (lf 918833285130780700) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229187940496) (lf 1004407179635572744) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007675) (lf 855780697230000164) (lf 1007675) (lf 1007675))) (node (node (lf 10330573028832560988180) (lf 900827140743299136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592311) (lf 8264952079822667284510) (lf 4362592311) (lf 4362592311)) (node (lf 761883) (lf 1062965521945559082) (lf 761883) (lf 761883)) (node (lf 3440925) (lf 1062977067220303976) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 126455045701766) (lf 1135020365459341328) (lf 126455045701766) (lf 126455045701766)) (node (lf 110514274869385) (lf 7527136367765052981292) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1044931879700856840) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 138548666195992) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 7600923333064909127704) (lf 1466419) (lf 1466419)) (node (lf 1504246261309063182) (lf 1135012671696404538) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 1990771) (lf 855780695753605134) (lf 1990771) (lf 1990771))) (node (node (lf 82814444134824463330082835) (lf 138550009159724) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 927843783054671900) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771141) (lf 950357387305697292) (lf 134704738771141) (lf 134704738771141)) (node (lf 25636552766) (lf 8707745998485074772004) (lf 25636552766) (lf 25636552766))) (node (node (lf 10671579275) (lf 954875284275494988) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405495) (lf 7822284265248361283614) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 129757338796140) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 130857453813816) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 1597573) (lf 1597573)) (node (lf 8191210140077751713934) (lf 900799095143366672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 837769590141796392) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 950373883738456132) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209028) (lf 3539313) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 837764100167843978) (lf 6862900447727854010392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7181295691) (lf 8264979113515059462196) (lf 7181295691) (lf 7181295691)) (node (lf 128108541542600) (lf 1071984263790657544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365067) (lf 113262784528412) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 954849988058529820) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465225) (lf 8265060184905422045248) (lf 5436465225) (lf 5436465225)) (node (lf 16980549845) (lf 96766955814932) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190661) (lf 918841538581725238) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 1008919572671741980) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 950367283447365652) (lf 1728711) (lf 1728711)) (node (lf 3383707) (lf 1044931881982558250) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 138551350525992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 792711608869699592) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 6862963498122637312024) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 1135023666410192948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 792727002301153292) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361898505) (lf 837756396606275614) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 837764092583575580) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573325) (lf 8265096221399022469198) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023607) (lf 1071984264595963924) (lf 2023607) (lf 2023607))) (node (node (lf 10671562903) (lf 954865381221548067) (lf 10671562903) (lf 10671562903)) (node (lf 4362510365) (lf 6715389548831227346974) (lf 4362510365) (lf 4362510365)) (node (lf 5973286937) (lf 950367284655325222) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 134152230699064) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3473749) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 8264979093723850162192) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 6863008545114027376684) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 7674593206973476683784) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 810731499300347928) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228177935) (lf 7527091320773662916632) (lf 4228177935) (lf 4228177935)) (node (lf 130305886822541) (lf 8265060179407863906358) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877774) (lf 1071961174314565644) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9731940489) (lf 107214866432040) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 138550545121308) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107)) (node (lf 16846315707) (lf 1062946280089419812) (lf 16846315707) (lf 16846315707))) (node (node (lf 84122774184073) (lf 954868685058244672) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 7527091324072197799966) (lf 532543) (lf 532543)) (node (lf 12765696388744587329562) (lf 116010423550002) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3408159) (lf 1099008063262589036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 711652306021744664) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013061) (lf 1135012670756880428) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 801715504221143048) (lf 7047274535) (lf 7047274535))) (node (node (lf 774698310208405636) (lf 10939072540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031319405306755432466) (lf 1135017067461279768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967751) (lf 1135017069742981178) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 130853696028686) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 837768490630152227) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 900825483422728220) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002018649834406036) (lf 1044957718492545036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980385985) (lf 1071986464692994084) (lf 16980385985) (lf 16980385985))) (node (node (lf 837756402512576650) (lf 1008919579315667022) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299327646) (lf 1135019266887221278) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810525) (lf 116010422566962) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 1071986466840477764) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597575) (lf 3326269) (lf 1597575) (lf 1597575)) (node (lf 12953313425) (lf 1008885487810871312) (lf 12953313425) (lf 12953313425)) (node (lf 55530505183301) (lf 1008906378532012072) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556802128) (lf 1062965524495695952) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 84122371432581) (lf 3277173) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578863022218) (lf 1134993977716752408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 7600923348458071916596) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 7010402336126691033100) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124972175) (lf 123158389325852) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852171315) (lf 98959536488476) (lf 7852171315) (lf 7852171315)) (node (lf 5436465169) (lf 1135020368680566848) (lf 5436465169) (lf 5436465169)) (node (lf 16443416757) (lf 130853696077844) (lf 16443416757) (lf 16443416757))) (node (node (lf 810731505810817156) (lf 1008906378532118582) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855786745484361882) (lf 138553498271772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023647) (lf 950352990869733412) (lf 2023647) (lf 2023647)) (node (lf 3293449) (lf 1071961176327831594) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3375433) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 6862999522521609830416) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 1008919572671741992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 792714907404632072) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 107212047613968) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 7822194189957278826520) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 7822257256844736544822) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 96766418944012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851336) (lf 864777994370547742) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134152566751396) (lf 927836086473162780) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085573265) (lf 1004392885984198664) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023657) (lf 7674593222366639472676) (lf 2023657) (lf 2023657))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 12282159251) (lf 12282159251)) (node (lf 1423172670513905708) (lf 7822194193255813709854) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 14564368537) (lf 116010289283114) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 936856486444400708) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682161262724) (lf 7600923328666862616592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 1135007173198659628) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 765686707202113544) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000833945388945089052676) (lf 837753097467224088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 166030416855054) (lf 7084387477402337886232) (lf 166030416855054) (lf 166030416855054)) (node (lf 8707800064226900869260) (lf 8265096208204882935862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040902862) (lf 8707800028486463782924) (lf 16040902862) (lf 16040902862))) (node (node (lf 114910844559501) (lf 16911982632) (lf 114910844559501) (lf 114910844559501)) (node (lf 1107989974220161190) (lf 918834384642424860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 130856850096136) (lf 1744981) (lf 1744981)) (node (lf 16980599021) (lf 7010564478907416199204) (lf 16980599021) (lf 16980599021))) (node (node (lf 14563877001) (lf 138551350525987) (lf 14563877001) (lf 14563877001)) (node (lf 4228341815) (lf 7084387480700872769566) (lf 4228341815) (lf 4228341815)) (node (lf 2056413) (lf 116011228856382) (lf 2056413) (lf 2056413)) (node (lf 3522847) (lf 9002866889763781591090) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852209159) (lf 3342697) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727112241161) (lf 819738698689249304) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 8265096202707324796972) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1044909887320424456) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 98966985670684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816485367955) (lf 8265096191712208519192) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717199) (lf 1135019268766269498) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 1071961174448783374) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509587) (lf 864790095440904244) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710617616424) (lf 1008911876090232860) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 974937) (lf 950352989393338382) (lf 974937) (lf 974937)) (node (lf 3187075) (lf 1044931881714122790) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 138552692867139) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 810742494416699432) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820749) (lf 116011227922488) (lf 6241820749) (lf 6241820749)) (lf 3506479))))) (node (node (node (node (node (lf 155655) (lf 3309875) (lf 155655) (lf 155655)) (node (lf 10551816850382935736334) (lf 711647907975233552) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575601) (lf 954857684640038952) (lf 12953575601) (lf 12953575601)) (node (lf 16980386013) (lf 15973736504) (lf 16980386013) (lf 16980386013))) (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940888539839889416) (lf 927825091356753944) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7969930299079227113608) (lf 7527091336166825705524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080514063) (lf 102265520603164) (lf 2080514063) (lf 2080514063)) (node (lf 6863008549520194945170) (lf 810734797835190300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125265038) (lf 7527172407557188288576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549875) (lf 9003074035555431710734) (lf 16980549875) (lf 16980549875))) (node (node (lf 46732801187861) (lf 138550545121315) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254906427) (lf 1008916274136809500) (lf 8254906427) (lf 8254906427)) (node (lf 974871) (lf 950350790772703252) (lf 974871) (lf 974871)) (node (lf 3285391) (lf 1062940778772758566) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 15101075609) (lf 1134993977179881488) (lf 15101075609) (lf 15101075609)) (node (lf 117111747322053) (lf 1008908577555300392) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 130857454788712) (lf 942183) (lf 942183))) (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234859) (lf 900803493189976088) (lf 7315234859) (lf 7315234859)) (node (lf 59928551710789) (lf 1135017069340327988) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 6272631652368769122316) (lf 16040943819) (lf 16040943819))) (node (node (lf 927820697673220230) (lf 810734797835231262) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 112155286634524) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 8265060189303468556360) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298262528114529304756) (lf 936830091722686484) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087250813060) (lf 864793387331960867) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362559541) (lf 864777994169024542) (lf 4362559541) (lf 4362559541)) (node (lf 9076798002143725928598) (lf 1004417077119418404) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293453) (lf 130853830524978) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 7527091316375616405520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893181639) (lf 6862999537914772619308) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 792723703497785352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907620) (lf 7084360455804573614104) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323589) (lf 7600923349557583544374) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 1062946278478807052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697059469) (lf 954870333990141982) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930803) (lf 837768490630152220) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322191048) (lf 1004400582565707784) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056315) (lf 8707628904894762926116) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 138550947897402) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592315) (lf 7084360459103108497438) (lf 4362592315) (lf 4362592315)) (node (lf 1777817) (lf 950367284923760682) (lf 1777817) (lf 1777817)) (node (lf 3522841) (lf 1062963873080770640) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 7600977371862391160848) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 8264979109117012951084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 855780695350951944) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 1008913529116033048) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879678096) (lf 1135009370879770648) (lf 11879678096) (lf 11879678096)) (node (lf 44535523139599) (lf 7600923351756606799930) (lf 44535523139599) (lf 44535523139599)) (node (lf 24696946768) (lf 792723703900438542) (lf 24696946768) (lf 24696946768))) (node (node (lf 7674638247921714299016) (lf 864785697394393132) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737953558581) (lf 864793387331960860) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 950352989259120652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 25636585590) (lf 130852890017828) (lf 25636585590) (lf 25636585590))) (node (node (lf 3959660571) (lf 1008916280780783688) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 7379562407478526738462) (lf 516151) (lf 516151)) (node (lf 1728715) (lf 127557510234216) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 1044949469739221048) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1138821) (lf 1138821)) (node (lf 10671546511) (lf 819734300642738192) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 864790088797028392) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 1044957721847988286) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 711652306692849688) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443753096) (lf 7084387492795500675124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 1071971069650927624) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080497671) (lf 107215269134364) (lf 2080497671) (lf 2080497671)) (node (lf 8929061901273685835922) (lf 900806791724777500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465229) (lf 1135017070145634368) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576181) (lf 7674584206371291693076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 864791194952532022) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276715) (lf 1008918473160097820) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777863) (lf 950357387842568212) (lf 1777863) (lf 1777863)) (node (lf 3350935) (lf 855780697632653354) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 123158188507288) (lf 954842291477217296) (lf 123158188507288) (lf 123158188507288)) (node (lf 125908377247941) (lf 927847081589604392) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 7010393326728413020168) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 7315234829) (lf 138548665974808) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 7822347327737772490804) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1071946880663191564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 819744752982736926) (lf 1187857) (lf 1187857)) (node (lf 7852171285) (lf 16911761436) (lf 7852171285) (lf 7852171285)) (node (lf 5436416017) (lf 8265096220299510841420) (lf 5436416017) (lf 5436416017)) (node (lf 974903) (lf 1071961174851436564) (lf 974903) (lf 974903))) (node (node (lf 2080563207) (lf 900827140340645946) (lf 2080563207) (lf 2080563207)) (node (lf 3959857181) (lf 1008893184392364062) (lf 3959857181) (lf 3959857181)) (node (lf 5973385241) (lf 116010289250342) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 127555160834104) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 7084387473004291375120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165191) (lf 7822230229749414133804) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 138551552507920) (lf 42333143932939) (lf 42333143932939)) (node (lf 4228210727) (lf 6863008534118911098904) (lf 4228210727) (lf 4228210727)) (node (lf 130306155323533) (lf 8265042165009354391606) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 936825693676175372) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11879456911) (lf 138549068849182) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 927840484519739420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 950367282642059272) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 882802294994272292) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573028832560988168) (lf 918841539252813888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356211743) (lf 1135006072747491358) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 130856045068330) (lf 1007691) (lf 1007691)) (node (lf 3490077) (lf 130857454403688) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 8265096187314162008080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035271) (lf 7600923344060025405484) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1062946278210371592) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 138551552573464) (lf 112709673787525) (lf 112709673787525)) (node (lf 92484965266054652776169490) (lf 7822284261949826400280) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1504246261309030414) (lf 7527172404258653405242) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 7852679219) (lf 882802293517877262) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 138551552737324) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 954865381221548060) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 116007872430092) (lf 134704470204565) (lf 134704470204565)) (node (lf 210014909153342) (lf 8707800041680603316260) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 12550660251) (lf 1008918479804039244) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 8265006123018195828766) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 15973638320) (lf 1663131) (lf 1663131)) (node (lf 3424553) (lf 130857722282040) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3244349) (lf 1138823) (lf 1138823)) (node (lf 10671562897) (lf 918813493921284112) (lf 10671562897) (lf 10671562897)) (node (lf 1663171) (lf 864791188308672552) (lf 1663171) (lf 1663171)) (node (lf 1585320401323098192) (lf 1062965523690389572) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 84122371432583) (lf 3178869) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578930204834) (lf 7084261376612771282968) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893214411) (lf 1135009372758818868) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 9003056017858387312648) (lf 1925227) (lf 1925227))) (node (node (lf 113809185431691) (lf 116559171977244) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638579221) (lf 1008893184392282140) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523123217) (lf 1135019269168922688) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549813) (lf 855780696156258324) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108257235077) (lf 927848737836482614) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610987) (lf 138552290164764) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023635) (lf 1062965520469164052) (lf 2023635) (lf 2023635)) (node (lf 3178761) (lf 1062946280492073002) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 7084324422609508073488) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 1008916274136809512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 7010402333927667777544) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 7084324427007554584600) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 1135030263480057908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 7674611223571009454092) (lf 7315497005) (lf 7315497005))) (node (node (lf 44531361882121) (lf 878304192522305566) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 864785690750451740) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858316945) (lf 1135030265627541588) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880247) (lf 1071986463619252244) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 954865381221621818) (lf 10268893319) (lf 10268893319)) (node (lf 4362444829) (lf 7084324430306089467934) (lf 4362444829) (lf 4362444829)) (node (lf 15101272277) (lf 1044951123167608870) (lf 15101272277) (lf 15101272277)) (node (lf 3391763) (lf 936853187909517374) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 810742502000967812) (lf 1135009370342899728) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 7084369473998944649260) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 810731500307120152) (lf 42334217707533) (lf 42334217707533)) (node (lf 166030416887846) (lf 7822239225953552613400) (lf 166030416887846) (lf 166030416887846)) (node (lf 130306960629901) (lf 1135019268497834038) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040935654) (lf 7674728317161321299980) (lf 16040935654) (lf 16040935654))) (node (node (lf 97316510998665) (lf 105564055535656) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841239) (lf 837769590141796380) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 1044957718224109576) (lf 1728707) (lf 1728707)) (node (lf 16846250171) (lf 130853696208932) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893321) (lf 954870336271843392) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 7822239229252087496734) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 122607493316658) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 1044932977064607794) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 83565568294936) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 1135017068803457068) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 7674647250169005228040) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 13086556188) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816619602099) (lf 7822338305145354944536) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858267791) (lf 7600977394952135344186) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 1071954577378918414) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 837768497676632116) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 918839882200645660) (lf 31339638497305) (lf 31339638497305)) (node (lf 9002984002601856041108) (lf 1062965519932293132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1843393) (lf 96768163774502) (lf 1843393) (lf 1843393))) (node (node (lf 1946378261) (lf 138552291123278) (lf 1946378261) (lf 1946378261)) (node (lf 105565935583414) (lf 8265096195010743402526) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321749) (lf 950367285460631602) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 1071984268622495824) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 15100797073) (lf 138548129005584) (lf 15100797073) (lf 15100797073)) (node (lf 46734412128261) (lf 138550679355432) (lf 46734412128261) (lf 46734412128261)) (node (lf 193520556769360) (lf 130856045379664) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 110511187370117) (lf 3309941) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 774702701744554008) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 7822284277342989189172) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1071934786035105804) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 16912769052) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 100059182333980) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 8265096213702441074752) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461525) (lf 1098975076034707476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954846693886673028) (lf 1008913531129298998) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078634) (lf 774706000279437342) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826967) (lf 116010289233956) (lf 1826967) (lf 1826967)) (node (lf 3326217) (lf 97868346490930) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 7084360451406527102992) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1008922871206674472) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 7231790284410349322248) (lf 1990891) (lf 1990891))) (node (node (lf 10403045515) (lf 878288798419763216) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 8264916047727113371672) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 8264979114614571089974) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 855780695619387404) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250834952) (lf 878307491057238046) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134152566751380) (lf 954857684640038940) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709085556937) (lf 950352988990685192) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007273) (lf 8560036937906308562980) (lf 2007273) (lf 2007273))) (node (node (lf 10671546503) (lf 1008908577555374138) (lf 10671546503) (lf 10671546503)) (node (lf 1423172670513905692) (lf 8264916051025648255006) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15101272265) (lf 122607359049770) (lf 15101272265) (lf 15101272265)) (node (lf 3293461) (lf 1044942877501489220) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 7822284257551779889168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 7084387488397454164012) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 7231889363602151653384) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 837753098071392280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1360121175145234446) (lf 7379535382582227583000) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 8707854109071898132620) (lf 1135023666544410678) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877774) (lf 1071971069919363084) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11879456905) (lf 16913031208) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220161174) (lf 927841584031383580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 64327403610181) (lf 950337596096102412) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549869) (lf 1071954578855313444) (lf 16980549869) (lf 16980549869))) (node (node (lf 972861642219094152) (lf 138551351337024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341791) (lf 7379535385880762466334) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 122608298623038) (lf 1810587) (lf 1810587)) (node (lf 3178789) (lf 1071984266609229874) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833158153) (lf 837753097467166744) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 1135023665873322028) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1062924286098341896) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 100066497314844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213615283) (lf 1135023664531144728) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532684431) (lf 7822347331036307374138) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675403390463279156) (lf 8707745986390446866446) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 29139004497941) (lf 878307492533633076) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511056563710483300376) (lf 138551350525980) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 729111) (lf 116010289053710) (lf 729111) (lf 729111)) (node (lf 3219847) (lf 1062946280223637542) (lf 3219847) (lf 3219847))) (node (node (lf 1288046537603203086) (lf 138553499082848) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 105015844192414) (lf 819749693805658152) (lf 105015844192414) (lf 105015844192414)) (node (lf 6241820701) (lf 122608297689144) (lf 6241820701) (lf 6241820701)) (lf 3522863))))))
set_option maxRecDepth 524288 in
private def p33561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e411d8e611cee226c12d862d0c5e09ac17b829691370034007826d0c6e0a623c1c38b20e63a1c11e825920ea095a1dfc38b05e608f41df800f002e096c316826c877f123c1c590731d0e422c74883bf00961e0a3c3c8a5112d1e0e72085650cb200f42078705113a1e1c41a8425094a056407b43bf9c62123c720838b20e63a1c8458e910aca196473d840303f20efc40b878311361c123bece770dde41e4400877d112e1c02845c48f1c820e2c73d823d0cde096c12c800f00960cd47188e7703f205ac1c1834708060bbc400877d102a0eec15782a51d1a398483ec6a3053141e60b582eea0c30b3c8308e60900b1e1c402506185aa4182838d08510290bce72a8237091e39041c58e7b20f23a348458e61054e0bcc015804b00a638c474384dd03f202cc32a84b1189a41f40718e770f4205ac1a483890efa200417742f385e63a4483c8e8d2116398415386990cde395411b848f1c820e2c73d823d04be0cd473b816b06920e2417788030f061fcc838828ca1170bcc748866f071608f412d823d001e0a64844c6a91d1d41e61798e910cde0e2c3af907885e739541c58e7b05e60d34742840905c9420620980530ce210e283fc55d0aca3a1c3dfc41300a619c421d42f385e639523c5c5bb0ae9138e2dd857685e7123c720838b1cf641cc74386590aca0bcc74584e30e091dfe3c587be89c709ec44c877f10220df420082e485e7123c1c59073047a199412d804b05e638c472081f920fe3a1a179c38b20e63a1c2478e410aca19941798e77047a096412d804b1c6207e400786590dfa354c8408e6101660a9483e84a509c61b32842c8a50fe1420635186cb05361d8c17b857916c141fe74684dd09620abc59d42f3846e123c720838b1cf605ac377834905e620043be889720e63a1c32c85650e01123e1c5823d009e123c746866b04b541e636584e38d3a3a3a247c04f071639ec11e84e31c6241e41888333067239dc748823b0dde194c12d862d0c5e199474586ff112e1df43f58801091e395483f82f107020e2473080bb053541fe1a2826a891f08ec13d8349091d41e6027838b180b08f412b44e389c63984027838b055e41cc602448f891e001c1794c0581961ac41c5823d1d0e1374258825b071639ec11e862d0c5e19947458c0504f63954832c26d0f2b005c14c44e381660aa483f80cb009e0e2c73d823d04be19c43378e871d2212c43ca44dd89c6176c26e47958d620c946298c4d0c1a138a1c5c23d057e0af41588e8d1c62398483c90651d0e19c41c5825c871b0844115438ba0ca3a1c33882bf1d1a0af471882b11cc241e40598699053e0c4483f8e41210239dc19a8e910ca63a44720803503f202cc34c8239053e35446a990850efa1fc4146838d07161e54843c6b901c6217644187a790c61e9a3cac1f90826129425984a9087210f42ea85b910ba15d43ca860b0c06219430e8b9ca10b00d40fc84130f42225c07184a5087a420e2ae8704a10300d40fc8413016608e41c4816b051a1fc43be87a10f72038c0c584a50aba10f283fc3110d3208e419983391cee3a441c486530dde0a343f8877d112e1bfa832c2bd1c620ac473080b3057e3a3434c8239053e1954258906520fa39dc1c4828d0fe21df443f86b8a0fb00e42078333066a390474881f90aca038c212907b8f4620ce4508832a0cb0af47188039057e3a342588655081e0ac4730907901661a6411c829f047a0974318866f1d221ae443f88810efa1e0c3f88833051a10941c083890aca39dc8328e40a0f302cc34c8239053e08f4008802b00a609440278e871c82103c32a84b103f2038c3d087a30efa1e0c3f88833051a10941c083890aca39dc74890778dea0c3283ac04f1c82012c718802b001e103c11e862f0c9219ac3378e8d1d2212c42b2842510661e0c3d182991cc202cc15481f901c541ce11e80530ce2096a838c2cf1d0a02cc71882bd20df02d471c814520db101c174506b91421f8a834c06f04d9419e35680c7053541960b9830ca0c70b4471c48778f0621dc31550619c723a3c06086d38d520a62367c6cf0c5e1b4a82fc7ad025722b43e941298252005c095505d9cb639441678e66a0b702fc82cc0c30be5415e06086a30539415634090538d3a1b7a828c60f0aaa16dc2d350278c22409a827cf5509563d4223dc47b08d6169a826c6a90db1378e6f18de10b4d412e3558298a0933ebc3708fb0a08f40fc36a50458eae1d543235043a03608540f68028891f19d41324489891e163c2445041882615bc336843ca07f1a9c35285f2a07b12742f986a50a1140ee2e281dea073219c81bc8a910a140d60f680c890a717fc2b481fb0f9b214c45187cca06717ec0fd861920631f2c4548866a05f127c28447918f22212a816c5870ed140ae3088447092e14cc28150298c1e14e4813c4470a0d4096223860f0a72140a811c7530ec940867288e6504f639b236ec6a905391b6e36e86370db5407e3e988ad0f8140763b4839f8fb621bc45a439d873e17c41ce501b837607ac10a50198d761b043235017a02e2dc41d48b40a02f0eac1db8c66a02b14a4809c0d5027540460f0900aa01f1af43618646a01b103c29585250841402e1e79006a01316ac2fb861aa00f06c410050058a62400e2d9861ea00316cc30b40bd817202f42f94fff82e60c2a7fec2350495) (ReplayFast.packedGroup 6 0x1d418785030c62131436640f981fe090c07c8017016e1e5207cc1a3072203fc07c80ff05a2418c72a43918d320bcc725865706fe0e1c19482490fc6228444084a50d710e1e1bf80ff034639ec1798e4b046a0e041c78e6106420a8412487df114a1fc41c38e8d0d3241bc14640f981f238e21bfc0ff1cf60bcc7258273050239541bf8e8a870f35546a980ff07260e4486581a3070d1e5671c82d11d1e3954340835504e103e60a290d501f10e1e0ac80fa81ff0e1c1798e4b054239841c390d11c62068c12182f31c9602ec15690a481f703ec00780fe870f10341c347018b86169a324cc49188a0db45fe4387870e3a140d18e7b05e6392c190840318920bdc1f38c568adb1a04354879504e112ce3518296870f3a142598e7b05e6392c14083871d1512ce74281a3048612cc73084a9070a3002259ce850346090c14a829720c2005c31b826d1ca912a617990c51c950e1e1798e4b034639ec12182731caa19f484c8e39070e0b4c7304387852a005c13643299cf60bcc7258327065239041bd8e9086ff090c1aa867d04d5068e0d18e8e86f7090c74341a386f6398414f82b51d1a0acc71881a3038a15b41798e4b046a39ec1908657006e093c3f188a1102e22043f088a710221ae425984a91cf60bcc72583211aa235543248e8508060f0c1de81e7070e175442f88a911161ba4140837e8adb0dec73086a91cf60bcc7258235053e0c8415a8e8d0cae0acc7188037049e1f94443889d1aaa18a43248e85080615b437f8e908adb0a7c1bd8e61056a3a341598e311cf60bcc72582350642195c01b824f0fc6228440b856c8c931aa4121838f053a1b5c36d80c1018e19fc281456d8dea39ec1798e4b06420a7c12183c3077a07e41c08e41053a0cdc1df437b85e60dec72a90d705a238e41448d531aaa3a3c204870321b605141c6c69d05950dee73d82f31c96090c1bd82811d1619f484c856d1c720b4c742437b9cf60bcc72583210346071414f82490fc2229c408837b04861924135437b9cf60bcc7258321068a0d541bd84031d09068e1c68e55034601bc1218700a13319f483441a3871a39540d18e611c720b4c74290639d1e1a042b6424985e6392c11a8248871b068c73090d7071a418a124c2492166091c32b8e9121323a3286dd0db0dae1b6c1fd87030c5a13f41c98391028a17cc16587630d9218143bc438d880e0e3286dc6db023a1c0a848c123210701b42d34819910e2062743c173066e41da381c40905d515b6121835504d510f634b82f31c9608d414683851d0a0d5485a438d829e0e32149c6030ae9068e14f82b505663a3471890db0346390414981f905e6392c11a8657006e39ec190824f0fca221c44e87e311421e8c12186310c7e191437686f5053a3a4400780af0e0642440714293856638c472081f905e6392c11a829f056a3a3432b80371cf60c8412787e311421e8c1219083001e008c0578293077e038c1a184a509623a1c336843d0872191c2b68449091a19dc747508384861b7474741a39cf60bcc7258235053e0ad47468657056638c401b8321049e436c3f188a11102090c0d183371d2243740b982f31c9608d432b80371cf60c8412787e5110e2274841819ea1bb0bcc7258657001e014474384b10d721a5c14e41a382e60a7c15a8e8d056638c486d82f31c9608d432b80371cf60c8412787e5110e2274121830d20ee18fc3768e910e0615740d1800f0539436e1798e4b046a195c01b8e7b0642093c3f188a1102e0e041c78e8508060ef286cc0c10531435e1678e84a1ab00341088122a1a717cc05e84c301f920de4318836a1a30bcc1558e4aa19f18b436b50cd81fa432e26284d70be54326224848c981b303c60683ab1639431e0b980490339431615582a1055a38c47308e8d01761a8c85e50c381760a52860c6990d7142fe22a868ea17b0acc14d50bb889600a285cc0b301c542de2078565084542d612186370c7e09c400c830ea133199c1798e4b005600fc01d80371d0e390471884130ade4262859c2350cb60cb412450b18b72169a857c0510ade0692137c07504dd42b634285a6a083014482050ab8d3a1b2a854c1f303e200a2853c63f0dad1dee3bd800aa14b41f474650a380de0a6431b8270a14307c41d0509f8cd61b2a84ec6ab0be5426e209909989aa10f284bc40f0cb2159421248018b7215d2268c4d1098217ca179c2f31cd51f1e45288008f271e4c3e350958bda137a3bfc70303161dfc44f5091894a4242849c62b10fe22944394885910a2002848c55d0aca10f4743508f882610f2846c0750b4d422e33b86d6a0ff19dc34a5075906a39de443889c910b229440a487984d209ac00b863705391e3e3c788848fd722943f54787847a014c338825c8f0718ac3c788788efb1a7c35085f2891f1a7436b42678c8e00a4133864700521ce40e18362877f007c147830c871708f433786f504be004418542f39cf6123c720832307160bcc11e83bf04b60034380c26d0c931a0474743bf891e39043378e9107160bcc8398665091241fc324862d20ca39843c18e87007a103c11e826b04da015c0378e39016a0efc1c28e8506aa39dc0b586ef00161c043c3877a877f0d142478e410cde3a441c582f320e61994244907f0c921e0c1df8e8506aa1df2832c23d1136096c316862f20c91e0e3c1838b047a)) (q (ReplayFast.packedGroup 6 0x185c2928bbd17722eec2aa87150c1643a21a7c71522150b8e3c582e30ea607bc1d183a10486449c180834f0382442639a8362869f0304037889b20d218ec01442e38f160b8c62d83d122110b8e3a981ef07460a24309895305c60db41bc8373156619240da85c70e2e0854605810118b2402443288ad0ff20f5416d42e392a60b8c89d83d1069d44ee559913987aa2022171c21705c60f547d4478b878a0fcc3c59108a26f208420250078b5e401a884c95318b6436e397836d21471014810c8110ed91e2e1f983c512a61e2c1b6837906e62acc32485c70e2e085c51a8c0b18b24024432886d115a21bc45588930eda1ca43a286890a621ba2605c5550c16302a404d11121490d3e2fd834e8f1717ec1e28405104220a4456886f115621b43b6857d0c350d3e3978263080a208441488ad10de202443690db06a50b7e3a9895318e62edc2fd81ef05be1e2c1d0834f156e0dc41bb8c5705ee31221a7c75303de0e8c1d0861312ce25a40da821501820d3c39a830106c601bc44d80288f17254c1e283f318ae1cbc3c59109146d3ac633e874498df22d4425d0e10c39202e7be828520411e2e1b88217156d0b7e63981ef0ea60b7c1d1878b224e03040e0873512ce0a6431b906906c51e2e4a98c7318ae0d3c55b872f07ce098c3c5434f98ae1d4c0f783a30c26259c0da8215042e030485183e712a60b8c1318f7885bf254c0f786130ea60f141f98c570e5e098c3c58ab7069e183410b8a3705c6202c637851b02160b7a405c4971bb217ca3c5c1ad0b660d4c40488ad0f8207340bd817f03023124638843d8e2e1e2a1a7cc6d12a60fcc62b82630c26259c2e381b5042e28dc17180fb01aa3ac46b4843c85bf202c1a7835305da16141d284ef0512213416f87ff905a1ffa405c80d101621bc451884b116213b42e7876ea26b098c1a95133916644c644887faa25f18343b2512d8aaa302a895c3e3203944a60cd81930051449e30981c103de0852892c5a30b420d7a891c60b0ec9448606a81faa23f125c2f9511d8fa622ac100835d8ba61da21adc35b0b4a0d7280ed01d0401446e2ee85df0741446624b854ca22f080440bc8170809445604e80970051444e456880890b322b442c8588a22342d42024e918ba63a422bac5bd0ae920ae416882aa21f22cc424c8911091443604281cea00f06040e64e6187ca401a605c1990ae930261f5876a8c2f16c42958616980f04748154c038cfa1a525ffc0bd00512e7e2d384ff0db52c6e2c281ca92a7254c3b98c0a953f199412c4a298b6214b430c49539636300c4a98bff173e28a454f836f035a302c7308771181243fc0bd8181180e1e2e2aa878aa217182c2ba4b9f9806254c5ff83d10e5e2c6c5cf90110fb71f6c43788b50ed928a61e8872f0436085c6048a290bf64426298861d21eb2194600c8ad11561db24a9cc031636254c60050a58bf63a1a4a9c953214a1cd46018b1b03820fcc1af82f721e9254e6018b1b12a630025fec821105222b443787d310da436c10049538e6a39842e3874512a60ed45fe82f7067a0cfc883c665032a096a149c5c10aaa0a4a882ce870356440e43882010fbb20b43ee51019146202a87fc5fb0b663a1c0e690fd90d243ee45187c4a1f31ccc39886469c971d34725839f1d214296852822ea1ef208441488ad10de1f4c43682010b9a186a408c811115543d61da8bfca18b43143e950f389f21b62878c049033a007c07e44e38aaa138a877c11d0a0543b62aa86090ae943ae2aa8574a1d3109c2b850e78a6e125c26d4e4b8362392a872c65f0d95438e2aa8570a1c321bc43642478d3a091a183c173060d407e80f81cc815b06fc22585a6815702ac00680aca1bf0dbc20250dd820e081286dc57f0c35435e43d868ea1ab1c2c38d8646a1a30bdc1ce50cf85ee0e82862c8ad10c9430e30d8865115a1f4c4558e3098030eac60047c38b5e15443e1480f905a203a85ac86d10de20a2836c5f720d942ce43290ad915a22aa852c7711815422639a81c120df0bdc1af4e8d8e5e0f443b44e619d1a301c37e8e6118161c5c3b88bfd181221440c38b1aa0db060c4284e39830e38e2831c865201141860e7832303953a4639783e90ed13a3638a8c0a9d0f16cc30d4e618bee302c3b88c089cab111c2464e4b879207a41004e398bfe21462a885ab0ad640e480447c38ad6073442888a90f8538c681682009aa7214445487d49aa31c1c3898646913b21bc3ed47cb91521f2a40bc7d3102322b441044a1894217ca3c5c60b0f15092e01f824a8fe3182421385728fc7127c812479581761b4a254c6a90dad09be11f868504dd10f613583938e6642b21c8c6430c6e01a41364387809203f21bfc0bb01e90ca63e387de848f197c36641a3828a03d207fc6a301760aec14d40f99cd639ec1798e4b06420bcc72580f91c6200dc1bf80ff034608d41948381071e4344730824701661f7c3f188a511421fc43d1828d0d2e1a647468e8f070e129406f812f20d90e1e86786cc86530e1c1948e60870f068c1219089052d0ca607f840903460ba40a78e3905a239547478355216a1a0436b4249818a17ca07cc243070e12a412181a3070e430c73080f9028a03fc0d1906c81f303e4746837f070e0ca412487df114a1fc407f81a30486355471c80b505a239541aa843d1d1e1a0413886d90032) (ReplayFast.packedGroup 6 0x92e32e824a815b184c0564861848221e2259c2410965217e12090bc8adb09042b643bf80420efa11dc23b20f1216e120889a85e308ec17842f584760bd2177c23b05dd0a3611c828c8843103c2104423881e108a212c40f0849093e11a824e8ad715442b545678aa2159a126c23504991f3e43787ce908321bc420478191421e023ddc8a10f751e6e450879a8f6f229c3db4845914e2262418c8a710611f8645387e09087224442247b391221eca2c4c8a30b111fbe45187ee8f1b22a43c6416d915205b241dc8a910851fe645687f8903f207c43e4839903e20e23cec8630f39204e44388128f7b221c3de462b914a18aa222c8a508891dee452877a8f5722943d5462b90e618aa3dbc8750c55175643085d48f1b217c2ea458990b61622222c83b088905b63db816c80171e3400547858f0a002a3c0c781001544ae3a681e92255452e33a8265846e09925dec5b90c122ef2400c60b10010c1e1218306a12f00f484b50d984824362834c23f20d11e561208794a0af090482b5077848641da1c5c33507154526340904ca0970904825502f8c2240ba36ec2410db9097e11e825e84bb08f412e4435882610d221dc41308751bee2ac86fa82f3156c0bc4259847a096212dc23d04b509c611f8270852b090414a426d847e09b2135c23f04d509a611f82688af315542bc45738aaa15ca2bbc5550aed128e20b84a2886f104c21b4439882610e2281c6110a05114e20a8452853b090414e429784820a5a14dc24105350a6612082988a0b184428245018c221402283c6110a0d14263088508861b090c186430f84860c3a185c24306150c2612183089fff090c7ff512787e6449a07fc24101fd426611f9098a0cf090483350658562419280dc6132035451e02380a2842b184c10a51438892169a890c1ad0b66073c87e9000a23b125c26f50ef8082028a400c5550e3e2002861c611088e169a805c4730b4d380e1f981c106bd369e24880cb09bd1f0e1b881ad0f85258e2e1873f08fe11cc4b18de298eb15946f94c6784ae31d2631c371152120fe06a813885bf1ba416f883e98c3199434a4a9f8372077a51bc1e11cc1259624b86050a6a1362491c1ab040121b611e8a9e84af28dc436895304ae0eac4b2892298ab2044202496587562ad41bc913890db28dc43682570756248e3b88c6690db171c51b825712a6248c1b68373075621b24b1c5651be6169a436c96312ca315462387350e2e450c3a28c650d124024436886f11263184349869118c635563a8874f0c8d318e37486e50a4a1ac48978c6298c3450c632900910da21bc44987170e6a1d143448c610a561ba2491ca3704ae0eac49183b5188d248e8a18c651246402262fc5df0be21d925dbc8a3107d2ade87e81c8905b16d40e747d1905a1f42455c8ad11561da2401c8a1100528de5db825718be28dc55b8c73a14a31ae43288ad1156315e3a68c56946f28dc5dbc77118e528de12b8c5f0e9a17ec5db8a370a62187443288ad1156315e1f0876a989f1d341ee872f0ed12ede6268217176d31362fd874d03ce0f8c625d0c3181715fc2be901c9773056c26c4abf8c26111c29d90ee957716f48a14ab981de00a22b4c5510ad1095e3b8825692c320fc45187b0911b110423247fb91221fec16e4649908e1eb221ec60122410b7e451888c84af0b7c4a9843d04ae192455f83790fa706ac4b087d3115a20844b3c3d7080925860f083d704010d3e2dd834e8c93095c16f843d0bf60ed44b385a90afe15f42d585b30b6231ac55e8ab90c162ef455d83d7223a1494456857190ca187212bc2df087a07844a9825712d60ed46288bb918b60db41e7d00b079e205a12bc5c7087a254c4b385ab0b620ed4635864918ae1cd40dc8961189e312c3a285550c160d3c5de81970ae2313412b847708fe11ec2928da71aaa09fc701464992ce16ac4a982df087a0ed463585fb0b8e07841eb8bfd0c92302c62c8c7186da1012324c649080931ae38b8715189d259e16f89670879315e17b8bb9189308f419e49698ebe13724b3c5fb0c36219445688ab0fa607841eb91468f8b106c230443d85be07844a9896918e6259c2fd8c6b156e06ac2d98e87228a219443483c5115a228c3e987c51cc210f462b83770e6a312438b913b05ee07c40f9835f067a0cfc0e19129009e067a635c2df18e6171c63588ad0fa622ac1f582df18db07848a34c6b8bf6219430d861d201216c46388c6b0e2a182c5de852518d9451e10085870ed944f619e913d067d1e2600588630f1145162fd81e12209450e3918c0a8da7090436945758aaa182c2ba514183e6126c2f9513f8aa205ec2b5513d809e096a16fc77105bd1ed641687b4908f22b4423513b8ea6433a83ec04101e90746120907c839307442bf81c8a2170f9c89a5107a2262082874d0fb10490d3e2aa834e86a715fc2be8352977b15548744bbb81aa144409d47f18aaa1fc2447c891111d2a460d690fe900310ac2b8443d839a073c0bd817f030202246248c7118d60b8e2aa860b0e46200216fc95305be0b8c5df85fb087a2a441bc8e87124721b443788290f170f54202443d92a62efc21e8bb512462ee45d9837307aa1e2a5dcc5c70e6a0bdc38b833f067a441c3a2443d86da0f443c58a91035a43fc1da817b03022ecc21e8bbc8f1717ec2e38405105221bc436861d2012))) (q (q (ReplayFast.packedGroup 6 0x10ea960c5c7033243b49608576a0f3170c83c52d18ad61f3421e52cf8b62144c30c52cd82e202fc01452cb8b62187a964cae9177a2baa881c57b0b0a440c30c52c78a324b143b3857d0b0618648e384e8a58b22cc45a884921c213a42bd8618a5870a5c14e80bb05994b0639a81b90e8a077c95fc0470cc611fc21c52bd8d4619ac15c86cc9f0b0adc02580fc9f0705540b084da9e7f098c1f38f829caf0a741624e4d9cae3d9479f82791c99395e7c2827304fe395a7c2ce7d04ea3e1295dc88f10d54a76305860d211d394694e828304ee394294ed29d1c8d4ae67a982a11f294ade76282ab1ea54ad602180a89e8b0a941508eaa9d6f3adc1558f449e8f0d0c0b9830e9d733ae415282ab1e8d3ae675c82a11d5905760a2815d0a054ace007801f033d4ac60068019033d4abe10580bf02454ab60ec80a2a5573d341568fb8a55319ac12d515b8b56456a953c7b510e14a9606a813ea54719bc12c52a18096301294fc0bd23414a7613e8f38a537007c0d252998cd6096294bc04903494a5627692938b921862948c5f90c314a3e2fc85250c314a36090811f00514a2e05b80f6a51302ec07b5287809e15e2942c04f00a615ca36cc63b0c821b62909d2130c3525de1218241073a25da8dcd1b90fa94a0e2e784e8a4fb438c93e90eaa50307bc116527fa1d6438c0b9927d80a2067293dc5dd0bbe0e8a93cc3e90fb628da93bc44709f2123293ac39304e149ce2d181bf0a0649c624f80288fe316e43f8526f8b721232936c049009a15ca935c0b7024d49a628c88aaa4cf1d3445552658bda1362931c44f0236140a8b9c5f722e547b68f68420a2b307ac8ac526183d617ca92fc4f90a91497602080f6a4b7143492cc49309d9495e3a983a0a4ab041c09d52538df20c2a8b6c1bf22d9475629091d4a4a31104274524f83c2248a926c63f0d99492e25185f2901b22744065249a0d61e8a923c2c520ae0b32922d24505420aac75a52459d520a947a152439d960a947cd5241809e48fe337825ea03f06ac80f8922a47b172c30d50b38eda42cc30c4481890211bc2d3523b8cf619e42d352398bee15aa455c8ab0c3107360d681cca46f106c2b45235801e0a62919c2bb03a148c61488646901f203c45b522f8a621872907d20f090948b60bf90fea42f05fc90b522b87da0bdc88d51f9836247e2455c8ab10c9069e04181c88343069c00881a0a453149c06a9032a44f060487f5225a38e13ba8a9c3eb22a5488e51b889d116a0fa4397876c9aa708046a9856aa443012c07a521f810604f290ec0c100511d5e1f88756a437020c4a9509f8d46427a90cc73523ea0bdc3a2833f067a013c332825aa42f0dac0e6521581760a62909ce9110c9484688987c0a41f011c847520d882e17ca905d0e120114826043813ca40f106426d520590e21ed409e50dd87d64372901c5f70c3148063b98b42a3ff041c09e51fd8d121ba28fdc49709c147e61f290dca3ef1ab40638298a3eb164c2c883ed20dd39864069101113a22c4730513b83de44ea8f9c1e907c61d3462551f18096097a8e0c109238213b28f7c25b001a09b244dc083113547b641c87e8a3d719a421c51e983c20802229c4530b4d0f6e0d883daa3cf1cbc2c488b0a38b47140ff51e5820e080a818d0310c35478e870861aa3c302dc07a51df888e14028eed1b710cd476e39886faa3b317bc26f51d78212080a8eac4412241474e2fb85ab0a3e106c8b75173a2e615aa8e8c43b0cd2137a8e7d1af0ec9424e84986b8a39b0c0c37d51cb8b1e168c0ef51c98ce2423a8e3c84910d547162c284eaa387143489051c18ba207fa8dfc4470a9146f620c8568a3771a7436651b98f9607ea8dbc0d5234546d62f68764a367013421c5199a33222ca58dc46708ca159458d51b190321e128d7c5ed09c146b6311823287b707a41ed51ab803206728d4c8490fb1469e6aa85f2a27f1bf489f51a58d12122a8d1c6010f9620ec0fd85d1096d468602480f4a33f1cdc17d86faa33b173c3b3519b885a121a748c12b215a39867488e608eaf07bc17b912707420e743ab90d8a33321242765197873617ca8cac3c5232707bc10a5191803e06728b4c1bd22d1463e06086d2a31b1ac4373518b888e140a8c4c10b1e05461e25886e6a30b126c26d5183808e10da8c0c593042945fe3338744a2fb199c365517b893217ca43cc1c310f125a65de842712d145e61f59144a07340e42b35177a166186a8bac56922e740dc433861aa2e313bc887876aa2df15a481b88670c311b8e27486e30f231e44449516d837600a283cd079091545ae39486890e8945a617c8178a2cf19b421c5165892e14028b1c44109dd0f6e3a683db2039458624984eaa2bf1744275515d8ca23ff28adc619207215aa8acc1bb02f1455e8408342a2ab03e4179833ca2a71f6c49151518cc610e28a7c0530ce2097a8a6c8650c3d448624984e8a21717ec80050bd85ee0d6a83cc5a10e89410e87190eb033610e281ec0510871319e38a8744966f125c28149638e521d12456c3e70ed922a635884de914f12f42f948a58e6a1d12451c44709092286032806b0a05226e1b891209133010c0238572912301ac2d3442f885e438a443cc67166d21f60bd857690f306f401448758e7a258a439c6132085214e2a8885290df1cbc88548518bee2142431c6112079) (ReplayFast.packedGroup 6 0x308a6ffcdff05314aa619983a09a7b34f49825233848609041d25149817648ca86ac6af0c8d415603480a29c4f18dc14c4e25a1ee1012707c01301f9381e02592a89bff18bc12d4df99a9a09326edc0bb052937463328dbb8096096a6d9c155046136c633e826a9b571bbc17a4da99ad60aac6d0481b806e206a6d2c017053136363328d789b0b183c2cf86130b1a4bd26c0c59d0b1a1d126bcc04504b535d617b83fc9abb1f9c3ce808a9ab7023c6a6c79d0fcd351e31b86cc9a7b1004611c09705c9257e01b80b110374c3412746ed9b42350c1418de88653403c3b2416980d209c204bc81b18464bbc04b895f1bb5025e40d8c2325de35742cf859d25fa0d848a48097056237c204bc0971036308c9778d5d0b3e167497e8361229236aa04bcd5d0b3e167440d8c2325de4bf41b082410c260fec148828f07020d1404b829f06220914140827f1bae0cec19e82b5056605a469e8d5b1a8e34ec33e86610cae00dc971824f0dda4c0a0b4c069008609b431d867d005238946ba8df902d2195c01b82ef0652093a611cd5d1036025c2ce859f1aae36041b18c231bfe3694140827f1c1e28846a64d5d9036025c2f285e30c260ff46ae8d811af2308c4af83a29af337fc6d28273050209fc6bc4d819aba206c15f92ec9abb206c04b85e50bc6175c6eb8ddb1bbe36cc15c92e90806308c1d0833506661d946c681f916fd308e1f08da89037308c98243c38786036c3d3881a9847360411f9055012e18442f285e105c21b6c6d88d851c0e36ac12882bd1846032471382851aba01a4134826d014618ec014818f22d1308e33e826d003a005c006826b0c221b6c11f85e30bc2094c15f86af21aa4b8c9758c229b0b025c30886db1b0a381a6d8c6110db60ac47038dab1b0b0a0413f8e27144235726c0d055012e18446c086db1b6236146dd82d11ba136c61588dbb1c0e09cc6d54d81a0aa025c6c08ddb1b6209ec6f482d11be24be46df5055812e1844309810102520b846ed92e11b6209e482a52ff80de09a2975c5e30b3a184c8cf86fb05fe0ffa970c6110c26360409490690cfa37a46ed828520ab05246a14db39bbe17942f18dbf07460e146d4c3d50c260fac5ee4d799af236ca6abc5e50bc6433a69ecd3d050a09fc6d44d3d9aae0a0469e4e218cfa4b8a6ebcda11bb609cc13f92e11b6228846a14d8380d209b26bcc26b04d219f40348d56975701a41344a2180d20b3e33e826c812f025c20582ce900f04446c242cf8bc6179416783a105ee4c0498446dd8262016404542d387d60f9c5d142cf812e0b3c97f86130dba360c40382d314420b846ef48078222201a36ec0c10dba384a169c6110c26042c0838baa859f025c3088613059e0b8409486db1c2637441698d84859f35e406582c90c22377c6df82cf1be241546d84c3d83f22cba1edc72f07b5308e2ce859f06be0be417d8266900f18443078613187a2eac9758c22812f375c40380971af2032c71082c525fa0f546ef52fd8c260e3c1fd4e2192be4bbc2f285e307464bf26ebce211bad4c4e962876a9c4318446178613174e04443078c330db614646c281511c413ac62d88d0a900f17942f18eb1100e0e8497e531187ae0f441e58bd0a5fb184497e86db1c254c3692480da9d6316742cf8eb106bd4c0e3ef87c705e13ac69778097067a025c6bc80cb12be0b343078e4b8ebe1de26ebc60f0c2608c24afc2b525d9201e30983fc812f392c2f285e3012e4bbc1d14097900e392c128823d0bc6175c15c828f0eca375c758833305fa025c4af8028812f183c2cf86130b1a08bc118809703bd3ac62f285e30b3a167c30983a106c20ff26ebc5e3100e392c1488253047a16742c68dd70df63ac4971c26d003a191a6ebc59d0b1a0bdc758826a900f392c1c08d79053e0c442f285e30b3a167c309833506720e941d082b107fa0d141b092e30c1e184c6eb8d8d1b0205ac1778231006a07e40588807025e1e9c06d4e4b9c9630843078c330c262e9c6268b229c9716742cf8613261a392c98183ab16064c44199835ea623183c2c68b2d23e617e42fb8b2f164e2cac39190eca61f17dc8f94e4ba61a0eac3098b031c962c7a986d2fd164218446118613174a183c613914503c22a8c6148abb184a4024432812b0222080a97ec61325fa184c1e583e3174d4c2e03493078d0209b2981c61307f54bb62f1860f0bae4bb43bc4d79a60a4c0c15986111af14c0e9829303260e4c269738e12a60f1024977c61325de0ff2982d2e71be14c0e2f285e3078a4bfc1d082f726030fac1f3861317454bfe1f583e10c262e9297ecc2107ae2e92977d2ef07f54bee35f8646a29318448a452f98c221aa433b86de9af31b6c6bc52f783c217ec0fd52f583be08ba979c86524054bbe2f285e325dd4bc6298861ea5831c7496052038b56480a977c2f707494bb638b8764a5d7313459452e985620adc6b552e78c221b6a972c68120d14b8e3088613018201bc09652e19bb637a41408da0a5bf0a0c73252dd867a15bc19d40dd8072108483d80dca1e71a7434090f28f3f20e43cf4f21a5ba3c841958f5aa5bb0c6c18c8f0ca5b705fc1bb90fea5b31bd4185528b808205049454d258a4a3492693c50f0a2a349a692c5190a56349296bc69d0d914ad603381d525694b562dd860b0e2a438a8d3c60d234d4b4e23f8663008e)) (q (ReplayFast.packedGroup 6 0x90c99f542394c62aec52f5421813640eaa0fc6c70ec9507626e84df0ade46d2a0dc7bd106950662fb8566a82f156c2ac830ea23f184488f4431886215ca536c11114d950563f8837b1779470608491c0a827125c299918d09bd47068e0858509dd22a637380cb115150460438e6ca81f021c232540d892e14cc8ef52938fb204ac4248865252613aaa05c20305b6502689887d8a80f173430c51c5892604248e2540583fe47042e6884710ca4002a01c7d9025621244329294a8030ec467550318bf640c497b53ff8a3234225ffc599036e2ffa9fec44d0b4d4fee2a98c84a7f30144243534f8bf24d3a9fbc3b1110d4fd60c0856aa7e70f7c65c53f1802600940ce53ef817a03f29f6d0eb0af216e484053eb8a56149468353e98cd2423a9f3c17327cb013c0d253e3883627ba9f0c6b1225d4ba602892e8a7b714ac9ed53df88362d729eec52b0c3d4f6e43292caa7b306e41fc51678ae6459c87553d788824b2c43288472385478e8f18828a7ab183407886c727514f4e0278c04a7a3467c80c87648bab175457051d1831e47429e7c5c5032e01521b2c243047e0d929e6d2bb0dd14f2e0f0817f203d4f2638691cca78f09441624ab394fa0edc55953c5977a2b829e1c24304820e72891c72322454f060c18b4aa77f0fac101513583620f9489a53bd8cd2199c87153bb8092067a9dcc84d0fba07fa59bc537166d4ede31b86caa76b1e1c27053b38862136a841c07121051c46388919ea763019401453af96e60f6c5b253ad835606c456d485381aa106c429538f97362e2420d8b90a66733d49c78cfca3a307c49994897a3a2136a315c62b112d37fe02580bb056e37fa9d5c52d02794e2e9c58202a753125c29b84dea74f194412753a5851e0e929d1c06f024549b693680f680ab10b444c926d250a01529d0c78709b94e7e1da8b728f231ba43c884ee89eb13d42d3539d87a6080a8b0c50d22c14e6e39c9142a73319a421a5329888e14ec99447c58a421f1240bc1e90792205c10153978d5a128a9cac58322414e4e2df84470a72121a85dc41521754e463118f02a41f14e422385bf241e4cea9b9c87926e6430a9c7c41b1a054e3635b84b8a717417c09d53898a7a498a9c3c419096935d61d28d7507454e1638f86c30ec9409e29d9026840f143c0888207235249622c0c58122414e0e0259346a7030cac7b4535b8c5a4d6a7a2c63b082a190420b8f44a6ff06e41b1537d80ca048a8e4c0532391175620d8ae28b1316242ea537b809e09729bcc04f04bd3d1e7a3833ca6ef18bc3188758a6eb05cc18653738e721cdc807537184d209ac0398392a6df09b4039835ea6db1adc06b8ec6a6d742b42a95369818e0a72926c63124994d9e351829aa6cb08f412082c4a6c7090c1808266a2a311dc8a8536182e60e82279c4f30be54d7e335825ca6bb1a8c364535b8c6e1b222c8c5910b260d7a9acc6f30eb14d5e08484ea910b19bc1ddc2bd1b750d6644283ba86af0d641ab85a6a6ab16342f953538cce19a42bc53518c6218fc364534f89261434962876ca69b1434948425f8cd6097a9a5c28f07454d2635882c8a68f19bc12e5345889e1422858c611088e42c28dfc48b237e12229a1c28907454bbe22392eea073147c20d90390c314d062828509088e153299fc23d06754cf62e98202a67716fc29c8e548f6f1ce422690508d671ad435987b6a6733d541508f96a66f10542ab85a6a66b1adc373533385fa05e2750cecb0aca3a820bcc1b302f14cc67a782ad1f814cbe0db8076a65b090c11f8360a657165c2ac830d06c14ca62468487264f198c8474a6b8a5214942878a6a9233245c48c802891ff240c47f8028812b49643c886e88127024c0008094883b148435a841d096924c61a1833b0dea0c3a497c92f126200a2971c94d12a200a291bc53b231517f62fe9236a5bf08fc9714e21847e3882956c5fb242541268248faca42f06b490b4f678d463d9a693c5191a4d456e02192ac915b0a0496f45538e5e22b2222c5f722b505b62a9816c8823104422252e98cda4ba27c2c0bb1f094c960228c04a647030414a513b87e644ea125c235049545be2d585f722dd4bae2db92eaa4830ce492048018b722002941d2830ed549c62838505089e49c2990c6170a5621ac44786eaa163155485852518a26494298fc1ef0c261d4c30685f2a63b021409e52c78e9a4b1a98dc5b70c06438a98bc4170c82105431d853d262d4bf62a092fca6331d344e453178dae14027a2c6d70a113ade7a28eb6a62b0f8c71853098b0e0802982c245055a3ae21cac3950be54c0e96182c69aa717fc6a951d787c6475a980c84310d54bf62098415014217142434e519ca239b47a982751ef94be62dd85729fb3171c2ab84150e6a06e42d34d53830e07846a94f67856a1b327afcf5f06260c647b34f5f9ebe0c847ec52f5939e106c4eb485f8176217a977c117093e140a976cf5306423eba975c6030ae54ba62b7843aa20b19dc3528646a18b07846254d858c3a43141014c238b96174c8824097812e4ba44a98c231b0936866d082a11b7d4ba66118dd69bdb36841568dec8ddb36c4376509b809a19a484d4d819846025c69e88871b0236166d48da105420ab46df91491bd9360604b8d8104b6013c0228d849b0319bc3328d80a5c301e409f51ef8cfa19948f74c23881a) (q (ReplayFast.packedGroup 6 0xd6aa65c62704c952fe91d84730d29259ea5f8966a98b197c36454c38c12109c26c54bb87d630241cf91e8956f2adc30d429ba0ce1a8c124829aa76f1564186479182161e42061c0c3024d4e060db889097ff18b49db44f383662ffa109c21309e542261f990888cf319e491d847b0b7610ea380c6950e6a1c026a9c5af035607840c3901f064a354a786cf0d065e4e027adc32d1eb550f618e8f68a6d7026c04f934b805242a49a553138c1a1b1c81151db8c8e411438582ff23b5466608591990ecd44d642390ad2242160c3b34a718e6a0d7a537c1b906bd297e292861c94a718b433e87270e890da61b49134949350f445a8c56948329c450d877314bd28be24993129437286c52483d10e5e51cc45b882b18e228ba512d36b10c9286e1ea8a6f10ca286c9848a24943752ec5298a1b14e244ec1da8a40a97731ac537c3d5298a52ec537861b0afa530ca64c7dd298f22dca3954c5a97629bc2fd8a1aa98729c4a5d8a6f0c3615fc50d83ab076a47a45298a4122762892a60c58309e152fe9848820a97b45ec323506f8e6a41baa5dc77114e140b603a826c97fb522c432435d904240b45fe90ad0afa0d72605cc0b262a2192a5cc7890fed52b644c9166a6a703ac0798028a1ab0eac9fb5075a6a615e487584d50b7246ca7b0c5570ab2179c2f490d49d73196475c4f238cc610ea366c29f0d993ae62b290b720ea1c12753c69905191e1600b800f014d0cc6198832b065a0c64791433186620c6c1978f6086633c2c18e8f10846b005c00780a283170eac63440d19d720abc1538ea6819b0cc42b282350cb2103ca5c824f019a002c3c288390f7a425c06c818a819b033406894ad031552e62b2840f0fbe1f943f3877b0f7a20dc0c580cf212d35360198d4d011d0936328824ca96f09cc12654b58c463fca0e6c36f039944362da910ca967171485d80290136121aa58c06524d51a0e17b90bd06be1a0c83451c5908e04ac0f091c4a79f02842e28609084e1fc42a093cf090e064485d80e9230952be1eb933d226d52b6a0d8424831305ac0c454aba95646fc2a654ab8b8617042a654a98032007c09354a5801e5292a53c5f70bf217ec5c654a5818251326a6cd4d0495528e163876520461d4414e4d338c0234ca97bc5fb25ee1f2c433861ca65f4dc499746ed8dda4dc26c2c1e11b09502e0f083eb2815528629380d7293f2eec3cfd2a70275024e327845d01261e7c210549da6be0b24602549b808a5266332825ca92f156c2aa81a4a92b1bd4184537b86724deaa49c059005a04c4047549181820a72a3ec00f024d51eea3e947aa91f15fc2c28464a25b16f489640558b720152a46c1f903153f6e355829a9ed33da47b083211fb53da618983191ed1522e42390ad28c1522613182dca72b42b442393950ecd521e351869f07455216369801704d9520e97c8726a90300d40fc80da81bf02c406f547f80d202a2a3ec2ad05563b1aa3dcf55055e3aa2229c39308a551e63558296914714cc451544ba0560404a254bbb8bf2149c30e44e99112224c42390e10c3a187c2e4857b09d119262498511021613b43248bbaa8ef05c40ce54758aaa1564393547387aa1db298ec52f263951c6296931ca8df0f34202546189de13b42c1919ca6d31db488784f0a353146c9b4886528c246a2101c205040616142c385d10ba613c4887876ea8db0ae412f546b98de154a796c12f285214bc6864f0d9e5a0cb478654698d464362a0cc5fb0c354dbe1ad86390e6e4dbaa03c98f280706e439a932c981707a43a68c0b0c3d4ee610282030afe501a9b4c84702564702968c7d9280621242bd84eea353187430f85c92771457e8af8865235110be38c85bb085d49662879258a47316ac91c417983e205e2949c5ab2831473639b91cc8bfb16b42fe52738d5a4da258dc5b51635475e2ff92d0837706ec939510387c607a4084851b23ae440c94946af89321abaa33c7151779519619a86f50e4d518e432933d87d64cf298ac1e9215a04ac3a69314a8a30faca28545787ae4c22a25c13b0196504aa1cc3a306c64d5e34084a8836306c4a1c533d82564cf4a2551a98212146ca2b861f0b9a17242bd820323524d5a9d1c0c127454ee62bf93b8a67b041c99e54618b9a18729dcc109277213b2a2fc3d3020e0b72a2ec10704c61fee3fd87d8a8b73a442b854598a5a4b2aa2bc51b0c3a457c43254558d22112424254538a321872a28c865261304ac856876b0eda174c984544f8cde1c9a816c3d7104220a487b90ad21c248f481653218d1a4c82a26c2c926be0b12a25d0ad02560fac81690dca1fb43f40e554498cce1c9a9b1c30326c5511e2ad8559061518ae31586fea88b1db42c19282a88711749905431822250c2a1dc7c121f604ac434943a89d7471c275486f86e221ba9a2c497268951068158c9ca7ff14ac9ff543f8b861d12a19c0832865226e298889a98470fac611876b116a50f6870889d28773a1c2e68922a03b16cc0d583e90e5e484c61185cd203950e6397901ca86f16ec87654358b86111c299848ca8670dc40e7515f908e04ac0848205040616148af53958a1a4e529c3c6b1270d4bbe29d92eea8630f4c102542f8a3232baa16c49b019148362ab920ca857296428d8d08a85314ac2988a58a84f138426e84970a955096296851314b905e61808178a67f) (ReplayFast.packedGroup 6 0x25163a9920c91cb23944fb49158b761cd499b48e5a8fa239491689d313ea16cc48a90a5228a21a44a290fb2a8a26cc3a9920d0c1627cc0c081cd132e44ec4c05545a45a0eac4e9496d8b7625b2a3ed47d13ea541e3b889f6a8fb51f44cb950713e654ee5129008aa0f104c96a89f6a8cb1c74a32547d922a48b44e98fd91a7a26061da8980a41b184c0f7920ca8cb16f4aa753f587d6354a9c5c60f0b824cda953c63b003a09b2916c77313ed486e39a861303824cda905c5e90bc6169a8e2c60b21c503ee0ad80faa30b1df487251378cde5192886c2b11af143a6027825a99030694006947c9087210c25b4c7f989244f263dd23b0e8931e63b9818a98ef183488f4c6986de51ba62ec51917f9314e39783e7269d2f0690588b4968714a49c54ac1880a43a48864a3987a2550c89b496f84e63eba387c70f2a0d22a63b8818a90134fd4a8187d38cb218aa232c6231f6d062e4b7818b158211945e09179168511962328c5d0fa631a4893810103162b045a190a510e21ed4454821d1472314c404813c98a728e40c5921b158122a62328c5d2112314c0c58ac1110e0dd445447d39686062c6398ac088cb1f4c64084651782062c80e8ac0901314c429285190a5628e463c8c7b180e31da232c18b1582119410e880892df1f4c64048099012221a4b6c71d0aed11960c58ac10fa6320451c8b43214a21a487d943312a5062e232818b110d119623282191781119623287d31902551451c8825a8c64022232d54514721f4c6408825178225b463c8527177621942328c7b238a2d0a232c7d31902551451c8825178225b463c8bbb10ca31fc2328c770b7a15547488c5d037254ea4b6c825178231fc2328c7716861f4c64085fb0fe206440cb817b0c12109caa28a3912de25b4916861d25ee2194065812b108e461429991c118f548b6aa28a390fa614c464048258432221c63f8b43245a20928c2d185296548b63e98c812a8a28e45a181b508ca31dc0cc87f1207631e403c852717764a9c9524465aa8a28e43e98c8128b211944a9418b8fa63204aa28b43245a062a232d549178206d43e98c812a8a28e44348bb70a5a16c42de8555010e1a34232954d0e6a3172aa7c1990aed5536438882b2a5e552e10c8886aa5f0f44638446588ca223421f952f18f55526aa294631471551e39794d8a0c7515c83155458446221c5a188250fa632045a185fb2a8a2194804861b0c3a31fc2d8819918ee1fc42928c78aa8b085c5e083d3168604ac85691e90b0e51ca916c61516861004118922d21122092916c8251472551443290ad245955168048bbb18fe31e4aa0c19929f148b662e905f8e5e51ca412c3b518a520263e98c81104a22a462e83d110122d0a1a8c1ad0b66187c4328869222643ec1a8831b039922a63e98c81168645141d58bc118d24224629922d07aa161c87a482586de0dd462e8c53104a2f04844818b168520963e98c81228a2d0a3e9cb43104a28e41128ac10eee221c3e9837912a520963bb8887168604bc4128bc104565504a9e8c7b03160ed4629933d104222a4297852918ee31e4a06902b12a631c462e873503720bdc972836091532d0c4128bc12a8222a49c58c7891532d0c4128bc10eee221c99e888903c254f463d86230c42125c454905eaa7b1474a9e48258eee221c10d8ac10fa60dbc1ba8c5d18a642240c547d38fa62f04aa290fb104a55042025545aa8a072410f921b147155160bd817f0302314c63f871d0525550e85688470a3a5112aa0c77707aa221aa9fc101224d54f61eb9461a8c20424101553b8e6a430aa9cc1810bf954de942923eaa6b08440944453a11a114a9c5c1e1020e4e2a930c55b24c154ce39a85a6aa633eb47a882731ef554be30885a690df06b4437538b81aa4e2aa96c54109bd20b6044882caa5716cc90b54338b6643760d69432901b06b4437880d21b94a1e951928718094a562d980830a36042c09e87ad0f66211c4359294aa53078480f552789924542869c04d21a554962de90e2a16f00f485b5523853e41caa0dc609250d425e84b803d0aca506aa90c01701e936ae0b58daa834702dc0d1551f808e47aaa8ec63f0e4d546e5c680d7148154663af9517853e1b3aa8ac29f01f5506ea0d818c8eff159401e816b0dde0c7c3bf5513a0e615daa30c7dd116e1f64424810928c15446a70839f1811543e0378126a50f014c943550d846608c40da9192a3ff45b42d34517a67a1eb48ff44ef8882145c277550b8e9a1daa5fecbfd240553062e794c0909b17dc65a47ff8ffe2132a84cdd91baa0d246d755078e9e467aa82d2cf10ca211c856919da33a4942a81c1810ad145161eb9144aa03111c29d94ff8b86121a87ad0f52149465e1cc9196a7eb17fc9fa54fda1d207228ebc1810b5e475aa7dc5bb21c553e638e9436a9ef005c07b54f58bfe06040fd54f3a25243aaa78c60b0be553be2008778a9db2eec29391dca9d705eca74c5c703bd539e30a8778a9cb1c5c9895119a2321422a71c10b2915538608393bea25b1c7489654df87d647a2a6ed23b0d29536e3cf861ca0bf479482f9254a3cb0f4c8f254d987aa4d3aa6bc5c3218528be2fc850d145d53561f0874d0edd473e30686c7239d534e2e1848ca9a313e436d537b8cde4dec1ce927b066a1bd43c39482a817041ca0554cf8cde4deaa66c243047e))))) (q (q (q (ReplayFast.packedGroup 6 0x18542fa85cb128a0ffa45fc513117e2394492c519126d2456050903a917f23944a18925127e143445f92e291c30a0472348d3a5962316a2b88648db3144c36c88c4919717e424992c5226a1d9c432857d0c31231647288c50a36185420984150a92232c084894325c60f6c90189b91281232e30a8549003a008c09288e5118a146c320863b0daa3c0a36cc513118a239436c82190ee6146c4f888ef0bf2238480046d98a262394462851b0c2a005401186d9139e03dc48780d50c8218ec2a486d51dbd1b6628988e5118a146c30a8413002a1904011863b0db24b54a5380f71196152436a861d10ca234c4ca83d12a85234e28d897b002a009c011801d28d623fa36cc5130db223944f889152a8e269236cc8e5118a146c30a80a5082610542a486d911a626bc4dcc86b0b86121444791fc92f7035476f49558b86122a49bc11107d64b4410148cb8c263f6411948c5919e2394465841325aa290446287731191231628688bfa406219442391c30b065362289c9370a26104c46792d51482231445f88e502223172462c8c50a26105c2ab931f119d24de30a88e50a36479c470861c92171cbc8ce48e1a9c62192462c513014a2394462851b0db226bc469886921f6242c470895513a624da4aac5c32436262ca198954921723940528513118a1b644d7851b11a62194423812b0b864704aa189372436262c10c83d11359234e209920313724b544e446d98c2a029447288c50a3611542a580a5118a2394011801d024e1b648c44513814a234c28987731391144e46980a512f6238447289ad1f12242c4cb89b90a26489c1bc89548a27242c0d589372436170c4d785132216219485688470b0e46727c4c8d3014a262c48588d3014a25ec470836f035a265c91389b892f7234c30a80a511ca4bf44d784410b62144c48591e7044626b430c8865108e42b44bd8efd131525ee7ec8d3d076a25ea7b4c3c523d13bf61e89282949304449df48d38c2a234c8f388e50a32251ea28861c925f0fac984488d8d1a2232469ca4911a624bc5248924925f23cc30a893f045e3f6469e83b51259234e46988e50c2a479c2098947134a24bc96a899320c626624a3ce9110ca514a497c7731349234e52488e5002a009c011801d125e234c492893e91a718548f383d111a64bf44a084410a264b3c4328847215a4a0a469c8f311a6265c0d6836f244e251a4cbc413002a009c2dd860921c6265c77cc60925f13bde28c948a9dd706040e64a49843a185420b8557263e1de2517c3e71df9274e0d581090a364b44a0249158046007409391269183188c79940f98c16104c00a802701f215ca1ffc9ff145e27c207cc0f921c50f769f189f887b714649eb40f98e460672052c3ff07b602943b988ee814b23949c583db07ba230428d85b30c3e21948568c4f262a0ffc4928773025e005400e89a524360fc40e085c314e2029448a80f8924b1dcc4a840f98a9603e21ffc9d313c623041ed89d311c616cc1ee88e50a36104c96a89d70bee480c8818865127e42b462789932436170c4e683ff121d248e2d59038922b23bc04289e89183274c9c584e691571c745de44e7aa0e276a1ffc4130a2622ac96a89e287bb0f6c9c589d311ca1d341ff89db11c616cc273893f1182264c39783dd23ce49a2460c61313b6070490d89150b862734289890f1157275c2d9841303ce0604819916f088a032c97a86fd13c6473c86a44e787b6274c1ff88e307c607a449187dd116e542a1ffc4e70c76190436f8381004623941f0801d043a04b41ff88ab1dfa101c77a48ab8c820e04011829d022222ac2058f9c91570a2c168892505c23eec7c083550edf0e247d343ff8c82008c14e863b003a09c41ff8efd1f120b447ce44e78ede139c45f476fa71623341ed88b90c8b0f8452444e787b618ec32086df07c2139c30988b9002a009c0e083f1122a22f4520819f03023cba273d38b119a0f6c45c88c30e5e535445a90e1117a239428c910a87b74e2c1c088e5082619043228027004618ec00e85c725e6457c1a2830f23ce0f6c30981b5266e1ca477b88cd117a079c3a683dd0ede0ebc45788c128ca29042a885ab0f1a09c409386df1dd6139c4554ef78702009c322915f068a0c3c97988e50c82008c31d801d04e2049c36f810b1dd73bdc77c83491dd50f6e9c591e722be4bcc4728f6907b6457a7b4c949117e146c63740d1a60a03427adcf691eb60c947b44c6f98de313a8afd2f30b8e4e2c4e9915f1326486c118515fa5e6171c9c588e522be23344cf851d243655144a483c528c1457e97988e5002a009c011801d08165514461851d22be0864497515f87c6457aaa2c6410c8a18ec31981b90e6a4b7c1b152e3882600540138023003a251c96a92e2a3cf479c48e85ff13e94bce9c588e513a6088c97955078ee627fa979c41313b6278c96a89d70bee4bcc4e692fd139e51f624992c6a5e7276c20989e325aa275c2fb92f3215a51f48f9893ea8fb171c90d8c4f13254bce4ed851325e6275a9c5c9d325d71ddc3b889e2a45b26cc4eb520d8796542a8f3c5fb0bee27ca4fbc1ad23ce313a4e9c3ab124227cc1e5950b116a1dc44e949f5882627fc96a89f893e7104c00a80270046007448c92d51241274e87083ab201224724d9c413002a009c975931b132f1c740ce48e5aa0e23924c0c7352715) (ReplayFast.packedGroup 6 0xba41328dcf059619cc24743158aaa156c021833703490bb613085eb0bd215542ad85970b320bb41a48361074a0c546c480431d9d0c562ad817b03f224c45a240df800e00ec6e3803f0fce1e743d3800104e634fc02d8625011e34fc22d8dc90c4a032c01f82450aaa0aac18a81651d4229046be841b01bd0c561628952849b179c2aa85d9062900ee3f3879d0076359c33a8555049a1b7469f8479087618b431786d71b9d1b7601b800104e615542ad805b0c4a09d40458d89038a067a312c1310c4919d60008273008e014469f8d89038e1b74312cd7d069b3a846de424d8076359c01b82731b92093402380511a7e362402d813704e909366e48d670fd2207c3f3879d0bce15542ec824d1b9619d43478455062b225c21b424d8aaa4b4c7918d3f08aa016c517403b8fd2207c3f3879d04e61554026824d1b9200ec6e592d31e4634fc22a803100b6024446081c51d723622126c04d0aaa549c2648dcb086e19d485f403b8aaa426c3708dcc800f00ec0034001800200ee32d86511ba61cfc6e5400180021fb43f085970b3209841b18315000f52dc0158031007634fc7688d888003165c2cc826106c60c546e2834d04e6155400387c70fbe00048a582651b961894a5b803f0062371c9698d3e800309cc2aa800100b652dc1268d3f0cba3c366e592d31b8d0c561888315288e3702003cdc5069a165c2cc826106c609cc2f585e90ab2156c19083a3061e37041c182ef05e2001ca6540b78082155c2ad80b727613b462aa855b1d9f07640cf4ecd855a0a846e64eb98aaa156c9dd4d5d9b16071c6a043278b164d5213ac27500620c9c0e38d5d296d3a9675282af054e3ad2752cec7054a3e5a750c407029e0baa70ac4b11c29381e316862f0dad36ae2578e1682470074011812289f718442ca84fb0be536162f385009a671014408876a98033b3c6008ed09817343c20d8d20980312ac7664a6da87a3d6a51cc6230a990e3636b84a907190e5e786832306420c947884395872e0e52517c137011d286e3bc873f0ec927e60b9819e93e33a8476049ef820e29b24f4c3d712cd279e22e8422828f02dc0a384f92a1d0d761eb835c93c700f475c40cd807603324e9c0352919024e0198092939f02dca5243c98792302a125c03f04951b7601686dc824b16ac092477f8cb21dfa4e4c5af2a05248e2fc89229287156c4a149b98572427a18fc31f1b5526c634e90e4935f196485b49a5808a51fa4cfc5fb1a6523963aa88e493333d140524995a62e02924c5c2bd1ba126061618e06818f031c9cb442f8c1210ba4b7d0690c6e43624a8c60d27a1099ea6682669293182ca0e40958a1e02524a1c5992655239e2d893dc91cb1cdc9e448db8ece443c27748cf8a4e527a466d0e1245d230e3aa91cc9183071c04848838d3220dc44186b8849719748f6824a917f013484d84d524de47aa45ccf6504fa3cea218c6090861202e45c880b1eee22e645c8e6504fa3eba45cc27b04f239b2403c8b9100e3d2c13d8f5291733ce47bb82811ef9201e13b896e8f5718bca8e47a18f561e823e0c5fb1b091b7e088939c8a2706aca5d44e781a604ea1ffc333066a15e2092c18122e504263058944814b029408483ff0ee22542084c3ff0eee139c1ff81090c0e278a084c4e707fe02944728641004618ec00e86df0daa144c09288c9021214749c845138b82144c11287c08a27104c20b84150a16143c28a89cf0a2627323e0d22d11c6243c2ae8015004e06040cf88c08dbf1ddc1ff44e787fe2394a9e87c111ca0f5c1ff84e7130206a4a1885c10826105c20a87d90fba212445b876d0b064a0c285850f0a2a1dc44f889e90c0a144e7c1848689cf0ffc27387711349139e472811108020294011801d025a190431d86df07fa28ba1ffc3ff09ce0ffc48e80a5129210044728641004618ec00e822f0a26267c7ec812d0dbe201a289c3ff014a25241eec3d7146e1cbc3ed40a587fe029447284170aae0f7428989c1119a24744ff931f0c9227ba289c21b1366170490d851307ba2394320863b0daa22fc4618a1b117222f436cc3d10e5e0dbc0d686d8917f005410d8027033e147446088bf11b623441e895430f5a042c0fc813a917f22fc4818181133122fe1b78a388f831dc4467451387ba144c3bb88c911ca147400a80270436238c4d9819f121e275c0c086410c76188c36a8f328a270ffc4ed83ff123a02944e0821907ba233420b86410aae18ec36a88bf0f82035428948bf923a08644738015004e008c07b899713f2067c0c0840d1e391f061ff88cd11ca147448e88e7002a009c76f8549132e27e40cf81811d490f761ff83dd25d608744ed43dd87fe087c10b88e7123a0f744cf872f07a20dbc0d689f50db3401c60087c087bb087c1ff891d042e239c05289c10db2129420980150c82009c31d921b211216ec2e18985033a1b7c4f3817f07ba3cc236cc4170aae087c4e0851393de4c7c4ff43ff91ca144c36c88bf07fe02944a189950a1a17e424992c512821db41e8898b2436170c9eb89ae932b2394052850d135a232c3b993189287144c36c88bf07fe239428685f9128253649a783e7128604042b8d48b0ae1250e893821d1325250628685f90afa160c30c91c722410ffe1ff851911c90ffe05289b111ca08744e783d507fe51ac30e899510ca449c080948a87ff)) (q (ReplayFast.packedGroup 6 0x2a028bfc51f259545ce2578c00a2e3498c24b915a9eb316cc55b4f099e120cbc7ac515f9f260a847a8515b801a005c07e514b85420cac78951358ea60e92894cf95054a3b12887cec1054a3e42885c415082e14040524f43a2163d541538f42a2170ab499c51039d7a0abc7d850cd962e04445ca50bf85fa428285bc75328f1427e05d909ea00f48d412d45d58baa2b7a7c6cf8d05423d2a707c0211c1d36fe1f090069ad735ac1528dbea14f007c00880fca13f010407e50718aaa53c281fcc511662311c6268bb2a073006400681a4a00f0fac5f150018b7a400279fc3711e7d4006305914f2a6e47120fac17703e93ebe34e908a9f2f00440bb90cc9f130e4c91d88069f07007c00880f49efb003c94d4f778cde47c27b2c5990b2e0d7a7add1250a113d1644b947724953cee298920520091e7e298879f20093ce61de90711d4d3cc614482da9e231b6c703920e92f714a44bd4f0d8c72429a768c39d24a60e8a767c60d283d3b362f785df057a4ed2516c5310a4a28b275cc04f26ea38a6318825c9c2b1f7445b85529ba71d34a884dcf87c20f9c60a4dcd836e50826e5c60929f537262a086c709b9371e363860d284d37167d7827f1ea5370e0aa94e89b83042c8b84c81a95232026dec1b5046127e60d089f906790a5e14c91f7052e07cc2f943e5a62236f41ec83e517b936f69f98bd29b5f1b0427047f1a2521fc26d6c597207e43e26d5c655007210826cec0c1024d2ab65568771155d362615f90729afb19441418ffc9a8f18b46a347078e0e1bea6b3c60d09bd34fe304911e987b16ec2d34c038c1a136a555c39726ea29b2517c5b724f924c600691aa920303c426f4703a99e1c0a460c18702fe2bba44bc00f2321207e11e86710f7e4e6c32348138cf21a523f6c18316f51fae1d78cec8fd3198c33090e28fc30eac64b47bb8e8a526c1cb47038f0e19bca4146dd809e526233ac2c5248a062a339cb8928962e4232bc3a7273d18962ad93b6891f36bc6ec82731b3d114e229836287bf0c94191885085db0bb470a8e1c878708440a88230870711e48c1437d9b2e38a42b28e1686b3179c2aa85d923921efc23b84de869b1a04a4243378d3a199c3af86ca862b15542ca858b27d24e64023848c85db12b46d5424f8cb6093a13ac7bb031109962cb8744800300046de415d868e0e0c1ac823a811715542ad93e4800300046ce8265057e373415e8d6702ba34fc2f585e90bce17646e1808b1ba61d94192827518260bb41998dc1074a30a41c18dc50c4a28cc0b28dc909be12bc61d42ed84ea00046ce8265057e022c2ec85e90eca0af46b38c3d1b1109d60008d9d04ca0afc0458dd31b860c940ae8d3f057a359c016829f047a179c2cb859904f20a146d68dcb213219f43328d7d1ec204c40588c031b6209b4006825d04ea37141af840306660f0c0fc8d8884eb1c0c91b86da8117370c0ae8d3f0002367413282bd1ace00b414f85990b16533c6c481df064607e40e38a7b14ee0cd413c82851b8236b46e5818921321ef46be87a50262022a132c15d1a7e00046ce85990b1609d49208d89110a359c0fc8dc303be071c1328a7684eb374c13a80011b3a013c2cb858b04b619943a242759b8605746c485990b16077c0ae8d3f038e00046ce855520e6371c2b28aab04cb09e41428dad23de372a0aec0011b3a165c2c5826502ba00046ce804504ea3a846e28d89047a02dc6b38dc30bd617a42cb8599074607e41769347066a37041af834707062d5a176c15d00ca00046ce80450296028c13a8ea11b8a370c2018d89047a02dc6b381f9057e17ac2f483a30bb21d945b98b7f04320f7c58c427582ba01940a5915a82bb00046ce85970b1609d4a67815d1b1a1d120aec0011b3a09d4a678dd31b86011411e85eb0bd2179c2ab85550ab6176415e82bf01921d94014832500d205746d68dcd1ace370c0008d9d0bce165c2cc85d91b8e13842588cad06660d846e0834919ad09d66be8dc300023674022823d0bd6179c2ab85550ab6165c2cc8d8904ea0a7c15e82bf1ace03246e680b1006a07e4014805700d236b411b82ed268e0cd41b08dc1069205ac58f89010f0209ec3d18dcb01c64b4c2588dc685db17a42aa85d91ba61d945978b9b04f615947864275800236742cb858b04cb35e46c6823f8cde1d120aed1c90f7e11e426f40df808e4fa2045c0b1290100fe22a80aa8003370c6de840d007e179c2ca800108063714750850300c305941754001800236b46e78681047e15642ab85970b16018434e86470cbe45fa030c5950bce00fc1228ecd110e0b2c0ae82ea807f1b6c6e7403b82a60baa003c5970b161d12000c321000209cc2aa80070fce1e7401d865d0cae196c3288dc71b9a374c6e5909b25a6359c69f803700b61894047808b08aa071c9748d88807700041a680df1ace00ec0aa8dbd0e06000201dc0070076371c01f8d7d00c2000406f8d670fce1e7469f826504e615542ad812f04ea022c6c481c5277509963818dbc81bf001c3f288130fbe1fac0008273048a032c06f82ed068a0992176c0df048a0c542ad855905da37041858343008615547674315848a001c06f87e505560bb46e088190ab2156c18a83371b120d140fc830f07020f0219bc24504e6000400387df0fd6037c3f28813019609961be84011b7a3a840af8d7d00c2) (q (ReplayFast.packedGroup 6 0x169a03dc77317361dcc03d43c98b8a0dae050932880f70f2403d821906d627ac7108a4101aa149c5dd88710f6a49545fc511383720fb48374e21844601ea65ad289058d2deea318bba957b0034a7b49fd87d62d0a4fdc2911c41160645788b30f1a21242c0407b8eee01ea25cc74d0a2501ee3b9807b1735069e1bb81a682730354467407fa682152203dc77300f6444c69b8abd1a6e01ec8528865215a154c66f407b95fe0dac5bd9113211227ac10e8a4101aa449c08086011a6e149c5dd85b310ce21c441d87b5027201fc042807b13f627f465a817f245246dc2e881e303ca12e400586551072108a889d11315fd44ae2f685ef0741444e9028d3696f72dec5cc8a890b662dbc5cc836b13d631ac9474b7b8ee6340c8f68c7316f5437686e921110dd424e06c938c9e4b07848a94b7b8ee634da3c8c4410f210dae252836b07912a6e3bb822c93db07a4a8843c98ee61ddc69b436b93d60dac48b8f2515120f243a6909316f60f2c62b88b5215a43844f6853115364bc45c9857b1b81424e1e48f2504322a22792cf25171a2902792cf2516f60f2c3a68d3306f22caa792c21d079126d67928b7a87932c548498a411e4a2dec1e48b9b0a320ea44da5093a62a2194978857f0afa44aa4dacb9327aa2cfa48bc36b13d6245c1d58d21136a4fda678c5c70e8a077c5108362936b31ac2fd86171926342c4da8a40992717ec91749b58d8e03c49ea85411ace346424892c6922f0dac4da891698cb17ec2988be198d618724dac773043231345fc491786d626d46398916936b0dac63991ec922f0eac577436b93d60dac4da8916953714c43d68865111251649178b85136f17d4a25491796de3c9454d81b90b8e245c4db8b150c2607bc89383f317361cd45bd860d0ea649a24dbc61503fa08c248bc9b716de2e6c7928b7b03fa2a6c48b91cd16a20ecc59f93d5124a2e4a54dcb611e4a2dec2a988b710560f346388b2a936f085c58a49b5953626dc4da85fb06d627ac6328be119e233a4649861d10ca21ac856888f19ff0f543b683b70ed61ba4373872b0e5a1d2c325909299e3319410c8be0992714c42958519148233c46038cfe98cb17ec0f091ef19d20f4c68183b70c1a0ed46328c930d8e1c5c3b2874718952a6e1b589eb245a47a454d94e72226500c93791cd179549be3a9860d0e6a171c0dc861303de449c1f9821724d3030c2d382eb1bb2100c6ee51138ea61cd40dc85fb17da07bc89383f3042e04041b18a4104c214c430e88650ff24d0c16c4a9ba9ce2a6c93494e524a50d4e131836d18e22084414911321c20d4c30d4a9ba4de49a454d9253876e095a54dc5fb24a62a6c52052538bf64f54929526997da17ec10b92691481212e4258828847f199411f51cda39a36047ec529b876a32d2937ccb5076a348254dc3b5153549a65f98cc8a4a70ed4644942f28d548b6916836aa497041c298923581a6536a916d1ef04321dcc5fc520f81964d228f7c22314822bde2fd8af6a1ef03cc9e34a9b97e632221b5c9eb06d62a6c5b78b9b1e4a2dec30a922d16a247bc5448b7b0b662c540d583d721ee483a916c60d2469483e5bd837508093c963b98b9a95372a6c9078f2513d6340c67490a510ca42b49168c930e2e18341ea83b70ed631943a3941ea45b0ed46744f25a41e2a6c1b5922d249642240d0908907e634841ea8f251969492e1b58a9b241e48b4925914517f1492e8bc8beca45b18544f5922d224e44ec1f98233020204740d090a510ca492c1ea8f25195e50bca454f2582fe0dd4792524b9dee3462916c60d245a48d617b871720464c4c3608c7ea45b45e45f68bcb876a2f2a907c773241e340a913c0792869483e3b98a9b06d6483c10e91270202290479d80831881483e54d8773240b45e45fc4a9b86d62b8c8f68aef0c2a2a6c8f7d12707e608cc0a7811d07aa1b6c7dd51ed8ee62bfa54dca9b23d30fac9848865283215fc2be8d2f8fb647a21b5c36b1a5d2ae60748ab8a38321c4415946e9a632fe48088d209a5f337c5cd8cf915fd316626482cc957b2af454485fb28d62b5a55ec531043a29021b5c9eb0ee60dac55e8c5916f62d8465ec3d106de16cc8f64c59957a33e465e8cc90e2e4c4c1db8c5899f328948524cd387a2462255eca8915c62bbc1db94e515790dae3b989eb19a633e45a88b7b16c20dac39783d106a20ecc2988519167e29049ea8b9299f31dcc6698cf91992344e1da8c8899f34294438882b10d243eca958c69193d334e5448aef076a2b22654ca2525e12fce298946a971b31ac80249eb9a62344c4f58cf907562e3257bc53128c618724f5cb8d1a62344c65489eb17e6422466991c11a5e2e3457b8d131a631dcc69851ed98aa10148f1c5cb23c52bde2fd89eb17e60f448c4946b15ee14c44f6c217148127ae5c689eb2446334a4f5d1c11a5e313467c8d31228a2bdc0fe840113da27ac8e68ca9876a32a28e6c7350b8e06e43a982f70e2e0d8419f833d0e8a19f40ca866523b6096c35e82910eca177c6ba51c38b6a407a8e0c7711a613156746836f18a930ee35b8c3a9ca709dc7294395859a0b149de935c818f031c1ca51ab9bb651ea446c5b50112223227dc605223d030e03885950be613ec061519d9f76084477a51918fc2328a8c4d0a521bf21c441590de91830ebc61047e18fc22d523f6c8c10fda) (ReplayFast.packedGroup 6 0x17fc11b88dd24de40244328871215a20ac1ea9473080a0edc3b587290e5a1cac1ef8ab10e96235c46a8ac3035e0fcc0e0943903f20e8c7dd82b31da923761da872f07a22b2c36ccbc10ed908de280855d034217fc0c085af0db22374804886510ce1fe485690371392103c1ea94730ed60ed411b48dd88020f541da8c8b07e6449c9c58f168a03252c4a78501021a1c5c18885ff0aba4be439a928920122194433886b215a20ec44783d518ae51cc1db876b11be2374396872b156a173c3a3874b1d9e06bc57081f90a4a48a425b8689287e17524a7c94b062217fc2d7894f2012219443387f9215a40dc4e4840f07aa51cc3b582378e5a1cac3a582371011253e2d783110bfe0f541d589bb137e253c613495b81e2473a280c6d907561404572494b821a44ec4a5871712b62b64804886510d62acc856888f262651cc56a8aa10e5248a4344868d0e8a170c569495b821a44ec4a583110bfe06041ea895b201243d443288670e5a1cac3fc90ad206e1dac4e4874b081e06bc11bc23704720b5a4adc3d50b5e0c442ff899d133630744a7c3791aa5252e36c8553116a22dc870882b20122ab4a3748eb8cfe411a42bc3ab197d209e2ff872f07a2209c2d585312165209e1e883450e2e34f42e385ff075626f44e088571d9e33ec06a8529184e31c44108823104e42b43e587b31d1a4a942e9807929d607ea42bc7170bd21d443a78f4704a6355487c8c7a8fa30eac1da8c948f9b032c20c84b1239e33ea100c19504011e4e20d84b68f1b0ed45e647078ea61cc417f87068a034024438882b07a231c4551420184a20d0a0c2c60d21cd043610094ef021a06141d5840114ae140439a81b904362f941fd81e129c20d8c3ec82612262517a280ccc10e5e086c93c8be4830b0eac2ff8ae714ae270c4e381810b5e0f541da818528e61dac280872d0e56174c3a5843d0f9a20220c2c8b710560614202450183020ed41ea85af0bfe51cc3b585870e5a1cac2e9874b1012215442b888f0f261f4467f81cb026e53d2100c20129de1704307810d08021e34280821b24aa07841eb953d076a4e5c4c4898719624ce4a7089fd267a259c24b87d90fba222489888b719fe14bca2f855328e6329c6468729204a111c0dc82eb1826273c2d3827926fa3502280c10d29de08043c685c10c1e100410d82eb1346253c1eb953d12b61cd40dc82f706c21f4c2ca85e70c4623ac4a5850092b707843078c1f07fa336c7d48ddd13fa041ca8893712816335c77687471ef20a2427d827903e64df482e494f8b82183c5ed873503720bdc1b087d30b2a179c6f786230db6252e972850291db14a42d680870d1a106c952896108cd1e363c685c10c1e100410d8a272446293439a81b905ee0d8417587d30bd637bc34084a90bd235d2475c9ef0db604a477a48e9a27e0cea3fbc53522c91f4e2d383932059080608682010fee1f4c90247f7821a53bc100855d080206043fb81a104561cd42e0860f07e6449c0e083d51e5e364c5cf47f7821a08043e9d089080208aa3c6c3b514850806100878995b60f442a988b710564bca34dc9f9068508062d783b50db20f5410084050d0b0de460f42019042208c8569037273906be8048867206e16ac42887d30ad10436086822529dd04360869269075616bc0c0810d29de087c5f283d72a5206161bc8c2882fb1a54403410da9de0894086410fa15206e417b91d106c200a46c1828f0d0a482c1d2410da9de268439a89950b820e042ff8551129607841eb83b5076e4e5c4a788e911da23ac90282f726121f24427888912ba256c0bd818502fa0cec128810f0352161c0d7836128e6098445788b322620b7416b810d0f121fdc146874b0d361e32087c1e107020804a5d87d90e8e1d2c8988eeb06c2098416e82d7021e0434a5c828c9dd7070c43c90a92749256e2ff895b03f525761eb857f0afa5324100495b819615a42b584190dfa1d1434486e50dd21ac4258850b09ba2be24a7c3d703c217fc0c085af0356407c92783790faa256c4ae903722a64e64a5d494ba9de087c2ff8a9d1296253c2d783d5076a4e7c6a9c78b1a662084411874b0e9242b481b88090e5a1db24d0d4ef044a26824d1c553116a22dc44e882b26212686a7785ff1dd626844d18adb0b5e0f5410f8bdb03c24eb46a99153261252ec396872b109e4bea775c72f07a21db445888b721f620ac6388aaf0b5e3baa9cfca9d06f22ec29cec5ff20be26844d18adb07aa1db43b593998e5a1cac97dc74b1011214e2d688528d8b1b1497d5397876e22a29c8c6050a6a44729c6c66909114e2e0a78232a6ab042ca44534f897e13342f95349858e4e0c164534387560ed45e24aad955a0db456c5339968632b2995c17b03f24b84a744c1186da0d9c608532982f601e4a74531988020ed48c85317876a3232988c3cd202231c45d8530587560ed456252fd8756295a97cc3ab159d4bce6388aaea5d70eac6824b37823a2cda962c68d0dd14a261d58ae4911b1454446526f876a2b2a934c3ab15cd49561da8bcea45b0ed465b52298a4a1ba2908c3ab17c948161da8acca3df337489d8cb28b03124c287860103ce315c3a6858089df042c2774d038756340a8f6c1012a19369e28e94b4995f44ec8938101023a4294432884724b60ed465744ed8a3a042c37384ed02761ac46d34e218186)))) (q (q (ReplayFast.packedGroup 6 0x25c465f44a387564bac85288711056161c61442fba5aa1c5430585bb0aaa184c39a81c1114a48ec996866308f635544a89042818f0714081894b0b76155430981ef09460bec3a981090c161c541a792d511be48cc93e927f0eca01440b783a1226a4ef4268877d23d6031c87c90b085f70ed48528865215a211c3428933224e040408e82fa9267334c6464685a11244e41b786848f17042446f44a383de0714081894b0b761554309878b076a0edc9168983130a31443a9860b0e2a0d3c96a93130be61d9493e889700a21b0c35e816f23d643e485884a28f17040c4a5908913ea237c3c58ce091bf1c740f785550c261d4c499860b11bd1e2e1b78c4310de441c3c5494b929625d44b090a510e220ac4a583ab0b0e30924bac3ab042e2b8a4b0c8d71297252c4f5897512c225e44c38217224e04744a08afa930f085c56b4941928253624bcc21715f925864ba897912c2252c4f583b5196632bc644497992c20c4489d821712ea47bc56b90a510e220ac2c38c1a92eb085c4a589eb0c0225c457e89738a4a51aa4b8c36f12d70f443978963a04251ba4b0d29b2112337c4b0821715fd25861e891891a6d252e4a584a5122e253e1da8cb29297129448b8d370e2e4c4c1db8c7c926b11ec331869492671d4c0f792330c26182c0f78555069e4b5402887150b761c1c81191eb0efa4ef487c8647125b1a443a2492ba38e1872494c0530911249e28180a490fb106443e48ed86de0de460e48e986de2a4246fd2d509a2408a46ec54128a9235e1d58d0091ab1df4365489d86f2020ca7e878a911723a419e487585ee43441ad85911eca0a441c992de90231f4c1b147cf878a41ba3e6cc11183a0dcc64547c98bd60852372c523010e4a922c3c3790f150bee65882db87aa0beca39410d824a1bf43a24103821a1dc408142379c42449a0d7c04f059905e64089472820704342ff8401046e171c08182db07aa161c804906310ca0ed41db93431256249c4968929215a2ecca3985530ed61cb43958bc30e9606e40bc81ae8b0f0ed43e885c70802260c4c28bcd03c22574a2b83b70f92213c4448c512446322c39a81b90b0e05e60bd817903be08c40af809d02aa4454147944c8b0f17fc2b581fb0ad21bf43a293130d1232ac25686e885b7040c11b85c70bfe06d416d83d50fa240241d5886510e20ed44ba90ad0f6a25e4a39876b0e5a1cac3a581af042e05ec0fc8a3d03be14c497042db820608dc2e3810d08021d4c0f783d50b0e402443283b50ff242b4a3985530ed61ca4396872b0e961b941f982171c060b6c1d146e5a01221c43da81b50bfe25c44b981af02f607e40ef821700f228ec298813e8b0f0f540f78753036a10042c3873507e6449c10b810128720bac8ce4587876a0f546458553116e20ac608840485f753043b54103846e04342ff840106221c5c081900910ca42b417d858707f60eac1ea94730aa6418c3b587290e5a1cac5e8893512661d2c0d781b902f633c22c3c2fb02064024435888f10ca42b411b810d0e2e171c200882728e6154c1db90630e522ed43a293130d1248a45ea42fb82064024435888f10ca42b411b810d0e2e171c20082fb07560f54a39876b0e521d1c3a28689042e1ba437292290a621ac4528860d14350bee081900910d6223c43290ad046e043438b85c72276085ca398553076e1ca43a2868924521ba42988a352626291a103c73514dd040e0868717046e17fc2008103040e0fec6df83ab17c607844ae9457202e1f2442788890b0e05ec0fd856905f6032c20c8a55239e2d0c67d45878e2e1dec65f836b8e6a06e467842fb8bfe07ec2b487cd08321b9c4ad84ad19f5081e20082310802209c1ea87170aba1f3c0bd834305f64c4c10091c903ee07e43bd8bd928ae22241039473116a2274a6f81a929d2370c0af89f0840f33542e387290b0e1d14103868919b21ba4290836b199d0bee20083b705f51f3e20088270e2e0edc17d93130ef61f3a413d40323991f3e2ff8cd517b207844ae94570f92213c44481fb0ad212b48c3477b8e5e154c93c88b7105654bc5d742fb92d62efc8e6922318b5040e11b810d0e2e34f42e38401036a0eac08189bd1382085c52a87cf02f653a480b8827067e215c61382eb05f61cd43a288750ef633cc4768cfa8f9f043411b83d50756040c10b8a55138226f40da87171a7a171c2009017104e215c39a870f0e8a1a243bd8cfb0a521ba44448893215a1f3c404c76b0ba610f23bdc7171d9e1b1c2f487512476191c17582532605040e0da87171a7a171c200913b076e1dec62d82172626292c66a80d50a522024081817b29d201e460e82eb027e23b43d68ccf215a21d44b194729013222c45786e922d651ca081c52901aa0edc1ea87cb087a174c3b58d3311661ecc447813f0dd20a14081477b876e06d438b84010aa622bc45988b70f66223c415952f042e040c0bd94e900f2095c9898c39146214a49524103842e40dc3e58717038a100412b8a31101203542949015236e17f421e813f0dd2040c082840f0832107c04881e300f21a2483c879713ca1dea404c717262630e216dc289071e47b416d4237880208dc11745018fa60d8211bc2370a024c1428082370bfe16bc3e8900910ca219c85690370756272420783d528e61dac1da872d0e561d2c4ba8808846f07bc08687530a02) (ReplayFast.packedGroup 6 0x31c12b87350c0615542e0860f0526070c517927f02de14020e1c3b70ee20f5c0e183ab24d230a41bc896683870a4c98d805113661cd430185550b82183c17b939725ba08f40e187dd116e140477582fb8e8e30220e1c8c30e6a155445287e9079e1a54822864708f6070c17d8878879f48ec33e81a91ed242f21dbc3b725820f3a1eec96106ca42a21dbc3b7079f1dc492a43b793661cd42aa85c10c1e1dc438e894d0526066c1ea939724220bdc9cf8d330e8e3bac28042fba152128212bc0f90206031c12b82fb07ba180c8968771262d0bee3b88603225a495212bc0f904ae1dc40f083dd275a2b6c1eb8789183d095e07c8771018e2f6c4b88a9c820703e43b88103018e03e412b8bf905f6340c0f081b90e6a4a6c17b836104c2089452091e52812517a17dcbf915fe0f544b383791881095e06381030802337c69887dd0e5e531a07cd4ef018e040c07c825705f60f3c38c84b5076a0d3c38a83ab03c216ec39a8745037217ec96a80510c161554200877b07ae312c1db8747207e1d947678c9123d64544292847b07f638323bdc40108c6494a342c47b102512d638c83b507562f1423183b717650f3e17d80f90e320ed41e787d108c716ec30587150e6a1d143f4940325aa104c1a788e52626408c81e8691201d0f3e1db8c5085f70bec34280f917950bee07c894e84af031ca77810301f2095c17d83cf075612d423188de896b07842fd92d508321c5430583d71896173c23183b7076a1d4c6229313190e1d9429286b10c3a4c0425a4463a55a07844ae43cfa6860f3c3a985fb0e2a182c1e883b5076e1d945d986c7179214944048ba0879f0ed45e142fb8f1a07843e683b5079e322a12bc0f9129e17ec48b8bcb0a4a1874432812b2022344a07ccd3d0e2e118c2fd82570e6a208c2aa85bb0c160d3c96a92c1114a03e43f4817b03361dec41383ab228a231417d48278bf60eac5d28a9506f216cc55b90ff011206a423d8bde8ef71c5c17b877b18fd208e23182570e2e1c642e388a50d12245c2fd8525279a187212bc4631046209c1eb81e10bf6312c3a3914523e60d3c0cd8abb0b7603e496a860b0e2e10041db82571d9e448c8f593bd0d7a212c56788d90e0e403c42bd0f91259212e1ae83d728b631c42928aa8904f0d3c0bd8abb0e2e0f541d5884b11d22a543a9882690972a4c5d190a506f24442413c5fb080223a454783b718e2095c4148ecf21c2297c54c482388c617ec48b868517ae2eb429283d11013212c638468587ae17ec48b85250c3a219409590ad18d9118e231868525821c623c4c379222d1dee38b82f720464c4c19e86bd23d608f434891da8e331004117468588c610041d58d01104e08ba231c6850e320f5c0f08abb08c61dec23183cf15b11dee0f081ab222d1c663bd8bd88d0b2fdc9118cdc88c723b45564365832e10c217dc61d11ce14949e28ade818f0bec3b880c686a70f4462a40c785f6086c08180c705f60d4c1b286850e6a0704828843f0b824bf41d5926926321c7498d88a508321a242358cf5010a14bc16f84628d0b49a41ea83ab0d0a33021b2c103018e0bec681835384360d4c3c489b30c0615542e0840110121cd40e083f3224e0d9411b905114e20e6c038927f0e3241143db812724d6003c12e82eb0ce920269028971262d1e2684487890e3a0a4c0bd880912e2227460f480987aa2934342c72f06de258a1a9c21b15fe0d4c844929a85f7031c081896b29de0bec2fd89830b8e202438a8abb0756208c34283b519061cd43a28531245e1a249e64685869e05ec1d592d508321c542fd83b5076e311c298922f10ca219c85691b71d1a1a14648482395760ed451e480993060bec4048a408d0b1d1c76742fb8fa227d434288d705f6215a342c98911ae0eac34281ad06de0d3c0bd83d1158231542028cf30ba6208ca3387cb087a33ea4c4c3ab14a9261e83b835e930b16ec38e94f292d7031c309810303de53bc3a989830b8e06d44b589850aaa182c38a834f25aa1e2c0bd8419046e261c2fd83b5204628ec2688531245e477464349878f160ed4645423783de184c11b498592d6260c52089851013245c2938bbb10ca219c43890ad0f961ed40da83d5265620224c2c3b523dd25ae4c181b50b8e1d4c0f7861312d61554084860b0e2a0d3c96a81972466408c9de84d10efa47ac87c847b0e8925ae4c181b5148225ac48b8bbb10ca219c43890ad0f961ed474685d3087a245c293932a92d725ac1b68c3e9307100411941cf81060de40e74979a16a31a211bc735046d25d61c989618aaa10bc304894ba08a52f2499c73321f241148bd492b8a1a24ac92d442d885a15da063c21f018d128e38e90430fd222921a9c97119bd031e081894b018e0d4c25148df876a320a1a9c8df06a60eac1da82171589237e96a841306a62aec17d92f915760d4c1e883ab21b62a8a342cabb2511128e4a58353042e49a21a9c5bb0aaa184c0f783530ea604243058715069e4b542f980510f16085c93e927f27e205bc1da83b7226a408c5588291277a13047a290f9216210e21a9c217094617ec902908907aa2b6c1a98aae8947085c58040c78206252c20080c707560ed42518685214a334c438882b11be0f5420283791819237e8528871105607142dd80f905f60f54202837918291a160e285bb094603e41d587d105f6)) (q (ReplayFast.packedGroup 6 0x258e016896291bb170c46e4c45a2e22a82570c07b15c1310655d900092d713544b54237838208da499c5971265207e209881e987f007c7cb47bb86221eea495c5f91255220e2ce8dac82bb100c0ae42a98552220a250c733094130f61f39354894716ec25147918a5e1e42061c59b0185309e15f8ecc983b1b1416640f98aaa1c3c07c4c118ee6304260dc5191fe50f3e0e083cf224d304660d821d17f2429443290ad1822429443290ad0aa6307c852886b111e14c43748865215a154c43887b501064a543468f3b254a336c66881011839306e844821d0e6a309c8528c1b10ca21ac856888f18ae295c29886e90d121d142e18cf50d1a30a2613cae718ca2812612d133291106fe97f8269037e464a60ed02b19ad306e37e871d024a01ea608c55314992fe62fd8adb17e6281242ac5c510a92fde5fb852b19c5115e2a8818109e6216422b81ca97ef14642928ce7180e33925f8c3b119c52efe9478bbe97db125c29b93a924c62ae21aec3d706b92f9e8bb8c4e93b745e4573491d923a031c4ed4b639996031c5b14be3837241ba58bcbef018e2c5a1aec82106ba04ac85685cd0b9638c25efd45120112f660638ced15e642248528a2519992f5e8f98b1897ab01ec5e8cc6b20112efe5758bbf15d1245648a823097973c6c7e085651fa92f262d58eb0978b090490e88729787187429292c896370224295868d16352f062aa85bb0fa52efe6498619140614646038aec976b1c742dd88a48e171c2c8cf4bb3864e1d1243ec46710fa072a5d7c52d0a4e341a216c5b908592eb66639259174b331c0858a44933b04c46bf48558372065404f81de908721542e88842805f00bc4ce4ba38e9a2dca525c55d018e06045254ba183b252b25cfc73503720d820f4c1e916cd2c565cb80c71a392c3e5f880c716312c2e3468a7695ff1a347214afd989e331257dc76b0eda1d343978cc095cb1ccc36b4ae38d122292570cbed018e2c52511c0c71615284652780c71421281e51180c7140d2b665f380c7161d285652c80c714292b5e55c84dc95a7481c2794acf95ba313c568488d87622b7216fc68d05be2232565c1e117b920269778808958b10a4a7f44fb8a3a522a096c4fb02592b0e09b8e9a95832b0474f81371e0500c6018828308be356c33c4ac1826a04c476f4ab78a4a296a55ac6a3057219ac80342e383260b8a493c20d045d1c2601987088a8f25542a3491b924e246a0a0c14129612ace6aa86fb201d1e8669287a0924f031c4ec4417882a105c4934ab18d462ac4259424d88fe011c34a824d256a11ea558c753052d2ab62cc81de9553199403ac0751b611c0615b8dda80eb19f416780750e0109b6316862f1b4a09b2550c00d2a412a6614f8298952b055492e4a9381760adc9104a9188aa1532448c06711212a3e022934694df0a7c07a467f8f0e1c8c8e444a9a3ee1b6c254918f0cfd29562dd85c30f7d294e2ee909494a317748d74a4b8fda2b1a523c5df23b128ee0da82148e0301cc3804a358a964d142a64a2f8b8602aa353c6770db61b5c70386a7231641fa33fc67f0a0527d64e7909084d709a413580171c4d27be2aa8c3c93cf07740eb85a693cb1aa482692ef053902a600b800f0151273e30991fe939345b410a49c7808a4152072c04b00a61382070c0e1000603924e1c02d011d270605380ab0b8e4e024dfc455087126760e3818885470a8c4ce49bd8d3a0ad425982970ea6381c36549bb85621aa480349a381660aa407149a18d52266a4cec0372171266e1599214932b00c4986867880df01bc6ce49898cd60afc6bc4975816204cc4ba49838cee31824bac459095a193c06e496b8cd246ca4b3c6c9298a4e324b1c0b10262036a4b0cccb04c630ca4aec4f92099253e68a8d1f083634321e3c3c716ce0f645ac494d87aa25321e3c3c7079a2d5a3d0cd271a52148469641138f42044a4a6c3e116cd24b6939909c8c7f18c431f86ca8d571aac3ac48ed818e180468b48e9853e408c3b28fdb1e8523960ce947726c1237e14f82e891b3375c3e947db87d61f6c52448d787d604449b448cb8d6e2be2462c173252d034e06380d301b2296a461d27f24fa06f4538489d8e5e154c407836883630fa40d8484b892e530a3bdd0450ef5209e2aa89749047485c65c47378e6e0c0c70140f9900216e49cd80f8901321e485847e1814a04744cc47d1831e0be48ac47cda3d60b323dbcad308362b523c6c5ff0c0227aa3c4c41909e503e66aa80f88ef748c41d14257892e095c8d347558a1a232a39cd10b24e1195e32b87e08e3318346d7471181e23722384c64f13cd054e0a9925e8d070ccc75c4679806235f227bc4b11b5513ce2ff89c886cb16f41b2435186ea0d4225ad3c326d5128631c8a5288f718b433c43dd8b3e13ca109c61104250f3e1f68682876f1d5438843b585fa45621d5c5430c06155424b84fb271207c455c93b321510a4e1ba81c884af184439c93fc8387146c2b8410389ee169a07cd00f2245031e07c80c70206095c1db81c305261c2438a92c1076a4c641d5822514850eae1eb8735037241443078fd928064b04a9e933919621edc22785c10c1e0f72149c2570e6a040c07c81c30372414430185550b82183c98d87450fd211aca6e41c3818e03e40818257076e070c38e871507ae0ed4902896706f2304a0e1c10301f2) (q (ReplayFast.packedGroup 6 0x184c7ec80c708c250a40f381b50bf618543c2817b032a07ec79190d50196371c2a684ef0fa619f42ec85e9065113be175836306c2084419986a72a621ce45158c2f09de30aa3c2c5c7114a1f44a0187350c263f6454f834306d61e140228983042200a44e08a351c3d25ce23094e691df305c66186170a561a349e6488d842e0212413c7332285118610c808485ab0ee44434085810a0b5430a823285b342b444640858ee6021207cc0831e750216230882701f202144778461214a21a487d817f034e0ee40c585b3242e21ac44788650ff2307c1f781c1224e1cd4080836304c20b62477d0a510d6223c43887b510ca42b42fd85310dd2154c3448c8d224e04040e1931d02723cec6588ca7244e32b2413c08505aa1184852886921f616cc07c8a43242e293489381c107de1cd41b18827148605fc0d08a3325ca0ddc795489b851e3b42413c3ef1135208e39a857085b314c416c879f0dce0a24206920e810b208c298882708c24294435888f10ca42b447786e90d120ebc852886921f616cc90b8cc10382184c39a8363010a2f0403d4085875e429443490fb0b66485c660873502fe17ec09286fd0e8a170c67a808507be3d62477c3c507e22bea413c82301f2209c230489b83821cd43098570904f2e3464b482388c2429443290ad05aa03e441183af14ad208e62b8a3c8e6f155469f44618ee6118416a8bf888c311841f781ef0c260704893873502021cdca668363113623bc41185bb104e04e457c482380f616ac2fd8823030e11848048867206e15a420c886b111e21c43da88510dfa03e40d0889b0e6a0fbc0e08363224e040416a8531072e04f437489c70d12117483c8af491370b54502482381f22b322b8cbc106c51186230877315cd11861d780f90ee62b3220fc16109090b5623082d5214a21a487d8865215a16cc10e80f9018e31cc20f93fb02fe485c6668753018e07bc8528867206e20ec30985fb0ae2331c08e8823113633144b98cc90c1641c438a92d5204612449c34973818e13cc2fe8419198614ec81384470b861a9c242489b8c1a2cdc2ca911e904714ac2928cc3205633122b8d0a510d6223c43290ad108e031c28c8ef7288a04041e286e923261a242c985a5021a319c664441fa14a21a487d85b3018e208c20f446181f2087416a94e7038242944328461224e0fcc0808151029e047477b80c70db632740bf85711e6606842dd87150c1649fc5384571818e14949ff8d1128ce068478e446181f2087416a94e7214a219485680c7111a031c1d78bf703824294435888f10d22edc43290ad108e16cc07c86130e6a15c467383b9110e4f54672889b19d24b544f790b1083210fc67184610d1a308244dc3af02fe429443390370bf6031c27983df0bfa10647ac8ce300f254022b8c735038217ec2b88101288a0f14373901b042a1ac42ef85f1130e1d92446cc57191d0b56063821d0bf60b5444d8ad10aa622d4870861715d22bcca33897315d50b56063821d0bf622344c68add224e040408e82d515d926360e080c70bf6315c39a88b521c22efc30b85ab15d22bbca3390b115d61604576488d843a539a20fd0a510ca42b42a98c5719050b5628c857083cb031c57941e3818e3482082c0c71a2d03e607c888d135a0b546088abf2276429443290ad07020a7c188878b0e2e4c4c2a990a510ce40dc3e580c7131a26445228cc9198a0604279843d0272107c1de81e503c604148d84abf81f20b5444689ad214a21948568c110e2e4c4c2a987170f1644ec852886b111e219c81b87cb10ca031c6648cc5030213cc29291d319861b9c35884b1204653d42ed85d3157e4e546634acf948a13ec66349ad9822031c5798bf101f11a160a4823281f3304407c868518e6031c67c8cb88f9b42043e6468581f2223438b8c110bf6031c3428bbf0c2e16ac5e18aee8d0b21948568ace81f322346088613018e070439a932d0d0a03e456e8ce9214a0494434886b176e43ec4478c21135a1c5c58d8ce30b86229434486930d221ba46aa895117411a1639a8555069e4b545da819b0cc61a1207cc1c10e6a4cb463981c105aa304430985fb018e238c62b88b521c22efc30b85ab15d203e45774bd981e230725dfc617177d1f863f088c897431494672489b8bf6031c44d8ad0911b185460887788c57031c5d042d5988e429443290ad111a2f6489d8c11018e314462390a510ca42b42a980c71822311c852886921f62edc433903710ca42b44468bd90f161d4c89d83110c2a26344c88cc9024a13cc58d8659198608cc16a83c50eda1dac395872d0e9618aa16ac2e503de06fc1d182d523ee2afa16ac6db198e3eec7c082d51ded31462a98c16988f2f644468bf1a27630442fd80c715a21e2c44dcaef0b56154c1f3872f116a42cc870852b177d223644680c71822221c2fd8c47076232e4610889b149e2fdca35488d97b2031c608888717e20f1444683b1214a21944358717215a223c3b5874718aa14c46284c55a66a1b9c9f08ce4911b031c4464bf198220b940e08bd9018e221c3098c470762031c61087170e6a0d8c5e090a519d221a40928181176e43ec58d8bf10b8622943e982cf2562362a628cbf7149d311e063888d110d2f660638c11110e0ec45ec4ba1876233b23e2c527254916b62de8ba0882f16b43e2415d862e05720ddc4170375) (ReplayFast.packedGroup 6 0x1d141e287290ed90b3e2308191018e02b404282d912e60b542fd8bf3198a44ec64d8187059d0b6616a84610bf6031c387819105aa02b42fd900910ca211c0e18461018e344406a8527025e17ec30a85490db63b7c5f98abd175a49ac8934191821202b40f78461010a031c25289172012219485689730ea618344a28191111a154ca0341918bf60b540e184a5122e25cc306812f015a118404280c717e6331c89d898d030e3272084c0ad03de02140da84610c2617ec063857505b20c9c2aa85bd08a62ebc30e8867107625cc3a981090c1641c4248849d093e1e1406a84ef096e1c7c38684190ae606440cb92330c8e00a4946844d072616b403b4785864e0214056857505b2114c06384610bf62fcc2b88cc48acf1c5427744538aaa125c98f8972888b2fcc6624327818e118405680850aea17ec5e4861b10ca42b42299127107e0c9c2b386151e5a21ac447878527f611143c986fd0fc120fe2a98cc88f27061c8e947858aea02b40428327018e17ec2308453224e159c30a8f2d12e606d48c983c51792186c435888f10ce20ec43290ad0e2e1f8406a90b30ed61cbc2e787931991159e5f98cc288a711842ba80ad010a0b6419381010ace17ec0638bc90c3621c43da86151e5a114c097854d0e7225cc435888f0f0a1eec22286fd0fc2474c3728187181d1f862e38bf30dd22b8c66247bb827227aa222c0c7088a248c0c38c9a8f0b07bc3a992330e2e4744100928c8e7318ec32086d72215159e06381391a0d0c9e06384610aea0b64056808512e61ce425289170bf62f240da8327224e464c1e290b30e5e23ba193c75303de183488f855b092e0c9c4a285fb0c36219c81b8085036a1184080845326261b1c37e84450ace1064919817b09c24a3402081de8e73185479644538bf6031c91a888685b302b42ba8461025e031c16c87390ea617ec30e8865108e07bc30986150a96114c83884910f0a274492889ca8f0b02b40f787390ea6184c838860b0bf6187443380a5010a06d423080c70db64b541a7841902f601440c881d9236e3a3c3c281c31a211e1624d842f098600a44998ac100e227ba229c6150aea04bc2a58461018e0b640568085036a184c36d8e1f0b8e1e1439a83f308a51e1623080c7179215d409782d9015a02140da85fb0f0a04045d291930e5e0f144c14785818e17ec30e8865025e2fcc567457585aa25cc30580ad0ea602142de855508c2031c10b8a59046e1e1452242d588c2021406382d5042e231a277c5bd0aea47140bd8419234502b60568461018e25cc27787e119d24b5438a834f083205ec3dd8ce3177a53b467247bb815a118406389730fc233a4042871509de17ec514886510d642b444787ba8fc313bc04280ad08c2031c804886510ce21ac8569037111e1f84647818724721bf43ddc5c70a621eea3f0c4ef201202140568461018e25cc298886b111e219485685c70e2e1eee2a986e915c632e216ac83f12e6118404285fb018e13bc0f787530f76085c3f08a41147e16ac0c382d5111a0b3c522872f07ce07ec85942cf8b8e06d4893873507e60d8c09088510dfa0b3c3a2488d888e1834299902b223e048408f855b0052027c56242d5830e021410b8461142a474c042821708c2031c52d818710a21bf498982d48f7725cc277883f111a031c2308a5d14821eec52d850d18a62ff4a9f8a448f77031c2308a5d148228fc0c380850bf618344c68a450e5e1eea4c6c7530b8e449c11b8c810db636624c3cc250aa5260e9ff90b289df0214056846109dd20fe0568461010a031c10b8a4f28464224a9d8a448f7716ac30a8c5d0a32040485983c52a191e162fd8a250c2d1ce623085fb018e070c68e470f838634622b8c1b50c261cd41f9857089df085c5084195a112264c8e881b50202048408f8029032a53a403c809f2756330a0e1c10b038512060cc933e88e71bf40bd87bb03bd0d5e0cc871d28ca55048ab4329818e298a16cd425285507ee2988ab6815b2234056838108c2031c1d78a3f19260b6443240ad911a25cc042835703f60e0423080c707ee11cc0bd8195031e076486a871701862aec2e3861305d602b43a290790b2e168420c9371091a202c285916f186102b62e386930d221cf405640c384863122056c1b50c264cdc6aa8ecf211e02b42ec8559065102b60da8613266e120405690c30b4e52cc4398bc524d607b41648763018511ce38b80850b8e0e040da861329d20cfca0b843d0c2602140da85c707021c5c19f9417104e53a404f807906864cfc23083f70bf6031c3a285a10e620c3c013901b02024354129900f1aaa1d94767929d090a142c30e886510e242b43da8785107e2bf221ec73d20150d5e0fd80850b8e11840da86130c2a3f6439a940310aa25cc38b870f114a1a4c34882eb1aaa25441ab90d5201e286c2ec836b066614021b5ccb505990d5e2e38717114a1a4ca018fd90d2235543878a9f06860cfc1b584731b1a0d5c80785d9143507ee042838108c206d430985fb018e50a430e886510ce42b43e5903709de25cc55d871717921e140fd817b0e7107ee0f385fb018e07ec86a80cb087a2bf448b91bd239d1e166278a448e73171ca748343067e01140538019061e1564398938089df185423085fb018e50a430e886510ce1de43e58847010a171c38b88a50e1e1f4496094030e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec86244b7896e2e72280cb9d151a2dcc3228b1889732b6c9118a9c85f3341425c8b00837b156c0de82f90a011dee03d85f702722dcc8f9870c835f239407681ae8e3f3c84190832306263c2a341ce75063239222bac5e90bc648ec6aa40f78ee603da277cc57168d12861f583771f5111862de8787250a4d1ca9241b18b9606c2229c5331095113e18e8f9e87df38548fc43e9991a40745e743cf96aa042465b43b7925a0a721c8ca6d060e0e5a16ccb4507d22c1a113c34302e60cf20dfc1bf0b46113c43941bfa05e14242f789c881ef1ddc07b8a33165e310c0428af7176103de3bb80f7037e0fc40e0822708c2184c411807b076e29cc1e78181010610341f881c10e6a0d8c53882190c260e446a082d91c7a1f4c34187431c8e0a0473643cf88c2086458043b78c260fc40e0882300f61cd41b1846104320f3c8938b01034241a45398181094210340418a2f1c7909462e18826837f089c07b81bf08c208645808ce10aea21bc4078afa837f089c07b846104320fbc0df8b011e7e338207bc22d044e03dc128877b0e6a06e41f6836304c229cc5fd81e107d6041c3fd94e084a303dc1138a7317f61c7c67040f7845a171c1138139032a094407b81b907da104422288230bae1c0c2068dd681ef08b420682270272065420582510aaa171c1db84ef1bae03dc2198807085e0d94304873f21d654945de81d310250e460348391138e08d48778e56844f1ddc11342d9881a3992113c22708a608b450f82d9151a03e45c68101224e2dca16cc22d07e2070450f873506c62a2c041878505b22dc23c2c3f103821cd41b1912721124b945a9840d06ee3eca16cc3e1081a0b645178e6688a7089c206821916321cd42e381b907d6102c1b182d99bbe37743e9419387da10440c982f705b2222c03d422788a608841138b65143e2a344068b1888a71e142298b9c8f0b086450f8b1916ca041c39c477b94e634145fd81e71ba51ce61f3898688a72a342d984528e4b49643ff82dc8e3f0f9ca2e8a368e1f0fac3e0443d887a5372386cbfb032a2c62313c1390c4d1bb629881248c4f34141d78cb68aeb34141ec8ce08ae7154c5a245678bf63d62279c4c718b113be0f9801f113512de58c8b65203a2a3224fc3eb2795114e5b28a1f21ba2a32219cbab0dd90d6e011835a876f16f422b845286b7005c007801f076d03de1ad80f708650e5693f90a124f90d6e936839481ef182488d927b25b20a3c00880f706d6199c1ad44578f0e533c9a3857300224b6488d44338b7a182488d84330aee065c7ff935106d510ce22b8433009a0d6a22bc0f706d619a41ad44538b7a1e1ca9285772236065c7148ffe8247048c4cc44458822208c39a85d70bc617943a2836307461fa44fd441186064dba0cdc1990b7a1c741a1819b067d09460cc871d225a0d0c19f840b081a094493d43b7a7864d2a1adc2c5059a0a4436443278b6606ac87e8e8684cf26640a8873884a30a441cc82ff0e3a030c2dd833304a2094c15b94370aee1f3420988570ef5066e199951283270bdc1ad92a721a20a4414782f7076e0b6419d833d0336064c392826685b343441478d5727860944129887910e906b61f682f706b6355c2aa871d176a2aa419e4139810a06b45f2813919fa17ec16ac525128d072e2d9852b039506b662681ac8397022443e41ad810a04e45fa85fb0a4a2f8209cc13915ee06542fd8139189a06b452b89c5279e072c67a41ad835a04e2167c5bb118504e60428be5032a182404282cf225a04e20becdd711b23e240be42cf810a31cc54e41cba8a2185a0d6cc4d13b506563b98108824b4f3430d4109835a01ec2fd8109030e16ac02e861b10d6223c42886fd010a14c40978615024a1ba439a86890e8a171c116410980ba01ec2d585fb0212186c0429463179d042603d85ab00ba042404285fb03960492084c195222606b408441cba8c6186a0d6c07b104a01720cac615010a0174097822c824b2fcc5ed410980f616ac2fd861b10ca42b40428c5717c9017603d8bdf010a042403d8bdf0ee601ec02e8223081a02140d08a9d179e06041ef8f14821b2ad46c1902306722a7a02ec05d00f62f7c04281098ee6289a02ec05d17be01ea02ec22302120434188807b010a065416790a510ce40dc279886921f606042d581ad039600cc63181250cb221942a8872f08ae216402e808f0f2e1e64418884508421bfc3138c5308210b3e3b98bda832b1dcc54e410d80f616ac04285fb05ee0fb45f187730c36219c81b888b153a0fb417b8f651aae1cd485e91f5155204320c8c19f067504e61d78bce821301ec5ea877317be02145f240ad855e1b9a042c139010a04242e280ad08c217ec063819112e606543058753025e1554a338237088906560428bbb0a4e03542b38866832304e404281090b8a02b423085fb018e25cc0c884a50c161d4c2aa8217046e07eca358a448323031ca33821714b504e605682d5032204e448b8bbb10ca42b423080c70f7654fc41f4139832a0b541678527201221ac44788710f6a219c81b85ab032204bc04281090b8a02b423085fb0c2a031c5f986e90d1204e4952810100f2449c8df8c850832061c2b4419585aa0b3c293900910d6223c43887b510ca42b416c80ad12e61d4c04281090b8a07bc23085fb018e1c5c91981b517e61ba40ca86892326) (ReplayFast.packedGroup 6 0x85c53c42e98b66187c43290ad0ed61db43a6872f03162cd489d8b3285ab0b5416d818b157612e4a28920285b7221c59881c311f623e41748b3305b62c1449b8b3d06a216a42d585b109722ce439a85b3101214ec2238a79013a466a1a8d4510c3d0b6e0e183510afa187c1d38865166a211c85691270202047416d8b3c86a3070c10b8a790b66187c43290ad28e50ba659881c30e5e0d4453c82e9042e2c12174cb310e5e39841b48952838713b428d8b05073e2ce450588a9168202b4443945910ca42b40e182e907aa315c3b58b350e8e07bc89383f3023e3eec36983a28a370e7c59c8a0b11522d04a319458873f282c1cf88650a364cf4582451b91522d0450581c3088e146c3088675036a27bc25c85ab0bae32a459945d78b8622a45a085d7073e21c43da886b111e070c33a851b088e18440da85a714161764298944b05d2379443290ad1bde497c8938c57166919d645482330baf22a45a08a0b015a2ccc1cf8865025647e4582821914f216cc654451b8e6a13b65998a25073f22a45a08a0b0a62480ca2c8bbb0972062c59c94671675070e59e8a0b038629e44548b41235213b2101cc09073e080a276c5d71609070e28e810b0a362d040e1948b0f5a222433a88db0ece466459c88b30926212459d86050a7e13b233ac10b0a362d0433a8b050386160c6e083d50442221a28dc51b0b66522c8a641c38b9622a40e18b408ceb46a4313c8a91681175eaa58a0b11522d04280c51b07aa070c2e585c91b82160c8cc44b980f6221c0638b3e896f1adc2194457837224520d6cc0d035a031c46044339a2a031c5c743f1818e2e2a1f6c0c716d20e9c5a543e38c164e121c9c9d9010a2432167c97d018e23f2143c957018e23d2136c2412461091665083af19d5072e074849b1acd06f65d380c7160506b659183a71641066e7e781979f921b847e9419182ca28e2086c197069d04261f58b0c81f30a9478985651f2102b63b9861503220434056877b03820fc439a8a7106c6087403d8139151a402443887b510d21fbc5978a1f010603dc0c5861316e6042429880f9027e040406582150bbe17ac2f8840d04c20c440cd824520e644dc19989c7050e38f47398e690d1a278a0cdc18b28f60a6c33a4191821a01ec2fb80ad02722dcc10c8bd6821b02b409c8b73021a4b045468b2f0b761c745da86890322287c10e8b1923e606ac1f193150bea17e4a1d883d21c62e440e58427171106469608b8d151904365b980f7031604261d68b54815b1dcc056821d021210cc07b818b021a1cd41f680f705ee47d486890bd1aae06b4136885b037a096c0c8410d87720b3a084c223015b03dc30a80ad0eae042411683ed05ee3d949158d57217a43448fa8abb037201ec1c985ab0bee40244339037021a222a084c0ad01ee1d5c30a822d01ee02b43ab83ed21a242f49d182f7224a4d5c89585090336042403d8a1f172e17dc0e140ad8ee6115c50f80f703160fb430a8531015a2a34802886510e221ac3da888f045a449c080879f1dee51c4a5080cb172e2e245c894130a665034254927a815b287c29880f70316086458c933d020e1eb444480ad027512861528f8e88af1dcc07b818b08ae17ec0428a4324962f3a22bc3b903150dfea3d837f1e85107e20f848a888b46ac7a14411a56e376c95c42f981ee0b9a170c5b30b622a0a16acc2314f10b3e0428457159908a61f083e716ad03de3b980f6835f1d7c19e417d8c12549207bc0f7043a05f20c9c1e12372493a0bec17d01ee08a4250822305f205f425080f70452088c5fd89ff1602064c0be80f7044608a45808bfb094232dc0bf83eb1e4a15f4a948377188505f62508109027205f407b8229133e088c16a90a510ca42b422281af035a154c5ed41af82fa11145fa85250942042407b82230452267c09c82d5214a21ac447886921f616cc5e7817f242e2f6c8c680f7044615749718bcf035e0b842088bb1059a0ddca678f14835f0fb42dd80f705c20b3c2ee81af0aee1e1c1cb4445894203dc111822902fa267c8bc82d595f20b5454e44118b760fb4a6680f7044603b4073815502b621e4538844510460c0439f85d70b360674a69916682fb03dc11482230942104417c8411094205f407b82290446099c5fd8b0103270fac92787dd116e1f5481b81ab2976154c79285cb19c215f40c94411894205f407b822302720424a7c81ad02f612e42d98411255a189a250c0f704522e7407b822308672c646118a8c882345e45ed4395925e4f6a0d4c92f109d05f607b822304521404250870d085e182407b8223132e16ec2aa82e101e24d9411483950e6a0fb420882cf0e060b345ec86b10f0a05f45808bfb196e310c69581e102fe0fac1bb91c282fb03dc11182e10866115c0be9179176105f60be81a925b5115e8bc8bce886717ec557932115e90e5607b8229072a310c5fd8cb7113a33821cac4a10e1a03dc11184b9214a2194095839505a6493c5d8439581ee0b8407893650446102c2dd8555072a1cfc22b8433100d0e562178609132e16ec2aa90ed1b9649f41ca878702de178c7c49044894303dc11182e1045212dc1f68b5516322a342508b2e8f0b109c46e470d80f603dc11482230f0a042458083cf27ea1c323c2c07b0f0a40245ce478590ca24bc38642f985f22fea313cc631761140631385008c8b)) (q (ReplayFast.packedGroup 6 0x23cea51818a91e30a7c8fb48ef853e48fa472c29f22f91eee3dd818a84bf0a7c12f48e3853e4de2259c29f0965237614f924c91b70a7c6c648d9853e3742468c29f231d1b4e14f86d291930a7c8f048c7853e4c92461c29f2645230614f9240917b0a7c90c48a9853e43c244ec29f21b10e1e14f83868adb0a7c2b64795853e1e521dfc3bf0315226e14f906687170a7c1c5488d853e412a367c6cf03151afe35f818a8d7b1af40c542c38586062a15fc2bf03150ade15b818a857b0af40c542c18582062a15dc2bb031503ce079818a85730ae40c542b18562062a15ac2b503150ace159818a85230a440c5488b853e405a075c0eb0315096614f825884b70a7c12d42e5853e0b92173c29f05cd0a5614f82948da30a7c36840fd853e03f2166c2cd03151b0e361818a84ab09540c5425384a6062a162c2c503151b2e14f86ca81cf039c0c540ed81da062a147c28f0315221e767818a8d8f1b1c0c54883a06e2b4a078c0f1031515de07b818b0aee197243ec7f10e8921e600082a11b3d21d647480bb039d21ce0ab907c90b7181c3b248599c560a9472d4857854e3e3a13fc27f1f991976216807a81f303e4921442d97960abc4f840f981f227c213fc2a71f2902461f58bcc80bb03dc0c58f4328f602ec097909f070e03f4015804d0286056c04893311c8e3d44827845b19562d34652805d085a1c54656409181ee062c42b93311e363bcc7e38e6f0cba016422d8fb1038e09fc6fc809090af03dc156818a90971aa4323483f8e6a1e5c1b145758762341200ac0150ae909b600a826c837f00540df4831802a4d4a413c0152519209600a8bc4904700545f64813802a2aca407c01513e9203600a89ce901300544a54257802a095a1d5c0150755043e00a810e8d8b005436247ff802a26123fdc01515711fc600a90f88fdf005444147e9802a1fc23f0c01522d912d600a84b487bb00541ee47d3802a476a3e6c01529651f0600a89508f7700549b9479f802a4d8a3cbc01510f11e1600a91048ef700548d34767802a4b323abc01521511c6e00a8d548e1b00546a84703802a21ca36cc01520311b3e00a900e8c8f00543234029802a00a233acb25279e2c9a320c23f21d10a6614c82ad055e3aaa31ecf53055a3f322ebcfb10bae3f3231dcfcd055e3b1231ac01515ad18ce1538f908c4f3f1c1538f928baf09ec7bf45a981ee11140c5459f833a068402891c48b3b3ed41968f4a8abb1b4c068455797d2031c588451b88aa1a52276c0150b3e166403690a920b200a220ad3ff1a1a145468d4413802a169c4e7820f20691026a148f2d14c1101e0b48806875b171c3a243278b2e167486542cf9bc231d46c542c79e920aac75d42999ede0aac76e42938d6e335a145c0f71bb5094607b87730d9d090e53582430a321474534424394d6299c2988d2c804f00541288d50804b010c9fc4013804e004c4ef8013004e00944c7828b0486275448685ab010a4ab449d4243804e004c4be823d04861c545364025804e004c145861528062434042822e8043031c483401385320a4c063828b0c2a009c01280130042006c47882c711fe500c11742c787ae0d7463882868527031c1208243058e0a4c48342c7804e0e9c167429383de44d2145c02705260a2c3b889de85270a4c1454299818e247a149c0c70ee2247a145c0271235099e120823d26ca49140c541cf858e3d0c0c5402781ee062c13380270482090c0e7839d075a27120e7c02701ee062c3218241047a18d40e74027804e099c20480f70316090411e8f43047a090c14540278482090c1ce826701ee062c01383b9120d009e013826685171d7c536426781ee062c13389770c86090431e86d705160f847ce426781ee062c3218241047a18d43b981cf8d96101c7a141c9a626062a0cfc5dd24c9060e00a82412439048e94c8c05009612e207ac37b26ea1be43b240a58ee61dc465080c716a5009e07b83ad0315008e2068f42802b099c07a8123002a238c06388d0803b060c149401581ea048c00a85c10465005607a819f014a072414c8027003a005401189190b5e243c209832710d221c487d882b082a23cc0d581cf11ed105690d8c691205104e07a819f014a07243b88920853315744f941c982f6104c063818102fe275c4b6897e833f22f406388c8814b03d409180a508260054013863b0c6600740518299121e23dc1bc8083039243ec434832713664e4c0cf89130d2a2bfa193c91d23ce16cc29886188533007400a8123014603d4063895901060a6448e91e7010a0c9c49f429981ea048c0528413002a009c4d99393033e273471f852f25ea14d472040f581ea18cc07b801504b503d632080f70c661dcc36580f7002a008c07a82988247171c05286111fb200542ab8027082a008c00e8123036a086c10c85a7123a1ca404288ff121e0f4436c89f285331904011829901a112e675282c98592062a1cfd4a70c390b2e6748ce308363392068c2cb01a2062a1b4c4990efa13621a8c3eb07aa2f72174c71b047e0d0a0e1c5ab0bee186c438882b03850b6e2d585f712f2186a16ac3790b5617dc8e0861a83870f7c202418b8316031c63c88868317480444383d518f2189c16a88870316149429581c316762ce4582946720c612e20e1c1c30a3214942958b3d1676301c59c42d583860b6c16a8b0505d2) (ReplayFast.packedGroup 6 0x30c00942578c22095a474c8e911e5204e36188129267156c49948ff818623fa101c11104050b36a3d82cc945334240638b82944f00041538dea9203240444d4a259712031c6874a0b80ee00a24a3c0bd128d27fe73f82a71cb91aae1cd86aa93ef367c1568dea921701940c1439187220bcc4858e3492030bdc895463593ee3f1a1c8c63512010c165558391060a29b24fdce6f055a391a4fbc2ad1ea1247648e82b893eb1b1c26e4629810a2c8a177d0850f8e0bbc17880090c520a324f9c757074927c647885f293b734e469d85f293af350c6a085f293ab379c6f485f293a3162c556484b8cee212a4e7c2f70675273639a83ac9393332c0428b58938f29840428a12849b198c126412b825621943ec8849269a15ec8b049c5a99e2a3c0ef495b9f4e3ecc18b8f1c922f3ea41408f4c8a4f0764119451193d6290429385111a69242e0998e2a8c6b04d431a490195863bc21a8c3e106a1229e9868ffc9117148468648739b8a0a0c7a5485d818e245c68f44f58c2213d2265c4cb114d07ee41181fb0811208e292852914c107ee4118857281a07ea411cd15281a215a1f8c5250a320fc4411485790ae346c28e8a6090af14c428c8a5c84b3105406382589047149428c8d108fc3031c5ab47cf920613823e0d46716a11dee870870ba0122d42383c5ab0b662b22371cb47018e323a1e0c3c1018e0ef231acef102623b0a2e4cceb018e2dc22cfc66b0d95154642b8fb88923217435c43d987b233aa220c88b28022df216fc143029e12e216ac66b1361009e32a90c0803b44d41d183f325b1005e10e88230ee2005c10b80271046014c0258185003a031c042841515e2343468d82df186500764118017004e014c96a804b030a096400e859f16fa2de45ba920318ba11044328101108e42b4485928316b2449c4a6401d8c6a1a24411801700a6012c0c292d5004e172412c82170dc6007438b855110ca21c442390ad1056124416a85930b4a1d1216ac707164a2e141bc82d5241a10145ad87cf16d11c1e3468b290882458c906928302024654590449196162a0a00ec707030a0964248801d15111c1e5a5868d1639124612c83b312b61bf48368b93170a0b7c595401da40621a487d8867206e2194423860d0dce1ac42708a5109221d9437e9239252600749e08a82803b494422e8a87003a2d3a371c635004e2e1c3468b2c8c6b208c00b80530096061496a80270b92096437445c984b2222442390ad0b922df45ca8b87241a1104a458efd16e204048938b628b93224c8708889108e480c5c98b850b5f185c2e492508aa3096410b85511512480c545455184b20b8412c8b95170e0b7c596425984b22e5428a8b8684b314ac28c8b8283971bac95d861e804f208c00b805325aa012c0c280450022003c006860d047a150410f82170e2221cc31a87c109121ac433584910d121a44a7f86d904b210fc383870b004e271c1d4888b16da14643714027818e02142cf8ceb15e22d8c2a885af13ed005e4118017004e548c3bd40278a82183411e86130d8e03c448081cb14a6179c24c87e1004e221a411c21f0ef1005e00b860d138a1b1c078882314a24d1c3b249c78b3e2d9c5be8b790bee4b1a170c2e10c3d271600b877b876a208c477860d0ef5208e30687170ef71d940cf815b14a1167e4da80851a3d0ed6335825a84d30ed48b483f6802f08f430987bf0aaa087c30487790e2a2954a1b877b002e007c24d80e9022a07b4a16931f042e17cc3ae88232a460ac42cf86db085e02a413483f7138a39c47dd8f8104f2373a4e2c6db1f651dee3df821f0ef208f43f0877b2a461b1c0788a5322461e1a3bdc71514aa1824338823d098e548c3c391230e3a00543a24245818e021412246378c6e12643bd49c18fe227ba3fdc0c7010a348a398c90309b118ae315873116fd1f063099261047a00a43fd87c090e717b42ee804b0f83014c26d473187522dca368d3bd0da10fa61f48acc8e3b1cc4399871b0d9e1d92217c42f0e3a16ec2aa81c1176a005491d87c0853f0a7c439455d853e15724d9c29f216d26c614f90aa82470a7c09149ad853e4a82320c29f0c81062ea72818a933f0a7c9434445853e11121f1c3e303152406480818a84db09b40c54411853e10421bfc29f06fd2666923818a906320c40c5436b86d6062a279c4f303150d6e1ad818a81ef03dc0c54997853e2ffa4c9c29f20f912a614f84a8869b0a7c1a648139026062a4c8c29f1541263e14f8ab0931b0a7c6dd426b853e09aa123c29f048d18fe14f863e930f0a7c9e94985853e31024c1c29f2341118e231818a821f043c0c546c58d8a062a4adc95b0315235614f88d4840308040c541d1853e07424bfc29f200d25f69a4818a92ef0a7c9f74973853e429a4b7c29f1c1d25b614f8c4492b30a7c8ad4957a1ee062a4a9c29f1a8d254614f929e92970a7c7bb4947853e48824a2cc2703150a5e14f8296927f4f540c547118e22062a49bc29f1f0524ce14f8c3e85370a7c14d492d853e43921c6c38d03150cde14f833692430a7c4b7491d853e4d9a48dc29f230903ee14f80fa92330a7ca344915853e46ea489c29f1361068e14f81a2921f0a7c6bc4907853e434a481c29f229d23fe14f913c91fb473c0c5486d853e21b247dc29f254523e614f91f0896b12d40c548f7853e3f6a47ac29f28f1))) (q (q (ReplayFast.packedGroup 6 0x3d820c6c08b08aa0dbc1bb897f1a8235a46f983110aaa00b46c58de1135e07e441a8839136a0c7c3de87a916de274c0c683a9001252040418b2a92ff0ddc2aa807b0b1616541b7806180c2121a417c76503c7078c5cd43778b1616541b7848b0cca00cc22a882f146e00cc2c5859506de122c3328487059e0ddc43680f700c120be1678d7b06ee21b451c837c86ef3d9c15f82a500010dbe045845506ee26241888df31b16278c6f0431f870215544da83111ad237cc6c58de1135e00d441788350f8e1ef418f818d1baa0bdc6ec836f16c10dde01985e90aaa17643b2886d01ee25fc06383771a42345c51b85e90bb21d942aa80c71a420b3c06a82ed02c6298a51ecd7703f2365a4bfc5e90bb21d942aa8b9b10da11541be8a39146e17a42ec8765006621b45c880f705da25fc1674a399c3235ec27b865509620aa416782b1000121b62f485d90eca21b451e837d14720abc6bd4a3d8aaa2e6a436c5e90bb21d942aa8377147201ec4364a3986fa0abc51bcd610aca35c2436c55503c5022e2c5808b008a165c11f825c86ef366c0fc8d7a81170ddc07b808a86ef162c2ca886d0915022e2c5859509161cfc04583770b5e28c65188d9b06463822518c325065e36421bbc08b0b161654243859920761fb42f485d906ee1d9431187fa86ef022c2cc903b057200041bb8a2d8bd617a42ac855b07460e941f9830a8fdb08bc2a2822a86ef031c2ac85550ab60c340d68377145a327c37181810712363a1bbc0c70aaa0ebc3f68add06ee36424bfc16305d5255e07b82ea806700cc51885410bce17644ab84e105ce19ac06480010d4625fa4abca31099e00cc2a082e71bfe289a0aec00101930a946b440338bce176401984e1047a156436280f7146214fc2a085950b160324293869109150326518854101ee14fc11981c50bce176401984e1057e08f42ac86c50d7e0ae4363866b094a155406494491b1637846f98d69065e07e484b40c981ee08c4119823d0bd6179c2aa855b0b16255c3488dcd10fa00a489b80c90422362c6ea8d691bb237740fc815c8067129422a823d0ab616644188a37013653a415b8001057a0b0c2aa855b0b2a165c2cc858b252e0ccc6f58de30caa1a64013887f110242144198421000600cc14683891a8928de07b8a310a7e15041194a318bce16542ec858b09b2136c243848511b60b0a517c0ad061528b61308ac694170a846b14407880e0d7a259c4b301ed25e62928531142d074695981d091c33af41558f4a91ab3b241558f5691a703e403d42c7858e0a941508eae8e63097c398435f850a238219bc97906be103407b83370e0d0d7e4bc80f7081a21e41af8da111aa0b143bb8a0b0d0a197ca8a84d5099e102c49b86c114de02e451680bd145e0d0c0ec848911a6457a517d377139a3b42505c40d01ee0b14a8a84cf22be1354020804923961dcca7f88d291ab0d7c54d47078e0e3e62426ca2d0efa2354366875d21951c1e1508f5686bf0d7c1a1840d058a088c02489f90ee603dc4bc840d058a1c1ca8b435f844610344bc80f7109a25e4505835e945b1d8c26b9516909b0b1445481a10e0f13546e5435f84461ddc07b87732a2e32dca1b80ad032a1c1c426835e9417088c20682c5136f0c4453690c7072d25e620681ce889b140c282844d0dad234e46985310a5e34aa469ca650a5629ca416c33326e91f3e47884930f9d1ff65168c390a5228c23e0c77313711dee44880a28e1716642ca855b14151a16a8a8a6f09ae02e405e875d11a9187e3358295809e096a124c8f111ea092414a45af84c22d22286c07b193d13fe0978a6e89270744007946c8247048c162435f960e484c5a242dd86f220b2095c4930a1a0f4c088812b040a4ee42c284ea84c3031c1308b0705ba0d7c5a5852b11a50d7e16e80c706be219438580c705ba0d7c4328a35169a519c5aa435f84c2031ca2b8b0685bb031c5aa80c70ee22d4a130c0c704c22d141af8a7b05ba2d4c2d984ef12f2187a277c5250a6214ac28c8b4d141a2d2c6038b4e88032224449884721c216ba1afc0c706be085c506435f818e09845a282dd16a614c45f98ca90aa614042fa85f90b6222cc5a78b4d16961ecc447944a85bb031c3b88b5484c3031c277912706be283434281c10c26100439a8261046617041ea82dd09fe14bc5a594d705d6377227fd4b529a213fc70585a685bb2d3c36d8da684c30704342873506c6098406384ef04362d4c893810107aa0b742b8877b0ff913be063840106be28345178b5303821cd43428233040e189406384ef0a0222d45a790e129ae239c5a5435f818e1f0434281c1043e085c5a98a7b0b66031c27788b521c21cd4473928f20120d7c5a58b4d282a2d423e0c0c70d0a449c10f811d02a22d4c5a786db07aa306a342c0c707e61a145a58a2f16a61004371874d09de22d487089b7169e1d5428c8b4d24061f043bc49b7818e0fcc3428b4b145e2d4c27788b521c222cc44787b3088e28d45a68b37141a14c44db922e946b17e452f4a2f880228ba342c40107e61a14517c77123211a160638b5311ce031c1f98865215a13ba182c685224d089e11383048c6f18bc31b487d818621f2515c311155504261ea810891e752741624317a586073a017c317005d22f645e80f68d571be4355484b8482212a162d2450589120624080128187) (ReplayFast.packedGroup 6 0xbc3df84e103ca018437e85eb0bd20ac41d280010b2e16641b08239047636546a781c71c0108ee158800101ee12c4154855504762c9c5bb8b5d01120db46a4423b818e1e340c08cc50f8630b211cc5d901ee27442f38555005e1efc270823909622a140638aea847337dc6a78db51c020e2413c8aa283cb27442cb859906c217ac2f485e70bb2058c0c481a3069207941578d61038e276a0f2c555005e1efc53e8ad50f6e03646b841a3855e35ba0c4c2af1ad9058e1578d6480ef062415e804b047a17ac2f4855b0b2a16641d2816320ca02ec3178029121e068c03b4189857a262c2cb858b031223043a24189831200044c58555005e1efc0f289d10472385c7028d971bf6388c6ac845d038e0e2456f4239854e0af20f2c2bd110a0cfc4634189857a012c11e90650176217c461862f121e1c2a0b1c5eb0bd2266c1d240c980f633a2030c5d90bd6155401787bf0bd2179c270876510da03dc1588001074a0182045c38916d501862aa802f0f7e022c0638d1719da302c030408b8aaa00bc3df938f16e601861c48df6806716542cb831e805f018439f8061005e15548e485e7031200cc04586c71ace1c5c9c14033805e548c017855503120324019909b02c6379a019c061005e19c42ac85550e4e0ce42f591c90312032489b85e90bce176426f82b900020e946c58d691baa07e4019418980c2155401791c90a7e150423c859903120ce481d81e501ee08ca0f2c02f0aaa4724264853f0a82131c02f840d04650626017855b215e00bc48180f70aaa472429f854108f2166481d823282c737943708dea819315548e485e70bb2362415e84de80c3001c2aa802f239208f42ac80610116058a030c0610192062401783590e0200bc1ac898b0bd217643b2858b00c2156406481890aaa4b4c4168a9f144e03dc6ec8d5d03ca2a320c4c02f05ee1e1a064c0610aaa00bc8e485e90b32511c199800725a640ec04580f7110e03246c482bd06b1058e34886c4819337646ae8aaf15b60db4579408baa4600ba030c02f00c2548c2aa91c90bd617a407b8887011637cc6ec8dd51bd60c9415c82648117165c2c58d890115018601795230d62018407b85e90bb21d9401785eb019237540038359056e00041d28238819300bc2cb858b01170af4045406181ee1764358802f0aaa47242f38061057a54b41754061818e17a42ec8765005e165c2c58dd500c2022e1ac874480c317ac2f482b700020e94019c38916e500be2f585e90066022c188802f0666032407b80610312058c6ec8de11baa08ec2588d69056e099600083a5071233b461483c106da0bbc40a423b9a2e031c5c8418d986a031c59741898bd2022c01780c9067217643b2823d0ab21b3c348800682c701840648163031200020b1c08b005e0ccc0b1834500c203241298339062200cc6f98dd51bd61bbc1c482c305e235a440280b30fea0a3434b86c882c70184064818d0002058c1618dea84730e24676418d80c203240c4c2b91bd5058e019808b005e0ccc064806102c60a2416485950b1636c4245935b02d1058e07b8dd50bd217ac14483a50712058c063950916ad058ea848cb880c3022c064825301ee00bc19983390066115411e85eb0bd2165c2cc85d9057a0ac415f8001074a1d940b1806106c206247028dfb1aee36e41c4834919763054176827909063562030c5950b1619f47b0930b00c106262cb859906c206240fb82a91ada06346b241f79bee36d40c6c389069233020c4cd6f055238020b1c5950b161214245816312ae03262c5808b005e0ce419982650cca23fa02fcd69055e37aa017c18d0cde00bc4c6802f0066017c6b480c9055e000495e8dea82d7059446f405f8b16165402f8487005e02de0b282e680c70a9c1528d76805f022c07b818d0b32017c81d8335062217ac2f4806306de221400083a51bb2362c6ea8d411aba0e2456e8aa3018e0db4167802e80c7166402f903b0066018c15882b91bb2362c6f08deb1ad2357425881f91509018e2f5808b01ee06342cc805f2076162c2ca8487066a17a400083a500c605948d640639bb2362c6ea8d691aba0e240fc8a7e80bf022c0c68335062217ac2f4805f131237646c58de11baa00f403182b9058600041d28d69015f0e240fc837680c70634337890e80bf0634337890f0116063419a83110066115407b805f00020ac41b78dd91b1637846ea8deb1ad207e401a84b109ee2c9c5bb883506f21ef40c4405f88aa022c0c68045066a1bf41888033047a17ac2f4854f04720a241d280af110a02dc6ec8d8b1bc237546f58d7f02d600f420783890caa02d475387f3100620cc3c0823b05ea108c210806300be0d2c37885630ac2129c2c481f706ed02be2f485eb05120e9407b831108aa12e413a8d6d1ade35846b88d77071200f41bb80c703ee3394057815f142102be2aa80f7018e33a42ad91d715ba026c01480af1e710dde07b837684eb17ac2f48289074a03dc18880b30f72365470b8e011bee07e401a869907120a345b38b210fe60de413a47b98bd617a414483a501ee0c4401c82a9147a365c7028dfb07120dde5b38b2106f20db40c482cf85de1ee2154c65509620aa427b418d859e063401985950b16262c15e848b02ae5452167c18d06de0b3c1bb8981144d0dde07b85e90aaa1764161882e86df00cc7c2431f8d0e)) (q (ReplayFast.packedGroup 6 0x94420680f7021e36a488f904711a9074602e844f0eee1dcc239840d04a2135c07b81d10589113e3bb805d04a2103407b844f0bea1d8c26b8609058a01ec351892d256e2734470821908e607641af8c43032a16ac5819213163d113e20680f7089e0b142298483873623d2229c05d089e103416286a301ee36a40878296889f01748a48219066d0a6e2f885e50bd6177c1cc829a80bb10340e782cd017603dc227877510ea18341c39515072e0d0c02e444f881a073c227838f07320e6c16680bb01ee27dc6f684530092260c1c3822313f218244f84453881a03dc4fb8ded059a114c2ed89070af21ddc239c39706860f3a229c343072e03dc20692ab13ee37b416685f30bea18842298cb708e6088c10c85c72a2a0b64876819488e732dc56685b30c3621948568573032a0214a1b805d0459114e0568cb6889f10342d441038c22040a207cc01095a45cc7f241639c9a0a040b143cd9cfa22b472443bb8a4a222a1bec77311bd0dde1ea83e119d50dbe7b886e11ee905e61b08b67079a0ddc2be817906c20dbc5b3437786c22d9c1e692f110e220ac1b7cc71164106c6a2d85cd03610d863b98b7286b32a040428af084c705ac4b0808504c507a60f481e7159507a60f48b0c86ab05c494b434b836a4f621a4cb170a4a155a19cc0390caa12c4843426384c62d62194c35f10e50c7e4a584b8863301e42b343179866031c59642f181aa180442985fd0836210a177c2ef1ed60c747ae42ef865a0c647ee42ed864a113a167d02301e90b2e11e8241039d0b2628e8b1285530b24154823084070fac10142c98ee2298a154c2a90652284a154c771138d0a7e39f8488851b011449441f781a607da13ac75311ed0996516862484771d6c3ac42398be20a6a0fbca1301ae2dda0f2ce2d054a39720f1c28304ee39620d1ce5904ee3a4a0c8c08705e506266de94e8801f003c12d416b8c5230ca0b1c27b050a39120a9cf411ee609f4727410f9ad20aac6cf4105811a0c5a05ac84909e10236354869d039d022e48f80c713bd01de4328a3480c7281450080c70ee6280a030cbbd0ebe114a019c5c70e6a0ba40dc94e928060bdc4e78b9f008a243c034810e804f1cd40dc85c70bee16ac8048867206e4a4c2398568801b02341bc89c280071554001807b001a056446f82bc801b000c2aa800d0ee2078a006c02f0aaa1efc00680030bce176427089eb004e05942a6402785da35c46bb84ab1ae5003617282be8007009c001400782b2237a001c003000e0afc2aa802f0f7e179c2ec803309b6546400692bd000100ce206800302d60afa013c0030cd60eea006c2a51ae201846b040078006187c15f40038aaa156c003800d000e155401787bf0bd2179c2ec8003066a1d9401384e110da03dc0198d711b2a07e45c8819105d900ce512938f08360412013c027047a012c15e82a70002419405d8033121e1c2c0a28a92806702ec83282bd009608f4317889d053e1c2a001c02700060af447c862f054e266c00040038aaa00bc3df806311f6009c2aa802f0f7e179c2ec84e10bd6018c37e85e9000e44dc33785590ee61dc403b81630caa18942ad830b0e7e0e0411e82b100020e8c516869906aa00cc04586b9086621fc440908510663a9c00180b5016640346af81531ae5022e017808b083602ba0b1cd9506463802057c0c715b2418c5c3408b8aaa00bc3df808b16ea38e4686408b8836248c6b88d9503f22df203bc2611932326c4918ca080c717642f4876510da03dc5188261194501862b28d7a804f001c2aa802f0f7e3814013837d226e0cd401e8d9706461dcc51e85ae807b252c15e40278aaa156c006c04f06660692003c0071bf638142aa802f0f7e385c2f385d900ee13842cb8599001a000483283611b720d240138a3d27be2d6a013c2b10b2e162c320400d9bf638146bb8555005e1efc70b85e70bb213842f585e90b2a0a240318389074a03dc16584031c22064475082ed0a063874677851519ed001e03b8027001a533c01780070cfa3182006d0650002018c2f485eb074a179c2ec8555005e1efc270800d00c200f46b8406181ee155401787bf00c2022c6ca8df71c0200d411c408b8d32195401c84b10922268a030c555005e1efc06381f91b2a363c1c482ca801b419400080610cde176403180f70bce155401787bf09c216541889475268e1dc4006930705d6053c28481650f42387a013c08b0bce17642aa802f0f7e01dc27085eb0bd202bc1588001074a058c3b280271ae235b41c4933282c7013c2aa855b06720692013c5e90bd60ac41d280010b2e16641b085e70bb2155401787bf09c21d9401381f71c01009e01c84b1004d02be04585970b320d842f385d90aaa00bc3df807709c217a40b18189034623041a48765055e155401787bf1ae2335c20d8cd0804f03dc08289a30f521e3c013408b8bce17642aa802f0f7e01dc27085eb0bd20794030866f151e243c886831100020e940458d711b2a37dc7008035015d08e61c48376811703dc01e84b10b2e16641b082391b2237d40fc808a847308e406381f9198a361c1a48d8e84732c9c5bb836d16b900f607b85551ade35846b6803d07120b2c063837683cb179c2ec8555005e1efc03b84e10bd617a44e881e5056200041d282391ae235bc6b08d6d13b60e240e385d4847301dc2f385d90aaa) (q (ReplayFast.packedGroup 6 0xcdc03dc40d01ee01ec332825b068205a63bb873f05c901ee03d82d302d203dca9187c108161ddc14580b908e6446c270416982d20b4c03d80f70526202c1a6826b1242094403d834101ee102c3bb828b12023d6c0b8426b81ee01ec0b4829304d6202a149c25102d20b4c07b95230eee52ac3fe813882d30b4c03d834101ee548c3b9890f0c5a19ac337910308161ddc14580b908e6446c19f88bd09c207640b48293146630ec9b68fa51f720d1c60c429385260dc446585d685270a4c2eb42d39bfe01ea0e8c80b05a501ee07b877308161ddc1b0898d081a0d0405c839d066626040e8937b0736548c93d83ff00f615947038fc286c302e4145839c868303dc3bb89ad05490b96025804f05160cfa163c40d01ee02f475f41718a9205c2145c2a5066a0ccc206828b01ee548c271865c854b10343b982e5054a153c07b42a585ca0a9403d877301ee0b1c1ef9102858f0b1c07b42e5854a1dcc1e742c79206238c4dc859f0f5603e2152c0f70ee60b1c16c80ad05490b662a78cb6854b0a9407b89030716138a163c98701ed0a9607b840b0172446c4cf409185b2065404842439cde0a9c72d41d188223c6a0d7c44f1cdd05c612181399f8e0abc76140bd855e3ee205cc773017202b45ce8773027102e63b98139173a2d941b093af189e2c6445a821d0432438450f90051519008e38f81d114d9001e00380010046029614581ae8047008c003c0010e2e001c36085930eba02940b880bc814b164c05c80a4817b02942c940b980021c5c06185930002001c05e84cf0ee21d7438b8343009202e44c1802902b225b412c915e817302e407488de817b1aec36087f109aa4b54267875d0e2e025c30682a50d220d0c36c93bb0092156405e87cc854b170c1d68489090a01040d280e9217505c604b855b02e221320c2cd0d010a2dd20bec0c7010a346a0b8c09702e224cc1a04007839e0344003859281df170c34890c8814b0b941624001854a164c07782c50002059475b400181de03443ae875f0d76164c00082a5014a004c285839702fa125c931818518ee01443b3844c82fb164c16380ef81de0a940ac81ce81df0a9407780a50b261b043af875d09aa15cc6d08879109a18a40be83968ae70564152c0a50b261834310875f0eba0a942b9914b1e1115ce2b982c48c43073c152c7730c4102963b98593014a237c31c400180020a945054639814a1dc43b98593058a073c267915f04c232842988a3e814b1dc43b98593014a0b140e784cf22be0984650852b0a32326464e8143205502960ac87730b26053c0b280a51d6d008e01185928c5324cc0b88330814b0294130852b0a32510464c462191be164a300cb232446305a2eacc21018e2c822e6cfeb1fda1b847f7407388a2169c03986868b530cac1918f62803b1d4c0f7801c8b271b1c06880f701e20bac0e7458d8b5e09840428ca08b174b4ca7c92be828f1a040a3895d01a116260638b868af311549744577818e2e022bac40d059a199407b825b0e861cfc02785768acf1dc450f41d19182159c0e882c4838f071c205911a8ae7368443c8950817302ec05c8da110f2432a2b3c75f1182199c8a489b10e0d158e10e8336827303dc09c85748ac30b9c4ab44dba322195c26d454f87722e7228ac40d05c9069611a899282c7058c0d243cd90e60f320d2ce4d034a394c72441a5850622e20cec4d127d105f60ce817d034913de01b88a689e308bc00b823289b71fac5bf44d78c7218c438d888689831a8c259892d114912ce33384b28493007c4788249111a07c42f944b38d461b2a163c6db058d129ea6b85e7246d0f661f283c7878e031c04283d91391128617e8028892709dc7bf44839fa60abc7644473a256226a229c6a92115113e1578e2a88230a9c789439b9faa0a9c7cd43699f260a947614327809619ac342429b86664f9a145c28b13020172145c773038f03dc02e9523038d097e2508ebe838f097c02e833301ee09440e3828b081a03dc03d89b901f10a2e30483fe84bf094402e80f7038e097ca0d88e312061034469849301ed071e46086f5066a1d7ca2789031df1017620680f700ba071c110c2c5059a0746351875f11c9071e07b81d1081a09440e780bb01fa0134a8a80fb00ba1cfc0e341d180ba103407b81d1039e37b44fb80bb05160e6c1cc82211531071e07b840d0c7a18d40658777044608740aa89fb0912117c1948b25186e2a9c5d490490b66071c81842218d520882145c40d03a20a2c0e74221881a4d3c39f819a83a3017437a840d01ee1d7c26b84d5099e074407f8da1066e21e410e8937061e0884865836926b1088605680ff066e087420680f71f1a1d7c05c89930e7e088420680f708220d7c62141d181ee074414d81ef066d074602e875f081603dca4388e480bb0174128840d01ee07442aa86090816113c309821d064e0b1426a90750092254487188c90be24602193c44f0816017412881d10c1203dc14d845321c6164c193444f83a2017419b844f08a703dc14d82510c12155420684d5098236a42f9839b0965113e19b80f70906074402e82510c12438c2c680f7066e1a8c2aa8296864f246410a41d1889e1ddc02e840d01ee1dcc31f81d1064e0cdc162821d136e24dc9dd8343145e32da193c77301ee01744cb82510d460a6c355892d08a613141938bb288a7) (ReplayFast.packedGroup 6 0x8c67243e980462b721f2c02313510f5e0118b7c879f008c5ac439d80462dda1c9c02315010e2e0118b7e86e3008c6514365804632821b0c02307f50d5e0118b0c86a7008c5f7434d80462f4a1a3c02317b90d060118bc68677008c54b433780460ff218bc02319d90c2e728816a85f3155401787be85d7008c1c942e5814202ba170c6f30df20cfa13cc2791ef50b6624480ae85a7008c1f283f90aa10b1e0118b6d018e339a152d52f02d508163b6876b0afa48f2101c3d30222146496882050dbe4ee42c285d109d507fe10185d300a902d60f085fb25a207fc2bf8585244a186202ac111040629243ed85cf0fb2160c05a4025804a0152149c1ef07e6433a145c80702d50a1e2929335257628d2138d1190a0d08ce0118a3b046505f6011817d16f1051e879814684d74b140b54237a1be400a10ecc7102d5074601183f6830b10148f18d32815f09c40118185018e09ac5b4823703a22b6411780af125e2e144328357146a16bc5c083b3043a1c540e441d180460614063826b16d208dc0e88217142a081c1438b5b17e60d9c2fb826117121e2c5c242878046061406390890ae216bc1ef8b8483a3008c0c280c704d62da411b8a83046632f45ad9127023a0742135c185050e031c1358b88850f09c40118185018e2a0c1178233030a1d3406383a917120a1c1a98b5a850f0614063823703a224fc5c08c6b146909c60c280c70ee22e22135c0230e9a09ac10d822515b227b450a426b830a031c11b826b15762f445c2426b830a0e041f6405d8b2a179c705805d1bc906160118d0f0ee2008c0c28ad9046e2dd43bc8c4d19c61d4c0118237030a2b645ba8c4d19c617ec4e59179125e2ba4432861d2012142c20a840901ee342c24b873706ca498c3ab425987aa070a11bc0230b1234320e8c0c703a22e1c11b825910c908de0638b8701722e24063823716d2480c5c289110c2607443a68755170210bc1f64237a4062e142aa861d05c22e242fa82170b8e1d4c11b4259818e42b477b920d0202449c5b4424980de42f20e8c023145106f60118232835b0de40b5418d8d1a14bca07416b8492008c18b816b018e06340de81ad14124cf45bd8865164e4024a2c8259165d06b6011818d037a09240b580c7062e0a1c611892f14ee21948318a3511ce19d4595418d82d6031c0c681d1165e008c0b580c704920c5c2a988b521c240244738a3504d50636011861302d6031c1248317050e09c42ea818d18ae22d40d690e1201228d4595842f164d09c6011816b018e09c41248317224e08cc080814f023a050c594892b164e13c416282cd12321b1c0c64271804606340b580c7042e282413881ad0046171c0b580c704920c5c9608717114a2cac34485f70b561bb2138c02302d6031c12483170e6a171c0e0861307aa0fcc844857110222c7459583df1bf909ae5938259964a519c595416b804609645528b23049205ac5d383170c02008c1f586450b9e17ec0dc8735125e2194804861b186215ec2be85b111ae30ac8588c2e84b3008c124831702d6308c5d342498046092406387711869094628e802305d61b6c7e442498ee22cba118c041008a0b32116c0230ff62dfa0c2c0230309088e011851d16f108860118db2831b008c0c6421d8046289210cc3d706ba1012103c3d5080a34cc41485cb119907460118b1f018e305a0e3c1b903660c2a0d2c02316ee02142194195836e42320b4c1b3031e077a07bc02327d6149429585768173008c12c40ad804602b472584b8815b0884a9180a50c1a1d7c47884e0814b008c3bc4097804608c2048c0230c55020e01183f480f73f8c7f484b11801017675085028047102c3bb80b900460174145839d0ee626e43bb802300ba03dc05c828b223644ac03d952309c101ee01180f72a4609443bb80b900ba0a2c895839d054a01ec111840d010642f48fa9125124215d41a6841f012e269405240838eee02e4206825100ba0b1c01180f705160e7403d8091012e05840418482814b14242a34083810603dc2b681d0812f09443bb80b900460174145839d01ee12a40cd40918eee008c02e82a501ee19940b4825a80bb0b4c011c777081a102c04180230122029405c8083004602443a990bf00f6088c16691232776017419d409180f60244166815b01ee27dc0e78083004602ec05c809700f6088c07b805d223644ac19d838709b24b7412493ba8123020c01180f7012212cc02e833c8123158c03d4083843a01ea011c40b0172020c03d822301ee017488d912b004629b438f82cd034215bc5dc88a881070244056808301ed02b603d82230ee60fa2048c0f7015a020e3b982d880f71ddc3b980b901220be4940807b01ee102c02e839d22360e842f485e30106238416684b3132e008c48d833d256e06542038c12832b164426040838172102c03d805d073a024417c80f70176260c38f833b01060944267899700f603dc1168991196e021405684ef163a09c4a98408380f6017407b82f90172102c1ce80bb13060cec38f8091045a069465b89fb010a29ec58e80831419024607b82e70b8e02e410c807b01ee09ac14982cd0d46102c02e8773038e081c01186cb096624b49de833d256e024465b8917032a2c72149c21904d6171c03d80f72a2a02ec4c9898314de077c21881b92292102c07b92ab00ba0cec38f809084d7))))) (q (q (q (ReplayFast.packedGroup 6 0x5b4067800a87df069c10f83eb0c410f1e11281a68717069c10f86210e9a018c06382250a26101a0d3c061015e0e2c03180c7215a315c18b85530a9e24bc310821b2112449c2038371020205fc98e87b121f6069c0b5438b80c202bc297838a854b02bc152835d00c10e2e444826a86bb087c1e342a58f220876346816a831b42c4314408d87a2417c45b882b0439018e1c58063011a2d940c68621042e086c0308b9d0a0218a42a98ca917e614c445985b10bea17e43d9888f0ce506360468b6500c6063411283ef00c106360468b6507162e74095c35d0549041e1128060811b018c0838061044a2e7404680af0a56018c0838061044a2e7410b8621011a02bca2892ca820f05ac04680af020e14bc031821b0c42021c28b4107825e0234057838b173a025c2d894590a5a21944348871215a2edc3da816b241204048938b7317460f2c3b48583031902361c587270c42018c0dc87350256018408394af2a7a18a4a6b816b0ac200bc6cf8d7f1bde0234139828125ca422c6db412b8e6a1c9c310806303720e2c0458225173a1cdc5cd93cf21622e4409586288e6f018c1128b9d0e4e1884831838a8e4f1cd4031821b173a085c03085c503720e2c1ea85010c52111ca6b90b124161c9c5cd829320122dcc43290ad2a151c9e2d7806304362e741c5855504b22e6a031c06316ca2a344b8838a80c71c9c0318a8d07160f54893810103de0fcc0e0906f0b5e0dd42028d3310421d1c3fc8f310745018e5b98a8d07162e8c1e580628e4f18841c58a8d035a27a41c546d98b4e430c47542b98b8a02ba0d1c1a302a5003e48e800f057119ee0e780a522be1b641f8463d8a5214745c543cd82d60d7e1e6835f1b8a39b2269c67b0cee141a1a6cb09018e0d321c3c6d10123031c53a4049859a073c02489fb017605544c94049859a01240e780bb009a03f4264833d0e7e024219ec1cf059a1e540cd4091859a01240e780bb009a03f44fb8589070e024426984c3232e0cf2024c049070e0292024c7270c7a4c6c16682250e6e01244fc47378c7a0d0a393c63d039e0b3405d8983068518f603c93310c7a0e1c39f87268e6307bc04b472789121c9c29f80a48e4f03ec166463d815e117439f863c870f1c5c0e782cd017609d4897838706850a9e22f84591d120a9c72f470b92aa02ba378c5f722e91bb67de845d1f891a5622a84a50d291b8e09782e68d9702ec365448b891602ba1f8c3f10866143c239c473018e2e5236fd149000d1b762f085890e611b461ac833a8d9f1c6c89746cb84ea029234ac9530d291a7e2ee869f0e361b42360c763021d1aae30682750ec91a5e166866706c519161669057058918ce3198fc08c031cd4a6b424f865a093a2ebc5e9076d043e1628da9021e263a2b8c747110d159ea4d86dd03bd0d8e166935d05890aa60d585b306f23892101c447015d018615480c70ace0182031c1ad1a65018615480c7143e0aa40638a1d00c6175c497820320c6219450c8a41146a239c50b8061015d018e15480c700c60d8c1309089141e28743c5953b14810d8e03181ef0ea60aa40638a1d037a06d43008a0f0e6a0fcc1b183a326ae15c41ea86451fc11806154872f07a20d9c85182a880c70aa430080630d0b0e9c13040638c020aa40638a1d00c629043a683cb20122194856876a80c71a142c482a9018e287455d860b00c616cc34b8a170bf22f9c50781c10e6a2ed425192d508d627ba34bc2a90e461a142c480c711762ef4057869710ca42b4627842f141d1a5e15480c711ce2872342c2a9018e28742eb91f3262a4c3c2fc88651482285c45588e7015d16fe2df80ae8c8b0f7c52044e38c8a13ac29884e289530a44147879e84db12a40638b1284ab1b3c16684b904aa09b2205c199153d0dee54280c708150c8e192831306463fe47ef837b1e69103e31c902b08110f1e0ff862080f7103c03d4157839e055c068402380460f1a1a8c02306a10f6601183d889e3008c278458d804616321ddc02307750d26011834886ef008c1bb41e9804607a2131c02304c519f601189268697008c1a54675804621721acc02306b1062601181888cbb008c3f641f7804607da154c0230551022e011808a860b008c1824657804627222d7c0230b5d149e011852684d3008c13445c9804617222abc0230aad19560118b16848b008c12246458046208a1f8c02307e118fe01186e28883008c22046398046215a0fdc02303f5102601184088867008c21941098046042222bc02308ad12de01184b68c57008c5b1462980462c52310c023161d186e0118a4a8c03008c50845d78046281a2eac02311d9174e011894c8b97008c4a740d38046034a26dc02309b50f0e01183c28077008c01d459f8046286a2c9c0232a1916460118d748b13008c6c0457b804627822bbc02313b915d6011893c8ae7008c49c456f804630ca2b6c0231219158e011893a8ab3008c4ec422f804608ba115c0230455153e0118ccc8a8f008c68845098046326a277c023198913ae0118d1489c7008c52d44d980462de2260c023193912ce0118aec8953008c5f544838046331a239c0231a35113e0118cc88863008c68f44158046348a208c0231a4110360118d168817008c575440780462bca1ffc02315e10ff60118ad087f7008c5b343f9804626aa1fbc023134d0fd60118cb887db) (ReplayFast.packedGroup 6 0x12c05b8193043e069e1b083510aa1064e28a81cf009603f40ad819300a902de28a81cf059600343a99023016e27ca0c9c04925de0fc20c6c7350b8619020c0c07512dd05fe04285d304bd05b626393e881f7132484740f7851a096a06ec20b041a1c0a06cc6130b2608cc11c80d78b321f22069c71711f5033e00689b322921d9405ec717129502de19a88ee812700344d9876481171cfc3554081aa46300a03ac23d0482001a031c4d90a320f5a016c51d0a5218f40638546801b14543b1860b0c1a018c8e4800d005a02dc03a80af0c76116404540758c1a0034031860b23921d8c01680930102176c303814900e902de3b1860d001a018c30591c9005a024c0aa80808127142c24480af01263e14153827e8127022c22d81ae81173b041578fc0805b018c33287630c1618348e4800d11b2096c0278761085a00b44f58ec109563b1a040c7630c16183403191c9001a142c30380612a2a020405782e7037a1d842e2808b11b6199424384470a220a54216408b80c20204057850b239206f42e284850b420eb2040c52d0a4610ca031c763001a181c306806300fb01842718529018e25e42194063801a181c30685db00c60b3416581cf12e625640a18155017600a44fd804d2662116c0578075a46e0fc2031c50b07e201248ef923725de05142ae4049815e03dc2908432801b012406580630ec6003405b82cc801b018c05b860b0c1a4724024876300c6181c006876102c201d2006c0490ec61d84305860d23920034016c2af1faa3f0406584b9085a3c6c0fc877f136a3e941d48b6f22060e3c20180bc801b17742ef860d0c16181c02480630ec6032c3b0807d025e47241578fc1035e003406380d9034a10cc4f5822f0b56071488181cb050a024a006c0490196181c3b18761055e3f54305829b1f4a018c2ee85df0c1a01f40a88ef3016206bc02c812f23923f0432c85f5220600b45cc89b528860032016c12f0cb2012415786070c1a157c040841b001a0a1c1eb400d8dde0c74016800d0f32211437f40818866037422e81ca80fb032c0d782af2392018406981f72a36035c09883b3075210b45a68b6b1de60f0c95440758196034ca8d85270859018e3b180490196145409c40498ec61834024951500c6056402a40638c1a03ea02ac6351f0a189a024c08106fa0124303860b0c1a01544da839d00ea0f5a02ac07d0c0e182c30684b70d6e27ac30685f50b56018c0bd805481030124303860b0c1a1d8c166876123923b2c7608ec7096e1adc0d28557073a27ac2b292f680c7021490190312066219c2ab85d11076424a024c60d00925454303806300c21d8c0de8ec709723b0c2fa85db0bb205c42a684b70b8a536c0808097268206d43548ae509e9018e173804980c605640318763018e01243068f8502b6189a024c049076616ba031c6070c1a018c25b807d8ec63b1c0b28edc80c7020403e80628103031c040407580ea480a03ed20310ca183403e892f0aad0206031920310d243ec2d5805502f6182c3068217034201f41bd81cd16ba44ec1d48b6a80c7181c305805502f6018c5cc860d00fa27aa031c0c70862021497b8ae080ab181c305805500c60204063808508610206305860d00aa27ac3038b9900fb17d403e40638c16183402a89eb0c0e17d41178063173201f630e807590d6223c99a40638c162b8430385f5018e10c430e8865076203241dc850d0c1600cc748844e80ab1d8402a81651dc23a8c3b185650532548c76b40558c1618343b182cd239210b2012c33705ee0d82005c063018e002c20a822d0c4200941ca80ae804b018c063800b082a08b4310802528a25062012c063018e002c20a822d0c4245e420380250a9e06e439a81e10afa16ac3ed818d0821009603180c7001608b491186208017018c0638055081a002c31480250c920182012c00b06ba18a2005c00b0a72018c0638055081a1704307808b004a40a48ef81010bce17b424e80811caa259c34886930e7a1cfc03a816b0c8e1ce437d854f0606524403e408182924a2c4bd8060804b002c29c80550b82022c70380250fc640942ed85e70bda17bc24e87ef0dae535c34890c900ce3c4444c87ff03761e5c01484db066e05d41d040259e1a381c03180c7001614e42238055081a1704307808b01023c4499d85550c0600940a4806500c24abc4fe87ef0c42047c40740818202015496b8063018e212c0b592e50e72153c03ec063018e0154206807d0c4227f416f806080fb0844107910880ab002c2e0860f0116181402a862100fa50348158e070416083c3f786d90ab6209c21488a31f5e259203ec07d00c2002c29f82510c51015603181e101020154314408183fa002c03e822b0b82018c063940d205605ac97292230a9e1cd40dc90c30ac200bc247407d801617041ae8629281a40ac0a1814924ee3ebc9c8400b80c6031c04582a50c52069c10f853d0c420e2c18b800b0c0a125c112840707d6493c03e87dd082222dc17d83aa80fb06042ff924f03261f5406588828017069c10f8621015e018c063840d078e101c1f7924f0faa40dc00595390821002e0d3821f0c42018c06383c7080e0fbc92787dd116e1f5c87d87d5107602bc2da81ab081a17540f0857b0aee180c2898f250aa6173c3a587490e5a153c20e878309460dc424f817f20c20c4c0c9808100fa)) (q (ReplayFast.packedGroup 6 0x14c338929d27da006c840823d001a0ccc02f87650e3a1a44409405fa102006c338823d0125006e11e86712392014c94e90810b72006a02ac3910057059c030401b801a1c5438e8744802f011c00b801b0ce2472494e8abb08c1008e2d4802306423c3a011c5a91e4d006e00b92bf001a006c35e86c301be16f4015401b802e011c006801b01420dac05085608037005c8c1860b0b59005e023800d002e015400d8023211e10dc1c1862d0c6219b402f82350342055c977828f077e0cc42d7826113ca143428484c10c36143c799405f80be2a540af82cc80bf497406881bd18be183c303885b2046175a011c01700aa017c0ab860b00361c543b290230bc61d4414e80230b8602a202fc01b228e24c41a740238c16155462f90eb112e0eda00dc055002e011c006801b0872460c1f18753008e10e431780a901560a740ab401b802e011c00d908f0e421a6a00dc05522461d4c3a885ed0e460b8c400855508da11f423c8589002e4afc023801b02ae0904485871b0a061b6c45287f110c21a1a00dc751008e008c00d914680ab547c06f92bf0b72003436186bd00571c5443e40238fe21dea00bc00d002e1af484091c90b7219c495f867f10f9005e84080470ce24a748e492bf0e2a16e43b2875110f90036015851500460034166823104b6008c28a800d059a19bc0118515011600360158515004608c400b837f0ee2003401185150056005c46d80d30eca408c3a786cb073601544e682d3126e076418782ed067e163202ac771002e06f2011c02b017a145436091490056010400b8515001a008c00384cf09aa131436e832711b600bc05785eb0bd237846f2845913a900ae3b880550056005c02f86df2a29017e02f87530056005c28a800d13ee073c6f6807f0d5a1cc42f9407f805614540e78ded13ee017c0068753052d017e0158515088a0154015801701fe001ca8a405580561454006810f0599012e3ae8a52805700ac00b80610a2a015425c88590eba017c040804b07220da403f82110a3a04dc1d1825f058e0e1475a404b8102017c015851500aa12e43ae815d1ad6005c02584bd09964c7c31184f1041a08242a5825f29d206341ec408180be00ac28a805509721d7402586bb0cd6057400b8061047a31dc03f8535037a1fc40c481b50b8e0834027810309ea06fa03fc20b0721017e28a802b0096005c04b805f0a6a125c040405f812e188c030812907210156025802b002e018428a800d00aa01fc9c8805f0eca188c1c884df09ba54d444d912b066a240a03fc055002e018401585150c4624641c8405f809600ac3118a5280ab012c015823d002e145400680ad00aa017c3b281bd0ea229445298985036a171c33887bf08d21fc4905405f80aa184c00b8061009600ac28a800d0eba24641c880d9097a08342f989d7133a35a202ac017012d012e02a804b0056145495e8d6b02ba003433586cd0efa1a843ae8915002e017c0f780b70a9201fc220821302fd02de311805480bf005c311809680ab012c0158515257a35ac0ae800d0cd61b343be801700c20e441058771012d012e015801700c2145425c81af0096234402a8139026e3b2202ac623001a00ac28a84b90096030413a8765002e167c38b89032955012e015801700c214541c886230096199433894aa809700ac00b851500c20e4431184b9009617bc06286d300fd012e015801700c214541c886230a9a05c4223805f001a218c015801700c214541c886230a9a08f400680b70fe252ac4818717075a06f2015c0172a2a005c0308515135a162401584cf064e00bc6f2852f015d00ae4d68589019e005c28a800d144e00ac3ad8946805700343b2804b005602bc02a8bbd20f2012c11e867101f603bc38d402b819e145400b80610056132429786268057033c28a82430c66117446c827e8047545400bc0f7002e008c32f851502da0b14091825b2a46187c188802b221e1d7c92180f90cb21c1444f883708461a54212416d801a005c07b85150326043a07ec0530eae067207bc0171302005c07b8953002e008c0ad814301ee03f4123865f0a0a1a8436640fd8302005c01180f702b6197c28a86cd11ba1a8c3b8867a81ef1b7c00b4023802e008c0ad815501ee25ac26a909b009a19a445f83150b3611244b785b9001a1a7c4bb40f78046055428a815b01d3122405780e901ee1bb473540f788b2117c73440e9891203a405740238a2a008c006810f002d008e00b866b121e005c3af81a701fa145407b8541257a2164011910f2252490c32683b5009e03e438488351cee048c18887048047005c28a8541257a35ac017800d0cd61b343be86a104ce014c0b6846908ea240c55d865d0cfa104c0f7825f0e6a008a07bc01701fa19ac07b41a781fa005c335854501ed03f6057821d01f9037610480dc81d33f140748e6c81fb1454894800d01fa1f3c28a91290b12005c28a800d1bce263a0c9cab5002d03f600b8515257a44a2074c45b1f7d02f6335890e816f167c049c6910e35005e28a80170126034c16640938a2a005c045c09309710156332825a802f145404581cf002e1c5c18f401780aa145404581cf001a408c00b81a68117015407486ab017a056c28a833d00aa03a4045405582aa056c28a800d00aa02dc05d82751f0a03f43b289fb009a4cc422d829f015d02de28a8959039e) (q (ReplayFast.packedGroup 6 0x55403041c9842e018204ec09d00c1045e08b806082930524030414b829601820dfc38f095106ee2cd88ea835f1a2419441ab83d609a20d4c5ab0de1069e0b386ce834b1bcc11d41a18c8618da0cec1671291003e335800e8327003426b418d801a27d20c5c00d05a90626006818a830f003447e418182ce359a0bfc00d039105f6006951682e30034443416d801a244a0b3c00d0d8d057600686c2814f1154053415788aa152a09dc455086904e622a843a815f12340574137890a02ba098c487015d04a629980ae824b11dc057412388f202ba08fc427015d044621480ae821f1504057410d8a7602ba085c471015d041623680ae81ff11ac05740fb88d202ba07cc42b015d03de34880ae81df1a4c05740df88de02ba06cc47f015d026604c80ae8137026c057409f813e02ba06ac44b015d034e22480ae819f170c05740c58026191a05ec4ef018e2d7205cc3fd018e29f2048c091067502de1f680c716d502d61f480c714fd02b63f083f48157288c1a340a18966031c54340818906031c5af407d87ee031c482402180420f9203ac3f9018e2422037c07504ad012617c881e805f003438e401d8016031c017806f00920d04040807d018e00bc03780490ac6007413680a1011600343a983e30c16155496a834f0b761c5444b80510392408c3dd843881170034231407d805e01bc570800b001a01f4063802f00de01241a0818701520d4c42886fd039202061d7834680fb031c017806f00920d040c380a906a616ac2fd801d04da028405587930de2214405784190dfa111c1a481250d1227344aa83df06320e1a024c0a900de08bc00580a9005e01bc0248ae1018e0d4c8048865215a16ac2fd80a1001a1c5c4e68c570d120d1c0c583490249012696080a0805f00bc2be857f07d634ba017c0a101021cd48f481b900fa02a4063804906ca0ee41d7800b0b92118c0d480c706ca10c40c385ff075e172400583b90ad615a437e808b065a07242e594d7005e368a024c0a9014a0fac8f481e10152031c0068717009201845a195110ae213aa024c0a101021c5c4e68689001a080406380a923d24b0421881b900fa24fc1e484eb015e01242e5892f107a213c23393290bf9022e063832506c90206054806f045d01f600e80a923d211ca037c0a900de031c005800d05d600740428473014202042c68245224e0fcc0f7875306b6495c0de810102420c04014810d0862061c03e86c7011501f6030801d08e6031c275807d01aa0bc409d80af0f5e1ed422384b50b8a468c44a8419234a1ba2045c00d0ea60d6c01484970c1a20c407285610599020603780c700160214050913b0b92315c459888f0102102437486890e2e27340de408181160204042800b014244ec2e48c571166223c037801d08e60704815807d0dce1ac42b08105005e1802045c081018e021400580a12276172462b88b3111e22bc3e581e700de0034175801d08e6040408f812109f213f404580b507fe02b403e86c71ace1fa406594f5086102d63e88855104d02b606380850b92315c45987b300de01841ff921f02d5022e06380af081209aa040c0c7010a002c050913b0b92315c459888f0f6601bc030801d08e607ec040810101160214063940d202613aa040c0c7010a002c050913b0b92315c459888f00de07ec3748689003a11cc0e085611bde1cd4a6b871704e2163c452406f810a028400e8473023a449c1bb85c9018e542c459888f0016003449f84eb03821cd425380af077609aa00ec0c70152020404b80610c9206940de84e50c72042c05084fb0f5a139c056912707e652a405a800b0392007439a806f26fd02d612490d0815b02a4040809700c2139408586db010a0ddc2b0919c810302b404280c7010215d42b985190152139405086db016a02bc052800d016e155c3aa8581146a13a43a587490dce219437486b5108e448421f858508861acc3c1887b103a1a2404280af0b861a3c05c8457139a410420f40b9818e1b4496d83bc816f003404285410e2203c476f8969083207e48b78ae0816b02b40408085018e15d42b985190bf602a41ed92cf08025414432872d0e56211c92884950dce1ba434588771102029400686b8815b02840568217038202a4063855909ca002c00686db016a172489383f303de0c143a981190286053c0a8925707460c0c180882504aa03bc05c8fc8816b02a406380a1015a003410b83590c2615641c0858107c2542c12284eb115e10bc38b80f1206e10c43c488fc815b031c05481ff06a502ae06381a50aad028605480ab010a0284063855307ce22c445991010f6644c4447856f04c621bc39c82d706b2040414485c7042e01842b08c3d02fa02b4207902b258a02ba056c061018e069427186e50dd21b9c95280af00161a243588079237e006c0e740ab814202ac32a8553116a43840568a350aad02b606386550aa622d487090a50676324c03085fb0c2e02bc2b184a5279e402433a40aba446028606380a90c56195c050834d09de01de49780768143031c3158657069a020424180a10016003449f902b00c20404298870e81531dc400540a181420d34057800b072a1dc431540a1818e002c3b88656812714fc057408b84d602ba040c519022202d203fc07f1c5e04cc71b407f826a04dc74e405f9df63b4c0988e848037472438a87872392) (ReplayFast.packedGroup 6 0x4c180883101aa0e3c41f81bf00d21984245406f807a0044030816703d60b32023c771007a000400c875b00220034088866d097603ec091873b008e511c0df8624808f007400686f500020efc3068013101a011c037838f25ce0424709406f8c1a059c07a949500f608ba023c5f3232e07d201ec06f007a011c00c866f002204a403086f50026178425d84990c8e034c39d873f0db6169c2458073038e0114051406f803218340b3801e808f18340b385e705f2138201ec0190eb6004409480610ee2003401e803500764d3c36d8dee8077184c04b403581e603ac00985eb0bca05dc96c88310e6a00d2008c0190c1a059c00885ef02ee41dc1cc8001003f03949a34011803200443a987510349004600c801f0e2a00642bc84bb0cda1dc400681390022014c023907725b20004279807b045e0e3c98f803b01ad007e00c87710c1a059c0068713003e179ca23862509c203c407981bf04ca025a00fc019003e1bd43b88c7702ae01bc27881c7138901be0b3800d01e20594166401f8e82006600e860d02ce004c0c9817f059e0c3400885af003e033c00c825d1455007e009819302fe0c340ba81710bc60c243128771003e018439a85a701be27340de401f8c1a059c16790eb0026064c0bf830d02ea0044184862518be1dc4006801900de04e40c3815701e1006600e85af0022007c00c817f026619941134133803a16bc00681330ce205ac0c380f1014e021c3468e97065e390a099c1710ea205fc14e8000813f027c09941798b46075c057413fa4ea09bc04d80ae827b0acc15e800682771b6c0cd4133813600a2097c1670e2e317a071c717001a064c0b88f470ea2094c00a887c8177176c8da407f836e0802019c033001d00b60f5802c80833a643708e94805b3bd409a8e7100fe142c29781ff0a5201040f5819b1f9e45240168fc313023d5c383824b05023eca016c4d5005901060f5852f0a52038c020812f017613fc06c8fc3056e3d5c1258a211f0209cc7d9412f9bde37c47cc81cf155204ba071d14901c63e64510812f85a23e02071c6e3058101fe03f813303d63b2203fc1eb1de9017e03f805e81930e044cc40c7869e04ea05bc4c7137d02d600e83d6815b09342c540ab803a0e72044c01d0b5d021600e810880fb0074114407584060434098405d826e005c05740358f2e0802007c00f01521724104803502d60224473852b0d1a21a45db90fb291e0b7201ac0a90b92017416385190069017610480c70ba6080c03e80ab00ea02a42e4805d019e02a41048179015a0704309953280bb179c02e85030a62047203ec2090152003c2e483d3041501d6285803581521724007900310d6223c438882b10ca42b410480c700ea01f41ea876b174600d42028747016e0dd40b887170c7d00d61ea876b0b0e1d24a3986e90dce1cb432586b321ad008624b812e801f003c05485c8801f02d40078035010a174c30a83fb02f202b4007802100f605ec03c86fd10a2032438a800a80f3273434485310dd2222444990ad21c2081201ac615012d008601080c903b20d3c00540218016082403c81dd001e185429885ab0bee18644348bb7006a085c05b816710e21ed439a85c7037204f408080970c26038c010806900d6224490589430e2e05c2071c1eb046100d62d585f7001e14c430c88710f6a21940ee80790136027c01a87c507f604f4080802128ae02aa010c5ab0bee003c298861910d6223c0dc80210e060f140e1863f01971ba438b8212806b1854007809f013616ac2fb85310c3221c43da800d03ba06e403c8021016e08641fd813d027e040406580b1035200d407180970f4a037410a8819078a070c1e042198c2a021404b41dd8c2a077405642178b62248c20d86fd08ce084e34489cc841f22442d380a702090836101810d0a0d082e154816a81932dbc06380c883bb05e4104400f801e02a42e4801d07f605e4056820b03ba2dbc0e490630155082e31f80a9003a0fec2e4816b06e6072410c80aa83bb16f4205407b8b8e2a7a007c161020e003c0ee863f00f6172204ec00d01e2060203dc1e7013a05540ec807b26be4e8203dc52b0045003e00781070b91003e05b81dd0c7e05ac0f3851f04160dcc0aa809d02be07644798023001e1e1c03d420b816e077431f81e707f61e4c064820b25aa136a105c01709b507760ee8209803a0fea0eec0a902f202b40dc85c90b1205ac0f3815f02c207640ee852b0d1a37947e2873505d210f208ac1150051080606a85a682f317240bc85c9018e08045b7820905b602d20d4c85103521bf420c81868413031c1008b6f0b9217dc2d581c9242602aa100c00b0c160d144b880b5157618fc1a7871507b20c1c0e4808308c20bba0bcc0c702f107fe101850683f702bc9938130825f080c28140a7825e029a0fcc12f1521055e0978156814704bc05141f7825e1522093c12f024d00fe097803e812f04bc04b41eb825e15820dec12f0379043e097822a80c3043c030410d821a018204cc09900c1079e172806081e303c403041e18a8601820e6c53700c105460a8806082b7056c030416582ca01820acc15900c1050e0a18060828b0514030414f829e01820afc15f00c105360a6806082c3058403041cb843e018208cc11900c1046e08d8060823b04740304115822a0182073c0e700c103b6076806082ab)))) (q (q (ReplayFast.packedGroup 6 0x1fdc088808106da205a035c23d05e639bc72d86e1071239b47388e630df21e12030c52f0321012e024867100a600b42f680930302002a024c06b007e19c4029803b047a0124a6786f302d2077c0db81b51062025c0308a5302f203dc362404980d617c401f8019047a01242d281b7036620c4052804b024a0eb2024c11f014a19c4029803b0b120be411e819303420124071406b8ce2014c01d823d00d603c42648169015a20c2035c03f004219c4029803b05f201ac0db81df299e05c4052406b8b1208f40b48029093617cc05f81ed012e018401582bf148d00fe3388053005b550409c402581ba025a010c60d001500660168019047a014c8e882f90b12034403580290ce200ec01280db00da0a44010803f0fe201fa010c23d00a600a4338803b0b120be401040db82d6474411e80530052132405681d9013e162c06d40ad8ce2014c01d858905f200fc03f80d50e7a02ba036c16b003208f402991d105f21624068806b005219c401d802509721afc26380ad00da0152056c589013e02b406dc52f00e31a347e2406b83e603ac14784d1097100863f88890803300b4010802501a21624029867105f208f401f806b037a181400c9141021e07bc88f85f30932130c02a812700db1fc4841406b812606f201fc16b00a619c409c852f010e0bcc263806c805b07ac0124021804a07ac012803f0246014c051806500421b6c0168fc8804b009406880530ce201ac2638061027201b6891800a80d703c4036806b005501b607880d10b12014c338823d057e0ac40358a47074a036c17b806d0c0a182409c80d509e2014c33882f900e101b652383a505ee0bfc11e805301b6162433882f910121144036807180764cba036ca4709e2072c2c8402581e21624029867105f208f4012803b02a201b43ab8a4721061afc3f8406d81a205440a791d100a603c42c482f909a212e40368182804b054407880d10b12014c33882f9047a00942ef81ef03e21d5c52384ed00e21afc11780190fe2169a012c0d10b12014c17c823d09a201b407283a313e60bf408a802481cb0a3c0c190bf09e20844096406d8b12014c33882f9047a0464036811b0b220ac4148813b08f61f4a06dc9f3285a1282035c16101b616240298671047a03943ab806700d603f2072c0f10b1202b411e82f900a6034406d860901ca13440af813a81fb03c411e8a470d7e2702072c1cd223e125c450875681b703c4068858900a619c417c823d02724b4c03080990eae03f40af813b272231dc05240d18ea6002a062c2b90b7e08ba059ce6503d6399405981651cf502ce0598e5d018a0ad473f86e11d02114c73e40c581a2031471640d18166397415582af1c922ad473f40c58166397473289a11d0102ce14480b313fe0a84724818b1d0102ce73280db1cfa1cfc06d8e7d018a39fc74082890166056406840b38cee1a644c586651c5a146c059813d1cf2014c09280e5253a002a06dc0c51cfe1b8473d8e8102d61a3408686da818b3a0434e82c1057e38b472480b3006e036c3d1906b049e3a0c333873f1cfa45749d381630d023924188832d0d06031437a8e8281cb07ac7418e7b01ca39fc329816d1c9219944c589bb1c5a079472e84af0d32124406b416d9cf63a0c0728e7f055a05b471684af006e035c924824e82db051435340e59a9635244de816d1cba0b0415f8e2d1c9202cc01b865b065a093c00e87e70a521e9c072417784f239aa00ec01d103505d600e895e82df007427b413d803a0ce2099c01d2199044600e82c8821300744ca40fb803a258a07ac01d12e9039600e82a281c300742e940df803a15b206dc01d01b5035e00e80e080e7007426c406f803a2e62034c01d1515018e00e83ce808f00744da4023803a0e4a00fc01d06ad00662df85b70271004e06781368023003409e4007803a14c411187f707ad000600e85af000e18340b38013000200440ce818d223a3df481c878700a200a40b980688023007400085af000e18340b3801102e20b3c00c819e80230074000800d01e6525c2d7860d0e2a1d6c9c188c506aa447c0344001803a05ac2d780070ee218340b38001031a012c88e87870b3e1b6c011806306e61732000c00702ce00049c18787033e05c2000c01d0b5e001c0b3800d00020e5c159873f03364d5c1454007803a00340088007003e16bc0b580470562533c547873f12b64d5c4054047803a01cc037816b0b5e007c0038011001a1dc439f806902521a3402382b325d901ce00e85af00220734034406f8022007438f85ae80d31b6c7af40478c1a059c0ab857923f500f60b7802880770ae42de8138803f001c00f817f0e021e1c0c3401f803a004453685ae80331e1c5364007803a18340b38007003e02ec07280190022003412e94990f0e1c6415e85af02d600d63468fd1063a3e8a00fc01d0032001c008860d02ce0034a6793830f0e25f427089450b5e05ac24b91350d1a1cfc36d83231e520c6c7eb4019819e001c008860d02ce00640bf91350bde007a00cc00f025200440b3801902e202ec3a8860d02ce001c072800d04ba1e1c31687190daa0af43b78f9880331d6c09481670026006438686db0d5d006639f800701a600640298045091500669a380068023004406780190eb600440308771001a00f4000804700de00d401d934f288e189407986f5077e) (ReplayFast.packedGroup 6 0xac402086e1003a0014018806b02be38ea035c6e10d12052c97281a302d50106370850b0d123fd4771836f002219440358175003a3c14002814b00620102035c32b065a3cdc02f8ffa8073145401c404d88be0b6201cc0130dc2142c0cb8fc10f2a0132009c6e10a16004c01c806b032e234477980f50f2a3b1a035c5150073004c34484190a16116416c864f0dc200e403582b305623b8c756807da6163acc13b816a80d7004400986e10c9e116401c8ec7056e3d5428581970d12106416c809902d64c1c249401388b2193c04382b5057600e476484590a161a2403e8012807300442568039084241ec06b40138d121064285845900d6414c101801280fb01f4067805c80fb034c1019052802f005c334805280f301e4195832d0ebe3c7a03cc75f1e11000e054807d0a62025c30981bd000601e40ec804b03d63eb46ec8f15017a00940858fab13ce1cec7da832f13c501e603e8531012e06f4001808d010202f403c80ad040606d4309873d0b4e07ac6ec408183d63eb2001c16b00060a0413d868d0d1206f42e383730112025c03e8531009602dc01294650102219485680a50e5251ca05bc5c7036a184c02580b70b2e168439a813f026e008479e40b78b8e02963a287170149000e0de816b0b8e0dcc044836d012e06d4309807d0a62012c05f81d9016e0324174800313ce52fc0f58fc48007386c0018de4819314c439a80a7279a28d205bc531004a519405b40bf837a05ac2e383730112025c0da807d0a62077c0cc80b7a79a0202046c5c7037901861b980888007000c030407d80fa025a03cc0bd009601e203ec1bd00fa171c39a81c100fe14a40b581eb011a02241b98fad1bb20e9c05681030145023603e807f0a5202dc62b88b30016223c065407d811a18aa03cc0ad004a080c3854015801600cc00a801100f20f4411b803f0192081ca35836700fa02fc04440c998de0e9c03e8abb011101e600881b1011500ce054807e802b002c00a877100fd0056053800b002a00fc01983cb17a2011438a807880670044007808110d6223c022803302f6214437e91fd139900ce0078045006609640444001800226fa05ec00103f102b600081f680bb000402e40ab800207ea00dc0010035005e0008016814f000405e409f80021a5a04dc00107e1024e0008348811700042ab4087800205f2040c001073d01fe000843280fb0004a53406b80024d6a02fc0012081014e00086c8808b00044f5403f80020dea016c001015500560e2808a802300042948531015210ca006c1e7045d001e064802a8003002c00a80010c1a059c003801100a6137a003c0010e2e003400a8167007e03ac306800111d21d94003819e802b002c035805f009605ac03e84cf0596038c26680eb000216240168129010e01fc38b80d10b8e1cf44748765018e08fc2f48015008a0354733407f81520004097805f009605ac01681290d1a01ac03e80e3097e1334079807f1bce275411080a7015a1d6c0908a3b0b8e2294049402d800202a4035805f009605ac03e84cf0596038c07980eb02ae00b4040807e805b08840a0809b013e00b4381818f0355038e035808b815206f2007c08b001d03861c0864481bb0a4c00740db87020f6206cc38103d103561c0834a81a3062400740c78702038205fc78b001d02de844800e815b4c7c00740a3a24e003a04ec753001d024e1c081d081070fcc007408180021c5c07b80ef034d01fe000806b009602a40de802500fe1a3415c848b0b421c5c1d6407f80d6012c02f80a9037a133c16580f301d60094a0882b9091603540b4802880fb07ac035405f8c46012c01280a500fa0002022c05f0e7e06dc0ea803b008a029a036d23b0a3501ae035806d001a0004078802500fb1c5c0c3406d80d60784052406b80d6059c005406b80160274029800080cf548c01040618e7e00ea02fc7430879014e38b80ba809b548c166404b801a002a024c2b903ce04c201fc4dd00420b32016c067036a028a012c16b005a07ac0108025024604941af402d80420594012812502460f32012c021007e056c0b282cd005a01442798024807f008401f81eb09e500fe05481f880770e5c1a18088804b0b3433480c7004900b633480b6804b26fc026836280431e1c003801b0015001e054800709e100663a280ff0b4d001e11e80530042001c01f809b01b2079c09180190ce200ec2c482f9005a0b0c15e8831033606cc10780250fdd00b611e80530042001c01f809b03ce048c338803b0b120be401681b5041e1fc406e86bf0932294c2f9402d800e00fc0f38097003319c4029802d000e008433880190b120be411e8123020a036410d89e703b21ccc02482e10d8a191c52986a5057a066a024c589047a1cec19f86f70d8a191c24c85f309be03ac0fa4007804219c4029803b00320124003804b007e024c0bc80af0b4253a4a6783ac8097014c338802d0ce2014c01d804b020e0be411e809304362a7c2c494e900fa020c0b481b707ba017c82d80288097162402982f900d5001e024816b020e00843388053007600642c482f900960b0c15b82bd0992086c030806d000e01ae0e9847b0e7a24d2003c671001e041c0b5806b00c2014c01d8a9f000e3e4c1c2808308c9001e0838135000d01b62f880af0336080c0dd4007820e14740b58671047a03fc1708785000e)) (q (ReplayFast.packedGroup 6 0x260e28005801202a403480110016003c00280a0801700240068091002202a403488e710ca211c00a80a1023a42b462b8553014602e2004c00d0152002c02580170caa006c4738865108e024c00a826d0002009496a8ae1010a00240b5401b802e1954008800f000a09b200bc0110391003e0868000801b006c054800d00d22494050400d82d600340fe801728a2003a00bc011026611cc00e801704f609f434681e70165006e025800b002202a4000810d0a16009496a800d02d60e5403780098d1a4b144448893215a21043b685830035001e0038008803f25c4004400580122504002401d8e4a001200dc417000900666998008802f02540024015a3aa0012009c379001100361e9800880070f5400440018012000c0068015004600340008019001500360098001800a0054025800d023a005c10180a90caa024c11780490286008451a82cd058a21ac358888f00021baa00bc023000a1a2400587710caa45fc435888f245100560a78013000a05640af804b02d6003427285210d1a00543538edb1d163c0402c80fb0162044a00ac00502d61a34290800b1fee141428380150c22007400b86610175005e2d1858f0cbe01b2006c00503fa05ac00b85210d1a0034004800b0ee208bc1ea8ff1066e27347f3871700c1003600b800b001a006600e862f0cbe198405d844c801b00440a7800c802f0044006800b0c22080c067805d01ee004c0a581170236051403a801b002e005439f873d018600ec00c80510079005e005801b00960e32009c00b0406033c02e86a704190036002800902d60044006804b01da039c00581fd0c221dc411785c70026148400f8de50e7e1cf40618fad06e602240aa816922aa00a40ca82788027171c308820303ce012402e80ab0cc603dc2aa860b0e2a120438d802f07ba0062006c01103fa004c0548017059a002c0ae82c50d46099c308822f004e080c00680c5015e1fc401c8453002a169c0e9803a804f00140b58521003e4264a984017859a00ac11781d9007200ea009c06700161dc400881fd045e004c10180488027005c009802382d6007e002852100e1004e00886650026052400ec4d30a35004e002852103fa08bc008805502d601ec009401784ce00440fe804f002e02a411781d903a6076c02a8117023600a40b9818f011205aca6785670069005e005801103fa031403a8771001900562ca8d848027053c0a4815125fe05dc7d6401180060022007ca3500090026002800f0e9a02a405a85f90012007c1f080d918950026002800f015202d400880730026080c30885250bf2002c06f8009004606d400a806301b61cbc93385ab008e182c38a92d513de03e401740158012008c0da8005001e02a405a801100e6004c10186110a4a315c45a90e10e6a27bc90180468027001400780a9016a17e46358616802300142fc947c801f001405480b5001e01dc00f400f801e00240e48022801f001405480b50a4a17e40048023001602745bd801f146a51ac4358657111e003c06e80a30dce011c0448101119e12c40134009800a071405481bd016a08bc29285b32522219442390ad0012004462b80a28023001405481c5045e02d429285f928d6195a004c0050202047492c8072800b00b400a80050012072401f4009815201fc2d981ad000d001601980051846022a003c3d503090016002808b007e029c0038bdf0089001e005800f15761a12002c12b0115000604382bb156a0ad4008868900023d4400280070616051c7ab4007810e00947a78e4708ba3aa477380fb0f461e6c0d79492800b021c15a8001156a00440b08f508003021c15d8001056a0044761800502c238aa002c087056a000415d80111d860094760845d0506353402c81511d35000604382bb156a1a8c15a80110d1200dc004801301d239ac00b86690cf20a0c00280530fca1f9c40c879d011e001c00083c100a201e2009c009010e0ad400980178ca222b40b74013801202c40b58087056a0a0c0a88e348013021c15d8ab5056a00e43288ab5010e0ad400480b102ea05bc140859c8013004404382b50d46005c0098651001205847784009806e021c15d8ab5056a09040a680c11f960cb4127801d0fbe001400487c7006100e63af809e806301940668f19008600a40b98fa10dde038417a40139f7a05347774011802600e404382b50d462ad415d8031002e3b047a780110ca201040ba81491ddd01061908faa806300e404382bb156a0ad4344801100823b247ab8e71021200140184041956a021c15a805680731b84020804d00263f0401c80210a16065c3448057a6ae0c2a026c0130dc201047e0803900420b34008815480830044009803905660ac402086e100ae3b647b68651009a052c9858eff1f1602c413b816e809b1b842858689009a3a2202bc03900260acc15880410dc2017c756806b1c6600c402b805b260e3aca035c03905620acc370805f1d5a004c03e804080bf00e400982b305620104370805f016201ac328810902de09dc140808126163e1a040c2811cfd01ae02f815f002600e415982b100821b843448e4f08be03ec3d1879b29264d5c0a9405f8072004c15982b100821b84344805f1dd2052c972815302d5017e01c801305660ac402086e100d60cac196805f02964b940f1816a80bf3b9402f8f0680d7194401c80130566) (q (ReplayFast.packedGroup 1 0x16cc0034001800a000400f862a80030024005808301460044000814f02a2000c7db400b82d6031c3a6800500260062004c009045d000628580010135) (ReplayFast.packedGroup 0 0xa902d600140098001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33561 : (runProg 6 (evenMask 217) (s33561,get4 s33561 0) p33561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h62 h63 h64 h78 h80 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4733 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1625,(R Z5316 u84 84),Z1625,Z1625⟩,⟨(R u45 Z2338 45),(R Z6542 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z156,Z3813,Z156,Z156⟩,⟨Z1004,(R Z4911 u78 78),Z1004,Z1004⟩,⟨Z1880,(R Z5501 u62 62),Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R (R Z6845 u55 55) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,(R Z4143 u78 78),Z300,Z300⟩,⟨Z1292,(R Z5049 u62 62),Z1292,Z1292⟩,⟨Z2043,Z5738,Z2043,Z2043⟩,⟨(R Z2970 u60 60),Z7158,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z472,Z4444,Z472,Z472⟩,⟨Z1466,(R Z5157 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2216 43),(R Z6124 u24 24),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3321,(R (R Z7509 u24 24) u55 55),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z813 80),(R Z4768 u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1754,(R Z5363 u84 84),Z1754,Z1754⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6664 u55 55),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R u30 Z1100 30),(R Z4940 u84 84),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u109 Z1936 109),Z5612,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2713 113),(R Z6905 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z344,(R (R Z4184 u62 62) u78 78),Z344,Z344⟩,⟨(R u30 Z1318 30),(R (R Z5077 u78 78) u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u56 Z2061 56),(R Z5777 u62 62),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2990,(R Z7238 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z508 u78 78),(R Z4505 u62 62),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1515 u94 94),(R Z5195 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2238 107),(R Z6304 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3372,(R Z7637 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4832,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5406 u62 62) u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z6758,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4000,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,(R Z4964 u62 62),Z1137,Z1137⟩,⟨Z1975,(R Z5661 u62 62),Z1975,Z1975⟩,⟨Z2777,(R Z6975 u24 24),Z2777,Z2777⟩⟩,⟨⟨Z380,Z4220,Z380,Z380⟩,⟨(R Z1358 u94 94),(R Z5097 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2088,(R Z5982 u24 24),Z2088,Z2088⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7407,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4536,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z5220 u62 62),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6406,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3432,(R Z7669 u24 24),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z4863,Z936,Z936⟩,⟨Z1858,Z5455,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6812,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z271,Z4080,Z271,Z271⟩,⟨Z1241,Z5004,Z1241,Z1241⟩,⟨Z1994,(R Z5700 u62 62),Z1994,Z1994⟩,⟨(R u56 Z2852 56),Z7025,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 Z397 80),Z4318,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1410 u92 92),(R Z5132 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2170,Z6034,Z2170,Z2170⟩,⟨(R u128 Z3196 128),Z7442,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4583 u62 62),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5262,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2319 109),(R Z6466 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3489,(R (R Z7745 u55 55) u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z751 80),(R (R Z4752 u78 78) u84 84),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u128 Z1660 128),(R Z5322 u84 84),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2360 109),(R Z6562 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z161,Z3826,Z161,Z161⟩,⟨Z1042,(R Z4915 u78 78),Z1042,Z1042⟩,⟨Z1886,Z5592,Z1886,Z1886⟩,⟨Z2628,Z6865,Z2628,Z2628⟩⟩,⟨⟨Z309,(R Z4147 u78 78),Z309,Z309⟩,⟨Z1302,(R Z5061 u78 78),Z1302,Z1302⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R u124 Z2975 124),(R Z7190 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z480,(R Z4463 u62 62),Z480,Z480⟩,⟨(R u30 Z1471 30),(R (R Z5163 u62 62) u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6182,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3325,(R Z7543 u55 55),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 Z823 80),(R Z4784 u84 84),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1770,(R (R Z5371 u62 62) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2499 49),Z6694,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3875,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1105,(R Z4944 u84 84),Z1105,Z1105⟩,⟨Z1953,Z5626,Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z6934 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4202,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1322,(R (R Z5081 u78 78) u84 84),Z1322,Z1322⟩,⟨(R u56 Z2065 56),Z5797,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2999,(R Z7252 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z512,Z4514,Z512,Z512⟩,⟨(R u30 Z1521 30),(R Z5199 u84 84),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2242,Z6332,Z2242,Z2242⟩,⟨Z3380,(R (R Z7644 u24 24) u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z905,Z4843,Z905,Z905⟩,⟨(R u107 Z1818 107),Z5433,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z6783 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z244,Z4012,Z244,Z244⟩,⟨(R Z1145 u94 94),Z4985,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1982,Z5666,Z1982,Z1982⟩,⟨(R Z2781 u120 120),(R (R Z6979 u24 24) u55 55),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z384 80),Z4236,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1362,(R Z5117 u78 78),Z1362,Z1362⟩,⟨(R Z2099 u120 120),(R Z5990 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7420 u55 55),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4548 u62 62),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1575,Z5239,Z1575,Z1575⟩,⟨(R u45 Z2299 45),Z6426,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3451,(R (R Z7675 u24 24) u55 55),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4878,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1864,(R Z5462 u62 62),Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R Z6822 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,(R Z4113 u62 62),Z277,Z277⟩,⟨(R (R Z1251 u87 87) u120 120),Z5012,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R Z2017 u47 47) u55 55),Z5711,(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),Z7078,(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z406,Z4332,Z406,Z406⟩,⟨Z1415,(R Z5139 u78 78),Z1415,Z1415⟩,⟨Z2177,(R Z6054 u24 24),Z2177,Z2177⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7451 u92 92),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4616 u62 62),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u63 Z1591 63),Z5269,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2323 109),(R Z6476 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3496,(R Z7755 u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z758 80),(R Z4757 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5347 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6614,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z165,Z3830,Z165,Z165⟩,⟨Z1077,Z4922,Z1077,Z1077⟩,⟨Z1890,Z5600,Z1890,Z1890⟩,⟨(R u124 Z2662 124),Z6872,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4154 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1307,(R Z5065 u78 78),Z1307,Z1307⟩,⟨Z2053,Z5761,Z2053,Z2053⟩,⟨Z2982,Z7200,Z2982,Z2982⟩⟩,⟨⟨Z489,Z4475,Z489,Z489⟩,⟨Z1504,(R (R Z5170 u62 62) u78 78),Z1504,Z1504⟩,⟨(R u107 Z2229 107),(R Z6194 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3337,(R Z7571 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u80 (R Z827 u78 78) 80),(R Z4794 u84 84),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1775,(R Z5376 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6725,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,Z4953,Z1122,Z1122⟩,⟨Z1962,(R Z5636 u62 62),Z1962,Z1962⟩,⟨Z2734,(R Z6947 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z354,Z4208,Z354,Z354⟩,⟨Z1327,(R Z5089 u78 78),Z1327,Z1327⟩,⟨(R u56 Z2069 56),(R Z5826 u62 62),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7275 u55 55),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4524,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1527 30),(R (R Z5206 u62 62) u84 84),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2247 43),(R Z6356 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3394,(R (R Z7648 u24 24) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z4851,Z926,Z926⟩,⟨(R u107 Z1830 107),Z5438,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R Z6794 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z257,(R Z4052 u78 78),Z257,Z257⟩,⟨(R u23 Z1160 23),Z4992,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1986,(R Z5678 u62 62),Z1986,Z1986⟩,⟨Z2785,(R Z6997 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z388 80),(R Z4248 u62 62),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1383,(R Z5121 u78 78),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6005,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7428 u24 24),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4562,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 Z1579 63),Z5247,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2310 45),(R Z6440 u55 55),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3458,(R Z7680 u24 24),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z988 u87 87),(R Z4892 u62 62),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1870,Z5467,Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R (R Z6826 u24 24) u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,(R Z4122 u78 78),Z289,Z289⟩,⟨Z1276,Z5016,Z1276,Z1276⟩,⟨(R (R Z2022 u47 47) u55 55),Z5719,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R u49 Z2911 49),(R Z7112 u24 24),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4421,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1421,(R Z5143 u78 78),Z1421,Z1421⟩,⟨Z2202,Z6074,Z2202,Z2202⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7476 u55 55),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4644 u62 62),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1604,(R Z5275 u62 62),Z1604,Z1604⟩,⟨(R u109 Z2327 109),(R (R Z6484 u24 24) u55 55),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3517,Z7803,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z809 80),(R Z4761 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1731,(R Z5355 u84 84),Z1731,Z1731⟩,⟨(R (R Z2457 u16 16) u47 47),Z6646,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z174,Z3843,Z174,Z174⟩,⟨(R Z1091 u87 87),Z4929,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),Z5608,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R Z6878 u55 55),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z331,(R Z4168 u78 78),Z331,Z331⟩,⟨(R u30 Z1312 30),(R (R Z5071 u62 62) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u56 Z2057 56),Z5768,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 Z2986 124),(R Z7232 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z501,Z4492,Z501,Z501⟩,⟨Z1509,(R Z5178 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2234 107),(R Z6222 u55 55),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3352,(R (R Z7575 u24 24) u55 55),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4811 u62 62),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,(R Z5392 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1128,Z4957,Z1128,Z1128⟩,⟨Z1967,Z5653,Z1967,Z1967⟩,⟨(R Z2759 u62 62),Z6967,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4213,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1353,(R Z5093 u78 78),Z1353,Z1353⟩,⟨Z2080,Z5954,Z2080,Z2080⟩,⟨(R u107 Z3045 107),(R Z7399 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4532,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1536 30),Z5213,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u107 Z2270 107),Z6386,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3412,(R Z7663 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z931 u84 84),Z4859,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1849,Z5448,Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z6802,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z4074,Z267,Z267⟩,⟨(R (R (R u23 Z1171 23) u24 24) u55 55),Z4997,(R (R (R u23 Z1171 23) u24 24) u55 55),(R (R (R u23 Z1171 23) u24 24) u55 55)⟩,⟨Z1990,Z5688,Z1990,Z1990⟩,⟨(R (R Z2836 u87 87) u120 120),Z7018,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z393 80),(R Z4276 u84 84),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1399,(R Z5128 u78 78),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6014,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3153 u127 127),(R Z7432 u24 24),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u80 Z602 80),Z4570,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u23 Z1583 23),Z5253,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2314 109),(R (R Z6454 u24 24) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3464,(R (R Z7694 u55 55) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨Z997,(R Z4906 u78 78),Z997,Z997⟩,⟨Z1876,(R Z5486 u62 62),Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z6841 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,(R Z4130 u78 78),Z296,Z296⟩,⟨Z1283,(R Z5034 u62 62),Z1283,Z1283⟩,⟨Z2032,Z5726,Z2032,Z2032⟩,⟨(R u113 Z2937 113),(R (R Z7134 u55 55) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z455,Z4427,Z455,Z455⟩,⟨Z1430,(R Z5150 u78 78),Z1430,Z1430⟩,⟨Z2206,(R Z6092 u55 55),Z2206,Z2206⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R Z7504 u24 24),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩,⟨⟨(R u30 Z688 30),Z4676,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1621 u127 127),(R Z5301 u62 62),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2331 45),Z6516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3536,(R Z7846 u55 55),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4741,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u30 Z1626 30),(R Z5317 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2356 109),(R Z6548 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z158,Z3816,Z158,Z158⟩,⟨Z1005,(R Z4912 u78 78),Z1005,Z1005⟩,⟨Z1882,Z5587,Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z6846 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4144 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1293,(R (R Z5057 u78 78) u84 84),Z1293,Z1293⟩,⟨Z2044,(R Z5741 u62 62),Z2044,Z2044⟩,⟨(R Z2971 u62 62),(R Z7160 u55 55),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z475,Z4450,Z475,Z475⟩,⟨(R u30 Z1467 30),(R Z5158 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2222 43),Z6140,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3322,(R Z7523 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z820 80),Z4774,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1755,(R Z5366 u84 84),Z1755,Z1755⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6674,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z188 u84 84),Z3861,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1101,(R Z4941 u84 84),Z1101,Z1101⟩,⟨Z1939,(R Z5615 u62 62),Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z6911,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4194,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1319 30),(R (R Z5078 u78 78) u84 84),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2062,(R Z5781 u62 62),Z2062,Z2062⟩,⟨Z2991,Z7246,Z2991,Z2991⟩⟩,⟨⟨Z509,(R Z4507 u62 62),Z509,Z509⟩,⟨(R Z1516 u94 94),(R Z5196 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6310 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3375,(R Z7638 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4836 u62 62),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1801 43),(R (R Z5410 u62 62) u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2517 113),Z6759,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4004,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z4979,Z1140,Z1140⟩,⟨Z1976,Z5663,Z1976,Z1976⟩,⟨Z2778,(R Z6976 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z381 80),Z4224,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5100 u62 62) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2090,(R Z5984 u24 24),Z2090,Z2090⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7411 u24 24),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4545 u62 62),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u30 Z1545 30) u62 62),Z5235,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6410 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3433,(R (R Z7670 u24 24) u55 55),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z941 23),(R Z4866 u62 62),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1860,Z5456,Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z6818 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z272,Z4084,Z272,Z272⟩,⟨(R (R Z1248 u84 84) u87 87),Z5006,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1995,Z5708,Z1995,Z1995⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R Z7031 u55 55),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z398,Z4326,Z398,Z398⟩,⟨(R Z1411 u92 92),(R Z5133 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2173,Z6042,Z2173,Z2173⟩,⟨(R u128 Z3198 128),(R Z7447 u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4584 u62 62),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u63 Z1588 63),Z5263,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2320 109),(R Z6468 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3491,(R Z7748 u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z752 80),(R Z4753 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z5325 u62 62) u84 84),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 Z2361 109),Z6606,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z162,Z3827,Z162,Z162⟩,⟨(R u23 Z1044 23),(R Z4916 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1887,Z5593,Z1887,Z1887⟩,⟨(R u56 Z2640 56),Z6869,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4148 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1304,(R Z5062 u78 78),Z1304,Z1304⟩,⟨Z2049,Z5755,Z2049,Z2049⟩,⟨(R u124 Z2976 124),Z7191,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z484,Z4472,Z484,Z484⟩,⟨(R u30 Z1474 30),(R Z5165 u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2226 107),(R Z6186 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3326,Z7548,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨(R u80 (R Z824 u78 78) 80),(R Z4789 u84 84),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1771,(R Z5373 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R Z6719 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3880,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u30 Z1112 30),(R Z4946 u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1955,Z5627,Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z6940,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4203,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1324 30),(R (R Z5082 u78 78) u84 84),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u56 Z2066 56),(R Z5809 u62 62),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7254 u55 55) u92 92),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u43 Z519 43),Z4515,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1522 30),(R Z5201 u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2243 43),(R Z6340 u55 55),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3382,(R (R Z7645 u24 24) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,Z4844,Z906,Z906⟩,⟨(R u107 Z1819 107),Z5434,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6787,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z4020,Z247,Z247⟩,⟨(R Z1146 u94 94),Z4986,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1983,Z5667,Z1983,Z1983⟩,⟨(R Z2782 u120 120),(R Z6980 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z385,(R Z4245 u62 62),Z385,Z385⟩,⟨Z1364,(R Z5118 u78 78),Z1364,Z1364⟩,⟨(R Z2100 u120 120),(R Z5992 u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7424 u24 24) u92 92),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R Z587 u16 16),Z4554,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 Z1576 63),Z5241,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2300 45),Z6430,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3452,(R Z7676 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z4884,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1866,Z5464,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z6823 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,(R Z4114 u62 62),Z283,Z283⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5013,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R Z2018 u47 47),Z5712,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7092 u55 55),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4350,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1416,(R Z5140 u78 78),Z1416,Z1416⟩,⟨Z2178,(R Z6056 u24 24),Z2178,Z2178⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),Z7466,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4626,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5270,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u109 Z2324 109),(R Z6478 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R (R Z7756 u55 55) u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z764,(R Z4758 u78 78),Z764,Z764⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5350 u62 62) u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6620 u55 55),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z166,Z3831,Z166,Z166⟩,⟨Z1078,Z4925,Z1078,Z1078⟩,⟨(R u45 Z1892 45),Z5602,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2668 124),Z6874,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z322,(R Z4156 u78 78),Z322,Z322⟩,⟨(R u30 Z1308 30),(R Z5066 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2054,Z5762,Z2054,Z2054⟩,⟨(R u124 Z2983 124),(R Z7215 u24 24),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z495,Z4476,Z495,Z495⟩,⟨Z1505,(R Z5172 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2230 107),Z6202,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,(R Z7572 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u80 (R Z829 u78 78) 80),(R (R Z4797 u62 62) u84 84),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1777,(R Z5377 u84 84),Z1777,Z1777⟩,⟨(R u113 Z2509 113),Z6727,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1124,Z4954,Z1124,Z1124⟩,⟨Z1963,Z5638,Z1963,Z1963⟩,⟨(R u56 Z2737 56),Z6955,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z357,Z4209,Z357,Z357⟩,⟨Z1341,(R Z5090 u78 78),Z1341,Z1341⟩,⟨Z2076,(R Z5830 u62 62),Z2076,Z2076⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7280 u55 55),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4528,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1530 30),Z5209,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u43 Z2249 43),Z6372,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3395,(R (R (R Z7649 u24 24) u55 55) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z4853,Z927,Z927⟩,⟨Z1833,(R Z5441 u62 62),Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z6796 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,Z4056,Z261,Z261⟩,⟨(R u23 Z1162 23),Z4993,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1987,Z5681,Z1987,Z1987⟩,⟨(R Z2786 u120 120),Z7010,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z389,(R Z4254 u84 84),Z389,Z389⟩,⟨Z1385,(R Z5122 u78 78),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6006,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u109 Z3141 109),(R Z7429 u24 24),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u80 Z592 80),Z4564,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u23 Z1580 23),Z5248,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2311 45),Z6442,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3460,(R (R Z7682 u24 24) u55 55),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,(R Z4896 u62 62),Z991,Z991⟩,⟨Z1873,Z5468,Z1873,Z1873⟩,⟨Z2575,(R Z6827 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z292,(R Z4124 u78 78),Z292,Z292⟩,⟨Z1278,(R Z5019 u62 62),Z1278,Z1278⟩,⟨Z2026,Z5720,Z2026,Z2026⟩,⟨(R u113 Z2924 113),(R Z7114 u24 24),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4423,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R (R Z5146 u62 62) u78 78),Z1424,Z1424⟩,⟨Z2203,Z6078,Z2203,Z2203⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7479,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u109 Z664 109),Z4652,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1610,Z5286,Z1610,Z1610⟩,⟨(R u109 Z2328 109),(R Z6486 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3521,(R Z7805 u55 55),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3603,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z810 80),(R Z4762 u78 78),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1742,(R Z5357 u84 84),Z1742,Z1742⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6654,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z176,Z3845,Z176,Z176⟩,⟨Z1093,Z4931,Z1093,Z1093⟩,⟨(R u109 Z1925 109),Z5609,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),(R Z6889 u24 24),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z333,(R Z4170 u78 78),Z333,Z333⟩,⟨(R u30 Z1313 30),(R (R Z5073 u78 78) u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2058,Z5769,Z2058,Z2058⟩,⟨(R u124 Z2987 124),(R Z7234 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z505,Z4493,Z505,Z505⟩,⟨Z1510,(R (R Z5181 u62 62) u78 78),Z1510,Z1510⟩,⟨(R u107 Z2235 107),Z6226,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3353,(R Z7576 u24 24),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4826,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R (R Z5395 u62 62) u84 84),Z1781,Z1781⟩,⟨(R u113 Z2513 113),Z6744,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3978 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z4958,Z1131,Z1131⟩,⟨Z1970,Z5655,Z1970,Z1970⟩,⟨Z2768,(R Z6968 u55 55),Z2768,Z2768⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4214,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5094 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2082,Z5956,Z2082,Z2082⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7401 u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4533,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1540 30),Z5214,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6392 u55 55),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3415,(R (R Z7664 u24 24) u55 55),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z932 u84 84),Z4860,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1850,Z5449,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z6806 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z4076,Z268,Z268⟩,⟨(R (R (R u23 Z1172 23) u24 24) u55 55),(R Z5000 u62 62),(R (R (R u23 Z1172 23) u24 24) u55 55),(R (R (R u23 Z1172 23) u24 24) u55 55)⟩,⟨Z1991,(R Z5691 u62 62),Z1991,Z1991⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7022,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4305 u62 62) u84 84),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1407 u92 92),(R Z5129 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6016,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z3185 128),(R Z7434 u92 92),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u80 Z604 80),Z4572,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1584,(R Z5256 u62 62),Z1584,Z1584⟩,⟨(R u109 Z2315 109),(R (R Z6456 u24 24) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,(R Z7695 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3794,Z146,Z146⟩,⟨Z998,(R Z4908 u78 78),Z998,Z998⟩,⟨Z1877,(R Z5492 u62 62),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z6842 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4132 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1284,Z5036,Z1284,Z1284⟩,⟨Z2035,Z5727,Z2035,Z2035⟩,⟨Z2942,Z7146,Z2942,Z2942⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨Z1434,(R Z5151 u78 78),Z1434,Z1434⟩,⟨(R u43 Z2212 43),Z6094,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3317,(R Z7506 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R Z693 u16 16),(R Z4685 u62 62),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5305 u62 62),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2333 45),Z6518,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3540,(R Z7849 u55 55),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z749 u16 16) u47 47),(R Z4749 u62 62),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5319 u84 84),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6554 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z159,Z3817,Z159,Z159⟩,⟨Z1009,(R Z4913 u78 78),Z1009,Z1009⟩,⟨Z1884,Z5588,Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z306 23),(R Z4145 u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1296,(R Z5058 u78 78),Z1296,Z1296⟩,⟨Z2046,(R Z5745 u62 62),Z2046,Z2046⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7167 u55 55),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z477,Z4452,Z477,Z477⟩,⟨(R u30 Z1468 30),(R Z5159 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2223 43),(R Z6160 u55 55),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3323,(R Z7526 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z821 80),Z4778,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1756,(R Z5367 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6676,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R u30 Z1103 30),(R Z4942 u84 84),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1943,Z5617,Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z6914 u55 55),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z348,Z4196,Z348,Z348⟩,⟨(R u30 Z1320 30),(R (R Z5079 u78 78) u84 84),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u56 Z2063 56),Z5789,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2992,(R Z7249 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u78 78),(R Z4508 u62 62),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1517 u94 94),(R Z5197 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2240 107),Z6320,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3376,(R Z7639 u24 24),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z4839,Z883,Z883⟩,⟨Z1807,Z5431,Z1807,Z1807⟩,⟨(R u113 Z2518 113),Z6779,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4008,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1142 u94 94),Z4980,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1979,Z5664,Z1979,Z1979⟩,⟨Z2779,(R Z6977 u24 24),Z2779,Z2779⟩⟩,⟨⟨Z382,Z4228,Z382,Z382⟩,⟨Z1360,(R Z5115 u78 78),Z1360,Z1360⟩,⟨Z2093,Z5986,Z2093,Z2093⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7417,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z565,(R Z4546 u62 62),Z565,Z565⟩,⟨Z1572,Z5236,Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z6418,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3434,(R Z7673 u24 24),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R Z4874 u62 62),Z960,Z960⟩,⟨Z1862,Z5458,Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R (R Z6819 u24 24) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z273,Z4096,Z273,Z273⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5007,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1996,Z5709,Z1996,Z1996⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z7049,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u80 Z399 80),Z4328,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1412,(R (R Z5136 u62 62) u78 78),Z1412,Z1412⟩,⟨Z2175,Z6046,Z2175,Z2175⟩,⟨(R Z3209 u94 94),(R Z7448 u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u45 Z627 45),Z4601,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u23 Z1589 23),(R Z5266 u62 62),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2321 109),(R Z6470 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3493,(R Z7750 u92 92),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z753 80),(R Z4755 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5341 u84 84),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u109 Z2363 109),Z6608,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z163,Z3828,Z163,Z163⟩,⟨Z1067,(R (R Z4919 u62 62) u78 78),Z1067,Z1067⟩,⟨Z1888,(R Z5596 u62 62),Z1888,Z1888⟩,⟨(R u56 Z2647 56),Z6870,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4150 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1305,(R Z5063 u78 78),Z1305,Z1305⟩,⟨Z2051,Z5756,Z2051,Z2051⟩,⟨Z2978,(R Z7192 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z485,Z4473,Z485,Z485⟩,⟨(R u30 Z1475 30),(R Z5166 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2227 107),(R Z6188 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3327,(R (R Z7568 u24 24) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 (R Z825 u78 78) 80),(R Z4791 u84 84),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1772,(R Z5374 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z6721 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3881,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u30 Z1113 30),(R Z4947 u84 84),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1956,(R Z5630 u62 62),Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z6942,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4204,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1325 30),(R (R Z5083 u78 78) u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2067,Z5818,Z2067,Z2067⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7255 u92 92),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u43 Z522 43),Z4516,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1524 30),(R Z5202 u84 84),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2244 43),Z6350,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3392,(R (R Z7646 u24 24) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R Z4847 u62 62),Z907,Z907⟩,⟨(R u107 Z1827 107),Z5435,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z6788,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z255,Z4032,Z255,Z255⟩,⟨(R Z1147 u94 94),(R Z4989 u62 62),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1984,(R Z5670 u62 62),Z1984,Z1984⟩,⟨(R Z2783 u120 120),(R Z6994 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z386,(R Z4246 u62 62),Z386,Z386⟩,⟨Z1365,(R Z5119 u78 78),Z1365,Z1365⟩,⟨(R Z2101 u120 120),Z6000,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7426 u24 24),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z588 u16 16),Z4556,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u23 Z1577 23),Z5242,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2301 45),Z6434,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3454,(R Z7678 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4887 u62 62),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1867,Z5465,Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z6824 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,(R Z4115 u62 62),Z285,Z285⟩,⟨Z1254,Z5014,Z1254,Z1254⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z5715 u62 62),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨Z2893,(R Z7110 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z429,(R Z4362 u62 62),Z429,Z429⟩,⟨Z1418,(R Z5141 u78 78),Z1418,Z1418⟩,⟨Z2195,Z6058,Z2195,Z2195⟩,⟨(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),Z7470,(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4628,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1599,Z5271,Z1599,Z1599⟩,⟨(R u109 Z2325 109),(R Z6480 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R (R Z7760 u55 55) u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,(R Z4759 u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5352 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,Z6630,Z2435,Z2435⟩⟩,⟨⟨Z167,Z3832,Z167,Z167⟩,⟨(R Z1089 u87 87),Z4926,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1904 45),Z5603,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6875 u55 55),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z328,(R Z4164 u78 78),Z328,Z328⟩,⟨Z1309,(R Z5067 u78 78),Z1309,Z1309⟩,⟨(R u56 Z2055 56),Z5763,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u124 Z2984 124),(R (R Z7228 u24 24) u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z499,Z4484,Z499,Z499⟩,⟨Z1506,(R Z5173 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2232 107),Z6206,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3341,(R Z7573 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,(R (R Z5380 u62 62) u84 84),Z1778,Z1778⟩,⟨(R u113 Z2510 113),(R Z6736 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,Z4955,Z1125,Z1125⟩,⟨Z1964,(R Z5641 u62 62),Z1964,Z1964⟩,⟨(R u56 Z2746 56),(R Z6959 u24 24),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z360,Z4211,Z360,Z360⟩,⟨Z1342,(R Z5091 u78 78),Z1342,Z1342⟩,⟨Z2077,Z5838,Z2077,Z2077⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7284 u55 55),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4529,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1531 30),Z5210,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2251 43),Z6374,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3399,(R (R Z7650 u24 24) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3712,Z87,Z87⟩,⟨Z928,Z4854,Z928,Z928⟩,⟨Z1837,Z5443,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6800,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z4069,Z262,Z262⟩,⟨(R u23 Z1165 23),Z4994,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1988,Z5682,Z1988,Z1988⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7013 u55 55),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4272 u84 84),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1397,(R (R Z5125 u62 62) u78 78),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7430 u24 24),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z593,Z4566,Z593,Z593⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5250,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6450 u24 24),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3462,(R Z7683 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R Z4904 u78 78),Z992,Z992⟩,⟨Z1874,(R Z5471 u62 62),Z1874,Z1874⟩,⟨(R u49 Z2579 49),(R Z6829 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4126 u78 78) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1279,(R Z5027 u62 62),Z1279,Z1279⟩,⟨Z2028,(R Z5723 u62 62),Z2028,Z2028⟩,⟨(R u113 Z2928 113),(R (R Z7115 u24 24) u55 55),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4425,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R Z5148 u78 78),Z1425,Z1425⟩,⟨Z2204,Z6084,Z2204,Z2204⟩,⟨(R u128 Z3306 128),(R Z7483 u55 55),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z665 u78 78),Z4656,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1619 u87 87),(R Z5290 u62 62),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2329,(R Z6494 u92 92),Z2329,Z2329⟩,⟨Z3522,(R Z7827 u55 55),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3604,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z811 80),(R Z4763 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1743,(R Z5358 u84 84),Z1743,Z1743⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6658,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z178,Z3847,Z178,Z178⟩,⟨(R Z1094 u87 87),(R Z4935 u62 62),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1930 109),Z5610,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z6893,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z335,(R Z4172 u78 78),Z335,Z335⟩,⟨(R u30 Z1314 30),(R (R Z5075 u78 78) u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u56 Z2059 56),(R Z5772 u62 62),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 Z2988 124),(R (R Z7235 u24 24) u55 55),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4495,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5185 u62 62) u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2236 107),Z6298,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3357,(R Z7609 u55 55),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4827,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R Z5398 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z6752 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3980 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,Z4960,Z1133,Z1133⟩,⟨Z1972,Z5657,Z1972,Z1972⟩,⟨Z2769,(R (R Z6972 u24 24) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4215,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5095 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2084,Z5972,Z2084,Z2084⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7405,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4534,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u30 Z1541 30) u62 62),Z5216,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u107 Z2272 107),(R Z6402 u24 24),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3417,(R Z7667 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z933 u84 84),Z4861,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,(R Z5452 u62 62),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z6808 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z269,Z4077,Z269,Z269⟩,⟨(R (R (R u23 Z1173 23) u24 24) u55 55),Z5002,(R (R (R u23 Z1173 23) u24 24) u55 55),(R (R (R u23 Z1173 23) u24 24) u55 55)⟩,⟨Z1992,Z5693,Z1992,Z1992⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7023,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z395,(R (R Z4307 u62 62) u84 84),Z395,Z395⟩,⟨(R Z1408 u92 92),(R Z5130 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2155,(R Z6020 u55 55),Z2155,Z2155⟩,⟨(R u128 Z3186 128),Z7436,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4581 u62 62),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u63 Z1585 63),Z5258,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2316 109),(R Z6462 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3467,Z7710,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z150,Z3800,Z150,Z150⟩,⟨Z999,(R Z4909 u78 78),Z999,Z999⟩,⟨Z1878,Z5494,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R Z6843 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4138 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1286,Z5042,Z1286,Z1286⟩,⟨Z2038,(R Z5730 u62 62),Z2038,Z2038⟩,⟨Z2946,(R Z7149 u55 55),Z2946,Z2946⟩⟩,⟨⟨Z466,Z4430,Z466,Z466⟩,⟨(R Z1435 u60 60),(R Z5152 u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2213 43),Z6118,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3318,(R Z7507 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z724,(R Z4687 u62 62),Z724,Z724⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5314 u84 84),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z6538 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z750 u47 47),(R Z4751 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u80 Z1659 80),(R Z5321 u84 84),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2358 109),(R (R Z6560 u55 55) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z160,Z3823,Z160,Z160⟩,⟨(R Z1012 u24 24),(R Z4914 u78 78),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1885,Z5590,Z1885,Z1885⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨(R u23 Z308 23),(R Z4146 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1301,(R Z5060 u78 78),Z1301,Z1301⟩,⟨Z2047,Z5753,Z2047,Z2047⟩,⟨(R u124 Z2973 124),Z7168,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z478,(R Z4461 u62 62),Z478,Z478⟩,⟨(R u30 Z1470 30),(R Z5160 u78 78),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2224 43),Z6178,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3324,(R Z7527 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z822 80),(R Z4782 u62 62),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1768,(R Z5368 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2496 49),(R Z6680 u55 55),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3868,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1104 30),(R Z4943 u84 84),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1949,(R Z5623 u62 62),Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z6933,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4201,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1321,(R (R Z5080 u78 78) u84 84),Z1321,Z1321⟩,⟨Z2064,Z5791,Z2064,Z2064⟩,⟨Z2997,(R Z7251 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R Z511 u78 78),Z4513,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1520 30),(R Z5198 u84 84),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2241 107),Z6328,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,(R (R Z7640 u24 24) u55 55),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z904,Z4841,Z904,Z904⟩,⟨(R u107 Z1815 107),Z5432,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z6781 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4010,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u94 94),Z4981,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1981,Z5665,Z1981,Z1981⟩,⟨Z2780,(R Z6978 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z383,Z4232,Z383,Z383⟩,⟨Z1361,(R Z5116 u78 78),Z1361,Z1361⟩,⟨(R Z2096 u120 120),Z5988,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3105,Z7419,Z3105,Z3105⟩⟩,⟨⟨Z579,(R Z4547 u62 62),Z579,Z579⟩,⟨(R u23 Z1574 23),Z5237,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6422,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3439,(R Z7674 u24 24),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,Z4876,Z982,Z982⟩,⟨Z1863,Z5459,Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R Z6821 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z4104,Z276,Z276⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5010 u62 62),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2000,Z5710,Z2000,Z2000⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R Z7070 u24 24),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z402,Z4330,Z402,Z402⟩,⟨Z1414,(R Z5138 u78 78),Z1414,Z1414⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R Z7450 u55 55) u92 92),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4604,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5268,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u109 Z2322 109),(R Z6474 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R Z7754 u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z755 80),(R Z4756 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5342 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6612,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z164,Z3829,Z164,Z164⟩,⟨Z1076,(R Z4921 u84 84),Z1076,Z1076⟩,⟨Z1889,Z5598,Z1889,Z1889⟩,⟨(R Z2652 u60 60),(R Z6871 u55 55),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4152 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1306,(R Z5064 u78 78),Z1306,Z1306⟩,⟨(R u56 Z2052 56),(R Z5759 u62 62),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2979,Z7196,Z2979,Z2979⟩⟩,⟨⟨Z488,Z4474,Z488,Z488⟩,⟨Z1503,(R Z5167 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2228 107),Z6190,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,(R Z7570 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 (R Z826 u78 78) 80),(R Z4793 u84 84),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1774,(R Z5375 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6723,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R u30 Z1115 30),(R (R Z4950 u62 62) u84 84),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1959,Z5632,Z1959,Z1959⟩,⟨Z2731,(R Z6943 u55 55),Z2731,Z2731⟩⟩,⟨⟨Z353,Z4206,Z353,Z353⟩,⟨(R u30 Z1326 30),(R (R (R Z5086 u62 62) u78 78) u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u56 Z2068 56),Z5823,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7269 u55 55),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u43 Z530 43),Z4520,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1525 30),(R Z5203 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2246 43),(R Z6354 u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3393,(R (R Z7647 u24 24) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z4849,Z908,Z908⟩,⟨(R u107 Z1828 107),Z5437,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6789,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,(R Z4044 u62 62),Z256,Z256⟩,⟨(R u23 Z1159 23),Z4991,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1985,Z5675,Z1985,Z1985⟩,⟨(R Z2784 u120 120),(R Z6995 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4247 u62 62),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1382,(R Z5120 u78 78),Z1382,Z1382⟩,⟨Z2102,Z6002,Z2102,Z2102⟩,⟨(R u109 Z3137 109),(R Z7427 u24 24),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4560,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1578,(R Z5245 u62 62),Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R Z6438 u55 55),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3456,(R (R Z7679 u24 24) u55 55),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u84 84),Z4889,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1869,Z5466,Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R Z6825 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,(R Z4116 u62 62),Z286,Z286⟩,⟨Z1275,Z5015,Z1275,Z1275⟩,⟨(R (R Z2021 u47 47) u55 55),Z5717,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R u49 Z2902 49),(R Z7111 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4364 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R Z5142 u78 78),Z1419,Z1419⟩,⟨Z2201,(R Z6062 u92 92),Z2201,Z2201⟩,⟨(R u63 (R (R Z3237 u47 47) u55 55) 63),Z7475,(R u63 (R (R Z3237 u47 47) u55 55) 63),(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩⟩,⟨⟨(R u109 Z660 109),Z4632,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,Z5272,Z1601,Z1601⟩,⟨(R u109 Z2326 109),(R (R Z6482 u24 24) u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3510,(R (R Z7763 u55 55) u92 92),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3601,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z808 80),(R Z4760 u78 78),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6638,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z172,Z3842,Z172,Z172⟩,⟨(R Z1090 u87 87),Z4927,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1918 109),(R Z5606 u62 62),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,Z6876,Z2681,Z2681⟩⟩,⟨⟨Z330,(R Z4166 u78 78),Z330,Z330⟩,⟨Z1310,(R Z5068 u78 78),Z1310,Z1310⟩,⟨Z2056,(R Z5766 u62 62),Z2056,Z2056⟩,⟨(R u124 Z2985 124),(R Z7230 u24 24),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z500,Z4488,Z500,Z500⟩,⟨Z1507,(R (R Z5176 u62 62) u78 78),Z1507,Z1507⟩,⟨(R u107 Z2233 107),Z6218,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,(R Z7574 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4803,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,(R Z5385 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2511 113),Z6740,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,Z4956,Z1127,Z1127⟩,⟨Z1965,(R Z5645 u62 62),Z1965,Z1965⟩,⟨(R u56 Z2750 56),Z6965,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z366,Z4212,Z366,Z366⟩,⟨Z1343,(R Z5092 u78 78),Z1343,Z1343⟩,⟨Z2079,(R Z5855 u62 62),Z2079,Z2079⟩,⟨(R u107 Z3041 107),(R Z7287 u55 55),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4531,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1533 30),Z5212,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2269 107),Z6382,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3403,(R Z7661 u24 24),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨(R Z930 u84 84),(R Z4857 u62 62),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1841,Z5444,Z1841,Z1841⟩,⟨(R u49 Z2529 49),Z6801,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z4071,Z263,Z263⟩,⟨(R (R (R u23 Z1170 23) u24 24) u55 55),Z4996,(R (R (R u23 Z1170 23) u24 24) u55 55),(R (R (R u23 Z1170 23) u24 24) u55 55)⟩,⟨Z1989,(R Z5685 u62 62),Z1989,Z1989⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7016,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z391,(R Z4274 u84 84),Z391,Z391⟩,⟨Z1398,(R Z5127 u78 78),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6012,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3151 109),(R (R Z7431 u24 24) u55 55),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u80 Z596 80),Z4568,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u63 Z1582 63),Z5252,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2313 109),(R Z6452 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3463,(R Z7692 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨Z993,(R (R Z4905 u78 78) u84 84),Z993,Z993⟩,⟨Z1875,(R Z5479 u62 62),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4128 u78 78) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1281,Z5030,Z1281,Z1281⟩,⟨Z2029,Z5725,Z2029,Z2029⟩,⟨(R u113 Z2934 113),(R Z7125 u55 55),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4426,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R Z5149 u78 78),Z1427,Z1427⟩,⟨Z2205,Z6086,Z2205,Z2205⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7502 u24 24) u92 92),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4668 u62 62),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5298,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2330 45),Z6506,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3524,(R Z7834 u55 55),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z812 80),(R (R Z4766 u62 62) u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1749,(R (R Z5361 u62 62) u84 84),Z1749,Z1749⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6662 u55 55),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z182,Z3848,Z182,Z182⟩,⟨Z1095,(R Z4937 u84 84),Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z5611,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R Z6898 u55 55),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,(R (R Z4182 u62 62) u78 78),Z341,Z341⟩,⟨Z1317,(R (R Z5076 u78 78) u84 84),Z1317,Z1317⟩,⟨Z2060,Z5774,Z2060,Z2060⟩,⟨Z2989,(R Z7236 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R Z507 u78 78),Z4496,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1514 u94 94),(R Z5193 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2237 107),(R Z6302 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3359,(R (R Z7633 u24 24) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4828,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R Z5403 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z6757,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3984,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1134,Z4961,Z1134,Z1134⟩,⟨Z1973,Z5658,Z1973,Z1973⟩,⟨Z2770,(R Z6974 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4216,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5096 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2086,Z5978,Z2086,Z2086⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7406,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4535,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u30 Z1542 30) u62 62),Z5217,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u107 Z2273 107),(R Z6404 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3418,(R Z7668 u24 24),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,Z4862,Z934,Z934⟩,⟨Z1856,Z5454,Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z6811,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z270,Z4079,Z270,Z270⟩,⟨(R (R u23 Z1174 23) u55 55),Z5003,(R (R u23 Z1174 23) u55 55),(R (R u23 Z1174 23) u55 55)⟩,⟨Z1993,(R Z5696 u62 62),Z1993,Z1993⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7024 u55 55),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4308 u62 62) u84 84),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1409 u92 92),(R Z5131 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2169,Z6030,Z2169,Z2169⟩,⟨(R u128 Z3195 128),(R Z7441 u55 55),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4582 u62 62),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u23 Z1586 23),Z5259,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2317 109),(R Z6464 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3488,(R Z7724 u55 55),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z152,Z3810,Z152,Z152⟩,⟨Z1003,(R Z4910 u78 78),Z1003,Z1003⟩,⟨Z1879,(R Z5497 u62 62),Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z6844 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4142 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1287,(R Z5045 u62 62),Z1287,Z1287⟩,⟨Z2041,Z5732,Z2041,Z2041⟩,⟨(R (R Z2968 u60 60) u62 62),Z7154,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z471,Z4432,Z471,Z471⟩,⟨(R Z1439 u60 60),(R (R Z5155 u62 62) u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2214 43),(R Z6122 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3320,(R Z7508 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4704 u62 62),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5315 u84 84),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2336 45),(R Z6540 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3543⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33561 ok33561)
