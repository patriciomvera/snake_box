import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30904 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213303) (lf 7331293373167672) (lf 3589)) (node (lf 7663276553) (lf 34142485616) (lf 7663276553) (lf 7663276553)) (node (lf 17618139969720) (lf 34136980526) (lf 17618139969720) (lf 17618139969720)) (node (lf 60132005) (lf 6627324605788168) (lf 60132005) (lf 60132005))) (node (node (lf 22722974341) (lf 202089) (lf 8390126299830352) (lf 22722974341)) (node (lf 31724755620) (lf 7895063669542936) (lf 31724755620) (lf 31724755620)) (node (lf 10891859525) (lf 54041676) (lf 10891859525) (lf 10891859525)) (node (lf 17075330607) (lf 16243326221324) (lf 17075330607) (lf 17075330607))) (node (node (lf 40184453) (lf 14594742986782) (lf 40184453) (lf 40184453)) (node (lf 33200369331) (lf 7472302250819614) (lf 33200369331) (lf 33200369331)) (node (lf 8600134121530564) (lf 15418158792762) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6777925770117435480) (lf 8596691142857764) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 15281266963606) (lf 58820192) (lf 15281266963606) (lf 15281266963606)) (node (lf 49641133) (lf 14178790186024) (lf 49641133) (lf 49641133)) (node (lf 8811378329097370) (lf 28485673044) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 67501248) (lf 8386822664648746) (lf 67501248) (lf 67501248)))) (node (node (node (lf 6836920372497540) (lf 219457) (lf 8390123078604856) (lf 6836920372497540)) (node (lf 15965644998792) (lf 7892864646271000) (lf 15965644998792) (lf 15965644998792)) (node (lf 15696547384002) (lf 23385380910) (lf 15696547384002) (lf 15696547384002)) (node (lf 16270021193) (lf 19071507468) (lf 16270021193) (lf 16270021193))) (node (node (lf 13904191757451) (lf 214393) (lf 13904191757451) (lf 13904191757451)) (node (lf 8468057615) (lf 8952244107526168) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485732878) (lf 58781792) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195757137) (lf 11701382566926) (lf 15195757137) (lf 15195757137))) (node (node (lf 48053911) (lf 15415754145832) (lf 48053911) (lf 48053911)) (node (lf 16257413687) (lf 7895889108576286) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 14182011411520) (lf 111303) (lf 111303)) (node (lf 17488499299514) (lf 9020140561659940) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 87715) (lf 13770116599866) (lf 87715) (lf 87715)) (node (lf 8471207455) (lf 26888671276) (lf 8471207455) (lf 8471207455)) (node (lf 114383) (lf 25257867312) (lf 114383) (lf 114383)) (node (lf 204041) (lf 15967641956400) (lf 204041) (lf 204041)))) (node (node (node (lf 51726981) (lf 210255) (lf 8319479992864828) (lf 51726981)) (node (lf 8245948021818506) (lf 25809682456) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14114132551) (lf 26891292726) (lf 14114132551) (lf 14114132551)) (node (lf 120427) (lf 16377276024844) (lf 120427) (lf 120427))) (node (node (lf 41754247) (lf 213375) (lf 41754247) (lf 41754247)) (node (lf 16380782793870) (lf 11840987879454) (lf 16380782793870) (lf 16380782793870)) (node (lf 13040393805) (lf 24459122742) (lf 13040393805) (lf 13040393805)) (node (lf 17343750705) (lf 8386818906552334) (lf 17343750705) (lf 17343750705))) (node (node (lf 29173822089) (lf 51207214) (lf 29173822089) (lf 29173822089)) (node (lf 25818393768) (lf 25008567336) (lf 25818393768) (lf 25818393768)) (node (lf 31769177) (lf 14183087250504) (lf 31769177) (lf 31769177)) (node (lf 34560931519) (lf 16240104988710) (lf 34560931519) (lf 34560931519))) (node (node (lf 5298136284355380230) (lf 26894702664) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 34276212383) (lf 7894104281216044) (lf 34276212383) (lf 34276212383)) (node (lf 120549) (lf 17618526316100) (lf 120549) (lf 120549)) (node (lf 217369) (lf 16380765699120) (lf 217369) (lf 217369)))) (node (node (node (lf 70153) (lf 210267) (lf 8390123883911230) (lf 70153)) (node (lf 8200149517) (lf 7260782894543896) (lf 8200149517) (lf 8200149517)) (node (lf 31325522569) (lf 34140126266) (lf 31325522569) (lf 31325522569)) (node (lf 28628557) (lf 31165800460) (lf 28628557) (lf 28628557))) (node (node (lf 106632) (lf 15415080173592) (lf 106632) (lf 106632)) (node (lf 91699) (lf 41476126) (lf 91699) (lf 91699)) (node (lf 42515) (lf 13219135520826) (lf 42515) (lf 42515)) (node (lf 32946899156) (lf 9020138414176276) (lf 32946899156) (lf 32946899156))) (node (node (lf 49100427) (lf 51211318) (lf 49100427) (lf 49100427)) (node (lf 33738290859) (lf 7471891276133416) (lf 33738290859) (lf 33738290859)) (node (lf 42571) (lf 30094180428) (lf 42571) (lf 42571)) (node (lf 17347441249) (lf 8317003138893862) (lf 17347441249) (lf 17347441249))) (node (node (lf 6587436581) (lf 34142485580) (lf 6587436581) (lf 6587436581)) (node (lf 17071677) (lf 8951422158153772) (lf 17071677) (lf 17071677)) (node (lf 30724709) (lf 8174062599686152) (lf 30724709) (lf 30724709)) (node (lf 197927) (lf 16799258171440) (lf 197927) (lf 197927))))) (node (node (node (node (lf 4650039322884967428) (lf 201017) (lf 9020143246014520) (lf 4650039322884967428)) (node (lf 24874667685) (lf 21246262296) (lf 24874667685) (lf 24874667685)) (node (lf 35395) (lf 12530330135598) (lf 35395) (lf 35395)) (node (lf 29150759) (lf 8597649457442824) (lf 29150759) (lf 29150759))) (node (node (lf 27022144137) (lf 209261) (lf 9023994757965904) (lf 27022144137)) (node (lf 6589011471) (lf 15413589088280) (lf 6589011471) (lf 6589011471)) (node (lf 14649955853) (lf 61516) (lf 14649955853) (lf 14649955853)) (node (lf 34288293551) (lf 16245742149644) (lf 34288293551) (lf 34288293551))) (node (node (lf 14588969297028) (lf 26213937182) (lf 14588969297028) (lf 14588969297028)) (node (lf 24878337687) (lf 13765121708062) (lf 24878337687) (lf 24878337687)) (node (lf 45651) (lf 17479744679994) (lf 45651) (lf 45651)) (node (lf 6777925770114281528) (lf 15964957597732) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 17055257) (lf 99960) (lf 17055257) (lf 17055257)) (node (lf 8740697655) (lf 14591109146664) (lf 8740697655) (lf 8740697655)) (node (lf 49757) (lf 17484844949600) (lf 49757) (lf 49757)) (node (lf 67485888) (lf 9020278805920810) (lf 67485888) (lf 67485888)))) (node (node (node (lf 9703941) (lf 209221) (lf 9023579219876920) (lf 9703941)) (node (lf 87595) (lf 7048714587756568) (lf 87595) (lf 87595)) (node (lf 15696546595972) (lf 14179595492398) (lf 15696546595972) (lf 15696546595972)) (node (lf 6489413298765219880) (lf 19876816908) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 18427031853572) (lf 221561) (lf 18427031853572) (lf 18427031853572)) (node (lf 23533014671) (lf 6133646834028574) (lf 23533014671) (lf 23533014671)) (node (lf 32132931271) (lf 66649208) (lf 32132931271) (lf 32132931271)) (node (lf 15195755057) (lf 12663457341454) (lf 15195755057) (lf 15195755057))) (node (node (lf 6565385) (lf 22591369256) (lf 6565385) (lf 6565385)) (node (lf 8739115545) (lf 15414398599198) (lf 8739115545) (lf 8739115545)) (node (lf 126687) (lf 14594330372160) (lf 126687) (lf 126687)) (node (lf 13378873891797052) (lf 8319476771639332) (lf 13378873891797052) (lf 13378873891797052))) (node (node (lf 5263725831013024772) (lf 15419384053818) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062194735) (lf 30109909036) (lf 17062194735) (lf 17062194735)) (node (lf 6345578553394901072) (lf 31193878576) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 199949) (lf 17616915689520) (lf 199949) (lf 199949)))) (node (node (node (lf 10228231) (lf 218447) (lf 8390123615475772) (lf 10228231)) (node (lf 8200149547) (lf 28494047256) (lf 8200149547) (lf 8200149547)) (node (lf 14112033289) (lf 30112530486) (lf 14112033289) (lf 14112033289)) (node (lf 32298539) (lf 12941557517324) (lf 32298539) (lf 32298539))) (node (node (lf 54345359) (lf 13421544225816) (lf 54345359) (lf 54345359)) (node (lf 8737021481) (lf 7471065300229150) (lf 8737021481) (lf 8737021481)) (node (lf 15192072783) (lf 7895892329801782) (lf 15192072783) (lf 15192072783)) (node (lf 6633810030940430384) (lf 8600948797657102) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 14868143221896) (lf 13770113454126) (lf 14868143221896) (lf 14868143221896)) (node (lf 25818386584) (lf 27692932136) (lf 25818386584) (lf 25818386584)) (node (lf 31765017) (lf 14595404113992) (lf 31765017) (lf 31765017)) (node (lf 34291441343) (lf 6627328632320038) (lf 34291441343) (lf 34291441343))) (node (node (lf 24607806119) (lf 15420057501768) (lf 24607806119) (lf 24607806119)) (node (lf 25684696735) (lf 13767000756268) (lf 25684696735) (lf 25684696735)) (node (lf 120551) (lf 16799258171475) (lf 120551) (lf 120551)) (node (lf 213279) (lf 15969252575280) (lf 213279) (lf 213279)))) (node (node (node (lf 9293627404848132) (lf 207763) (lf 9023992342046782) (lf 9293627404848132)) (node (lf 14645746213) (lf 12802255254552) (lf 14645746213) (lf 14645746213)) (node (lf 8177645701663940) (lf 28504533056) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28613165) (lf 34393317388) (lf 28613165) (lf 28613165))) (node (node (lf 47000211) (lf 17476664491032) (lf 47000211) (lf 47000211)) (node (lf 12806297306258) (lf 7471615056047134) (lf 12806297306258) (lf 12806297306258)) (node (lf 108179) (lf 7472855764734010) (lf 108179) (lf 108179)) (node (lf 33354359) (lf 9023436949084180) (lf 33354359) (lf 33354359))) (node (node (lf 57750676) (lf 51216448) (lf 57750676) (lf 57750676)) (node (lf 6697975103968410) (lf 13216717504552) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114397) (lf 34124390476) (lf 114397) (lf 114397)) (node (lf 33878641) (lf 12667215437866) (lf 33878641) (lf 33878641))) (node (node (lf 7663276583) (lf 27700031566) (lf 7663276583) (lf 7663276583)) (node (lf 17070641) (lf 17477865627692) (lf 17070641) (lf 17070641)) (node (lf 28625445) (lf 8174200038640648) (lf 28625445) (lf 28625445)) (node (lf 208167) (lf 17624968783920) (lf 208167) (lf 208167))))) (node (node (node (node (lf 99973) (lf 215355) (lf 8317005554812984) (lf 99973)) (node (lf 31321313959) (lf 10878098357272) (lf 31321313959) (lf 31321313959)) (node (lf 104131) (lf 12805208044590) (lf 104131) (lf 104131)) (node (lf 62770887) (lf 8597924335351816) (lf 62770887) (lf 62770887))) (node (node (lf 11278859) (lf 213361) (lf 8601373194116200) (lf 11278859)) (node (lf 14911036967) (lf 14176642702360) (lf 14911036967) (lf 14911036967)) (node (lf 12502469133) (lf 54059086) (lf 12502469133) (lf 12502469133)) (node (lf 17486886587598) (lf 17623895037964) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14433815) (lf 44123688) (lf 14433815) (lf 14433815)) (node (lf 8668436978558118) (lf 13765133242398) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 42567) (lf 7895069038252096) (lf 42567) (lf 42567)) (node (lf 63083) (lf 17614231330852) (lf 63083) (lf 63083))) (node (node (lf 38679886872) (lf 13770115551286) (lf 38679886872) (lf 38679886872)) (node (lf 8740695599) (lf 22580092968) (lf 8740695599) (lf 8740695599)) (node (lf 59095765) (lf 55336972) (lf 59095765) (lf 59095765)) (node (lf 206083) (lf 8601227433662506) (lf 206083) (lf 206083)))) (node (node (node (lf 18094597) (lf 216393) (lf 9020281221839932) (lf 18094597)) (node (lf 25144679083) (lf 11840182573080) (lf 25144679083) (lf 25144679083)) (node (lf 19172871) (lf 15416546082862) (lf 19172871) (lf 19172871)) (node (lf 31333388969) (lf 11429454825484) (lf 31333388969) (lf 31333388969))) (node (node (lf 10615537167) (lf 212349) (lf 10615537167) (lf 10615537167)) (node (lf 32123999887) (lf 7892865451577374) (lf 32123999887) (lf 32123999887)) (node (lf 32132402831) (lf 12806281786422) (lf 32132402831) (lf 32132402831)) (node (lf 15195230801) (lf 16236883763214) (lf 15195230801) (lf 15195230801))) (node (node (lf 23343625) (lf 51206188) (lf 23343625) (lf 23343625)) (node (lf 10981929802813464) (lf 17475986579486) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 126615) (lf 25801318464) (lf 126615) (lf 126615)) (node (lf 130687) (lf 9023576535522340) (lf 130687) (lf 130687))) (node (node (lf 30781297317) (lf 26222827584) (lf 30781297317) (lf 30781297317)) (node (lf 25954186927) (lf 6556823253969964) (lf 25954186927) (lf 25954186927)) (node (lf 17622443342040) (lf 16242520925752) (lf 17622443342040) (lf 17622443342040)) (node (lf 197903) (lf 15968178829360) (lf 197903) (lf 197903)))) (node (node (node (lf 43848327) (lf 217429) (lf 9023992073611324) (lf 43848327)) (node (lf 6051088909) (lf 34131213336) (lf 6051088909) (lf 6051088909)) (node (lf 5912387943877872648) (lf 25818595386) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248651) (lf 12667215434764) (lf 62248651) (lf 62248651))) (node (node (lf 23529856647) (lf 42807320) (lf 23529856647) (lf 23529856647)) (node (lf 15179471401) (lf 24469072926) (lf 15179471401) (lf 15179471401)) (node (lf 15192072777) (lf 8952248134058038) (lf 15192072777) (lf 15192072777)) (node (lf 64874163) (lf 6696732888421396) (lf 64874163) (lf 64874163))) (node (node (lf 81563) (lf 15416559452206) (lf 81563) (lf 81563)) (node (lf 8202774059) (lf 44101672) (lf 8202774059) (lf 8202774059)) (node (lf 59093705) (lf 8952250549977160) (lf 59093705) (lf 59093705)) (node (lf 9024755801373886) (lf 9019865952186406) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 24607805063) (lf 17481633430600) (lf 24607805063) (lf 24607805063)) (node (lf 34275684015) (lf 23114848300) (lf 34275684015) (lf 34275684015)) (node (lf 124651) (lf 12937530972168) (lf 124651) (lf 124651)) (node (lf 200993) (lf 16245742149680) (lf 200993) (lf 200993)))) (node (node (node (lf 44372615) (lf 217441) (lf 8600956045414468) (lf 44372615)) (node (lf 25412589221) (lf 7261195211407384) (lf 25412589221) (lf 25412589221)) (node (lf 8177645701663880) (lf 34141699136) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 31871060140) (lf 16242520911884) (lf 31871060140) (lf 31871060140))) (node (node (lf 11415071251) (lf 42810398) (lf 11415071251) (lf 11415071251)) (node (lf 93751) (lf 12803049026590) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 8950599403475002) (lf 15725791765) (lf 15725791765)) (node (lf 66973427) (lf 8174203796737060) (lf 66973427) (lf 66973427))) (node (node (lf 57768084) (lf 52528712) (lf 57768084) (lf 57768084)) (node (lf 8809037429298330) (lf 7472853348814888) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 113307) (lf 8951426721556558) (lf 113307) (lf 113307)) (node (lf 33874497) (lf 16790399770666) (lf 33874497) (lf 33874497))) (node (node (lf 14107824679) (lf 17483252431956) (lf 14107824679) (lf 14107824679)) (node (lf 33849905) (lf 25815449646) (lf 33849905) (lf 33849905)) (node (lf 64344805) (lf 12662652035080) (lf 64344805) (lf 64344805)) (node (lf 216365) (lf 8316592432643122) (lf 216365) (lf 216365))))) (node (node (node (node (lf 75403) (lf 211265) (lf 8319479455993912) (lf 75403)) (node (lf 31317117577) (lf 22588444696) (lf 31317117577) (lf 31317117577)) (node (lf 5840189336398889988) (lf 7261747920015406) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 119401) (lf 9021511193108488) (lf 119401) (lf 119401))) (node (node (lf 44899979) (lf 219505) (lf 9023586199198828) (lf 44899979)) (node (lf 8468059687) (lf 14588961663000) (lf 8468059687) (lf 8468059687)) (node (lf 5984586550283113484) (lf 55631956) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17486885526702) (lf 8314800894396430) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 48050839) (lf 13766462834216) (lf 48050839) (lf 48050839)) (node (lf 8668436843023510) (lf 21237897246) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 60951) (lf 15418957797440) (lf 60951) (lf 60951)) (node (lf 66975467) (lf 8597653215539236) (lf 66975467) (lf 66975467))) (node (node (lf 22051) (lf 15419383005238) (lf 22051) (lf 22051)) (node (lf 17062723103) (lf 11980305882156) (lf 17062723103) (lf 17062723103)) (node (lf 48719) (lf 16246159497252) (lf 48719) (lf 48719)) (node (lf 220075) (lf 12943973445680) (lf 220075) (lf 220075)))) (node (node (node (lf 43324037) (lf 212301) (lf 8177093236006972) (lf 43324037)) (node (lf 25144678027) (lf 7048852026711064) (lf 25144678027) (lf 25144678027)) (node (lf 8106588688450694) (lf 17478134063150) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16042568028328) (lf 12941289080844) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9505146765057542) (lf 219517) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 32128196239) (lf 23126890526) (lf 32128196239) (lf 32128196239)) (node (lf 8389164252630158) (lf 7895067696074806) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15195218481) (lf 8175437794537486) (lf 15195218481) (lf 15195218481))) (node (node (lf 24870465173) (lf 23128240172) (lf 24870465173) (lf 24870465173)) (node (lf 25952612009) (lf 7893279110618152) (lf 25952612009) (lf 25952612009)) (node (lf 23374409) (lf 26872944712) (lf 23374409) (lf 23374409)) (node (lf 6886012573489609790) (lf 9018903879504934) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 15690632610948) (lf 26222846016) (lf 15690632610948) (lf 15690632610948)) (node (lf 25954184863) (lf 12530061700140) (lf 25954184863) (lf 25954184863)) (node (lf 54887) (lf 17617452580412) (lf 54887) (lf 54887)) (node (lf 205077) (lf 17617452562480) (lf 205077) (lf 205077)))) (node (node (node (lf 52240007) (lf 213335) (lf 8319480261300286) (lf 52240007)) (node (lf 14641550861) (lf 8949357889481752) (lf 14641550861) (lf 14641550861)) (node (lf 28104298121) (lf 28502960186) (lf 28104298121) (lf 28104298121)) (node (lf 62772907) (lf 17615036634124) (lf 62772907) (lf 62772907))) (node (node (lf 72840) (lf 13765812719640) (lf 72840) (lf 72840)) (node (lf 5480322201191733288) (lf 41457694) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 59089609) (lf 13219123986490) (lf 59089609) (lf 59089609)) (node (lf 32946899156) (lf 16787446980628) (lf 32946899156) (lf 32946899156))) (node (node (lf 41760403) (lf 26218131502) (lf 41760403) (lf 41760403)) (node (lf 5660817756472759322) (lf 7893828866436136) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 48733) (lf 27680349260) (lf 48733) (lf 48733)) (node (lf 33881713) (lf 8386822127777830) (lf 33881713) (lf 33881713))) (node (node (lf 8104385361822854) (lf 28505319500) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8950050334534830) (lf 14179329154092) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 124579) (lf 8313700577454088) (lf 124579) (lf 124579)) (node (lf 202021) (lf 16386402865200) (lf 202021) (lf 202021)))) (node (node (node (lf 27022135943) (lf 207203) (lf 9023993147353156) (lf 27022135943)) (node (lf 16243074880676) (lf 8950045084254232) (lf 16243074880676) (lf 16243074880676)) (node (lf 5948486421909898250) (lf 30117249096) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 122479) (lf 16243057784844) (lf 122479) (lf 122479))) (node (node (lf 18977856170500) (lf 13770109259806) (lf 18977856170500) (lf 18977856170500)) (node (lf 8470160935) (lf 12803058463774) (lf 8470160935) (lf 8470160935)) (node (lf 6128982939130169364) (lf 14593522968634) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 17487962426550) (lf 6485628801799204) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 16530959) (lf 54101582) (lf 16530959) (lf 16530959)) (node (lf 16021037) (lf 15415736571944) (lf 16021037) (lf 16021037)) (node (lf 108187) (lf 27680366670) (lf 108187) (lf 108187)) (node (lf 17345856065) (lf 8175441552633898) (lf 17345856065) (lf 17345856065))) (node (node (lf 14105727525) (lf 17484854656096) (lf 14105727525) (lf 14105727525)) (node (lf 34544647865) (lf 28499814446) (lf 34544647865) (lf 34544647865)) (node (lf 62245573) (lf 14311925768200) (lf 62245573) (lf 62245573)) (node (lf 203057) (lf 9023578414570546) (lf 203057) (lf 203057)))))) (node (node (node (node (node (lf 5637) (lf 214327) (lf 8175718309591096) (lf 5637)) (node (lf 14107828777) (lf 34134097016) (lf 14107828777) (lf 14107828777)) (node (lf 34410429628) (lf 6556823522405422) (lf 34410429628) (lf 34410429628)) (node (lf 118375) (lf 6697693350490120) (lf 118375) (lf 118375))) (node (node (lf 44380809) (lf 207209) (lf 8601232533936208) (lf 44380809)) (node (lf 89647) (lf 13764325838872) (lf 89647) (lf 89647)) (node (lf 14651005515) (lf 55617612) (lf 14651005515) (lf 14651005515)) (node (lf 15195741743) (lf 16793084132364) (lf 15195741743) (lf 15195741743))) (node (node (lf 55915157) (lf 15419376713758) (lf 55915157) (lf 55915157)) (node (lf 25684176551) (lf 7894514719031326) (lf 25684176551) (lf 25684176551)) (node (lf 7755433910044820) (lf 8952248670928954) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 6777925770117435448) (lf 12666410131492) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 15281266963598) (lf 83568) (lf 15281266963598) (lf 15281266963598)) (node (lf 50690733) (lf 8951009304419368) (lf 50690733) (lf 50690733)) (node (lf 113245) (lf 17483234336852) (lf 113245) (lf 113245)) (node (lf 34560655552) (lf 9020141366966314) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 68101) (lf 222127) (lf 8601229312710712) (lf 68101)) (node (lf 8175441434724488) (lf 11565304664088) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 14595424355460) (lf 17478134044718) (lf 14595424355460) (lf 14595424355460)) (node (lf 16270021161) (lf 12938336279564) (lf 16270021161) (lf 16270021161))) (node (node (lf 18422728758276) (lf 215971) (lf 18422728758276) (lf 18422728758276)) (node (lf 14914706983) (lf 20432609304) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485730830) (lf 34150087776) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195757105) (lf 6626363338413070) (lf 15195757105) (lf 15195757105))) (node (node (lf 48049799) (lf 15419379335208) (lf 48049799) (lf 48049799)) (node (lf 7664849433) (lf 14589764872222) (lf 7664849433) (lf 7664849433)) (node (lf 126681) (lf 14182013508672) (lf 126681) (lf 126681)) (node (lf 33876589) (lf 8316590553594916) (lf 33876589) (lf 33876589))) (node (node (lf 91811) (lf 26221254714) (lf 91811) (lf 91811)) (node (lf 17062196783) (lf 45127724) (lf 17062196783) (lf 17062196783)) (node (lf 130783) (lf 29979867184) (lf 130783) (lf 130783)) (node (lf 206089) (lf 16242520911920) (lf 206089) (lf 206089)))) (node (node (node (lf 13491068014725) (lf 213327) (lf 8389848737566780) (lf 13491068014725)) (node (lf 8245948290253962) (lf 26883428376) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14112034313) (lf 47749174) (lf 14112034313) (lf 14112034313)) (node (lf 29153899) (lf 16789594458124) (lf 29153899) (lf 29153899))) (node (node (lf 45948551) (lf 215423) (lf 45948551) (lf 45948551)) (node (lf 16380782791822) (lf 23395327006) (lf 16380782791822) (lf 16380782791822)) (node (lf 15187877453) (lf 17479207786550) (lf 15187877453) (lf 15187877453)) (node (lf 6633810031209926736) (lf 9020137608869902) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 12664958429320) (lf 12530341407790) (lf 12664958429320) (lf 12664958429320)) (node (lf 25818393752) (lf 25813876776) (lf 25818393752) (lf 25818393752)) (node (lf 25473561) (lf 8951013599386696) (lf 25473561) (lf 25473561)) (node (lf 34560929519) (lf 16789862899750) (lf 34560929519) (lf 34560929519))) (node (node (lf 5299825684777029154) (lf 14183098522696) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25684700847) (lf 12804937511980) (lf 25684700847) (lf 25684700847)) (node (lf 124645) (lf 16248963387475) (lf 124645) (lf 124645)) (node (lf 218393) (lf 16793084132400) (lf 218393) (lf 218393)))) (node (node (node (lf 9808654857) (lf 212315) (lf 8601230118017086) (lf 9808654857)) (node (lf 14645748269) (lf 7471889128649752) (lf 14645748269) (lf 14645748269)) (node (lf 31329723081) (lf 26893914176) (lf 31329723081) (lf 31329723081)) (node (lf 29678157) (lf 31703719948) (lf 29678157) (lf 29678157))) (node (node (lf 13380115) (lf 15419375140888) (lf 13380115) (lf 13380115)) (node (lf 15450533427) (lf 41480222) (lf 15450533427) (lf 15450533427)) (node (lf 109267) (lf 8950049647657018) (lf 109267) (lf 109267)) (node (lf 64342228) (lf 8598063384919060) (lf 64342228) (lf 64342228))) (node (node (lf 49624725) (lf 48842298) (lf 49624725) (lf 49624725)) (node (lf 25684694683) (lf 7894103744345128) (lf 25684694683) (lf 25684694683)) (node (lf 63051) (lf 30096277580) (lf 63051) (lf 63051)) (node (lf 17347441217) (lf 8600952018882598) (lf 17347441217) (lf 17347441217))) (node (node (lf 7661178405) (lf 14596229081166) (lf 7661178405) (lf 7661178405)) (node (lf 17071673) (lf 15416279744556) (lf 17071673) (lf 17071673)) (node (lf 27576901) (lf 8314800089090056) (lf 27576901) (lf 27576901)) (node (lf 200999) (lf 17623895038000) (lf 200999) (lf 200999))))) (node (node (node (node (lf 69253) (lf 205113) (lf 8316593237949496) (lf 69253)) (node (lf 22726658697) (lf 6555171302161432) (lf 22726658697) (lf 22726658697)) (node (lf 36419) (lf 8949360842271790) (lf 36419) (lf 36419)) (node (lf 62771943) (lf 8175711867140104) (lf 62771943) (lf 62771943))) (node (node (lf 7048439726935172) (lf 205711) (lf 8390129521055848) (lf 7048439726935172)) (node (lf 14911036971) (lf 20432590872) (lf 14911036971) (lf 14911036971)) (node (lf 14651005509) (lf 66649164) (lf 14651005509) (lf 14651005509)) (node (lf 34288291535) (lf 16248963387404) (lf 34288291535) (lf 34288291535))) (node (node (lf 77335) (lf 17476666063902) (lf 77335) (lf 77335)) (node (lf 33200369319) (lf 7261745772531742) (lf 33200369319) (lf 33200369319)) (node (lf 48729) (lf 13769685110848) (lf 48729) (lf 48729)) (node (lf 6777925769845846072) (lf 16239836553252) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 25443865) (lf 66668158) (lf 25443865) (lf 25443865)) (node (lf 8740697647) (lf 8951421621282856) (lf 8740697647) (lf 8740697647)) (node (lf 24422989) (lf 17484844953696) (lf 24422989) (lf 24422989)) (node (lf 199555) (lf 8317828309491754) (lf 199555) (lf 199555)))) (node (node (node (lf 18092549) (lf 211273) (lf 9023991536740408) (lf 18092549)) (node (lf 7931189803) (lf 11840171038744) (lf 7931189803) (lf 7931189803)) (node (lf 101959) (lf 14591912355886) (lf 101959) (lf 101959)) (node (lf 6489131342348980264) (lf 13076581066764) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 73231) (lf 199555) (lf 73231) (lf 73231)) (node (lf 32123999911) (lf 22590017566) (lf 32123999911) (lf 32123999911)) (node (lf 28105870991) (lf 7471893155181622) (lf 28105870991) (lf 28105870991)) (node (lf 17343766065) (lf 12938336296974) (lf 17343766065) (lf 17343766065))) (node (node (lf 6564361) (lf 17480963652648) (lf 6564361) (lf 6564361)) (node (lf 16257413673) (lf 15414400696350) (lf 16257413673) (lf 16257413673)) (node (lf 114327) (lf 15418962001984) (lf 114327) (lf 114327)) (node (lf 13378873889699900) (lf 8600951750447140) (lf 13378873889699900) (lf 13378873889699900))) (node (node (lf 10280713976038404) (lf 26221273146) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17062194719) (lf 45146156) (lf 17062194719) (lf 17062194719)) (node (lf 34553049809) (lf 31730751536) (lf 34553049809) (lf 34553049809)) (node (lf 203021) (lf 13081949796400) (lf 203021) (lf 203021)))) (node (node (node (lf 10231303) (lf 211285) (lf 8601229849581628) (lf 10231303)) (node (lf 6588487181) (lf 30104666136) (lf 6588487181) (lf 6588487181)) (node (lf 14114132489) (lf 47767606) (lf 14114132489) (lf 14114132489)) (node (lf 28087851) (lf 16240104983564) (lf 28087851) (lf 28087851))) (node (node (lf 54353551) (lf 11841667356696) (lf 54353551) (lf 54353551)) (node (lf 15179472425) (lf 7893277768440862) (lf 15179472425) (lf 15179472425)) (node (lf 13040392777) (lf 14592986097718) (lf 13040392777) (lf 13040392777)) (node (lf 64875251) (lf 8601223675566094) (lf 64875251) (lf 64875251))) (node (node (lf 14868143220872) (lf 26218108974) (lf 14868143220872) (lf 14868143220872)) (node (lf 95803) (lf 28498241576) (lf 95803) (lf 95803)) (node (lf 59093717) (lf 8951425916250184) (lf 59093717) (lf 59093717)) (node (lf 9024756340350174) (lf 6697697377021990) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 23532490375) (lf 26894721096) (lf 23532490375) (lf 23532490375)) (node (lf 34275686063) (lf 13767010193452) (lf 34275686063) (lf 34275686063)) (node (lf 124647) (lf 16799258171487) (lf 124647) (lf 124647)) (node (lf 215327) (lf 16244131530800) (lf 215327) (lf 215327)))) (node (node (node (lf 9293627408781830) (lf 211297) (lf 8317831799152708) (lf 9293627408781830)) (node (lf 14641547789) (lf 8949632767390744) (lf 14641547789) (lf 14641547789)) (node (lf 7614145052117128) (lf 30115151936) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6561189211801688108) (lf 16379155080204) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 47001235) (lf 17480959458328) (lf 47001235) (lf 47001235)) (node (lf 16654588003474) (lf 8949358694788126) (lf 16654588003474) (lf 16654588003474)) (node (lf 109141) (lf 7895068232945722) (lf 109141) (lf 109141)) (node (lf 31780455) (lf 11429457447972) (lf 31780455) (lf 31780455))) (node (node (lf 29577262228) (lf 52465699) (lf 29577262228) (lf 29577262228)) (node (lf 8809175004832938) (lf 13216719601704) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 113363) (lf 34124394572) (lf 113363) (lf 113363)) (node (lf 33878625) (lf 12942094393386) (lf 33878625) (lf 33878625))) (node (node (lf 6587436553) (lf 15421668114516) (lf 6587436553) (lf 6587436553)) (node (lf 33849917) (lf 17477865631788) (lf 33849917) (lf 33849917)) (node (lf 30722597) (lf 6626362533106696) (lf 30722597) (lf 30722597)) (node (lf 197931) (lf 8316180115779634) (lf 197931) (lf 197931))))) (node (node (node (node (lf 71303) (lf 219451) (lf 8598480533620792) (lf 71303)) (node (lf 31317118601) (lf 7469964983286808) (lf 31317118601) (lf 31317118601)) (node (lf 100933) (lf 7894516866514990) (lf 100933) (lf 100933)) (node (lf 62770855) (lf 9020136803563528) (lf 62770855) (lf 62770855))) (node (node (lf 11279883) (lf 215409) (lf 9023585662327912) (lf 11279883)) (node (lf 8468585999) (lf 14176644799512) (lf 8468585999) (lf 8468585999)) (node (lf 14649952781) (lf 54063182) (lf 14649952781) (lf 14649952781)) (node (lf 17486886587566) (lf 17624968783884) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 40185491) (lf 51204136) (lf 40185491) (lf 40185491)) (node (lf 8668436978558102) (lf 8950595645378590) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 61011) (lf 13769694548032) (lf 61011) (lf 61011)) (node (lf 63035) (lf 6697697108586532) (lf 63035) (lf 63035))) (node (node (lf 38679904286) (lf 26220206134) (lf 38679904286) (lf 38679904286)) (node (lf 17062723127) (lf 17477328756776) (lf 17062723127) (lf 17062723127)) (node (lf 115421) (lf 31730751500) (lf 115421) (lf 115421)) (node (lf 208131) (lf 9023439901874218) (lf 208131) (lf 208131)))) (node (node (node (lf 9710085) (lf 218441) (lf 8317006091683900) (lf 9710085)) (node (lf 23533541003) (lf 8948670694709272) (lf 23533541003) (lf 23533541003)) (node (lf 54366919) (lf 15416548180014) (lf 54366919) (lf 54366919)) (node (lf 31332864681) (lf 11704333781004) (lf 31332864681) (lf 31332864681))) (node (node (lf 9502945590383622) (lf 213919) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 25681546895) (lf 11566107873310) (lf 25681546895) (lf 25681546895)) (node (lf 8389164252632262) (lf 7894517940256822) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195230769) (lf 16374323240974) (lf 15195230769) (lf 15195230769))) (node (node (lf 23360025) (lf 12804950881324) (lf 23360025) (lf 23360025)) (node (lf 10985779033828392) (lf 17475986583582) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 8670640303869078) (lf 17480549982272) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6886012574028586078) (lf 6626366559638566) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 11842341913732) (lf 14594751899712) (lf 11842341913732) (lf 11842341913732)) (node (lf 25954186911) (lf 7049404466883628) (lf 25954186911) (lf 25954186911)) (node (lf 17622443342032) (lf 16795920558136) (lf 17622443342032) (lf 17622443342032)) (node (lf 206095) (lf 16243057784880) (lf 206095) (lf 206095)))) (node (node (node (lf 52236935) (lf 218453) (lf 8317006360119358) (lf 52236935)) (node (lf 14641550885) (lf 7049401782529048) (lf 14641550885) (lf 14641550885)) (node (lf 5912387943877871624) (lf 26892341306) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248619) (lf 12942094390284) (lf 62248619) (lf 62248619))) (node (node (lf 27829026447) (lf 51195928) (lf 27829026447) (lf 27829026447)) (node (lf 15183667757) (lf 25005945886) (lf 15183667757) (lf 15183667757)) (node (lf 30253883081) (lf 24459141174) (lf 30253883081) (lf 30253883081)) (node (lf 65922739) (lf 13076581081108) (lf 65922739) (lf 65922739))) (node (node (lf 79507) (lf 15419380908078) (lf 79507) (lf 79507)) (node (lf 8471209515) (lf 34135407656) (lf 8471209515) (lf 8471209515)) (node (lf 59093657) (lf 26875060296) (lf 59093657) (lf 59093657)) (node (lf 8989227831901374) (lf 6697972254930982) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 31050256007) (lf 17481641819208) (lf 31050256007) (lf 31050256007)) (node (lf 34275683999) (lf 23116945452) (lf 34275683999) (lf 34275683999)) (node (lf 120515) (lf 13074970449928) (lf 120515) (lf 120515)) (node (lf 203041) (lf 16383181627440) (lf 203041) (lf 203041)))) (node (node (node (lf 52761223) (lf 218465) (lf 8390124689217604) (lf 52761223)) (node (lf 31855040165) (lf 7894513913724952) (lf 31855040165) (lf 31855040165)) (node (lf 8177645701662856) (lf 52467784) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248108) (lf 16379960389644) (lf 62248108) (lf 62248108))) (node (node (lf 11415071237) (lf 51199006) (lf 11415071237) (lf 11415071237)) (node (lf 8470687283) (lf 7260783699850270) (lf 8470687283) (lf 8470687283)) (node (lf 6128983214411523140) (lf 24993896506) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64874167) (lf 8314941286140964) (lf 64874167) (lf 64874167))) (node (node (lf 81439) (lf 83532) (lf 81439) (lf 81439)) (node (lf 8809174868251802) (lf 7895065817026600) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114379) (lf 15420841050190) (lf 114379) (lf 114379)) (node (lf 33866305) (lf 8315766725174314) (lf 33866305) (lf 33866305))) (node (node (lf 14103629321) (lf 30107557984) (lf 14103629321) (lf 14103629321)) (node (lf 5769115597764849712) (lf 26889195566) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 61196997) (lf 12937530990600) (lf 61196997) (lf 61196997)) (node (lf 219437) (lf 9020279879662642) (lf 219437) (lf 219437))))) (node (node (node (node (lf 83595) (lf 213313) (lf 8389848200695864) (lf 83595)) (node (lf 31321313929) (lf 6415121007530008) (lf 31321313929) (lf 31321313929)) (node (lf 30791799493) (lf 13767278628910) (lf 30791799493) (lf 30791799493)) (node (lf 16267923017) (lf 8319473013542920) (lf 16267923017) (lf 16267923017))) (node (node (lf 53288587) (lf 203659) (lf 9023998516062316) (lf 53288587)) (node (lf 6319525391) (lf 8951419473799192) (lf 6319525391) (lf 6319525391)) (node (lf 106063) (lf 55636052) (lf 106063) (lf 106063)) (node (lf 8953285932850350) (lf 11426504657934) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 41758355) (lf 13770111881256) (lf 41758355) (lf 41758355)) (node (lf 94777) (lf 17475986561054) (lf 94777) (lf 94777)) (node (lf 6165082517612825622) (lf 25799202880) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66975419) (lf 6697971986495524) (lf 66975419) (lf 66975419))) (node (node (lf 26147) (lf 24470413366) (lf 26147) (lf 26147)) (node (lf 8471211567) (lf 24472742956) (lf 8471211567) (lf 8471211567)) (node (lf 65119) (lf 16247770109988) (lf 65119) (lf 65119)) (node (lf 222127) (lf 13081412923440) (lf 222127) (lf 222127)))) (node (node (node (lf 51712645) (lf 215373) (lf 8317830725410876) (lf 51712645)) (node (lf 6556273527833738) (lf 7471064494922776) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 102985) (lf 17478134067246) (lf 102985) (lf 102985)) (node (lf 16042568028328) (lf 13078728558604) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 41754251) (lf 221565) (lf 41754251) (lf 41754251)) (node (lf 13080233331854) (lf 6556134180149278) (lf 13080233331854) (lf 13080233331854)) (node (lf 8389164117101710) (lf 13768352370742) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17343763025) (lf 8316175283941390) (lf 17343763025) (lf 17343763025))) (node (node (lf 24870465161) (lf 26217607212) (lf 24870465161) (lf 24870465161)) (node (lf 25952611993) (lf 11979766914088) (lf 25952611993) (lf 25952611993)) (node (lf 31765077) (lf 26875041864) (lf 31765077) (lf 31765077)) (node (lf 6885977045520137278) (lf 12666678566950) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 15691169481860) (lf 26222850112) (lf 15691169481860) (lf 15691169481860)) (node (lf 34276212407) (lf 7049679344792620) (lf 34276212407) (lf 34276212407)) (node (lf 58983) (lf 17622165946428) (lf 58983) (lf 58983)) (node (lf 211225) (lf 13494536666160) (lf 211225) (lf 211225)))) (node (node (node (lf 43855495) (lf 214359) (lf 8389849006002238) (lf 43855495)) (node (lf 8200149541) (lf 6768201681630232) (lf 8200149541) (lf 8200149541)) (node (lf 31327621829) (lf 30113579066) (lf 31327621829) (lf 31327621829)) (node (lf 65918635) (lf 24710766604) (lf 65918635) (lf 65918635))) (node (node (lf 54598792) (lf 13770107686936) (lf 54598792) (lf 54598792)) (node (lf 10703752285149224) (lf 27690310686) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 30119664840) (lf 7472306008916026) (lf 30119664840) (lf 30119664840)) (node (lf 64349412) (lf 17612083847188) (lf 64349412) (lf 64349412))) (node (node (lf 41760395) (lf 47737891) (lf 41760395) (lf 41760395)) (node (lf 25685227179) (lf 12529524829224) (lf 25685227179) (lf 25685227179)) (node (lf 47699) (lf 17482429013068) (lf 47699) (lf 47699)) (node (lf 33881697) (lf 9020140830095398) (lf 33881697) (lf 33881697))) (node (node (lf 8104935117636742) (lf 30115938380) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8950050334530718) (lf 7895890987624492) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 100003) (lf 5851894024521736) (lf 100003) (lf 100003)) (node (lf 204069) (lf 16798721298480) (lf 204069) (lf 204069)))) (node (node (node (lf 40178309) (lf 209251) (lf 8319482677219408) (lf 40178309)) (node (lf 31720821924) (lf 13764316401688) (lf 31720821924) (lf 31720821924)) (node (lf 61710027) (lf 52486216) (lf 61710027) (lf 61710027)) (node (lf 15195756111) (lf 16380497262604) (lf 15195756111) (lf 15195756111))) (node (node (lf 40184467) (lf 21918947358) (lf 40184467) (lf 40184467)) (node (lf 5588619561984091158) (lf 12803060560926) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32940337813) (lf 14593525065786) (lf 32940337813) (lf 32940337813)) (node (lf 17345866297) (lf 6626366291203108) (lf 17345866297) (lf 17345866297))) (node (node (lf 5155429569463331854) (lf 55658068) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17070637) (lf 22577977384) (lf 17070637) (lf 17070637)) (node (lf 128715) (lf 17482429034574) (lf 128715) (lf 128715)) (node (lf 17343758913) (lf 8316179042037802) (lf 17343758913) (lf 17343758913))) (node (node (lf 7661177353) (lf 17484863044704) (lf 7661177353) (lf 7661177353)) (node (lf 34544646841) (lf 30110433326) (lf 34544646841) (lf 34544646841)) (node (lf 62245541) (lf 15961199501320) (lf 62245541) (lf 62245541)) (node (lf 207153) (lf 9023990731434034) (lf 207153) (lf 207153)))))) (node (node (node (node (node (lf 5639) (lf 219447) (lf 8316455798995000) (lf 5639)) (node (lf 14105727497) (lf 34142485624) (lf 14105727497) (lf 14105727497)) (node (lf 34410429624) (lf 12530318601262) (lf 34410429624) (lf 34410429624)) (node (lf 29151847) (lf 8175436989231112) (lf 29151847) (lf 29151847))) (node (node (lf 52769417) (lf 209257) (lf 9023445002147920) (lf 52769417)) (node (lf 6589011495) (lf 13764327936024) (lf 6589011495) (lf 6589011495)) (node (lf 14649955909) (lf 58769484) (lf 14649955909) (lf 14649955909)) (node (lf 17074789935) (lf 17617720998924) (lf 17074789935) (lf 17074789935))) (node (node (lf 28628560517) (lf 21918965790) (lf 28628560517) (lf 28628560517)) (node (lf 25684176535) (lf 13215375327262) (lf 25684176535) (lf 25684176535)) (node (lf 8600134121530516) (lf 24996012090) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777925770117427256) (lf 12941289087012) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 15281266961550) (lf 99952) (lf 15281266961550) (lf 15281266961550)) (node (lf 25819444396) (lf 7895890450753576) (lf 25819444396) (lf 25819444396)) (node (lf 25475669) (lf 17483234340948) (lf 25475669) (lf 25475669)) (node (lf 34560655552) (lf 8316591358901290) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 3412485) (lf 200005) (lf 9023441780922424) (lf 3412485)) (node (lf 15967659052168) (lf 23125317656) (lf 15967659052168) (lf 15967659052168)) (node (lf 15694935983236) (lf 7473266470984750) (lf 15694935983236) (lf 15694935983236)) (node (lf 15194165801) (lf 16236883745804) (lf 15194165801) (lf 15194165801))) (node (node (lf 18427023725572) (lf 217465) (lf 18427023725572) (lf 18427023725572)) (node (lf 14910508559) (lf 17475181273112) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853350202382) (lf 61552) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17343766121) (lf 8315213211259918) (lf 17343766121) (lf 17343766121))) (node (node (lf 6414433838244998) (lf 22591365160) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16255315497) (lf 14589766969374) (lf 16255315497) (lf 16255315497)) (node (lf 111255) (lf 7895893671979072) (lf 111255) (lf 111255)) (node (lf 13378873891805276) (lf 8598065532402724) (lf 13378873891805276) (lf 13378873891805276))) (node (node (lf 84517) (lf 14594750326842) (lf 84517) (lf 84517)) (node (lf 17062196767) (lf 27693980716) (lf 17062196767) (lf 17062196767)) (node (lf 114335) (lf 28371355696) (lf 114335) (lf 114335)) (node (lf 208137) (lf 16379960389680) (lf 208137) (lf 208137)))) (node (node (node (lf 69127) (lf 215375) (lf 8600954971672636) (lf 69127)) (node (lf 88621) (lf 39884824) (lf 88621) (lf 88621)) (node (lf 14114132549) (lf 27696602166) (lf 14114132549) (lf 14114132549)) (node (lf 28628523) (lf 17614231324684) (lf 28628523) (lf 28628523))) (node (node (lf 54337159) (lf 217471) (lf 54337159) (lf 54337159)) (node (lf 8737021485) (lf 7048852832017438) (lf 8737021485) (lf 8737021485)) (node (lf 13040393801) (lf 14180669234230) (lf 13040393801) (lf 13040393801)) (node (lf 6633810031209914416) (lf 8316999917668366) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 14863981684872) (lf 13424771230766) (lf 14863981684872) (lf 14863981684872)) (node (lf 24878076056) (lf 26887622696) (lf 24878076056) (lf 24878076056)) (node (lf 31765065) (lf 7895894745720904) (lf 31765065) (lf 31765065)) (node (lf 34560929471) (lf 6697285060158502) (lf 34560929471) (lf 34560929471))) (node (node (lf 5299825134215644166) (lf 14183106911304) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25684700831) (lf 12804939609132) (lf 25684700831) (lf 25684700831)) (node (lf 117443) (lf 16386402865235) (lf 117443) (lf 117443)) (node (lf 220441) (lf 17617720998960) (lf 220441) (lf 220441)))) (node (node (node (lf 9291426234108932) (lf 215387) (lf 9023442586228798) (lf 9291426234108932)) (node (lf 14642600461) (lf 7894101596861464) (lf 14642600461) (lf 14642600461)) (node (lf 29180138121) (lf 50370624) (lf 29180138121) (lf 29180138121)) (node (lf 29678125) (lf 31972679692) (lf 29678125) (lf 29678125))) (node (node (lf 39660179) (lf 26212360216) (lf 39660179) (lf 39660179)) (node (lf 10774259140674578) (lf 34132786206) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108227) (lf 13768879804474) (lf 108227) (lf 108227)) (node (lf 126583) (lf 8319474624155668) (lf 126583) (lf 126583))) (node (node (lf 58030741) (lf 51213370) (lf 58030741) (lf 58030741)) (node (lf 33738815147) (lf 12804400641064) (lf 33738815147) (lf 33738815147)) (node (lf 38427) (lf 17484844941388) (lf 38427) (lf 38427)) (node (lf 17347437121) (lf 9023164487094310) (lf 17347437121) (lf 17347437121))) (node (node (lf 5513169417) (lf 27691638862) (lf 5513169417) (lf 5513169417)) (node (lf 17071665) (lf 8952246791880748) (lf 17071665) (lf 17071665)) (node (lf 27576869) (lf 11425699351560) (lf 27576869) (lf 27576869)) (node (lf 202023) (lf 16799526607920) (lf 202023) (lf 202023))))) (node (node (node (node (lf 71301) (lf 210235) (lf 8598068216757304) (lf 71301)) (node (lf 31317118629) (lf 6766277536267288) (lf 31317118629) (lf 31317118629)) (node (lf 101059) (lf 7049679613228078) (lf 101059) (lf 101059)) (node (lf 64869095) (lf 8316449356544008) (lf 64869095) (lf 64869095))) (node (node (lf 71179) (lf 209263) (lf 8601235755161704) (lf 71179)) (node (lf 8468586023) (lf 17475181254680) (lf 8468586023) (lf 8468586023)) (node (lf 10891856397) (lf 28508203086) (lf 10891856397) (lf 10891856397)) (node (lf 34288291503) (lf 16386939738124) (lf 34288291503) (lf 34288291503))) (node (node (lf 8139287) (lf 17480961031198) (lf 8139287) (lf 8139287)) (node (lf 25683644055) (lf 7472852006637598) (lf 25683644055) (lf 25683644055)) (node (lf 45639) (lf 7261750335934528) (lf 45639) (lf 45639)) (node (lf 128635) (lf 16377276031012) (lf 128635) (lf 128635))) (node (node (lf 25461279) (lf 66684542) (lf 25461279) (lf 25461279)) (node (lf 8740697631) (lf 15415740776488) (lf 8740697631) (lf 8740697631)) (node (lf 47701) (lf 34124394608) (lf 47701) (lf 47701)) (node (lf 199939) (lf 8319477576945706) (lf 199939) (lf 199939)))) (node (node (node (lf 5511685) (lf 213321) (lf 8316593774820412) (lf 5511685)) (node (lf 5370334616419582986) (lf 7259820821862424) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 20746823) (lf 14591914453038) (lf 20746823) (lf 20746823)) (node (lf 6489413298765205544) (lf 16237689055244) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 10611334667) (lf 201607) (lf 10611334667) (lf 10611334667)) (node (lf 25681548943) (lf 7048440515153950) (lf 25681548943) (lf 25681548943)) (node (lf 32132931215) (lf 7894105623393334) (lf 32132931215) (lf 32132931215)) (node (lf 15195742769) (lf 13075775774734) (lf 15195742769) (lf 15195742769))) (node (node (lf 14955029) (lf 11980317154348) (lf 14955029) (lf 14955029)) (node (lf 16257413657) (lf 8952244912832542) (lf 16257413657) (lf 16257413657)) (node (lf 126663) (lf 15418964099136) (lf 126663) (lf 126663)) (node (lf 13378460767533116) (lf 8601226628356132) (lf 13378460767533116) (lf 13378460767533116))) (node (node (lf 10280714512909316) (lf 26221277242) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17062190623) (lf 45150252) (lf 17062190623) (lf 17062190623)) (node (lf 9022690991124688) (lf 32804497456) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 206093) (lf 13494268229680) (lf 206093) (lf 206093)))) (node (node (node (lf 37556871) (lf 212309) (lf 9023442317793340) (lf 37556871)) (node (lf 14642600491) (lf 39903256) (lf 14642600491) (lf 14642600491)) (node (lf 5912387943877872708) (lf 47771702) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62773995) (lf 17614499761164) (lf 62773995) (lf 62773995))) (node (node (lf 23529856651) (lf 13423423281176) (lf 23529856651) (lf 23529856651)) (node (lf 15183667759) (lf 11978424736798) (lf 15183667759) (lf 15183667759)) (node (lf 15187876425) (lf 15417619824694) (lf 15187876425) (lf 15187876425)) (node (lf 65923827) (lf 9023436143777806) (lf 65923827) (lf 65923827))) (node (node (lf 79387) (lf 14182430317614) (lf 79387) (lf 79387)) (node (lf 8471737907) (lf 30108860456) (lf 8471737907) (lf 8471737907)) (node (lf 56994505) (lf 15420035743816) (lf 56994505) (lf 56994505)) (node (lf 9024756340341950) (lf 8175441015762982) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 24606232199) (lf 26886336584) (lf 24606232199) (lf 24606232199)) (node (lf 34275686047) (lf 13767012290604) (lf 34275686047) (lf 34275686047)) (node (lf 118467) (lf 17623895038035) (lf 118467) (lf 118467)) (node (lf 217375) (lf 16793889441840) (lf 217375) (lf 217375)))) (node (node (node (lf 9293627408781828) (lf 213345) (lf 9021519246172228) (lf 9293627408781828)) (node (lf 14645746189) (lf 7050088977301528) (lf 14645746189) (lf 14645746189)) (node (lf 8177095005538440) (lf 50389056) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248164) (lf 12943973445644) (lf 62248164) (lf 62248164))) (node (node (lf 47003283) (lf 13423424854046) (lf 47003283) (lf 47003283)) (node (lf 16655124874386) (lf 6768202486936606) (lf 16655124874386) (lf 16655124874386)) (node (lf 15726848533) (lf 13768889241658) (lf 15726848533) (lf 15726848533)) (node (lf 31780407) (lf 6485353923890212) (lf 31780407) (lf 31780407))) (node (node (lf 57768090) (lf 52512328) (lf 57768090) (lf 57768090)) (node (lf 8809175004832922) (lf 13766463885352) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 113355) (lf 14596207323214) (lf 113355) (lf 113355)) (node (lf 33878593) (lf 13079533871146) (lf 33878593) (lf 33878593))) (node (node (lf 14105727527) (lf 28505333844) (lf 14105727527) (lf 14105727527)) (node (lf 17068593) (lf 24473267246) (lf 17068593) (lf 17068593)) (node (lf 26511909) (lf 6696731277808648) (lf 26511909) (lf 26511909)) (node (lf 199979) (lf 8316454993688626) (lf 199979) (lf 199979))))) (node (node (node (node (lf 75399) (lf 220475) (lf 8177092699136056) (lf 75399)) (node (lf 24874666633) (lf 10878107794456) (lf 24874666633) (lf 24874666633)) (node (lf 11428729413) (lf 13217522810926) (lf 11428729413) (lf 11428729413)) (node (lf 64868007) (lf 8598061774306312) (lf 64868007) (lf 64868007))) (node (node (lf 19668491) (lf 216433) (lf 9023997979191400) (lf 19668491)) (node (lf 14914708015) (lf 7895888303269912) (lf 14914708015) (lf 14914708015)) (node (lf 14654151181) (lf 34145369166) (lf 14654151181) (lf 14654151181)) (node (lf 16455422287022) (lf 10189554067470) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 41759383) (lf 12529536101416) (lf 41759383) (lf 41759383)) (node (lf 8668024526163094) (lf 15414394394654) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 60999) (lf 13769696645184) (lf 60999) (lf 60999)) (node (lf 33355323) (lf 8175440747327524) (lf 33355323) (lf 33355323))) (node (node (lf 18979) (lf 14594749278262) (lf 18979) (lf 18979)) (node (lf 8740691487) (lf 23398997036) (lf 8740691487) (lf 8740691487)) (node (lf 113365) (lf 28357189646) (lf 113365) (lf 113365)) (node (lf 209815) (lf 8601364872617002) (lf 209815) (lf 209815)))) (node (node (node (lf 18106885) (lf 209227) (lf 8598481070491708) (lf 18106885)) (node (lf 25144153739) (lf 23393754136) (lf 25144153739) (lf 25144153739)) (node (lf 52792967) (lf 8952247060316206) (lf 52792967) (lf 52792967)) (node (lf 31333140680) (lf 22024308748) (lf 31333140680) (lf 31333140680))) (node (node (lf 9505144613639174) (lf 215421) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 32128196263) (lf 11566109970462) (lf 32128196263) (lf 32128196263)) (node (lf 7825252091006094) (lf 13768342933558) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17343765073) (lf 16786641674254) (lf 17343765073) (lf 17343765073))) (node (node (lf 5047131659050690568) (lf 26217584684) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 10985779033828376) (lf 23129511976) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 111193) (lf 17480549986368) (lf 111193) (lf 111193)) (node (lf 6886012574028577854) (lf 6696735304340518) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 15691170269858) (lf 15418975371328) (lf 15691170269858) (lf 15691170269858)) (node (lf 34276212411) (lf 12530050165804) (lf 34276212411) (lf 34276212411)) (node (lf 52837) (lf 17617452574268) (lf 52837) (lf 52837)) (node (lf 198933) (lf 16380497262640) (lf 198933) (lf 198933)))) (node (node (node (lf 39657095) (lf 221525) (lf 8598481338927166) (lf 39657095)) (node (lf 8199099917) (lf 7893826718952472) (lf 8199099917) (lf 8199099917)) (node (lf 27030030985) (lf 48797754) (lf 27030030985) (lf 27030030985)) (node (lf 65920747) (lf 13079533868044) (lf 65920747) (lf 65920747))) (node (node (lf 7259959083209862) (lf 13424765463576) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 15183667753) (lf 25811255326) (lf 15183667753) (lf 15183667753)) (node (lf 54894281) (lf 17479207804982) (lf 54894281) (lf 54894281)) (node (lf 125557) (lf 15962810114068) (lf 125557) (lf 125557))) (node (node (lf 79499) (lf 23396671534) (lf 79499) (lf 79499)) (node (lf 8471205403) (lf 6767928951204904) (lf 8471205403) (lf 8471205403)) (node (lf 56988313) (lf 17481623724104) (lf 56988313) (lf 56988313)) (node (lf 131713) (lf 8175715893671974) (lf 131713) (lf 131713))) (node (node (lf 6415535501558918) (lf 27700010060) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 34275679903) (lf 17477865609260) (lf 34275679903) (lf 34275679903)) (node (lf 120483) (lf 16236078438408) (lf 120483) (lf 120483)) (node (lf 198949) (lf 17620136927280) (lf 198949) (lf 198949)))) (node (node (node (lf 22722974343) (lf 220075) (lf 8601230923323460) (lf 22722974343)) (node (lf 31859235499) (lf 13214570020888) (lf 31859235499) (lf 31859235499)) (node (lf 104011) (lf 27701320776) (lf 104011) (lf 104011)) (node (lf 31871060140) (lf 16792278822924) (lf 31871060140) (lf 31871060140))) (node (node (lf 18969802318852) (lf 13426109218846) (lf 18969802318852) (lf 18969802318852)) (node (lf 7664854567) (lf 7471889933956126) (lf 7664854567) (lf 7664854567)) (node (lf 6128138514200037396) (lf 14181208202298) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973415) (lf 9018628733160484) (lf 66973415) (lf 66973415))) (node (node (lf 16530971) (lf 99916) (lf 16530971) (lf 16530971)) (node (lf 96829) (lf 8950596987555880) (lf 96829) (lf 96829)) (node (lf 114331) (lf 15420843147342) (lf 114331) (lf 114331)) (node (lf 17345864289) (lf 9019454172193834) (lf 17345864289) (lf 17345864289))) (node (node (lf 7663276581) (lf 30115946592) (lf 7663276581) (lf 7663276581)) (node (lf 25954187961) (lf 45652014) (lf 25954187961) (lf 25954187961)) (node (lf 61196965) (lf 13074970468360) (lf 61196965) (lf 61196965)) (node (lf 198961) (lf 9023166097707058) (lf 198961) (lf 198961))))) (node (node (node (node (lf 99979) (lf 215361) (lf 8600954434801720) (lf 99979)) (node (lf 12667110115464) (lf 6766964731039768) (lf 12667110115464) (lf 12667110115464)) (node (lf 28641168005) (lf 13767280726062) (lf 28641168005) (lf 28641168005)) (node (lf 16270021221) (lf 8601222870259720) (lf 16270021221) (lf 16270021221))) (node (node (lf 44906123) (lf 211321) (lf 9023998784497774) (lf 44906123)) (node (lf 14910510631) (lf 15413593292824) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853485732934) (lf 34146942036) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195757161) (lf 6626088460504078) (lf 15195757161) (lf 15195757161))) (node (node (lf 48049811) (lf 22591346728) (lf 48049811) (lf 48049811)) (node (lf 8739122729) (lf 7473264323501086) (lf 8739122729) (lf 8739122729)) (node (lf 111315) (lf 25801300032) (lf 111315) (lf 111315)) (node (lf 65922747) (lf 8175715625236516) (lf 65922747) (lf 65922747))) (node (node (lf 84643) (lf 26220224566) (lf 84643) (lf 84643)) (node (lf 8471211551) (lf 25009615916) (lf 8471211551) (lf 8471211551)) (node (lf 48671) (lf 16240105006630) (lf 48671) (lf 48671)) (node (lf 198921) (lf 13493731356720) (lf 198921) (lf 198921)))) (node (node (node (lf 43330181) (lf 216397) (lf 8599305704218684) (lf 43330181)) (node (lf 8245948290520738) (lf 24467500056) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14112034373) (lf 25012237366) (lf 14112034373) (lf 14112034373)) (node (lf 31333126312) (lf 15964957591564) (lf 31333126312) (lf 31333126312))) (node (node (lf 45948555) (lf 210303) (lf 45948555) (lf 45948555)) (node (lf 16380782793894) (lf 11840976345118) (lf 16380782793894) (lf 16380782793894)) (node (lf 107089) (lf 13768354467894) (lf 107089) (lf 107089)) (node (lf 17343762993) (lf 8597650262749198) (lf 17343762993) (lf 17343762993))) (node (node (lf 24870464137) (lf 17477875334188) (lf 24870464137) (lf 24870464137)) (node (lf 24878338713) (lf 11979769011240) (lf 24878338713) (lf 24878338713)) (node (lf 23374361) (lf 7473269960645704) (lf 23374361) (lf 23374361)) (node (lf 34560931575) (lf 12941557522470) (lf 34560931575) (lf 34560931575))) (node (node (lf 85543) (lf 17480559688768) (lf 85543) (lf 85543)) (node (lf 25954180767) (lf 12804928074796) (lf 25954180767) (lf 25954180767)) (node (lf 6381115388755739682) (lf 16243326232126) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 213273) (lf 15968447265840) (lf 213273) (lf 213273)))) (node (node (node (lf 52252295) (lf 217431) (lf 8600955240108094) (lf 52252295)) (node (lf 6588484109) (lf 7049676660438040) (lf 6588484109) (lf 6588484109)) (node (lf 28104297097) (lf 48816186) (lf 28104297097) (lf 28104297097)) (node (lf 61707947) (lf 25248686092) (lf 61707947) (lf 61707947))) (node (node (lf 106638) (lf 26212341784) (lf 106638) (lf 106638)) (node (lf 10703754299202600) (lf 28495620126) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 43603) (lf 7894518477127738) (lf 43603) (lf 43603)) (node (lf 64349396) (lf 8316176089247764) (lf 64349396) (lf 64349396))) (node (node (lf 49102491) (lf 47793718) (lf 49102491) (lf 49102491)) (node (lf 25416263339) (lf 8949360036965416) (lf 25416263339) (lf 25416263339)) (node (lf 47691) (lf 15421642156108) (lf 47691) (lf 47691)) (node (lf 33881665) (lf 8175853332626470) (lf 33881665) (lf 33881665))) (node (node (lf 8104935922943110) (lf 51175500) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8949980942916766) (lf 14591643920428) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 8530729332999330) (lf 11288260397064) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 207141) (lf 17623358165040) (lf 207141) (lf 207141)))) (node (node (node (lf 44372613) (lf 199017) (lf 8389851421921360) (lf 44372613)) (node (lf 31724755626) (lf 7261744967225368) (lf 31724755626) (lf 31724755626)) (node (lf 54367883) (lf 52490312) (lf 54367883) (lf 54367883)) (node (lf 15195754063) (lf 16792815695884) (lf 15195754063) (lf 15195754063))) (node (node (lf 28628560531) (lf 26213914654) (lf 28628560531) (lf 28628560531)) (node (lf 5588619561984085014) (lf 7050089782607902) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32941386389) (lf 8951424037201978) (lf 32941386389) (lf 32941386389)) (node (lf 16271069753) (lf 6696735035905060) (lf 16271069753) (lf 16271069753))) (node (node (lf 25677344399) (lf 55674452) (lf 25677344399) (lf 25677344399)) (node (lf 25953662637) (lf 22580074536) (lf 25953662637) (lf 25953662637)) (node (lf 104091) (lf 15421648453716) (lf 104091) (lf 104091)) (node (lf 34560918209) (lf 8597654020845610) (lf 34560918209) (lf 34560918209))) (node (node (lf 14107824677) (lf 42791024) (lf 14107824677) (lf 14107824677)) (node (lf 25953925304) (lf 45670446) (lf 25953925304) (lf 25953925304)) (node (lf 64342725) (lf 16236078456840) (lf 64342725) (lf 64342725)) (node (lf 197939) (lf 6697974670850104) (lf 197939) (lf 197939)))))) (node (node (node (node (node (lf 9739) (lf 198969) (lf 8386824543696952) (lf 9739)) (node (lf 14107824649) (lf 6062590089247768) (lf 14107824649) (lf 14107824649)) (node (lf 34410428600) (lf 7260510969424942) (lf 34410428600) (lf 34410428600)) (node (lf 27577895) (lf 8316174478635016) (lf 27577895) (lf 27577895))) (node (node (lf 52777609) (lf 207213) (lf 9023582441102416) (lf 52777609)) (node (lf 8468586027) (lf 8950594840072216) (lf 8468586027) (lf 8468586027)) (node (lf 10354461197) (lf 57420) (lf 10354461197) (lf 10354461197)) (node (lf 6597710796861000750) (lf 16244131530764) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 55913093) (lf 26213933086) (lf 55913093) (lf 55913093)) (node (lf 33201943223) (lf 13215377424414) (lf 33201943223) (lf 33201943223)) (node (lf 8600133718083732) (lf 17479744675898) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777679273082794040) (lf 13078728564772) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7824008685366414) (lf 83576) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 97855) (lf 14591107049512) (lf 97855) (lf 97855)) (node (lf 25475661) (lf 30096285792) (lf 25475661) (lf 25475661)) (node (lf 34560655552) (lf 8598066337709098) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 5509637) (lf 202053) (lf 8601366751665208) (lf 5509637)) (node (lf 15967659051144) (lf 6556133374842904) (lf 15967659051144) (lf 15967659051144)) (node (lf 8036632260609156) (lf 7895478939196462) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16267907625) (lf 11289867855884) (lf 16267907625) (lf 16267907625))) (node (node (lf 9434640309031940) (lf 219513) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 25681548967) (lf 17475181277208) (lf 25681548967) (lf 25681548967)) (node (lf 32132931275) (lf 66649200) (lf 32132931275) (lf 32132931275)) (node (lf 15195755089) (lf 12251138908174) (lf 15195755089) (lf 15195755089))) (node (node (lf 78361) (lf 26216554536) (lf 78361) (lf 78361)) (node (lf 16255315481) (lf 8951420279105566) (lf 16255315481) (lf 16255315481)) (node (lf 108183) (lf 14594328275008) (lf 108183) (lf 108183)) (node (lf 13378873891805244) (lf 9020278000614436) (lf 13378873891805244) (lf 13378873891805244))) (node (node (lf 10276865685341188) (lf 15418170064954) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8470158879) (lf 28499290156) (lf 8470158879) (lf 8470158879)) (node (lf 115297) (lf 29981968432) (lf 115297) (lf 115297)) (node (lf 198925) (lf 16792278822960) (lf 198925) (lf 198925)))) (node (node (node (lf 3936775) (lf 216399) (lf 9023167439884348) (lf 3936775)) (node (lf 6588487205) (lf 27688737816) (lf 6588487205) (lf 6588487205)) (node (lf 10890807817) (lf 28501911606) (lf 10890807817) (lf 10890807817)) (node (lf 29152811) (lf 22292745228) (lf 29152811) (lf 29152811))) (node (node (lf 45956751) (lf 219519) (lf 45956751) (lf 45956751)) (node (lf 15179472429) (lf 11978415299614) (lf 15179472429) (lf 15179472429)) (node (lf 15187877449) (lf 14180671331382) (lf 15187877449) (lf 15187877449)) (node (lf 6633810031208865840) (lf 8319473818849294) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 14868143221908) (lf 13426113413166) (lf 14868143221908) (lf 14868143221908)) (node (lf 13219017609368) (lf 44079144) (lf 13219017609368) (lf 13219017609368)) (node (lf 23368217) (lf 14595402016840) (lf 23368217) (lf 23368217)) (node (lf 34560925375) (lf 9019453635322918) (lf 34560925375) (lf 34560925375))) (node (node (lf 5299825683971458054) (lf 14595423774792) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275686071) (lf 8949635451745324) (lf 34275686071) (lf 34275686071)) (node (lf 117411) (lf 16798721298515) (lf 117411) (lf 117411)) (node (lf 210207) (lf 14319978842160) (lf 210207) (lf 210207)))) (node (node (node (lf 9293625257364484) (lf 218459) (lf 8601367556971582) (lf 9293625257364484)) (node (lf 8199096845) (lf 12802253157400) (lf 8199096845) (lf 8199096845)) (node (lf 31327621769) (lf 27699223616) (lf 31327621769) (lf 31327621769)) (node (lf 15195216429) (lf 32779558924) (lf 15195216429) (lf 15195216429))) (node (node (lf 40708755) (lf 26212364312) (lf 40708755) (lf 40708755)) (node (lf 25146779283) (lf 7049402587835422) (lf 25146779283) (lf 25146779283)) (node (lf 124627) (lf 7261749530628154) (lf 124627) (lf 124627)) (node (lf 31780467) (lf 8601224480872468) (lf 31780467) (lf 31780467))) (node (node (lf 49362068) (lf 50415168) (lf 49362068) (lf 49362068)) (node (lf 25145726619) (lf 8949634914874408) (lf 25145726619) (lf 25145726619)) (node (lf 6237280849675981850) (lf 31514700) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17347428929) (lf 9023439365003302) (lf 17347428929) (lf 17347428929))) (node (node (lf 14103629349) (lf 27700027470) (lf 14103629349) (lf 14103629349)) (node (lf 17070649) (lf 23116963884) (lf 17070649) (lf 17070649)) (node (lf 28625477) (lf 6626087655197704) (lf 28625477) (lf 28625477)) (node (lf 207143) (lf 17624163474480) (lf 207143) (lf 207143))))) (node (node (node (node (lf 75397) (lf 212283) (lf 8176268065409080) (lf 75397)) (node (lf 24874667657) (lf 7047752515075096) (lf 24874667657) (lf 24874667657)) (node (lf 102083) (lf 7894104549651502) (lf 102083) (lf 102083)) (node (lf 61197991) (lf 8386818101245960) (lf 61197991) (lf 61197991))) (node (node (lf 3938827) (lf 211313) (lf 9023448223373416) (lf 3938827)) (node (lf 6589009423) (lf 7473263518194712) (lf 6589009423) (lf 6589009423)) (node (lf 14651005453) (lf 30118821966) (lf 14651005453) (lf 14651005453)) (node (lf 34288279215) (lf 16799258171404) (lf 34288279215) (lf 34288279215))) (node (node (lf 14430743) (lf 13423695911976) (lf 14430743) (lf 14430743)) (node (lf 6697699689188502) (lf 13765131145246) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 61017) (lf 7472856570040384) (lf 61017) (lf 61017)) (node (lf 65147) (lf 16789594464292) (lf 65147) (lf 65147))) (node (node (lf 25461273) (lf 13425310200886) (lf 25461273) (lf 25461273)) (node (lf 17062723131) (lf 15415742873640) (lf 17062723131) (lf 17062723131)) (node (lf 47693) (lf 28355616776) (lf 47693) (lf 47693)) (node (lf 203659) (lf 8390121199556650) (lf 203659) (lf 203659)))) (node (node (node (lf 9705989) (lf 214345) (lf 8598068753628220) (lf 9705989)) (node (lf 5372023466279846922) (lf 11840180475928) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 27038279) (lf 8951422426589230) (lf 27038279) (lf 27038279)) (node (lf 6489413298764681256) (lf 16375128533004) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 10611334663) (lf 211325) (lf 10611334663) (lf 10611334663)) (node (lf 32128196267) (lf 7470652983365662) (lf 32128196267) (lf 32128196267)) (node (lf 32132404879) (lf 12806279689270) (lf 32132404879) (lf 32132404879)) (node (lf 17343765097) (lf 15962004807694) (lf 17343765097) (lf 17343765097))) (node (node (lf 14955017) (lf 45172268) (lf 14955017) (lf 14955017)) (node (lf 16255308313) (lf 21237915678) (lf 16255308313) (lf 16255308313)) (node (lf 102039) (lf 8952249476235328) (lf 102039) (lf 102039)) (node (lf 13378873084393532) (lf 9023439096567844) (lf 13378873084393532) (lf 13378873084393532))) (node (node (lf 23264053893) (lf 13770118172736) (lf 23264053893) (lf 23264053893)) (node (lf 25954186935) (lf 34136456236) (lf 25954186935) (lf 25954186935)) (node (lf 15491736383696) (lf 15967641970232) (lf 15491736383696) (lf 15491736383696)) (node (lf 208141) (lf 14318905096240) (lf 208141) (lf 208141)))) (node (node (node (lf 39654023) (lf 214357) (lf 9023579756747836) (lf 39654023)) (node (lf 8199099941) (lf 39907352) (lf 8199099941) (lf 8199099941)) (node (lf 5911824443228325896) (lf 34139077686) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65919723) (lf 22829618188) (lf 65919723) (lf 65919723))) (node (node (lf 27829018251) (lf 13423691717656) (lf 27829018251) (lf 27829018251)) (node (lf 8737020457) (lf 11978426833950) (lf 8737020457) (lf 8737020457)) (node (lf 15192072781) (lf 15417621921846) (lf 15192072781) (lf 15192072781)) (node (lf 64349875) (lf 9018626585676820) (lf 64349875) (lf 64349875))) (node (node (lf 15482395) (lf 14594747181102) (lf 15482395) (lf 15482395)) (node (lf 8471737899) (lf 44097576) (lf 8471737899) (lf 8471737899)) (node (lf 56994457) (lf 15420037840968) (lf 56994457) (lf 56994457)) (node (lf 9024756338244798) (lf 8316178505166886) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 31052354215) (lf 26894725192) (lf 31052354215) (lf 31052354215)) (node (lf 25683648159) (lf 14179318143020) (lf 25683648159) (lf 25683648159)) (node (lf 118435) (lf 11288257239048) (lf 118435) (lf 118435)) (node (lf 218399) (lf 15970863194160) (lf 218399) (lf 218399)))) (node (node (node (lf 40178311) (lf 215393) (lf 8319481066606660) (lf 40178311)) (node (lf 5408123594249619468) (lf 13214560583704) (lf 5408123594249619468) (lf 5408123594249619468)) (node (lf 8177644761352328) (lf 50393152) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31871060140) (lf 15967641956364) (lf 31871060140) (lf 31871060140))) (node (node (lf 76309) (lf 13423693290526) (lf 76309) (lf 76309)) (node (lf 8527424342803602) (lf 7049677465744414) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15727897109) (lf 13768891338810) (lf 15727897109) (lf 15727897109)) (node (lf 33353271) (lf 6626091413294116) (lf 33353271) (lf 33353271))) (node (node (lf 29577262228) (lf 52465731) (lf 29577262228) (lf 29577262228)) (node (lf 8809175004828826) (lf 7261747114709032) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128733) (lf 14596209420366) (lf 128733) (lf 128733)) (node (lf 33874529) (lf 16240641859626) (lf 33874529) (lf 33874529))) (node (node (lf 7661178377) (lf 28505337940) (lf 7661178377) (lf 7661178377)) (node (lf 17331155505) (lf 25010140206) (lf 17331155505) (lf 17331155505)) (node (lf 62247653) (lf 8315212405953544) (lf 62247653) (lf 62247653)) (node (lf 207147) (lf 9020142440708146) (lf 207147) (lf 207147))))) (node (node (node (node (lf 99975) (lf 209815) (lf 8317830188539960) (lf 99975)) (node (lf 31321313957) (lf 10878109891608) (lf 31321313957) (lf 31321313957)) (node (lf 5840188786643076100) (lf 13217524908078) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 60657319) (lf 9020274242518024) (lf 60657319) (lf 60657319))) (node (node (lf 40705675) (lf 218023) (lf 8601373730987116) (lf 40705675)) (node (lf 14911036943) (lf 14588959565848) (lf 14911036943) (lf 14911036943)) (node (lf 5984586550283113540) (lf 30120394836) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17486886575278) (lf 11289065703438) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 40185479) (lf 13766462820387) (lf 40185479) (lf 40185479)) (node (lf 8668436978551958) (lf 21235800094) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 36375) (lf 14182002497600) (lf 36375) (lf 36375)) (node (lf 66975475) (lf 8316178236731428) (lf 66975475) (lf 66975475))) (node (node (lf 20003) (lf 15417633194038) (lf 20003) (lf 20003)) (node (lf 17062723119) (lf 6556273498151980) (lf 17062723119) (lf 17062723119)) (node (lf 49759) (lf 28362956836) (lf 49759) (lf 49759)) (node (lf 218023) (lf 9023989657692202) (lf 218023) (lf 218023)))) (node (node (node (lf 39129733) (lf 211277) (lf 9020693538703420) (lf 39129733)) (node (lf 31590275755) (lf 6767377047903256) (lf 31590275755) (lf 31590275755)) (node (lf 54365831) (lf 23385399342) (lf 54365831) (lf 54365831)) (node (lf 31333140648) (lf 12666410125324) (lf 31333140648) (lf 31333140648))) (node (node (lf 9505146761122822) (lf 217469) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 32123997839) (lf 8948396622106654) (lf 32123997839) (lf 32123997839)) (node (lf 8389164252632206) (lf 7261748993757238) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17343765041) (lf 17611278540814) (lf 17343765041) (lf 17343765041))) (node (node (lf 20574972553) (lf 26217603116) (lf 20574972553) (lf 20574972553)) (node (lf 10985779033821208) (lf 11842330056744) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 25473621) (lf 14183076239432) (lf 25473621) (lf 25473621)) (node (lf 6886012574026480702) (lf 8174478943081510) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 8033879178167428) (lf 15419385626688) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25954184879) (lf 12530059602988) (lf 25954184879) (lf 25954184879)) (node (lf 54885) (lf 17620555333692) (lf 54885) (lf 54885)) (node (lf 199957) (lf 16792815695920) (lf 199957) (lf 199957)))) (node (node (node (lf 43851399) (lf 210263) (lf 8317830993846334) (lf 43851399)) (node (lf 14645746219) (lf 12527377345560) (lf 14645746219) (lf 14645746219)) (node (lf 31327621831) (lf 27697650746) (lf 31327621831) (lf 31327621831)) (node (lf 62772939) (lf 16240641856524) (lf 62772939) (lf 62772939))) (node (node (lf 54861449) (lf 13425302336536) (lf 54861449) (lf 54861449)) (node (lf 10700453750265896) (lf 26885001246) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 59089615) (lf 7050093540704314) (lf 59089615) (lf 59089615)) (node (lf 31779413) (lf 16237689069588) (lf 31779413) (lf 31779413))) (node (node (lf 95899) (lf 26218127406) (lf 95899) (lf 95899)) (node (lf 5660817894048289818) (lf 12529513294888) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 15422343712920) (lf 17481623728200) (lf 15422343712920) (lf 15422343712920)) (node (lf 33881721) (lf 8316453383075878) (lf 33881721) (lf 33881721))) (node (node (lf 8104935923207842) (lf 28496930892) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 6768549873409182) (lf 14179327056940) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 124611) (lf 9776431897608) (lf 124611) (lf 124611)) (node (lf 199973) (lf 16248963387440) (lf 199973) (lf 199973)))) (node (node (node (lf 27017941639) (lf 197987) (lf 9023443391535172) (lf 27017941639)) (node (lf 25278370980) (lf 13214572118040) (lf 25278370980) (lf 25278370980)) (node (lf 20748875) (lf 28506630216) (lf 20748875) (lf 20748875)) (node (lf 62245036) (lf 15968178829324) (lf 62245036) (lf 62245036))) (node (node (lf 9716662359303172) (lf 13765814292510) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8470687271) (lf 7894102402167838) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523092) (lf 7895892866672698) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973367) (lf 11704335356964) (lf 66973367) (lf 66973367))) (node (node (lf 16530967) (lf 54085198) (lf 16530967) (lf 16530967)) (node (lf 17070651) (lf 14591099705384) (lf 17070651) (lf 17070651)) (node (lf 108235) (lf 8952251355283534) (lf 108235) (lf 108235)) (node (lf 17345864257) (lf 6908804147998762) (lf 17345864257) (lf 17345864257))) (node (node (lf 6587435529) (lf 30115950688) (lf 6587435529) (lf 6587435529)) (node (lf 34544647869) (lf 27694505006) (lf 34544647869) (lf 34544647869)) (node (lf 64346853) (lf 13487288901640) (lf 64346853) (lf 64346853)) (node (lf 201009) (lf 9023440975616050) (lf 201009) (lf 201009))))) (node (node (node (node (lf 99987) (lf 217409) (lf 9023166903013432) (lf 99987)) (node (lf 15967659052196) (lf 11565293129752) (lf 15967659052196) (lf 15967659052196)) (node (lf 30791797381) (lf 15416541878318) (lf 30791797381) (lf 30791797381)) (node (lf 16267921993) (lf 9023435338471432) (lf 16267921993) (lf 16267921993))) (node (node (lf 53302923) (lf 213369) (lf 53302923) (lf 53302923)) (node (lf 14914706987) (lf 15413595389976) (lf 14914706987) (lf 14914706987)) (node (lf 6020121941324106766) (lf 58777696) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17343766125) (lf 9018625780370446) (lf 17343766125) (lf 17343766125))) (node (node (lf 41758343) (lf 14178803555368) (lf 41758343) (lf 41758343)) (node (lf 8739122713) (lf 14177450105886) (lf 8739122713) (lf 8739122713)) (node (lf 114393) (lf 7895481355115584) (lf 114393) (lf 114393)) (node (lf 65918651) (lf 8316453114640420) (lf 65918651) (lf 65918651))) (node (node (lf 85667) (lf 13426116558906) (lf 85667) (lf 85667)) (node (lf 17062196791) (lf 25814925356) (lf 17062196791) (lf 17062196791)) (node (lf 115423) (lf 25254721584) (lf 115423) (lf 115423)) (node (lf 201993) (lf 14318368223280) (lf 201993) (lf 201993)))) (node (node (node (lf 51718789) (lf 218445) (lf 9021518172430396) (lf 51718789)) (node (lf 8245123388097674) (lf 25004373016) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 9816541705) (lf 25817546806) (lf 9816541705) (lf 9816541705)) (node (lf 31332602024) (lf 16239836547084) (lf 31332602024) (lf 31332602024))) (node (node (lf 54337163) (lf 211867) (lf 54337163) (lf 54337163)) (node (lf 16378768215182) (lf 11840985782302) (lf 16378768215182) (lf 16378768215182)) (node (lf 10892384841) (lf 15417615620150) (lf 10892384841) (lf 10892384841)) (node (lf 15194169905) (lf 8316450161850382) (lf 15194169905) (lf 15194169905))) (node (node (lf 29173822101) (lf 45696558) (lf 29173822101) (lf 29173822101)) (node (lf 25952604825) (lf 24471694376) (lf 25952604825) (lf 25952604825)) (node (lf 25473609) (lf 7895482428857416) (lf 25473609) (lf 25473609)) (node (lf 34560931567) (lf 15965226033190) (lf 34560931567) (lf 34560931567))) (node (node (lf 7394316839) (lf 17480969944128) (lf 7394316839) (lf 7394316839)) (node (lf 34276212399) (lf 7260785578898476) (lf 34276212399) (lf 34276212399)) (node (lf 118501) (lf 17617721009726) (lf 118501) (lf 118501)) (node (lf 214297) (lf 16243326221360) (lf 214297) (lf 214297)))) (node (node (node (lf 6977933276680327) (lf 218455) (lf 9023167708319806) (lf 6977933276680327)) (node (lf 14642600485) (lf 12802243720216) (lf 14642600485) (lf 14642600485)) (node (lf 29178038921) (lf 48820282) (lf 29178038921) (lf 29178038921)) (node (lf 121453) (lf 25517645836) (lf 121453) (lf 121453))) (node (node (lf 54598792) (lf 14594741413912) (lf 54598792) (lf 54598792)) (node (lf 10703754299201576) (lf 30106239006) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 58963) (lf 13219133423674) (lf 58963) (lf 58963)) (node (lf 32946899156) (lf 8316450967156756) (lf 32946899156) (lf 32946899156))) (node (node (lf 49100435) (lf 47744566) (lf 49100435) (lf 49100435)) (node (lf 25416259227) (lf 7049678807921704) (lf 25416259227) (lf 25416259227)) (node (lf 63069) (lf 28485658700) (lf 63069) (lf 63069)) (node (lf 17347441265) (lf 9020278269049894) (lf 17347441265) (lf 17347441265))) (node (node (lf 86569) (lf 51179596) (lf 86569) (lf 86569)) (node (lf 98881) (lf 14591646017580) (lf 98881) (lf 98881)) (node (lf 28627557) (lf 6485212726839304) (lf 28627557) (lf 28627557)) (node (lf 208165) (lf 16386939738160) (lf 208165) (lf 208165)))) (node (node (node (lf 52761221) (lf 201065) (lf 9023170124238928) (lf 52761221)) (node (lf 16243074880676) (lf 7472851201331224) (lf 16243074880676) (lf 16243074880676)) (node (lf 16108059722890) (lf 34143796296) (lf 16108059722890) (lf 16108059722890)) (node (lf 17075330639) (lf 17617452562444) (lf 17075330639) (lf 17075330639))) (node (node (lf 55913107) (lf 14590448019486) (lf 55913107) (lf 55913107)) (node (lf 24878343847) (lf 13215365890078) (lf 24878343847) (lf 24878343847)) (node (lf 32939281045) (lf 15418156695610) (lf 32939281045) (lf 32939281045)) (node (lf 17345860153) (lf 8315216164049956) (lf 17345860153) (lf 17345860153))) (node (node (lf 15277104901262) (lf 58803808) (lf 15277104901262) (lf 15277104901262)) (node (lf 50690747) (lf 17477328738344) (lf 50690747) (lf 50690747)) (node (lf 128667) (lf 8952252160589908) (lf 128667) (lf 128667)) (node (lf 67501280) (lf 8316453919946794) (lf 67501280) (lf 67501280))) (node (node (lf 14103628297) (lf 51179632) (lf 14103628297) (lf 14103628297)) (node (lf 17618139969720) (lf 45674542) (lf 17618139969720) (lf 17618139969720)) (node (lf 64342693) (lf 16785836367880) (lf 64342693) (lf 64342693)) (node (lf 210231) (lf 6909080904955960) (lf 210231) (lf 210231)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x382862318891618f0e2da40d63bf8e88e098eecc42228509b2c69099188d16644f461f1878a62188509b3878dd226e8a7636b90998cee33a38063b708182322a7828d8eccade2b886d98ebc9ba36b89ed1e2cb4a1e262a71e3a2a58eac15606c63a7042a18d426c9ee42690a645990ea44f918245c8e023998d3a39263a3317913d8e7e1920b4639b03d80de01063972d282a20bf956a05d81ae8b882898e4cdd28ab61f7271a1f5407d166407638f387a2e93ffd17e3ff638b2c982a22d2822a2a9a1562d887ee0b662ef2caa2ed8e1cd128df63838bd913942bd17e42b8a358dfcde237a8bb98decb468c987822988e9987cc9c687c63771ba81de0b56373462908f44b908d8dbcc42847636b3108cc682063672d2879a85763632a28c42384635f1d7a35b1bf87f98d5c2a28c2635329f89a22d4634f2738b018d2cc1e31c634701b80de8d0e1920b6633f06680418ceca2a228633721588a18cccb4a8cc4a532948a628ccc7668576273271a271401d1464014f7f4518f7d8cbccc684d503340c91798cacb461e08e9a2bf83018c9cb461e0a1558c8ce3238b8bb98c7cb4638d879a3a9631b0648969282c9c62824a032718a01439d0ea439631721a8a658c4cd123468bb98c3ce261bb8e518c2cb4a1dc82420c063070a882d955ac23e55a63030ad81760bf62c38b090998bfcca611f62fb435a2f745f91791c9cb36377872639a62f30ae8b4a85786da08d824217562ef08182d58bacb36377875639a62e737787268ab62e308081f601062df21988e18b6d166458509f4278e5245191698b5c8a68b4d09a8b3d16641662cb451909d1e2c78a090a15d8abcb363878eba8ab8e6a8b1d1628b0d16646062bf42691663de62bb08a828d8adcc163a5618386091613e7d0ea3e762b343990ea453503345f90318abceba3f0ce1e3944cef08aa15d0d4cb3e33b406b01a83513ceca9a2ca8a0530bcfc24558f3930acc2e30a8a658aaccb234962a738da2a337b8e99440c33e30b9101076cba22ea81da176629f4538f8743a8f858a6cbde31b629731ba2932e58db58a3cba236d6287307a2858a2c13a2c0628702b83b9444c34644462833a38f0189fc0aa299627b07485d30d185d189dcfae456901189ccb22282626f084a26b2ca82d9899cbde336626388a8fa90d6c32a0d6625f2b682d9896cbee36d62572f88db5894c86a010624f0478145892ca9a299510302e83b527fc07e27f42c344d91010afc2c20af80413d4d15a3d4624715480ae11f8b920ee62433f091563fa85ad3c6cf1a004614788585b93fec33a8514f8b4558ff93cdcf363e243730ce8bea0dc623f2fda23b0ce837188dcc1e31b4853206885188cc0ba299622f02b83b13f5cbfe0dac33a0da4f173f58f163d38145444c1d287a4f2b3ca911188ad1563f062270ce808230083713f2cc1631b4f1f3c78fc943dcb7a3ca90f5258c81e02c89623088871888ccda887cc9e3288b01886c2ca2c062173f091563fa6213091862d883c12212584593f6d15a3f643770ce801a0dd620b0ce8375881c81a0208c02212484f2068082300884d880c33a2fa836987fd1563f561fb86482dd443d10e3d6d0d23d661f72a6a1f32ca8a0987bcf56413d13641361eb36785d90d9c33a0d961e70ce8082300836d3ecd1363ec61e332e813e12061df3298ce933bcb222a58b5d339cce62e08ced876c33202585360e24f8f45f8f8d873cc1631a543719586421969435871e1c687361d73b48eae3b69a65874c3460a982ae17661c7871a11a34fa129873e1c684861cb0248c0e0e2566f59b8c4a5e661c78718d5e34ea139871e12e352a135870c44a10e8bea31a555b28f8a3a418c2aa3ccc13e2c04f2f04c8ca61214c7f31f955a5888c465874a2f452914e3cb8f324188f862288a2e09a61bf452a1bb44b906186dcb3e2a889b22d761b3507942a310942d86bd5ae86ad5c631095c155ac1828664c7f31f956a310956531fcc4a313965d31ecc7e2df8c79869cb3e2718a9629961a30f683c26f0619f08482d1866c2a20bf61971559b4f32c8d296d2db4e6d28a6538fce3e35f8d7280c4e3f7d08d627d14e3b38f8e3a2ee48e70ad8041236c8e629088d927fc81a27f8bfa2144caf0ce8c020dd4cab32b8caa2c061930a982aa010618f2aa8291862d0da317d1664264c5b3178b6a31661870ad8141860d166436617f23e8975111c33a0cf844585ecb462998e7a2c050933cc909185dc8662cf89a625a617338d8e9d85bcb4637b8e363a985621b7616b38d8da61764d336f29be20f89bf534bccb212147b734c8b9234b46d737b87b50a5c47611f82ae32d8cba2c042870a58a4a0a146bf1af813a12046d31b58afe1b4616715b83b9858cbe231a615f0ae8301856d3124c38bb9853ca921938e092accab25839a5a0c594ed2ace14e595831254f4a1726e8a162ac89ed855c2a20c0615352798de18f9899853c31e0c6942d852cbaa2e0a14701e8375850c1d2175613f0ca8351) (ReplayFast.packedGroup 6 0x2918a620a26553216917d92bcb0a29b899620aa4ad953c18a010419b06681a2010504702b9045901cc4e901654b06481bd951c1060a1654308aa30255aa2e194fc1060a4653b377a491930e41642ea4c194dcc02214653308aa19994bca620a4652b42390e1949c22a0a465231a08291947e2f64208e1e33f8e6628a89458e5c22a8e5651b2098daa2804a5b2968975945c7a60c06513423918a39c62d720a8b168b589e9943e3be27b650b90c8e49941cb360878dde41a918e399650324ea37239964ff451844d93ec2ae1c264f72c982d993cca620c064df3b48e1e374a4dd93bc79a93ace363a664e74238f998c5c0aa8c564e33408e6d937ccfe39964db2b18e6544bca9644b63833878dd239962eb8baa382853430f0ae830d935cbe28588b9636c48a7229a2d38b489e5934ccb211f64cf38a8dd23b08e69257ccaa25788fd900c64e90064cb2198969931c07621164c336b8c428ce64bf2c9a1b508ec24608e618b86289e592ee37224e64b720a89ea24b907a42864af92b89e992ccdda44264af31790da2d4642f2c5882a90b89e992ac93a361a4a74249131928e3aa24f62cf226a2ce24b649f2c9a39d926c2360106497374a4933878e69923d16a394648b2fe8849371e3a22794dbb3718b8636e64872c98b5d920cdda29e89ba36b8b1a853913a44f90ae317887e279647f23b893d91ecb0a3b58dae2d4a18a27b64770a8a4732ca82d1907ce2a39a63df37b8e998f6cbe621262470e4862d884c39a884616f85b8e01883cc4222961cb32c8481868ced636ba14d32bc08232b616f28a8899859cc423ba8e1545fc8ee24e51672b18e55456c07e212515733f8939451c06e01d8a05450c24644dc0a6299512f2c88b5908ec23a010511b2618cc624b893a445d08241b41fb2a781f9442cb1290750f33afa3d928bca8e28b42970d0829543bcdde8f7509b3af90991e1c78685b406b2f6806943ac34289150d30f5a1a1433c3e687243330cca20d0e0c32e0e050470cfa165172c336172438b0cb83890e1c32e0e1445f0cc845d116c332116482f204882d20cc81220c49f326e89f124fcb3224f49ef26e89ed279c9ba2794b532cb8b5139acb3639a42f72ce82f539bcb3639b4e672cd8e6539dcb3639d494b2cc8949251cb32251493b2cc8939250cb3225043570ca83550d3c32a0d3502b411902942fd0ea42f506b43a9069419d0ea4194f3f44d8f3d3c6d15a3c6504b45690493dbd15a3db4faf4568fad41ed12e41e4fe344b8fe142cd14642c50bb451914142dd16642d5073459907140bd17e42e501b45f901923cd02e23c50cb40b9119431d02e442505340b90513d9d0d23d94f474348f45405d1164054f734458f712ded1562de4f634558f612ded0ee2de50c343c8b792b3d0ca2b350bf4338acd42ed0c22b350b74318acd28dd0ba28d50b342d8a3541ad0be28d4f2742c8a3523cd06a23c40133c980110e3c32e0e363532cba35191bc2a2904c22a0c04e732cd8e71853cdda85362b72d1a2b58a1caaa9044f3b2718f3988bc33e8a161eb0cfa22d55acb4a55a619b2d2a1993cbc3423cb61970d1a1e985fcc2686561732d1a1712d0cb4285f616b0d1a16934bc34234b484320688411afc3421af436f0ce836d0edc33e0ed43bb0cf83b911dc34211d4b672cf8b652d7cb3e2d74b5b2cf8b590ecc33e0ec43af0cf83ad0eac33e0ea4a0f2718a0d281c9c628148ff20888fd211c81a211484b206884925acb4225a48732078871121c342121447b0d08479120c342120447f0d0847d25bcb4225b49672d0896525ccb4225c49772d089753a9cb463a94e972d18e953a7cb463a745db0d185d9177c34617745d70d185d5850c346850430b2d283090bfcb4a0bf43032d283013a6cb463a64ea32d18ea1878c342878646b010a2e20898289919cb262d8cb3e2a88b61918c6ea0b6430f2d2830d917c70e855cb4a855645b2678cc6842645721989aa238645300a8211913c18e0ae87920c1cb4a0c1644b8e08e09910cb4691064472c48e1e374a41d910c2421e9a1558adcdea8ad643f2ca820e0b4643b28c826990dca620a341fb0a3829207ea3998c0cb4a8c063eb20988d5417e3ea417507f43a907d90cd0a645c62cf8b3907131ccbea31c642f8b4889990ac1760608041907ca823b5a41d909c64a3768e09908c6223944cef2cf8ced907d162394641b44f8e0140cd0321f96417451905d904c22a0428289903ce1244e917b45f8b3645e8e69902ce2a2cd873e3778e698c6cb4a21989aa8c66407192a4033768e118a8cb4a1e9a2a127ac9ba27a63ff2cf8b618feca3238463f73118c4e5e563f321688a18fbcd92450a3eb45191253c8c0124348f218a9cb468a963e70a1828a08c86813e0e1ba3e050a743a90a58f8cb3e2a98b61420d17e42063db2cd8dd28f662ff0d0a2fd8f7c7528f163db3408d8e39ca3d78bd911d44ad12e44a63d33118e118f3c79a2d18ced8f2cb4a33b615f2d2a15d8f1c37e17e5163)) (q (ReplayFast.packedGroup 6 0x31098965268dda088887d9b5d8ee64699329a199065fc885a3418ed233188ee92a54b33858e0e3b48dda62551539838efa2c98b6626ba60e3be8b268ff8a463a68e1a29a8b6625e8b627cb89ea52c81de19c863620186ea1c18ce69b58b1a36b89ee8b2916a3948ed245497559b5d74e62399323b4a6d5454d93264898f66438b1a33491519b5cdda98b98b256e99321ce8cca832661b26b81a97cbe60e8c98a4a7cb8b263bea3fd7cbc67e98394b21e082a20c1a3262988236084807a98689ea077867218d9f2e5d4974e5cd8ed67fdcdda98b5f2f19c867e52ca60e27a82a21e083068c98a6208d821201ea61a852a6ce89e8dba07786369b087f67cb989264b8dda98b8ed264f5f2f3b5a6d661e988e36b9ff683486a67cb66d73b58dda98b98b29b5818e5fc66d71cd84567c4637b8de8ade8c166cf11d8482158a6cb38c8ea5989cfb23d549eb19c989a52c98be983867e52c81de38999369898b1a1e082a28c983062988236084807a986975a1bc89ea45ca6ca2b78e9a6448eaa98dccd239549eb8c98a621e099365278a7a07790e642989ea9b28ade3a699123aa882a98d98f99b2d75a8c98236084807a0a887820c1a14a8c187f68de8e32120818e5ff87361159dfa7b684ba72a6627389949e64d95c626e8b1a2ce829e0c599422c98efa2d98b629898ace26b991223b9925989d8fa5278a7a8b289ea20a9911986c70613b85020b68f2e2b785623a9660f52c867e19ca62652799366268b1a654a60e62f8a7a077a40a4608c5e27a88269866627987a6ca077867e19c86369898dd298ba6ce9b58a9252466d718d81de9898dd298b8b26623a40a46190ba9a18e119b4e3fe1fda3059a1e1b69a166cf18d81de374a62e9b366cb19c94b219f81de18d8f36992a6ca61e8dda98aa6cf52c98b19b2c67219f81de9928f3618da626374a6ca2c4a65a6238636077867219fa64a3cda626374a6ca2c4a65a389873e902917a461897a3df9492087826a03081c19b2cdd2624a40a46190ba382a6c736b992d9b0e6c29b2a6c67b584ce72766cb12384ba12d9ca59b1c49e1289cb99b0e6c27829c6a12a9ded9b0e6c271984c277d66c3125849271c66bf0728249914c01691466bb01ea6af2ffa209972d7fa62e84565d5614b006803208450ab85284813cdca829ab487f26e887e42590aa31790ae3cd913e09a8886383515323ba4b5285c07e21449f306581bd21fc9ba28589f221f826a3dd8f3642b9152972487f21f889242b913a38366b7401918690262fb8be8b519acc222087942d9abca762a4952922bc8c622b8a659aacd2215f66a72c289ed6bed5322a19af99a8d5829a7c316518669b3b0a50d45ed17a2d4669764f8ebe65166930c59499943cb0a943668f64e8756623668b07482119a1d9329a0cc4263b667720a89e9995e4323f060a7334882a82966472c68b1e6af54b318d867219f81de991a6560ab86fe0b68b062c994b299d880552cc76652ca67f650949e99ec31657154b352ca67364b95ba0c59491575ce1e9128e6952cca7699ca65a3748dda52c8316575667329da67199dc2ae1bf82da2c9a6563bf6673997a65999bc97a070666b4398b51999ce0a998e2b22d454b33748dda52c665f3748dda668665b36ba50d995c67e1bf82ae19c876a38da5f61b7a1420748da22e18ba20848ea6006806e01e8cda140847e15881b1994cda285066479918eaa993c6fe201664719f87661daa6422c9a646992ceae3b59945991e64655396660c59b15991ceb6650445b049851211666430aba63f1bf82d998ec4621b7661b18d949e62f989a65499360878b36377a40a26e8a7a2c69182461918e3178f7e42c90e627a826a215887e03098fa98da63a98682a257166372b68b2665099122d4831626095c68c69925986d0e6527a63a571a61a98d663b0c5a1b66506637527993629e830229288d625e8b520b6994298cc7f68ff662f29da62b36b8b1a943662764e8a7636b8b1a943a623376989d987ced23ab994d986c7ea0b666178ff87ea2928301984d952983ceb2652660b36b9899981cafe0b44fdb3f68fed980cafe2b782d197fd13e8b68e521ba82d597ec11219e823286365f70ab86d997cc83a0838f39975e5d6234517b45e90d597bcdae38265eb30783b9979ca7292d65e3243902d977c13201050eb04c90e9976e4e625165d701d8851974c8222c065cf3ad97d5972c87a38365c70e88041970cdd238265bf0e4843d96ec39211246db38d86d996dc56e34a65b33878dd23928e0234e8e6596be1ee20b65ab1978c4638565a73aaa595968caa6965659f2fc8849966c87229965972c9a3fd964d15e392658f8e88e0195dce2640b48a342ea41642c8e12228821618da575962d06a4536587088a38e37790b2461658302c887145dcbe28a4a16140ad02a45d657f3668db595ece363a96577030829195cc2320a4656f03a822e0a2656b2b18931959d0ba905a16d958c5626d3655f0428285956c8ee40b6557) (ReplayFast.packedGroup 6 0x798b2a40782da55a80e20a682ae56f81b207098b6055818a061897a1ce82f664797f63e6908e64f8d0625088ee64250ff24f908e28d501f864a269239e42a0c2e4820c2830608f88e517de37e3a845c71fa86ea19f94966508a9219c98924c092fe07987061bf975262d8e2617d81de0b1820e07f85c656fa1560c1823e05d8041171c21e18d873a0a7901e06c80c2107826a3dd901a1ab845211585c5407c29e4c092fe05582f63e4901e1ab84565fd90fb05e9023061804117dcb2a91d95be62d8e265d486ea0878dda4c092fe1ce829e17d84521ab90263e782f605582d206c8e230aa82a627ac0fa038804117dc73a4c092fe17d89ea388825676984967154e236fa84966e949eb03e80e28e745f70a7873a087863676886ae7b6825640890266f690063e7841e17e82f6055851e171c5765fd41e719c89ea0048dba9ac81e6650992e6248dae17195be17d87ea1c186fe5d498b61ce9dc67e1825670a842a79284ba74145f727a82cf0b38ae20b845c700481e627aa6b2650992e19c989238899462c68dae17d85c6642504b3898e5117dc2a23aa85f5171e32629882a2853913e8b6904a38685c61fd82cd412ce4a331993d388cb1a36b8eae387a14e8ba913e56fa2da392a32a330d90a3349751079e6b219c8a86079989a64d8b0a33099523778eb638783165718e22412917a25e99122608996649a54a63e504b19c989a1c3873e99398bd388c1e69ac831657189ea1fd9f2d330e6b207989ea33087f67cba679330c1e69ac89ea330a679375e322373ce9a8e18e9d2b2caca25041e73b581e5330c2a217d4b7b34e8941079cb7a36b8b0a079a6b22a1867218d831633090d643690de8bd8c5e8b690ba279a166868a5b252c882656898826278c32043a6068c94cc39ac83162a18b528d4897a267899256c990295298e52dec1e69ac8a862c48b7a2d4899e6414b7b9ac81e627a90da8b68b120c595ba64182a20b386ea1bf812a62c41e764ca6b22a1867218d83be2c2a6de43690de317a2da42e8dae8688e0a27989ee38592b64af8dce37581e62de882a6214b7b2f18c5643e90fe2de904a388882e3308e499b8c19206e66df9ac83162a18b0a2d4897a19c8dae62595c2868913e317990e279882a26098f6648a54b043a5499b5cc564318fbd9acc01219f867218d949e525949251e8f362c28dda3b58dae382914e4398b52526899e522669b1d988059a1ce2a45e66170ae8305981ca4a29788dd962c73a630650756c898256d64f314b82f5926cdd29a664830ac82360c045f717d82d18cac7067cbc2a20b35b7f0ab86fe0b35ae33828622397585f0a882d5455c4ba1359dad43dcc560348f46441506b23b8941402caf63a74f9708fa4993c9c99a23b885a4554f1b0638305383c9ae6528cfe6494c3f339a13530dc9ae2d948f329d8a8a53f487b3be8879229dae2341985d21fc77a063830921ec5f68ff8a46292a329205e58a38448131408f2e13b45f72b88ade1e0a4f2171c7823a6433723b90b5078d94e31098fd04ace263318e55004c9ea2c9a60618d867e27aa6169b8a5066df88a60ef801236e8b162c98b628ff8a467cb87ea0b48afe3a6812a20a8dae29d89ba37689e64258c5e44f8e0e38281e23ab95c9078cb3a088873a42ba0aa221884601d9c2904ad5ae63f8dae9b740132298b2636ea60698595b236b8b2604a8012522412b2d898e5004c73a0a782222ce8b2629d89ba376915218d887e07981e2205913a4258e0e30d8c3e2c68e26279881221e8f2642c906a40790b63e5900a0bd85f617e809604a833617180123c6a48243d48171ce829e0888b3a26e8b2618d8f8e3ff90ae0bd85f617e8816216885e218833640689ba4548b1a389902e04a80123c688f2920cfc63208c960e286ae141851e1ba82d60aa84867b848a79858b26454a1b69ac8a7625e95a662998ba51f98aa2ce82222c68dae3108ed220aa4822295b7f9b8a50627a8b26454867e62c8b2686da61656e94929a199322ce829e1ce8a923b48e26900913a44fa2f6902993a3be8b6625e89ae641a6d66468b1e1df88ee6df90b59bac2a69b9c8fe2c0650764d89ea2c9a5069ace6062d9650727a8b26941a6071fd82e1941c9ae649867e27aa6e26528b268ff8a462d898fa45498be389897a98595c61ce829e5278a7a26ea6b2216a506654a6e697681625ff877e98165db97682f59b9ccf23418ea21df97fd941ceb233fa505981e6063a666e319c989a27aa61619ca6e262366172c982a20b587f698566e327a8b26454867261e95a27cb87f61faa3fe36ea60a29182d22bf8e9a627a6df3ab874a8345f2f2c982e1454c2ae1bf82d527ad1527cb867227a95a219c867e27a989299cc31651e49eb19f89ea7cb81de99c8dda18da62e9b6ced23b5993d983d0be45c63ab030a3a9454e60e3be867e2c9a3fe29a8b6625e8b627cb89ea077867218d91521df89ae9b58b1a36b89ee317913e52ca1ae9b698f662094863b4a14d9b6cb3a))) (q (q (ReplayFast.packedGroup 6 0x6b8975916cede916672f027826e9bd64973aba4959caca7e2628b5104bc1ce04b80419c9ca7e8e167232a28c42959671f462918e42390e624e8a1a2d4671b33f8f26377a5119c5ca9e03d820a0a26713081a471782dcba78284d67d9670f140847980ac0762f988c22125f3f80b9f3e359a0299c2cca62fd84e633867073118c425b967030df87527a566ff313966986ac2062815bcb44a90e16eed69e31096896eddbba0fc83da1029bb56eedbba0ff83ce6f25bbb86a9bb9788de221339cd19bee6fa78e9cee12e9f619bee6fa73084b671e66fb13384c278463f71cd837e7ae566f59aa3f659b97cd9bdc06e0455df79bd9df672984a671c5df712c9df59bddcf278f84a27bf449f12784aa1339dfd127dcae1279c7d9bcc3ce0f69e099bbd3ee310939178dc3164725e0f783a6ee79184c678d66ef12d84be8165e0f7839f7e1349f559b7ceea99966d315583ad77dc4d677d66b3079868999cc4361a2664f1329f09941c73a1cd9585780de02796849a7875c877219e5a1329e1d907de2272284ca79764038788cb21af8b01742df127e28496742633f9988e118caccb211e61ab0f99dd5411d7da1939469383cbf60da4c1b30990452b2cb222a5a3fd221cc1a37c45c739586ea8c1443710d867e2b2941207991a6468a41d10dcaca38385c610d88863b595c5221c43638385c686a88868c8ced64c461ab38385c610d8ed64c350ff3ad99512dece9e3a88dea8c8488790781e510dcaca0798672221881a10d92ba90795a110dcaca10d95c638385c62a1888607990fe43790ba9008c324369072435908220995b22c3a1aa56ba33e043a45656da50623b892e06c81562de95c186ace0e17184362b295c62a190fe43790ba86aa40143fcaca38390fe171443722181e610d88760a8881a90fa41e2e3884910dc2a2221881a079a43e8ca84362f9884a22d81c1907c2a290f956a907632b079956a8caa41f23987ea407632b8ba810e4b64ab7374a41d221c1e62ca88862808a060838e0e1718aca19f86722ad82168caa3069af80e202a81b196ccb0e2d4654b2e38bb236d64bb2e28bae36d642b1e088e58cacdaa07786361ba87ea1bfa32a92ea42a37692c24ae88e592ed3124c388e590aca8618d8e0a45390e63e1826a03081c225ea3872c48b512adc1e62ca88862808daa2b28e0e171867218d8ab61ba87ea1bfa1568cad5a6571a1a26e0ce264424ab719c81e62b2a3862ca88862808daa281820e38385c62a18ab6853914e43992b643fd5b25708f7f2c3899e2d44ab74c4930e571956a40748872b281e629288868ca95c5221c6720798aca292a386376821e0798a9a2928e0e1718a862b2a33e8ca91e647888860b8901e0388ab643790ba86ba4012adcb2e06c81c2055818a25e95b62d4885a2ad8aba43f48873768b2a2a18b2e18d86ea1fd86fe5698b12389910a36a8a0e07788864378b5226595b1221cdda08790ba3dfa40209a88922219b8242c63878ca95a18cfca9a29295ae8cae1560a887ea89a62eb0cf833a11061a35718dda5685f2f01e80822815edb2e08d29769c3ba37a8c263a95c2b03881c12b2ce0e1719c2a3b59eda769867e7cb949a2b28806993870651f944a1ce8cca339a0c92b2c67e7cb8e0e171949a46991a22c49c2a3b59eda0888a82079870e1fa82e240780e22b261672ca8a017cbce0e0c585c57b6ce0e171867e19ca671771ccca3319745769dda61fd8e0e1719c2a079867e19c831646891a60b8901e03891a246982e2407947a771874e51a9e4b06181b1771cb1251e82223aa8a822b2c1b20558186062946a52389923418b524358f8e4208aca0bd5da738385c619fa69170ace0e171867e0c5949d6facb2a4544e0f0798a962c8867e19c86368ff8eaa3be9c2a383949a652994e0878a923768e1e76995c28e387568ba918636a90ba3df90062808a0a38485fa0778c320de826a030844286da205383c63619c81e62a58b228ff8efa70aa63238399520b38dda4c5931a2a58b228ff8eaa0d4897a083a1b626b901e63f991664aa36223b885a44e9082038a4a1383c6720798a962c8a3fe3be9c2a0d49bea3835da72a58b229b45beb18d86720798a962c8a3fe3be9c2a1fc835226b9be9741c2ae0b65beb2a58b228ff8eaa0d49d0626c9be96f6cb1e6f65d07377a36244ea2f67415da32b18939741cdde387a4de8e38e6a4bb92f256d87526e997ed6facdde63a9bea2c798e570ad89a625989e715988a70a8b1e6215c5726b835170adbda6215beb2a58b228ff8eaa9379bda46198e642ea3616f6ce1e3318a962c8a3fe3aa835225e88ee937918241ca2da6f6892d383e3fe3be8eaa654994a3778e1e383a1b626b8e6663e9912649918a4238f256f6e51a3925ba7920a47685582a20c1820e08fa33d52ccdb62fe8a053e6cade2b886dd220c88242b45c707985c63e682e32ca820e0b852bf342885a23ba4ba39d52b72caa305239e4822394f9b171867e5258672624821e4c092fe) (ReplayFast.packedGroup 6 0x6180e206c67570f6a7557cfce3e7cf649b2a0a49904acb1e04a66cf04ca6cd947ceb294765ab2a4a5a9257cada25762d729ca2d590bca7290b43a70cf83a59d4c4969d468332f88fc96f8c3fa6f85afb3cd9af99f6cec6a0c4c372c98c359decb0a9f6472738787259b4cc168a66517309a6d1186c0b61864da7027a77923cca9223c432b090a51501ac32a01a4da33688ba22e58d2a3698ea5a0ecb36426683708aa3319f5ca969f5683338a871e39a674319d82329d04e6b3748e69a0be35226890e244a8d91892c9c689263bf36ba3be279493b262885a24e682b2718b2aa06cb02257c1362574fc337491623f048ab02988aa21c511b23b8b1e4465117445892d9fbc2ba0bf67cb08a82928c0a3999dfc81a2eb8b8a2caa81999ac8ee9d265873b98ed64dd64bb1bb81297ffe00a73689267ff4f1b0a88f1986ac2a29d360fb1c184f9427c1ba06c810e26d4ceb83e8cea951909e1bf880d33ae0fa33aa15b1c1880d83ee0fa1c187fa0b3909e0ab876a84bc2da2c98efd83ecb8a0088b9a00ba20a33a8106951843a427a35e1bf83ba1d887f933acb8a2e9881a4e28bae2e693e28568b8a2eb8dc233a92eb36b92f933ad2262e280228828ba633a9e329df92624ba8cd284653e32e68b8a31b53cf2e28bae2e98b9a856509f4f381de206938a2e98bae2e68b8a4b292fa1bc8e262c693e23aaa15a36b8a764275b8b99a91714f8ce26206938a4be81de2e98bae2e68b8a968930285693d329b8b1a36b8ed6427d09e27b53cf4f3870649853cf2e9803a4f893d24f384814f8c0222e2a20a4f3e8124f353d313b92614f3c0222e9803a2e2870613e8502121a23a19f81069f287f9397cb1e397926f1ba82cd49ad26a3318cd249b526b4ee8cca49a53c71bf82ae1da86d94f0cbae2e28dc14ead1828b68e494e2cb2a86a42531d2a495004e8122068bae2e28b3a0048eaa3be88d24e982524f393fe4ee9396500897e23b885a3748b1e2a28e1e9408d0a4ab93ae36c93da26e8dae20aa586279933a425876e42b82ee82a42532e68ba64e98d222e288d231a8eaa2ce938a4ef93824f093aa3108dd22a2898e33f885a9379b8a83e91862d5a41622890b28fc825246e538b2e68ba63488b8a31a881a331938a92ea0e24f7938e4f893c631093d1838ca962c88a014f4ccfe845538b2eb8b8a2758db24e253a72088ba62078b9a26ba7ee25a538b3318b8a2e68c6a2068ba6348938a20aa0de8398c425028cfe4f4538b4e793a64e28dae33fa12d4ebc81a2eb8b8a2a58b22a0648d3206881e2e68b8a2a889b223488d60438c6d004cbae2e68b8a2b2a46636c8c6a004802200f803a00ba0e24ef93ae4e08ed2310a36f36ba129838ccc6838a36e4e3939e36ba8273b4a1358dbccc620a93de3b4a36d838c81a83ba0de35e9f95004cb8a2e68c6a2eb8db220693fe4ee93964f6882a36ba0e283c8c4e37f924e004a025a08c49e77d681f2068bae2e28a9ea06cdb628068173908b01a04cb8a2e98cd9942cdae942680f83d9f9e351a0f99fbc19634989659bbcd2625d5bd39bb93e9434dbb69fb90d277883ee6f443df0f79e7da02c81a2078aaa2376807981a18d78dde364fa68030d29df6134849d1b1c6c62c067ff2d189ca207a7eb37ba7e99fee7fa26089964e267fb4ea898a4e061ab2a7a1a99fdc81a207810a2aa88d59fcdcb6738849a72867ef6ed9bf678483ca79f67e73b7a7e59fac23229951cf0c591cd9f9cbba3b493ed417c98e8fc905e36467e305f88fa25a67df9cd8cda3278e959f6ca6e2d4650b2c6a50a27b67d72c88a051c9ceba1c964eb1e5a4e9393ce4e2af8e5d91eca8291e675b04c8cb29d657631d5874a5d867d3005801a06a62176c38eb66c650cf025a2150cbc32e43367cf0d084822e980419f2c55a06c67c723381159f0c60630783ad9efc3f212e96699eecb462cf8f059edcbea10c80720db67b33d18fb9338cb92338676b125a7699ebc76e1fe662798983590e9cb9a0e98041971c46697167ab580882a57e4c8b322845d9e9c0ae0ea67a33218cd59e7ceae619679b02883b19e5c0a20ea679302380c9325cc923258e5b9838e59898e2629e1662798981459e3cf5a0516783024a7819e2cc8e1174c0b3548c0a3156787025854a9e0cc120e260cf04c8d2d7f2d0c63f44fdb3f685ad7cacc2687a434f017834d7c3cc46165864a7d0452b14a9f867b8853e7f25e3378ca03a0fc9f4d14ac52a83385167c3452b143852a7ca677f10183fa7875be30fc83fe6f8677b09ba6bd9ddc132154847d9dcc06220ba1ee052676f014a13d9b5cc0a9b5676b048a75d9b5cbca9b5a76596dcc9a309895a96d6767017a13d9d8c8ba881675f323851616d8fdb3f6845d9d5c0969d5675b158847d9d5cc0e885c51e16da2160e26753048850a117674f1de8f199d2c85a262893d4ebd3b24eb80419d1cdd23af8e659d0caa60a3461b2988e963a68c2615a861a0ee673f2e5a1619cec2fa20267373268cd99ccc966)) (q (ReplayFast.packedGroup 6 0x87c695f3138b1620a8dc5a56c13216169571da880585cc76a85c66931c182cd98dd91a95498ed971c706140650f51f9492528829e389874a8fac90a460a49565dcdae62344574ce86f211599756e2c74645e599b2659b8a4cece264ce598b9258e1e8b1933965dd02a1ab4ab71d28ab54f2c58697185814cec6f298d53373348e5d42dd0b666298da08aa8368c993364ce993e376a46e1c3822a8668b0e6539976260930a06493ca95059772a0917a38a98b94ced93e8d5a3ea0b3533708aa326a0da35691b870e66693364ce995e66a8b0e2a08dd238a917a2659976926e5428a1598b42d98da662993e9a4a49a2a0a50ea499172439a5b226598f5943c2a2943a26a858650f0a8a26a2a08b0e94366939268a822c3a35666599762ca89962d4a692436666337499a9943d52e6a3a14e265a661926ca822c398f636ba189662d93e662a49a36aa1622ca8a9a4c29306280956aa35817606e88ba06c649b6628daa87da161662ca828d5998a926a9029438dda382913e9a4e2da9a46953064a1999a4e9268c1650f8d5a9024cd933a665a5f255a88e640787821baa44666a649b2a08ada2ca952e665a14e45390e696c89828c69ad9662ca828d582a29a481de91e8982a40a50e9268dda66a998aa53c78206483059a4ca828d5a9026258dda382913e8b6a9260b359db4cd933a01050b7636a692570993e42d86768eda16236e82322c78a826768efe856a3a6339a94e84d59db2a090b619da3b685882322ce8b1ea5486fea49915e45c90e6429a5b2265a3a66769a8e0a78e2626e89e6240902da54c6761dd87f9a53ccd2a54694b2fc8a1542dd0b664f6913a45a62d42dcb1e2a0a912a499172429a3ea077820642d63eb2a0a92645c90e696c898225e916a42e90a68fa938a2ca8a9ea1fa81e2fe8db62eca7120a982aa8e681c18faca822c7a1628fa8dda9098e0a18da5465a763eb665a94e66289e62aa810a219a3e9a44ca822c782ce0778206080a94a96c897a260a9122aa810a235886664867e3219a7e1a54d7ba8629795a53d9968629975a52d0da31790b78eb9931242e2da3178b1e29d8dae279890a42d618b265882a8628b519a4e69257069472caa8f5a50cbfe36d693f1bca0099a4e69264f693b0ab8e3695ea92e1b78b0232a88fe347a8f60a566cb9cda6ca33669371bfa926533a933457874a8bda495a4bcb4638d8f321b7692b334a135a49c6ea1bf870662e8b1e3898e56a48ccd25d5691f197969d858cdae64c439f0e7a161242c90a392691b08182cda45c1de0b34a0f8818a0da44d93292b98f5a43cdaaa42ca9ea1f65bb19ca5b9a41c4561ab6903526864e62568ff19ca35da3ec206a2991460a268f70ab87020b668f31888e0540fc59a1c58d061f98d8e44a903da3bcdaea2568eb1969485a39d7f28b597e58f0c7e68f08e4da38cd0641aa4a6362506b34190698b7caa2269a2dda37e3ee38468db16a85a659a656b2afa569a35c1fe0838041a34ce02a33c622392687723b885aa1d68cb0d0a49da31c7a2161663b1e58e3698e68c336b98d1a2fc39208e846615d66ab1bc812998ec2ae1c0a6397f8cb9e0d08baa9aa5fdb0aa82d97b9dee67c29fe21a8a0597b9dfda7bf869a7b95fdb1a9869e7f668bb7bd8dfa7c868b71208b8288268b320789ca29966eb00c89d29ba68af0d185da2eba3418bacb8e2e78c6a8ba4dc729d8dc5a2ae29a2f78ce1a29d38a2a7a48aa1f5ee321b89b5780de027b884be1239f217b8dfc21299ee190dca4690d43a70e983b5a28caf28648a662e78871a27d8f633f98e9714dc2e82f83fe79348fb0aa88fa0505c4f7169c4e12f9c5118ac3460cf8629993c4969935ffb7fea89b1f387da7dc5ffb7d487d28045f577fe87ce1f187da7d55ffba269f361f49ff9a26c7ca1f09f314f8c10a4f8a809235c8e22358be621464eb3c4a4e98b4caaa0a2828e044868142dc9ba2c590b5036ca8a2c7882a36b80d78b48899000c0d600080d9381ce062878e158b5c99a310a2d5a25cb1629da8958ddcdda1908dae8dd6897310882a371cdc638565770a7a575a24d38aa1fa716922688f08c810619e8291942ca7694262471e88dee08c867a891688b08b80ee0a2688708182d1a20c0f6037a49da1fc20687c68671c786eea19615f1e4a15d912cdae29d8dd21cca86692587ce9124e5f2c78a822d490da8b68dae91e81de397687b065a4cb26aa4c9a1dcdd238a8cfe940687326188ee3318c4241d686f37b8de2175685b331a85a393686b3318c4226688ee216a4a9a19cdd22c58dae8ab637729d9ae28dda62da18caa22698b5da17cb1e20aa3bd9b9c0e621a88da23789aa28ea6e5a16ca8a266916a45b90ba44aa85941dca8a2c78dae20aa56641d892da16ccc63108e161f68d91a15cb1e36b882a8c3a432279685326ba8522908b5da14c196347897186fca0a9f58daa2098e1686f8899a13c2421e7a155a12ccfe2618d89a11c9ae2d78a42292896a2be82fda10cb1699d683f) (ReplayFast.packedGroup 6 0x2014f9f1ef90b692f8f76094995ea7681e618d8b260778b1e3e7a8f666582da32f82a6140807a0844f9f653954a387914d3ddc7be42d976e1c18f763be880d3ddc7be42d976e1c18b2674182521ef90b6a7181de2c7998a36b99f26c1952e0a7874a0868f769259186463a4be9058f9e6a382f605581ba06c897a26b80c26b6826a37ea3f1662c2529148b1e07787be42d976e1c1999632f8b2600485020b6833a01ea1915dbc25265787be42d81dea718ce68fa998a3be88021dd876a5dba7ae36b97ba54b8cd2193a0499ebcce6815a1361938cd2517598b07782521ef90b6657a9c68fa8b2674197d1552d54a387a96d5f4cb1e5f48dae5ee99f26629b058facce62c786fea49a16245c97d24298efa8eba136783ccd25ee425365787be42d820e83899aa1ef90b62b282521fc8b262a5a632657a0e23be9d06339994e10d975662ea1e678342531ef90b6657a0e2083825266ac70692f884a8818bf214042531ef90b62b28efa2a5a77e0838b2666a8252741a902526a91e4c1975662e86f2407a7ae038825e009a5ca11d9bd566ac7be42d8aca3be8b260949d06339975662e8cd2a4f42531bfa926457a2f6653825262e595f66a8db95dbd76e389995d5f4cb1e2cea73e6658cd25f497860a7a3e9665e73e9429b0667c874a4ea576f665a9325db439f10e839e113696f54b945ea4cccd29424f773dd8f7a8bd8c5e925a3ae6c16823334a82166ac7be42d8b262a599aa98c9d06a4c514f0868a922c7994e3748e0a2b3914e3348f865e5966a0318269a4cc7be42d99aa2c98a9698ca212083a9321408bfe10da239a4ce28e2c9a6ba0b682aa120a6c25d566ab26b88fd8a3cb828a359ab1ef90b62a5a77e08399aa9aa87be42da9232c9870674166ab1c187be42d8b267f6a212140a0fa0ce8bfe0b6a19288e8db6a0fa25b2e88485884ddba89659ab1ef90b62c999aa741a9221ef90b62b28efa2c7a73e66aa6ba33989fe36a8b262ce8e4a45782da0a682aa943a212a40650f8089b629789ce1884e7ae11d87fa9b0870e4ea97d1366cd9a3908b8295f59ab9ae87be42d8aca3398efa36a8b1e1ba86fea4987ee444949a457916a2a4901a42ea14e66aa9222a48daa884a91e7389f46385a7be78b62139cfa21166ae9023f099a9884c61e0e498ba653a5ca0a7874a1ab4f3b3cea212a5ba50ea755dcf773825670e5e0f1d29e0d943e50e0b366836eca7b60969dc94eace1e4ea650f3318b264548706339a50e079a6321fd8aa284d8c7a36ba682847650f331a50e3bea04a774a1360968dae524650f9438dae64e974e62ca9329aa650f3318b3aa74a50da75e96e8848f3aa758b26a7682d62bf81e618d91521a2a9dea78cefa1dda3dda77e162a71a6922c7a9229cf8ace374994da76c1e62c9870698c87f68588ce62a8a13631e8cd259ba129a75e96e3cea9d60b363eb1d297d28fa97b9a75c706339a162526a922a74ddcea73c25a81169cb3768dd25ae69c729d8a9254b6663376a6615b3ce2638796cd6ecc25a0979bb1a70e0160bc9d75a6fde520fa9fada5fe97e52569bba6e9495a6bdf4680c8d5281062133ce87be42d8cc68848dba079a692339a9ae84d8dae5ed970aa6dc5a27f169af87da211a6ac5a27eb4c3f1c1a6c630f696f3ce8db9a4dddbaa5b62133ce87be42d8cc636ea692339a6c6811a212773673f3898e1e683659337b8ea1766d4ca193995952ace2695da5914ead3aa925544376694aa1929441832cd9ea505dbb2e18ba23365d9b193865e5ac5aab76e825670357271bc85a27d9486f062886d3cecb1e3ce8a962b2835289ca7d692f8efa25e89ae36a88262fea20636d884a9cf82e201d86ea1fd844e5c98cc6393917245a907e42ea72224b88ee53ea5aa5b757271ba8b1ea49916a42e9726a4d95495c9ca92a478fc23819aaa31397253cee69233987be42d8cc63ce9dd20b38cc6884a04a1fa9fc683282f2766a9aa70f825652569ab06b9d22842891a35fa0ee80aa11d884c25a5254f3b3cea1f71fd82cd3cec2cea6aa1f63ce883636d8d962eca5f22068daa1ef90b63318b2a1ba87ee393916a42e9496853a5aa624969a884a39da6ac7be42d8cc69a48ce62ca9152a6b87f60b8843631ea7060d99fae820a9aa79469af3bf87be42da69233994960b38cc61ba87eea6b98b663c812a310899a45b912a3618cf2a6da9bb1939891a6dcdeea6ce6023a969af76ea01609582f27039d7606b9ce27cfa02e80a891a80865772cea5756a2ca762a29a89a6ac4b65d469a708c9891a68c8ee2608d0a9c78e71a67cca611e699b260a5b189ae26a524654f2fda209241ca822c389052b3e8ce382417f05fa54d241c9ba91ea3ae94289068b28acda65d47e4ce9449a64c46a1b7698f2ffa239a62c026407698768199ee925a9838b0a3ada5fc65e5a6697b62d87425fd69771df8805a5ccb2a283e1f6283696f2fb8db121bc86e25d696b2ca8b01a59cb1e62d99465d4998b1d29989a58cb2a52cd4b2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ea9442532a50a38996ce19794d5532d7161979535510ccc692f88f231e88ae80ea50a31197151e1c78642693aa1d294c619796c11e1e4be23c8785452cb1e0948cc60798dba42a8b2620387fa3be9d062c78cc61c393aa0778cc692f88f222ba50a64e50ab07786ea1bf8706393a14a339917274790a67f08d9a5d384ba1259e5a42a9f21366ca768eb47871e188af3318b1e2b18e2667e99e2266a4b51e1ccc62c7a50a3929a9654d917245a825e41990ba22b42eb04b8f3a0948cc60778b1e0ba8d9a5109d7a3868e2653282ae45286fe84d8efe1fca0c697d86de0bc81d27658212852a6b201e8dee1e18502934a579452cb1e3ce81de094812e0ba8cc675e8e2653282ae386944218d8ce676e8706452876a98e86de97d84e632981d2336821291485d62df8bde01b83b237b90d295e970a6d3a8965b989aa07054cb3cd99ee53296c68eba3a296a5d7b9428e4a54a970a45a90ba96a514b33987063bf9d7a452870e1d793aa997a62e6bf5d7b3bf8f36201870e4eaa9866bf8e26942544336682ea3ce82523319442a5fa045510cd9a0ba8f3a0948ce675e9d9a1dd94428158e8e8139f4e354a03a80bcbde657a299766cce61c187f975ecefe85642eb04b8f3a0948cc60778b1e0798d9a75e8efe7668ce6811a02e89587761da82e9895c1e61fe602f3cd86ea3939172429a3ae64b5d9b3bf81e63cd87061fe87761da8e8e0ba9f4e8138d52381913e317a2da8eb8e4a38999ed75ec1e630f880d366c12e36e42eb76682ea389a50a66442eb766864e389a50a54a412f3ce82523318b2a083812e2a58aca0baa6321fc9d7a80b8d9a838a0967f0a22679684b692f99aa31e966e8464d9b0838b2a7418d995b7e4be26b96dd366e98e1409112a63a28e33182da0aa848236660432b28efa0d48b2a33189ae14082da0aa8482a089ee65df9bda5e3602f10d82e975ecb2a2a5a632339a2128388bf23368ca613b84368895b6380682f275e4ca32fc8ca2336589f528864e627599731090ba3854d9ba089ee65ce42eb2b28efa0d48b3e0838b2a2718252331a4be26b839e0ba8c7a3669d060948cc62718b2a0838b3e2b28efa92f835226b839e0ba8c7a3668b1e6d899968469bda4ea874a31099cd6d8e4be31ea28ea6385020b682aa120a82259a966e80c865e5124d9b1bf87060b183663669fc28469d1e9ef9e59366e28e3668b0223f802604d86279bd81b10bac252083839e92f8aca3be8a969df81fe2ca8cc62c782ea1fe870e4ea99967418625665e0e22128be6078a119189e28e189a6ba0b682aa120a6c25d74627140a0fa7f6833a121a83e010439f339a21266aa0e10bae4be2b28efa0d4820e0948cc61ba86fe1c182c61fb8e4e339917245a906642e82ea838a0c6212a2060bc8be676581ae11342eb0d489ae92f8b3e2ca89c68a38d9a2c088fe04d81b203088ae63f9bda63a412f0ba812e3ce82523318b1e189868a0e7870e1dd93aa651439f0e7a136452cce61c188050e7cb2a884a64227fa0ee6e68b1e62d9d2224394a90bac2ea3ce82523bf8b4604b87f21fd863607f820e2ca89c6189868a37ba93a37b8b462ca89c6331976e831914a0bc8a9a765a77e280a316889901ea2b85022ea839d5dbcdee3399dba9b29fda1768b822e28b8e2fd82da08e84ee2bf863212185563a942eb3ce89f69dfa28e094a21227f8efe2d1812e1fc87f618d81fe0838b2a2718cc6189868a37b914aa6385025db82ae38da57aa4b82eaa0ca6e55dbc20e444839f62d9ee60d0839d452cb463318b1e9c18c7a381a0b244f914a0bca2da44a9d8e3928e1a3898ea633ca82a36182ae26699d5189c43604b439fa62848104bcf3a0948cc604b839ea5f8626a6e4c971dd8809189e15aa3f880a1dda9650e7e04a884a0550bae5f6a4b8346010412f3ce812ea5f83be0948efea6e8dee1dd8cc62c787be2cea8fe1fe86ea1c1839e3399d1e8319b927f082ea0bc9d969b39f221258c9614381223f6439f3bfa9ba1dda97e1fe82c6a3f8dee2d1820e2ca89c627f89f69df911218786260cf823a0e7810e98181b2895813638b8b010e7e97ea6e98f233187fa1ba8706393a6ba45c916a0e7906642e80c222bca8a310899a8ce412f3ce8b2a0948cc65db8a9a04b88ae8118a02339a22620d870613b8f773298cd922bcefe331a21222b87fa3a3a9ae2f8a29522bcf767d1412f2a6a77e3bf8b460838b2a2718cc604388ae8118a0233988361c18cda1fe82da06c8baa3a2a31604b48af0438efe2d189c633182e6884a28e7d18f761fe8e8e3a287761df876a810a9ae356a02e22ba6be02d802610e848683ea6b95dbcefe331976e8119f4e33987061fe8e8e8138d5280e998b2f78c6a657cb92336576f3bf8cc68849f463dd87fa3a39176a6b4f776d889fe8088b1e1bf87069ae9ce278b890e12e94aa5e04253094a1623dd554b14084ee201914f329877e1214f9f31ea12a339a92a59b4f773dd82529ac87be42d995ea768f9e3be8776) (ReplayFast.packedGroup 6 0x83190f12d8cdba771a9c22d88b168ff81e237e9a964ea63ff23089e28375a9731081e21d298a52d8d93a2d89a9663b50f3004a49d109cb26990a3fe2a9a5a22c98b5e3bea742109823219d829203081de8ed897a2ce87fa1c3876e5eda39e86d8c4636e8c7aa39859643c9fb6900cdae64e57b764c994e2c797b518ac2aa2bc823218aa8b2450a2e18ffcaa6a235d8f2e6881e2e988229bb442708081f607786768ed82320a48b3a1c187ee0ba9c8610983665f49d8e22e88ce771a39e3119cdfa6f9cdd8e7d69642696a5737e03273789268075d8f07797d22ce8c7a06b96e2771a0b20bc9d8d5b8cc4231196e242696e9109c2320a480c22cea5fa0e484265f49dc6a39a39e82c87421d698c18e7cc42078909a63b60c72e38b9e0cf833a31a843d765e62e64b4c3f8e7812e765867618d8b1e30f82ce077992e6248a76376a659242cb3a0a78e262425d9730f83ca1ef90b6331a39e30f992e62d8e26a45a5095ede49629da98130fd7b68e78dba1ef90b63318c3d721c62e1878de617657b71fb87f68e78dba1c186fe1ba812e1ef8b1e9b190b60ba8cc6393a0c67f091720bc90a6765a3fe07782023669d1e5ed849612e9f227218132a2d63ff957a5469c18c7a846639f04ba91a04ba3fe4e28a9ea1f8bfa36da57e365a39e1fa8e9a900639f4e28a9ea1f8bfa2caa81e08182860a3807608ba39d934e5f2a22a39f2caa39d92dc7f6a46640304b82066faa91a1c1a9658ffc2062a7a3ea97ca88a4e28a9ea1f8bfa0818b2aa07a39f36d8bb28e763eb081938aa29a91a01d87f60a163db081938a19f82860448076a2963d3079880d8ebcc4276663a322e88b6113a33b020a535454c1de4546297211807e0b3616b329848582ec846210a20601d8be61136043807a4c67025d9b3748e2a1d2a40d764c07a88e5d7b2338c79703c55a3cb5a97310a0b167ecb822e18e41678c1d217659ab12e9cf1655c4ba738576f9ae9727881a0e15c5cd9636d8b7e37c56cf0ea83ae02d8c295b0c60245da0e1552c2f224f54cb0aa8481510ca9689ca48a9f5514f22e9146212514b2a4821a09a50ab0aa84753e7c13e1214f3b21aa249230e0ba0bc9d91170cca6120457b0ce834213b42eb1c18ce5094dbb26aa412f3ce812e0ba88c222b85c215e8dae0948cc692f8c7a91494925a598ee20da6f60319c352d8c74a1d5995528bcc465b845c31708ce51accafe0b645c3170a6b21c18b260948a2e0b68afea7845c31c182523e7a15915ed14a0798dae0948b3a62c94920a790aa3898cc62c786ea395916e44a915e4068dae1c1974e079a4be63b8b62310899a1938d86364997633c858e5fc876e0e4857a187845217086b1452c1e60948ce61c190ab2038f9f3be8a2f2c98dae91492ea62c92f664ea4be63b82da266a876864991a01b89ae07048c30baa6c604b43cb20387fa1da8efd0e7c80e1fe87763bf42eb04b8f3a2ca82ea9908daa83882520f2a22608383521808aca3be81fe331a4be0e799aa26b884a2df8b822e18d2239085da20d9e5223087ee9be9fae59a83ea1fca9ad230ccc6083839e0d489ae2cf8b2a271a04282c82c60bc8b02763813623f48373119bb90f2c20e0948cc610d83c9180c8b68f643cb2b28efa2a5a77e36aa0e20d4a4be0e789ae881884a2df8b822e38be6348843e113a9ae02881ae37e901e76387ee0bca0b10bacf3a2ca89c604b8daa0948cc60ba8b4620d86fe0ab876a38da92e97d86de2c08cba23f88c25a6a97e311a8f633982960f28d1e1a2860295e48c31bf876a10d87f920dcf3a0ba812e07f820e36a82523318a2e5a6a97e311969a2ca88361a2877637b88c25a698b64bf93022ca8f9e407802609197265d4850283ea23a0b68b822e1a1d212183a30e886313e7c7061fda9b65d448c31dd8ce61c1976d20dcb2a3e783cb80c8c7a2a68a0288988362309e2e31b9c0e0f28c1e7a74f9f339a23e1c19fda13b914e1fe4a2f10d8f3a62d8e260a782ea4bf93020948cc62c78b3a28b8ce65d486f24ce915e40690aa1df81fe2ca89c61fe8b62a0fa9ba3e7a8d542ad8b60a797f6a5ea9053e7cb460e4817a187858615da16a9004b639439f4673884ba78b8c023fe4a2f10d8b464bf93022ca87067f6880e1fea8d63a280e207081b206280b202aa24a26d42eb5258a923ce82523bf994637482ea1bf8a2e5a6a97e3118e1244ea2f6925870e2014a2f1bf878710d880d0bad9463748efe2a4a96662d874a856a49618d8436461969a42ea3d104bcf3a04b82ea1e188af2c9a6411e1cdba4528b260948cc61e18efa8ff8b6284d8a463e7a7de1c19fda2fd95491e1cb1e0778252331878618d88ae2ce8dd2387909a4ea874a2b38a9253148af1e1863645282529148cc6077a4be23ca6f622b81c2942897a5c595366a58c4696a80c628b478736e914a2c9825233181de2c790aa510a1368118efa7418cc62c78b3a1e154432c782523318dba42a914a2c981de339a15a3be9d063318b1e1fe870e)) (q (ReplayFast.packedGroup 6 0x9344f230008f3e3e94dc70aba71133ecc4e371415f03a815e04b4cf73c78f5530ec85a90b4a27169a8dd270caa22698b5926fc9e64288c5e86e913e85b49333118e0523accba23f415f92f88e9056c98633188ee2c78b3a0a78e268c394aa457917245a8a122888a2626f89c24208c3e41f90ba380893e33e8cf624b893230e815a05790c20188f2123adb3a180a1be23a945252188f23318b1e310899a51c94766719492a1c882a36b9076516a5662b186f69235477531a87253054733108b1e92ea856829951d514c8ea86f9b3a1808b2630d89ae3c0a85287c947653f94ba51c8dae671872a51486f6a3a9cdd51dccc6266a25251d94c616699c63399fa1894e8ee36b87cea1661f323c8cc61c686ee87c94fe51c8dae166a8ea8f061f32c7a4ba45b912a3318c42266a856364859a51d48eb86f9b3a1808b262cf89c68a49c5687c947e0ab8e362c088ea0b686ea521835225e8cc62c78a8a310a85a36aa0e2523882687dc85a8b361f35218b1e92e9c562a28c42829948d86fc60252660a721688ee266915e45c9082419893e8eaa3f16cec6025205a1f376a85d671cb26a3d59bf36b97f166dca9689c59af207a251180c312180576f193987d1accb16310a67690b8c5e28a913e8d8460318086b25b0c2ae93d46b392f86021c0973e6368cce1ba99ae38d96c219398c661f8b1e310899a37b878e3a98cf2361912241ca2da3938e5636aa8c22b186b283856c318099ae38d87025cf98da33382ae631a8ee310899a6348b262cf89c62c092d2339973e90f835251096c226b976e6719d16794813e1289f1966bc6021c0973e6368cce2a48f0263198e22c78e1e3108dd2a348acaa30599726988662a8a5d68b7489b42ea416385a51a22646030c48601532cdee1e88ea5452c85a86f4acf2098daa83846b3209892d180c60233198d9180cace92f8602a3086b2096825e63698c68b598d11ace4be2c78a925328e2645281de1ac82cd532d9b666fa8ee66b514b392a50a45a9a4e6659a1d1ace4be0868a922c986ea5328e4e26ba852457917207081ba3e38f86030815645281de0b4829a87d82f5180e4be2c786b21228a922c98a960d4897a26b90aa180865e193825e5a198a263698c6633987e31088ee216a4aa417a3f233e8d0616b90565f88ff295d83923c783866ce46032c9a4be2a590aa0d489ae25ea77e18086ea7f682ce0b896c2671d2ce63698c6633a8d631088ee216a4aa80c8d061a4a83e5f846032c794ca36a8a0287c98a263698c6633807e04a8c4223b86024579b8695d54cb2c79ae23938a2645a90ba38594ca23b94aa66f8c4266b54cb6908c4268650ab8848a0287c807e9674acf671a29263498a2638890a1d2918239a46b35cf870a1ac865e096825e5a192d24b398a238986f2334a50a63482e24078ce60389c191acd73e1c28cd253286b21a18ce680246b342a973e3348ace37b87a25cf94ca334870a1ac8ce636ea8c282554cb1bc98a11accce692f8b260b894425db86b23a98d120b694caa084acf8a499c62c78a92a308ace37498e142ae4be5cf870a3348ce682990aa36ea8c2634a096a3b86f262950ab92f8b260b894425db82da42aa8218a4cf022b259c73878e2667161f762887425f860a766f982a0a787421154f333cc82957b1c64298b5e5737686423825e332f78c694cecb1e4ce5dcb36b8e51115ce262c78455737ccd2162a3c1676cc422668d8d657c98605890695f4c98605882f693990695b8cd2e3e782aa2c0509b42390a130fc8ee420902e288917d04bc0ea04b4b63070895a06c44472dfa291109c23a3ce412f635831252540eb04b8c3e9688b2603a87f6741a5a203aa4b619f86361098b263be97d2077a1b62ce84465b88b62a3b909a63f57d3968a1f603a4b6364e98ee62c8a8a766444799898f62a2a85e64c40eb2c9a64203a43a780e8c4e6a340eb2c9a1b603a411330a83b503ae5a23be811208180ea10983a608084462c98aa62d79fda2cf826e88b82e61fe87ba0378b615edcb7e65750f378c9e560f19ec52d8e2e226b81ae7f843a79688efa03a811208182021118c7a10981f60778b262a9829208b9fda2d890f22ce82e61fe87ba0e990d28e750f30cea23a2e2a4692d8c20208181f607799da5ed875665344472118c7a0778b3a1c182ea0d997d25b8a39e7719cdd044cb2686d81120b341371d2a0a5044e5a20ba87ee1c1a3ea03a8c7a1098aa60a18efa2c98b5e2ce8cea06b80f6a20884604497d25b89dc677241132d8930503ac4262c98aa69688efa2cf90f204d8446044826e88b80ea080a0c68d0622f2e68bae37ca8b1111c13643c8b2686d84457f8c33e7f85a972eb8ba6208a815111caa60a4822e0808b2611193aa8d08b8e2e78c694eacb8a2e68c69111caa60a4822e0808b261119fda33aa46904dc10643c84262a9829208b8a4e0b1a5a21c182023be8b262cfa4be33a81b2831a2e204d817a2c099fa882843a88b844d43ccaa60a1a56e0408112) (ReplayFast.packedGroup 6 0x40740e76e1812e2a08b1e0e990b62678b52436a2da0c5a9961c18b2a0b68afe0a6a69208390e244a90de42e90d63e38cc6737947e51e91a64688dda088873a407a3620bd948605580e606c5cdf0e7867251f94323119d9a3648d86528859633c94ca51a5b8f1c386ea1fe5b870e994820c5812d6d9c0fa06c5b6302ca27d6d7d172439a351442ce2637686f244246b326686b16a3ca7697b462b36b86293ffca8a901437b0a782223e38ffe40682f617e86ae055837a114857d69cc89a4495a1f11884ed5d9c0520d5570f0418292113843a08ba5e95c0cada85d56df2c696bf36ba30d42fcb8a010502742f9025385c82a385914952ac92e2b38e4920ec83a4519f2e021514b25fa55118bc39237b87a218b4d9b2c68d990e9c31a0e9990a0e983124528dba2ce948a52a99062c9a4be2a989ba36b990e6398b5e31089ae640885a5b7a88e5af98855b7d8e6310968e31e85aa7ed514b0d48a962c8897a26b89b252292de52a990e64098e6081863631091495b6cb1a8c356cb5b29a7231396f55b2cc4631096d95afcdda190822220554ab29d8a8a64198e648cc9b20d4442797c8426a35522f2c490ab2a0a665363cd8e9298945424e49e08ba1a5254cb4637b823295e89522994cfb2c78e562b1892d289d12a45b489b3108a8a42e889a28aa36126fd09241043a70c683a518ac99a26f415f190865a51e415b260a47d03ac15e33e8aa605682064e28b262d7a27236a88260e9897a03a862aa2182ce0ab86ea63698a2631a72245a812918acaa6081938a2c98b5e89c8bfa453881a97c8aa60a2822e18a415b03a83a605698d120fdb8620543a7056815e33e8aa62c98b5e48b83a618d8642623938a08192324b743a748b8cfa2c9815e2a980ea0e99cde289938aa29820689ca88642aa206005807620f82ce11182ae31a870a4b5c44206c84f615483b9289dcde48b815a0578cfa2a98b262d7897a26b94aa289a8f663b991a62c8b1e2a28c424b54a2762398ee5d39dc63768a8a3108a2552ac15a64c462b36d8bb292743a748b815a0578cfa2a98b262d780ea2ce86827378c7a4b789ae0e98a2e6d7988e63b991a37682222a286290e9cdba5c3a1620e952df4e2a8a608180760a1523322e828548bccfa0578aa6a238cfa2c9815e2a98b5e26b9cde0578cfa9688aa62c98b5e31e80ea3c08232a3e815a25e922e48c8b1e6468a2e63b98b22a292d7829a4b928bcc4228b523336e99f25c39ada8589a8e51d8c4e2c788ee4579b8e95d522f37b878e671a57a33c922ea368cc6362911e420a63548bcce636e970e8589a8e7838c4e846509b1959695385d09a52a467b20a94a9056c15a0578cfa96880ea3c0415b03a89d633e815e056a8c22a98b262d7897a26c98da26f98c5056cdae056462b2168815056c9d633e815e36e8aa62c98b5e25e867a26f862a73789ae38598a64b798ea4b58159385ccc626f8b162c982ae671a37633997661699fc119ec62a19e8642625467b33e815e2a98b262d7862a29d89b219e98f6a1598b919ecb1629d8b260ab99c66258dda8dda85e334979518acdae37b8cfa05782322c58a762a98b262cf96ca331867a18d828e0a481de18a89ee8b2916a687467b0578cfa2a98b262d7897a5b289be3318a763859cde19ea88e0578cfa2a98b262d7922e48c96be05696dd19edcde5b2815e33e8b262758dba37b8aa62d78b3e0ab8e361e3a57a5c0867a6d9a81a6d8570325e8cc629d8e1626f9689385c5aa3118e155b2ccfa05782322a996ca18d86560a481065a756cb737815e33e8a762a9970263da95ea15a88e5b2570337b823229d8aa62c98b5e25e878e95e8cf263da95e20aa85e52a8a2a42590a2420a1ba45f889e030829219e89ae5c05cdf92f8cf926fcb1620a8c4226f5a1f9188e4d52aca762c589e5385e3ee38542df1c082dd516cdee1e3a579514c2ae0b451632fc884126fca8a26f50c32aa820697ca88a4e2881a52a4cfb057945251c8cfa4308636190a9a68e950c3057810a2aa80ea41d90c2077820236e992e2198b1e9b18d9a98b89ba64790963728dda23b989295da5fa62d969a93a878e5fd872a1649f85430c15e41d992e29d8b162aa810a0a28232624a6c6376993e73782cd33ed45251c815e4309a8a33e863619086565a6a54608098f236e992e4589892211a6c620a878e1f1a0a933eda8a057945a0778dba64b91629b1a62e33e8dda85b9891516e6c66a2815e64b945a33e54c33769ae133ecb1663c969a20a8cf9516d4c263c9a1e624516363ca85662d50c32a7a87e4308daa63c98925168a8a3768642458947586fc82a81a616f1e3867a80687ca7d35cdf33186ea6b85b3b1c082cd219c86626a88d5547d9ae23754c319ea54552ae1929c4547303a98d5514d45203a9472635545303a815e635907651454772c7a30d51cd92e9129945514d452516cdc662d54534308a9ea1f8daa65198922c786ee8b950c32a78b2a08ca8f941dd38a2ca8a9e081a87ea078bfa))) (q (q (ReplayFast.packedGroup 6 0x8edc6768ed585f91b985e1faa2b992dc4e292d65d30fca76596ac0961478389966c0a2105811578fde0678a83da7765e0b0a8830566ade3e78284b666a5e0b78f9cc61339e0978fc4d213584be72e5c7378f9c7271a84da7825c731319c7178fde1671f84c278f658f278990595acc2a966415f1ef815e854656737785f9956ccb611e655308aa18d94dcb322c3a559370cdde3b39179273c9c62738dc194bcec6039651b99c8685944c2a298f650f37b8ea593cc9462508a2a93664eb8a98dee1218cb63a564d3064a8462b68ae225a8a5e0bf4e7319da3a5252ce728dc8949930ce363a564bb2f8844631d64b71ad8475176c01e00686ba13884822e885d992cc2ae89b64ab224882d2b0c4e695348033be8801228e5022b088a160acede60a64a32c48ede04b648f9ac868541ac98641a640f3b8a40d257cafa257648b29ba6a589cca6e89c5a8b2a09a8991fca72a1064632aaa8893e7ccba3e748a32a288a1912ca7293064272a0a6dd4afc97e4af501f0b8901d8bccffe8bc640f2c7a4b9296ca5a3a86407312a82d8ffc4fa88f84ed71cc4ca71c63ef00f802208463eb2fa8ff98f1c46213e63ab332a39f3878e558ddd92605897fd8d8cede6985a6b3ad9a698d3ceb63b7994d8d0c64643b576f5db94818b9c99e95a62df26aa7e1883c82a88362d736aa90aa3062c3272a5d18a4e1922c04c233088d2989fe14e52042df0ab82dd89ccb0a279412f3898cca04b4e3b36b8e012eecbba38ea34d89acdee1dd8ea1397ce5e8fc486f263886d894d0fa06c61f796389ed87cc17a8b861bb33fa51245f616f2c3a9a1783c8ee4385d0b08182856e1c97a42a5b7f38a9a3d6d7ca4694b486f163886d54acbf2214465f520865e5a150cb20a952902fc39a02f4fd34328fd1281ca069228a096cec0ea5bc5a3f374a40d666c07a0d94657195865a50c595f05e81b120ec1b207089aa06a420b2aa820a20e53370d1833e18c510b1909881438c1b2070815625e893d41dc0ea53d50230f5a7813ffc3460d086d13e0c07aa634e5f86e90e1227c85a25f889d392e3f241590828bd893e0bca495039c3a663280e62d380e9371ccc63714e0b3108dc723ba1f5363c98668f490b088874e8f149072fc8bee280486f21681623418d8d205c26a3e0a3f11b7c98e216816278344572a4864e3768815039c3a60398e5d0e7ccde780437b376a911039cdc62a080e60de81de081820207d839e1158aaa04288661b7890a0398dc60de820608081f60e784560428aaa21986de1bf8b12641991a260886d1b7c6fe0ab8b122a08dae4ba92f6641991a2608b5243590828bda162657a4de66f993a1d88e361b781b211c9021115c37a07783a6115a47a87c8e49115c456371839e1bf80e60de82062c498ee641899621bc86e0f24457371839e1bf80e60de82062c48a8236b98ee64189962d490de42e84560f2439f039837a08082060778dc62a0839e2aa810a219890636b890b91e8d9a25e8c5e235913e297a3a618d86763828dda621898262249072c498b2641991a26088ee2d490d6420a576288a4a10e7c0e60de820607783a60e7890a91e8906392d8e6268990d241cb122a08b3a86298a60a78e26241490b2c48a8262c98ee6418e262658b52436a2da3928cc642d486f18d867642a8dda623439f039837a0818dc62c48a8236b999a62c98ee64187060a789962d490d643790e23e390ba44a845685687fa0e78efe858870e65d877e3318c4236482225fca4f2361445736b867619f99763ff96950decdc66df8dc69a48a8203983a621ba55e18d867619f90760de845624293360b398aa62186ea389a4b1242d7465ce966a5cd890a44fa425115d8b25d3910a623437b957867618d810a9a48dae65d98b25d39906376873a0a78e261bc82ce4ce84561fa87f645799be74281b2158837921bcdc69a48b122a080e60e99b3a6e1a16e4cd98e662a990e6d7886d4cdd33687cc99e42d616f5d1a18a5d060ab46190ba3805b876e1a6922a099996e1d38aa428a9e9c4a91a8f692dea29a3ea8818bfa111a8922bf86ea1fa863619d801603d8c762988e9a91183b643496a56cee6922a08daa36ba90a666cb1262c974e641999a63b4dc72c48a8203983a66e18dc66328dbaa3098d286298c62aa810a6ce81de080a47a21989826335b3b6ce973e3c48ce6a4a5b872c48a8203983a66e198ca62898d224290da2d4899e6365b872c4a90a2a78daa6329076a2498c64b78232265863661f947337690a9039c3a60398e5f51c9909039c0e60e983163979b85829e4968b08d99397c2ae1bf948a42d8cc62678e5e89a5b870c583a652040e76e180e65225ed32be82d9783c742341a5d9737ccbe9fc84b21329ed16e1c316039990921bce26771974604bc6f239540e70e9812e42d899e3318e5e0c594926e1812e2a08b1e0e990b62678b52436a2da0c5a9961c1a69243590822ca820e0b68afa0398636856839e1fe8efe1df8e8e411995e46991a2523886e) (ReplayFast.packedGroup 6 0xa98ea6378a5561779d4e17c928a4a1a881308dd5a6ca8b4639f8caa0a982aa0b18d2e750980674d8c221749d4d601cb46769a56e5b34c231a98c2132adb2a0b48caa2c0a27a5b8894e7539d4234a86a63099d36308c53217c9805254c6ea6caa5a29348b262a98b4638d82ae1c08b020b4a63e254a6667598e8e25386e6368a141254cb4608c8dee1e3945a2548a6632a8c2195ee57a86687ad95ec23208a87ad90dc796161a57a90da5561078681999dd561c08b262d19b2a98f9d423399d6271081b212c81069e5972a14e9d35998e432366665b03a983d37fcdd282a8ab537de65a37f8df6822665b8288dfa82342bf01082bea64663f0ab86c23cc66372f484d69d9660708aa7ed251ccfe251a4dd399d11e28ad0828bd917e28a8e65954ccd233197b9860ca7e265933a7e2e18296c46f338986f2a415f539549f8a1fa9f517e2df8a954c7f61fb9f35938ce1e93862a38a88afe0ca65372989e0aa068ea5934caa6921618f090a15503bc22e03ba18d281d14628164772c8914651064633878eb2399645709083016dfc7466df48df260a5b294d90d5184ce361c245733a385721ed4337292861244042f70bd83362378eea3af9a5d440d1020ed80b62996263961936e3b693ed0d5e2620d563a33558d8235ba10148bced648b61bb3b683a5742c4e69ed5beb1a29b5f09e82cd127ddf612784da12b9c656aecd429e848c72318c7969acbd6019835567ac05699980d1663cbca0d559830e2800a117570f3aea39d5beccc6166a8e15bdc22a0a4a7ca06b82b30ac82fd5bbc9ae934551fa42938a2fe82062ca8a9e0a1914e0d4524b2d18dee45052432a790c2a24523f081a47548ec2066fa41eb07181e948adc26224a06d23dc8f625d4a173548d6684c42f70bd8a163b28ef66c54a176c38ece6c648df0cd9a663b09a550cdcec63bb8ef26c442f769a9a59089c10a2aa922a48f82f619f8336a0d86fa08988061d881b2285883a00580b208b951e80b952a2374a17006a455089c2260cd86fa0bd87f28eca8f5089c3361be82f619f867648a810a2aa8a16918828a08985d62e18b962e8923a889885213b9a1e0069d09285c10a48a923e0bd867e4f886762aaa1422e18b9631b8a16237886a99c4f93261a1b9319d6a25a796a6a0e9695235d6f65be96eea0e96fd0d8c5d289e81d60a243379a482f619f93e248f827204281b21c1820207d951e8ff90fa3cb42f748f810a2aaa18e08b82f64f8a6710bdc10a0a181de863823208b8a5e085a5520bd923e48a8aaa0cd970e0d8835e2858866235a60626c870633aa1923e482da30c87fa3aa8b0698d870e31996566ba9ac66199b0e9969a01319e6c6319964203a9ab9319ca7687d8dda6244337042922a863822e0899b5e0bd923e06c81c205e89b28e8a606319924a0d7930201042f7490810a48a81e6863822e08982169548aaa48f81c226a82f60cd524b10e8566154880a49284f50bdca82070897a06c81560a181de2d38ed698d99821c18cea080a1920b687fa2c1870e2d490d63e382f60a7a47a62c59832a081561c18cea080a1920b690fa2c18b52435908298f4337079a88e5718226085a6762c48b4e98d81c225e81b205582861c18cea08087fa43e870e998998267a8336663598362f83360a799825f4981199dceaa3e4524348f810a2aa93e2490822e99cc1b29a48706080a45691a5abf23b89ba9834f9385682729a443373898b2e0a7a5fa3e48f8e4358b529de8a126af83366b766636c09a0a6bc9ace59789ba9de88ee95d90d5490c10a2aa828a0809241494ced64945d0b042883aa0d8485490d3e248f922a0428aaa4909d0a54a88de21a870691a81b2915c1328ff5d0b48f951f0428aaa0a2a5c683e81f606ca66204c99ad490d2422fa8bde97152533b79721490e23a49097b6971524b9b28efd490c10a2aa828a48a8a1648f870607d81b28ff8c6e04c951d48fc33a0d0870613b523b0428c6e981522b04290c248f923248a923948fc33a0cf867e10e523b0ce833e2e78b8e4908c6e434522b430833a0cf8b9e2e3810a2aa9d0a18d867e19d8c6e91590d248f922a494923a49289863768eea2c3a90e42a66679ec80698cfca828cf6663889a23a2fa88dd997c132121665b0a797d198fd5b256195c241a95b598dc6fa0f26623113843e02883b982fc03a00d80264075e4f374a621380ca82310a3528ac8e01060c87e060928249f80414aed2c24ae819a5f650bf0ce90be88e5c2f7e29ebe0f683d60f0a0be70b9e4e98cc0720dc5bbb6eea46d8dcc13211d5bbb3b59bb93fee5460418ffa10e5bbb1e0a69520dc8366ee8c4e63d50ff3b990fe1e098dd251e37225141bf08aa3020bf81be0aca39997ec29e088873a0bd65f7023a5f301280d171cdc721409c0e13b5c7301ea23e88e84fa2e08132156848566ad9aa71c65ef11ea95a120629332d8481295c2860a482022938a5608ba29197acb4a0a8a2c1976c2020b364f3420a2f693c65d73be8ac9)) (q (ReplayFast.packedGroup 6 0x52cdba0ef8eaa0939cce6ff804a17980e60c88fa63e88f3e3d480ca0028146052848a0f745e76448dba6ffa88e0f785e67f097b64589e327e69fb622498f9179dcce32f89267e68846210a206005853f2df8be64b543df7338ce67f089267e688468a5807e51487090ede556a6c4087021a49d0a2d2ea4c4414f013a5a22a9a4d22d1a46e08a8e8aa2ca4be8baa395033d5a286895c67b195b9014df7a7e08d3a7df404f013a5a23be8b460148aa61a0829208a8a4e8f9820636e81f6080a5a23aa824e033872a1a0a4be06c8c7a0ed93125a8828a0538d310a2c33e43e96cd053c14e7d083e679d414f11c83dd033dcce6ff814e889a23e7e680ce7f0414f92f853d033c04a2f38926053a77220b800a4148f4a033414f21d889231e9fb502ee1ee053405392fa5a23be8aa6013a3e608080ba88e8b7e88fa2260dc804e9348aa626b81b29608dee08c80526d29b226d49b56249839502ee5a23be8aa6013a3e63aaa4be31e80ba0b1832a17980526cb9b1e0a29b51179caa69688efa013a3e692f80ba9ff820293489ae06c80b225888725168b9e5ed870a91a813213d40bb968a4be2a9804e08ca7fe37b8efa8f982022c9a4d22d180ba01482da26b81b202ca8a114fcc7a7ed9e1e6ff828b31f83fe03996a102ecc7a6cb9b1e6d488360ff96a1013e4be01340532d1a7e9013c28a077a4d29689d7a3aa8aa62c98b4e0b482a203da476211804e7e48dba7ed89e296395ba03a9935013e5a22a9828a077a47603d884693481ae01383963aa8efa2c982d20a88c7e03982f214f8e8e26ba6028dd931201494ca02e453f72f9f762499f7ea4d9f8627899350e5d6ca5a89ace3129a750a2e4be0a283632c98aa6451a8a50a2e4be934a5a275e8efa3aa8b2636e83621ca828a76a82d20a88c7e03780f603993125a8a49e31293990a2caa69688efa36e836207aa4be0a2804e9349d7a3aa826e09ea19a0e5853e36b909914fdf420398c7d0e5cefa07a872a75e96a20e584727d043972d187c611c863a6d49f7a308989a3a38e8a24d924a95a839511ccc4a63e43b707a80e665d8c7e1909f410e5c63a571a376a3198990d8e4be0a2804e934a5a275e8efa3aa8aa62d19b5a7ed9db209b827a8669f4e31f82f27e18e8a29980a603989ae5a8a56a0f89e850a2c1ae934427704784d62f4a62507bc4b277b41c72df8ce102ecaa696880ba0e5a88102ecb4600b8b9aa2c83b63a28e86161405396881c60148e8e0e5404f2d1a5a23be853e0139d663468d1e3a18e8e75681b26caa4d22a98102299827675487c609b80ba36e9d6a07ae8c263741c708b8052a32833e15d410322c80a621c40bb2c98aa64e2a77ea58914622a8bb2424405308ba49d013c53e141a5a23be8aa62c9a4d20149d6a36e89d64e28206a588bfa3679d4e4539d2a071824e6eba3e60a1804e0ef81ee3da8f7288a8fb69e09d361088412757998e74b405314f8cf20e5a5a23be8aa636aa90a1ca80ba4baa2d604080521e8a2465169d5a8f987c208081f675593ca1c240536eb8daaa42a2d60d89d5209381ea080805107ac1ea0a241032a9853e36aa90a02ea5a23bea2d60d89d524ba839609ea60253281010d8c6421f199761e89d59014ccf214186820ef805274d857e9e08fc63eb836274b842e2b09d5e34e9d610d8cbd65d940530ef84221049d5e74b8c42014998e3ee8f4600041eb33c8506093823265d8642754827209d868274aa4366eb83620ef804e75381ea3da8f7288a8fb69e09a6a74d841274b40bb14f839602e931206c826ea2040bb14f83964c480b90e5c33e0d0857d02ee4d22a9a5a22c9853e30889366ca8b460e58af62bf8e7a3a0a17a16180ba17943972a9a5a23be853e53283960a3828a040c68295b8102927439714f94ca2a98b269688efa11c9b2a2d183962c082c675598de1bb98bd0e5e4d22a9a5a214f8c2224d9b2a2d18396009813e15f85823a285e792fa5690e5e4d22a9a5a23be853e8b8839615f8cba9aa44732d187960ab8e365168586160a2c290d833e11ca2e20e5c396028a52114fcb2614f82ae25482d914fe5a23be8aa6934853e08c8dee86685e63a39d6617c8dba1c69d6a1ca8d06308a2d686e8e7f36b95b9308c9ae649472b858994917cc206a588bb217c471b36e9d6a66f97fd179c2328669d5a4cd85f236e9d6a179871aa30982d1c6d9be608871a56745e7179872a1c595f636b95e9179e8c217945f308c9241179d60e1d099c114fe5a23bea57a756853e75587c20b381f608185d236e9d4e75a869aa3098bd14fe5a23bea57a6ca8aa62c9a4d22d18c2275985f274d853e2bf82c6601453f6ca96ce95e9d5a0b481f6081870a1749d4e179853e7508f9e1388b0232d848600983ba30a8c1e09c826e11345e736e9d6a39f85e67548cab09e81b117ccaa62c9a5a29348efa95e8c227599d5a1518caa0b481f608185d236e9d4e75a85f239fd9766044cab9688efa95e9d5a2a98b269348c2275985462bf82c6) (ReplayFast.packedGroup 6 0x5ff90fe6268dde24e493f1e98b1239d894a91b877aa0da3565f9988262998fa37798ea3ada46e1c38d0a2af89da24fa71d2afc982639494b91b8aaa8ae87ea0b347a739d8d3208aa19a055a46e1c387a663398d6637894a2aea2866314abb3b08a82262893e9d2908242390d64628b522af8e69252cd321e998d691b8e7a08aa19a05587a639d98ce34c98d6638a4428b498c62529082435898a9c9494b99a98c91e9c22a866818e1e9493f2a08dd22b18aba45e47a739d8d3208aa19a055a46e1c387a63a9a28624f991e65097f663c990a3748d0a21688ee252493f91b870e34c8e763a982a29c48e1608aa19a0558a6e24f99266448f6a63e493f2c28a6e0a8a71239d822a86681563748e8664098ea265893d3a1ce865fa97e63dac98299aa52a96c4e8724e8c526394e17641993664b991a5fc8dd285b4cef34c923e64b4b07275991e65097f6642a6c663c8d0a38547a708aa46e2c18cee3a1a2d21e9923e64e4e870a8a47263b4cef3da8b0633b822a6548e8663e4cef91b8e7a2c28cee8a198fe639a4422608dae44294726204cef39d822a64a8e8663a4b073da8e7608aa19a055a46e0a8887629f82d22c18b2a33b8fa639e8b5243590da420a2da3ed893e645a3ce3dc4fb7649a66a6444fa72628996640493f24fa1893dcd6de62a4cef2ca887664d991a641898a33b4f6b34c822a0a89946650a4428b4989263c8dda19082d22a28b062ca990a64b882a3b6a3bd3d2cb2a0818a9e6174ea73b38ec66504e87910a2d139eced643f4e7708aa951367cdae37495d534ce38a2fe4cef24f8eda2c7991a63b885a23b8a8a34c993a3878dd29408d0a5fc8d9e8ab917a1bb80ea64b98b256e879233b4d9f1c3873291b95b934cceda013992e96c90d643690de420a2da42e917e34c9e5633c98b2516988d24fcb1e36b991a63b88ee2168eda86e8e7e91b822a866870e055893e420908e435918a9caa4969b1804e9004d3351d96da641493b9ca8d0a43590828bda4da24e4ce342590824524cbb8d9879a38da535296d00a2964c533b3872e85b4bfb9688bd70138f012ece5d63bea48e2024b773aaa5a1277d0c2a2949db1d18d0a38a8e7526fde267a583c27cd45cb25687b50e3cbc692a400f003800a17a85ca2dd838d258cc12323853a6604953254899a25f9851254d836261983122ac38a7f28c511e5e09e7c1853a7ad46132c68dae8e4459f02b85520ea457f3b5a36114fc6ee56943df3178d990edd5ae20a95b90e7c0ea5704363077926d09bcb1e29c882a27990a28b282ce41e916a1ba8cf9082ccca942414f08a82fd021d8de63280ea56a404f021804e9688efa3aa8aa62c9a4d22d392ce0f7814e9688eaa92f92ce93489ae25e817a68e9a2a6918cc62c788ee216820a6948a7220aa2ce3549119082e4be2c98aa6081a71249083620b382ae08b82328f9859e1c2417b03995a9021c39e0218b8e0ce83422ea8cda13d925d044d20e86e93fd021c39e013a5a23be8eaa2a98b26934a4be26b83de082808617ca8f605e811248380e64ff4113037a4d206b80f6041a5a22a98b46a20879609ba2e211981422bb81122d18dee1e8853d05ec1b2254818605ea2468f9a7fe8b840872a98b269688eaa3be804e0e7a4be93489ae0f7820a02183b6a368106a0f81b205ea46a8b888aa93e82cd021caa62c9a5a23aa8efa013839e92fa4d226b83de0828b46021a24637ba7fe1e8853e06ca3e6061a1f114fc2322c9a8f693489ae92f8aa603d81ae037a8821e581f609ea2e2721846695a8aee050408701385aa2a98b269688eaa3be839e92fa4d226b83de0828b46021810603d81ae03792261e5a49e09ba2e211981422bb8113044857e3a38575021caa606c818605e80868f992268b840872c9a4be9688eaa2a9859e021a46a47980e64c4408792f8022080835e0218842458853d167e90aa299f2e111a21245d92d5082c20aa238106184a8f6167895357081b205580e66b39a0a6bc9aa6669a5fa23b885a93990e1184d72a16685f35f3a1ba55f459f166958603997fd082c20a16685aa55480e659e420b17c859208243df2d182a291ba3963a0a2c10e7c04e9348aa616285a60e7a46e1ea92aa4aba3950e7c04e16785a6162848a9688efa3aa8b262d183de17c839e22a82d207d82da184a2c243e81b2041820922ac2020b4439f12282ae1c2a5da0a982ae0aa839e1e5c2aa0a9871b8e6a25117cd86e86e95990f7d20a03993f90e7c48a00b8b8a2e9a81e4f0828a9f3a20a0e743b749da1ba476420b5c8a1ba559414f68d960a03a9a61052c7aa91b40cf6498d065ff404f0138106013a5a23be8aa62c980ce9df8206a42a96295b82d20b3a28e8848bb20aa82ae864870a7cb820a13d9176121844215385560ed40cf013a4d225ea5a23be8eaa2a98b262d3814e92f89aea23814a1ca80ce0f79911179c9be1f943df63e992664d88ee216a646331882a44590e1033c1ea0399976033864237695ba27889de276a3bd))))) (q (ReplayFast.packedGroup 4 0x8181de27692ce4bd92c61bb8e264f4930d060c036910879229f87a608181de4be92d24c492c229b8dda190a62900dc036060479300d822a8c981831e9931a4c5a54100dc79225287a607d820234c822a866893e29b88860cf80360ce92ce4b6a3a60428182a0d863610d92c64c392226ee9bb66df488725287a622192e295048871e48e622aa87a608a8b4a042a542a028bae4b4a8b28d588851e4cb06252879225e89822af92e69fd89d91e4cece2c1894a1e981f6080822a866815691b893e9de90d693c8d0a1e4927e4a0a49a5f9493f1e9820624f47933b3a77a435a2f61ef870ea1387924ae8aba90292c92aecb0a29b8e622ae819a38a92c52c1c7a639d8b05252c7a639d894a2c1d2f24bba541252ca7e2524ac73ad8ee66384a7f39ea46d252cb129ca822a8668156435908299a894a29f4abb141a84e06692ba4c58dc24b34a7f4b99312276e5421e9494b26287a608181de91e893f4be92f695047a734c822a1e9a3263d2894a24f98fe651995264e8a7e2c49bba900a18a645493f39d87a6252a46e1de8d3224f8b0633b493f08a87a691b877a8c9a8368d58e7634ca19a055870e2c4893e29f89da64998ae6ee9e4e38a8fa645e49db1c38aba) (ReplayFast.packedGroup 1 0x252ceee039493f338a47d221ceee03a47a72169e0d1e4c10606c418334c87a600d93024bfa54100dc18200da3ce1e487a6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(3,5522754073161387531),(4,30250205727),(13,41759329),(19,66962073),(20,4295746325519301680),(26,20075359784997),(33,13215379537984),(46,11440149518095364),(47,3573301278731210887),(51,14179597607535),(53,548755403131451269745732),(54,2183407246257721926),(57,25803420191),(58,8812358572575),(59,27026076295),(64,15833585258121),(68,26213933121),(74,13378872673597499),(75,13378872677529133),(77,571540325420259006875458079),(82,34271477401),(83,21381067406),(86,11758256690334734),(87,24467505721),(94,13215379550784),(95,7296518382493316),(96,81561),(102,3500961729889246852),(111,7331702757995150),(113,62246572),(118,31590016667),(120,17481623728745),(121,28504847017),(122,28504549952),(123,3068225480511735821),(126,3843905316872072330),(130,2310143832854125076),(137,27028445849),(142,6838365632402564),(148,8316176096614425),(155,1367368993284015823433),(157,7495392958980),(161,24736245896),(162,55674485),(165,4006951485453719178),(172,21380015758),(175,605380804738976608546262148),(176,203625),(179,96404),(183,29577009812),(184,55933061),(186,62227133),(189,34150121601),(191,21381065870),(192,25543128214),(193,25543128206),(194,6838846670838916),(195,13081841052814),(202,34273574554),(203,20217631100425),(204,10488935200871949),(205,2273100658110023945879),(211,20072003291661),(212,59091664),(213,2003119425784651268),(214,20079520532996),(216,31253),(217,23129574020),(218,30646816933),(219,15691170269828),(220,31316855428),(221,30646815371),(222,6623474308378679),(224,10347922430381574),(225,10351222040580135),(226,10351220965264902),(227,11406962320478724),(229,26887639628),(231,5567943152812109),(232,4438239663630396551),(233,17211621919),(234,12530342776454),(235,15829952975015),(236,15828877659782),(237,7472852004801054),(238,15829952974470),(242,15419116189368),(247,56000555540),(265,1163753587530411975191178),(269,50688681),(273,125671),(277,605580814634194384466454),(278,10488935200347663),(279,10492233332577802),(284,13760031150633),(285,12805221734026),(286,16105367754923),(287,16103756617354),(288,16105367230090),(289,16105367754378),(295,8316453934619172),(330,8601367571130415),(335,12803046144542),(348,17693037657743),(350,49371811),(351,25803670080),(359,12529940123279),(368,16311525660298),(369,6853222939071404124),(370,17486880005263),(372,25012299410),(373,32528492178),(374,13012050987653),(375,16655125669522),(377,6039331575407079472),(380,11840985793068),(381,2365785303046307806370),(384,2078722829643056168473),(388,4476741737544764),(390,17626477186711),(391,13081444705446),(392,195449),(393,7048439730084998),(394,4511929872980553),(395,8984683874177686),(405,11565304939065),(407,6766964745994297),(414,11971017158466121),(428,605580976552881839960084),(431,16105769883291),(433,2309849960702910756523),(436,13081982624938),(437,4456324981715721374),(438,8985096865277082),(439,1043666750166766728214),(444,11052161374640666),(454,3500961729083937924),(457,51304497719),(458,55634544),(481,34410428585),(482,49114783),(484,44380814),(485,2365477294646656792623),(489,22970579589705),(493,34154060974),(512,8987502718843064),(516,6627467174693007),(517,251872878025808138563233800),(523,11406618723912196),(524,11406619797654020),(525,26887647849),(526,7084037221453958),(527,149870282973551750493717415882774),(528,30657319109),(529,28506688132),(530,30654171780),(531,28506688165),(532,30657317508),(537,7614420736086148),(539,1182630912362328906271),(540,15833181032070),(542,34284602015),(543,25949978262),(544,1951427610150745149837846),(545,4265087228740127),(550,1018956456831687860072518200),(551,5911824375046506504),(552,35850658006940828097370376582969207591494),(553,2346562809799903600212),(554,567718890720012741398022),(555,59081403),(560,4403689086428172319),(561,31329723048),(564,59085507),(565,8951421608153108),(566,15970888681608),(567,1182792796278001277466),(569,13357122403972),(570,27702154890),(572,14595412521561),(573,16386830994574),(574,27827707019),(575,31461054090),(577,16317309628629),(578,5588619149530911263),(588,6777925769848188969),(590,1182883607762180018735),(591,3876132708717076),(592,11759150178276366),(593,2292093695785995278),(594,13210409533983),(596,7261747920804398),(599,16453806429839),(600,5378642594998538279),(601,16383207118022),(602,14321487285390),(603,16383207117966),(604,16383207115918),(605,16383071587470),(623,3429221070727049257),(624,17622442811081),(627,64342227),(631,28630921860),(633,11970670340647492),(634,6837403558417545),(635,11970670340647444),(636,27971640968),(639,64326293),(640,16797136956100),(641,7755433907398793),(642,16797136956052),(643,16797136145044),(645,4620076133990584881),(649,195441),(650,3811562971044052508237),(651,3826100919570059860),(653,7642263195390348310),(660,33202468511),(661,1182624660796196881248904),(662,9024754719489166),(684,15418974089336),(685,13449243308357151),(688,31854512772),(689,34141700705),(690,67224277),(691,30254885445),(720,16383070510219),(724,12393708111573072),(726,17622442815696),(727,30256771280),(728,62758536),(729,34418833616),(733,59060865),(734,4620674419198098594),(748,8987502718839960),(750,566865534806481813436712090),(757,34553036953),(766,59080857),(770,6489096157701104168),(774,32125832847),(776,30253838414),(778,8142874722520726),(779,151305),(781,67224271),(782,1876493624795238932),(783,1951464593711159725300250),(788,2291987043023356463),(790,12674635349135400),(791,213845),(793,17483245309972),(796,16042560671909),(798,61182120),(799,13766485398046),(802,10492439491008010),(805,17626462253239),(808,62232261),(810,24870464142),(811,51730597),(814,4601497697041333914),(816,30109915744),(825,121516),(826,26223145113),(829,151309),(830,3510866665342051321916),(843,16448965138058),(867,2069753065526071171648),(870,45665790484),(871,2310319751359134776),(872,8988741414250158),(873,12528190827145),(878,125652),(881,534588303682498603553348),(883,2365785724841891552930),(885,2365785021154449776290),(893,4620286973400348729),(895,1182883714622579308063),(896,1182775522679616485449),(897,13238136269230136),(898,293094673543910906301551172),(899,31854776485),(904,13354303829641),(910,6777925770114281557),(911,8319479457292856),(914,157511436976804929400001281544),(915,26130611492924),(918,577200570935075087611930),(919,6362747906616496648),(921,3405734601422442372685),(923,13449243308645438),(924,13838566896278),(925,54345369),(927,14589767248414),(933,17626477227246),(934,17626477227198),(935,17626477223102),(936,17626476174526),(965,20553032537092),(966,49897119),(967,203559),(968,19869602951177),(969,11760322838567497),(970,208749),(971,16311526184591),(972,2309849960699147671194),(973,15421656855129),(974,8670639898832007),(975,203529),(977,207625),(978,28639051417),(980,201485),(982,207629),(984,199439),(985,207631),(987,201493),(989,62245035),(991,12393710260367437),(992,32927468181),(993,219929),(994,199475),(995,211743),(996,1182883608859946290238),(997,6836922120737924),(998,15212555105962),(999,27295046827),(1003,201509),(1004,203557),(1008,1182883714620968695864),(1010,32139233448),(1012,188199),(1013,32928518309),(1014,978832084612458237962),(1016,217901),(1022,8034704349809817),(1023,25550747299),(1025,215863),(1029,204601),(1030,211771),(1031,14663336150150),(1032,10351839844781577),(1033,5678834495882040346),(1034,195387),(1035,7444245549811274778),(1036,6904022703862214704),(1039,310019597908537092518735919),(1041,6415533341962798),(1042,13378873080182843),(1043,203589),(1044,208709),(1047,605507100067750834626568),(1048,8811378329081483),(1049,219977),(1050,11759356201950734),(1052,213837),(1053,1847417107871984270872),(1055,219981),(1056,211791),(1059,217935),(1063,30118859406),(1065,219989),(1066,1182775522677467684920),(1067,7444104811786046486),(1068,7588219999861902358),(1069,7890111710665280),(1070,215929),(1071,5922332856618116),(1072,28641150105),(1073,208745),(1074,2069859743371461167640),(1075,2021204812185488911),(1076,15965241806889),(1081,220001),(1082,12530075127439),(1083,5588935808879710742),(1084,2254688602800704770089),(1085,529875341137308364835844),(1086,6837815875280516),(1088,2273100658525699920039),(1091,187149),(1092,32932193941),(1094,3983403811900484),(1098,217969),(1099,34418830032),(1101,4439367835568378503),(1104,4439367835577029255),(1105,15147331818117),(1108,29578589717),(1109,8313688345028621),(1110,30654171797),(1112,31865278661),(1113,13378872006448700),(1117,64344776),(1118,605636479971047367548990),(1119,11759150178277958),(1139,13420730565151),(1162,2364720687567690043964),(1163,4265433515728952),(1164,59091657),(1166,28639065753),(1167,55918233),(1168,28630921878),(1172,22582444584),(1178,51206253),(1197,55933087),(1199,1173570162493812407343),(1207,28640899225),(1210,28505338485),(1230,26130601244205),(1250,55937177),(1257,34150391491),(1258,61182147),(1259,59091651),(1264,64334019),(1265,34276210354),(1267,99960),(1272,27028967577),(1293,6415121025106489),(1296,15490523146372),(1300,57767572),(1302,34288006839),(1309,13378873076253243),(1322,471221006172015650690593495626),(1324,16659698002580),(1328,605581031300247319506999),(1330,17557083483823),(1351,30254919833),(1354,31865277060),(1362,6019629290723245599),(1366,17209454057099),(1370,81543),(1435,13767024890412),(1455,6849983360657556027),(1456,59078843),(1458,13766475698764),(1462,13378873078350395),(1464,1182800229829547936799915),(1467,59088543),(1469,3898476968131772057),(1470,1182630067937940364814),(1472,15491598750350),(1475,13378803286966844),(1477,34156178102),(1481,16797807251621),(1496,3357093515296004127),(1499,6767926818668601),(1517,121575),(1524,1043666891110413513750),(1546,6767373969555502),(1575,8949357889516089),(1621,4257879401934641701),(1623,45946504),(1629,14592988473910),(1634,62247624),(1637,8178472619974345),(1638,23129574037),(1642,31724750893),(1643,7085755747341444),(1645,32808217236),(1649,59078317),(1654,3396511017660878983728),(1656,32529540757),(1658,1299467443392221702),(1662,34157218490),(1671,12944406305444),(1679,1182883750150548782136),(1692,893228171591766425903075896),(1698,15421669438041),(1699,13238136269744696),(1701,4583483298533962906),(1706,4257882161466601497),(1710,6561154026619312172),(1711,3516305816324423850522),(1720,605581067611619371022392),(1726,15421656838740),(1742,4041145052993441823),(1747,16454879108267),(1751,25281507977),(1752,8670640303840903),(1753,44375173),(1760,2183901960047982136),(1761,1929994864145377572920),(1762,310085877745176252185081391),(1763,25952288317),(1769,7507628380734623),(1772,8313700577473049),(1778,189281),(1780,15420057506400),(1782,4060742679531920973),(1784,12662664876581),(1786,12944139702409),(1795,16312200418959),(1802,54612615),(1803,4618382616310086697),(1811,8314801683179532),(1812,2365369278208000687145),(1813,59091663),(1820,3447377582350215823),(1847,12667229335597),(1857,57768123),(1858,16317833628297),(1886,31327604873),(1891,17482581367950),(1892,30645766805),(1893,2069858900670026903572),(1894,1182883713795790499871),(1896,11760047558270534),(1902,124653),(1905,45146733),(1906,6849983433271192124),(1907,4403826936893200409),(1917,8316453934626861),(1920,8601227446249517),(1922,49888910),(1928,9018486444810285),(1932,31870799048),(1933,15419375149087),(1935,4185825808123712036),(1938,45944967),(1941,6777925769841639991),(1972,57775804),(1974,16454885153966),(1976,15421266824839),(1977,4258096022131628091),(1987,4185822708901895721),(1994,16447352950415),(1995,15147331832453),(1999,8319482697146936),(2004,6803588990398512),(2005,25550745665),(2018,13414054901096525),(2038,57768075),(2040,17482441901710),(2045,4511926107270676),(2046,17617467277377),(2047,4258307129145063480),(2058,61180553),(2059,62247592),(2064,2143648414567096152072),(2089,8743636204564),(2090,6904026559683809368),(2094,14595424350377),(2095,55933067),(2097,26891866787),(2098,64317093),(2099,16448965138063),(2104,32808217284),(2110,31726066346),(2123,34560637082),(2127,10280714513697284),(2128,32528492181),(2129,10387094950403112),(2130,28494080651),(2131,13238136269205017),(2132,13218607067193),(2133,49888918),(2134,34410426541),(2135,25144671894),(2137,32805857988),(2138,16311526184586),(2140,17626474054331),(2141,15489718391438),(2143,32132126375),(2144,4510275770545709),(2145,13904193068171),(2146,1182684710162629171785),(2147,49901215),(2148,13353362459780),(2149,32932193938),(2150,41757838),(2151,7755151098061956),(2153,16935246204054),(2154,50683551),(2155,26885018142),(2156,7047752523725848),(2157,59095241),(2158,31752735),(2159,2254040221745264497212),(2160,8106174216227976),(2161,4620287392188786801),(2162,16448964613770),(2163,32139233480),(2164,63530651),(2165,34141700729),(2166,10351220562611727),(2167,31869458603),(2168,27295045803),(2169,26486067365),(2170,15828877659791),(2173,605581067611344493128212),(2174,3970006381315034244),(2175,199467),(2176,31317905573),(2177,52529829),(2178,30646815364),(2179,1550054273126811286409736),(2180,125677),(2181,17484845740144),(2182,4511425016225936533),(2183,8354875116201114),(2184,8354394079863962),(2185,51728549),(2186,199463),(2187,8952115276639382),(2188,4439367835572841607),(2189,31332585639),(2190,30645766788),(2191,31853726340),(2192,10383794401466408),(2194,8670639898856598),(2195,18422729284100),(2196,6837815875276932),(2197,14594482993321),(2198,16723843045002),(2199,53311642),(2200,30115987585),(2201,62248169),(2202,17626474054327),(2203,6625265192346756),(2204,23380216818244),(2205,160549),(2206,25012299413),(2207,3471452007208137556023),(2208,34556707007),(2210,4511425704497862283),(2211,125675),(2212,17273598334602),(2213,28506688188),(2214,31870799016),(2215,193305),(2216,34426678943),(2217,34426681015),(2218,17486885510315),(2219,2291988350435097660),(2220,193377),(2221,17626477220583),(2223,174873),(2224,17209723291290),(2225,196477),(2230,213885),(2231,54366859),(2232,6836921314907270),(2233,5985115762736798220),(2235,28637738137),(2236,8812748686325407),(2237,211839),(2238,13484423646326864),(2239,16309915047562),(2240,41757835),(2241,57768095),(2242,25952075418),(2243,13378873080185403),(2244,4602202692570930850),(2245,4439367835581750919),(2246,27836125855),(2247,17556546614943),(2248,51184225),(2249,34276195990),(2250,16448965138603),(2251,4620287240223908429),(2252,25953123990),(2253,5915731559813517832),(2254,55675557),(2255,1182775521852833964088),(2256,5588935739084911126),(2257,3970006381316352649),(2258,16042292236455),(2259,66650721),(2260,12393710260369481),(2261,50687647),(2262,25953924792),(2263,25953136823),(2265,34274623126),(2266,2180901764144123122236),(2267,4620286965347307605),(2268,12805221734031),(2270,17626462255263),(2271,8989020060222626),(2272,26268053336686),(2273,24206461153360),(2275,26268053302815),(2278,6836921314120841),(2279,13378874560788540),(2280,8390126304813617),(2281,27026076310),(2282,6849983775794821165),(2283,605636461780105964580895),(2284,15212555105970),(2285,28639063705),(2286,3027449752200130366472),(2288,1182685095331800051760),(2289,16243078553261),(2290,25550470809),(2291,34274623129),(2292,17620690892969),(2293,196465),(2294,28639056537),(2295,17626477198519),(2296,34418833561),(2298,31317904021),(2299,28505354389),(2300,5912387943879447048),(2301,2143250896027635179049),(2302,6777925768231022615),(2303,12942525943940),(2304,17483234341493),(2305,1182631054339324796969),(2306,26268053304887),(2307,26128587981371),(2308,25543128217),(2309,215881),(2310,7498501710496714840),(2311,9023439096535588),(2312,13273320775530556),(2313,1118157804649053200440),(2314,8985372407709316),(2315,1876493624525753364),(2316,195413),(2318,5048224577770235912),(2319,55915653),(2320,66940575),(2321,4476745906681912),(2322,3885349735610827444744),(2323,49110687),(2324,28494080647),(2325,25549422234),(2326,9023444998210125),(2327,41757759),(2328,26267916755566),(2329,67224265),(2331,49888921),(2332,55915668),(2333,7931355767842953),(2334,8328098127892),(2335,23376050819604),(2336,49888915),(2337,59093200),(2338,23380216818196),(2339,28502748312),(2340,26268053335102),(2341,51304526398),(2342,13838695612057),(2343,7929837080611972),(2344,26128593221165),(2345,189263),(2347,4510276845343252),(2348,6627532935079044),(2349,6733226448865930),(2350,32944525480),(2351,115401),(2352,17626476174523),(2353,28506688137),(2354,27836125838),(2355,13449173777284155),(2356,59089049),(2357,32944531656),(2359,26267917541967),(2360,13449243306261551),(2362,4620674413153048202),(2363,17626476148383),(2365,59078810),(2367,2143793094708754204805),(2369,11978411898423),(2370,4511999672232468),(2371,17557083487415),(2372,29578589855),(2373,16448427479207),(2374,48589976),(2375,14539888233848334),(2377,14868144796296),(2379,13211216937503),(2380,41759374),(2382,26268053306423),(2383,14868147417750),(2384,13353363518101),(2385,24740442772),(2386,125603),(2387,31854774916),(2388,14591643134029),(2390,17273598859435),(2391,27026076308),(2392,16454879106703),(2393,5588936221332884502),(2394,1163753641891093769170054),(2396,14868151087752),(2397,14537478889829919),(2399,65923812),(2401,26222854753),(2402,8949629261213215),(2404,17626474052791),(2405,67224280),(2406,7048372756222596),(2407,31862131332),(2408,67224217),(2409,59093121),(2410,10351221367918095),(2411,9471478259026436),(2412,12393708110520397),(2413,16455819415183),(2414,8176061791425160),(2415,8175443316134564),(2416,6777926182836940856),(2417,31726066340),(2418,12805221703723),(2419,8948667606155820),(2420,5263905602373962253),(2421,34284612289),(2422,49361541),(2423,3500820990655270020),(2424,1951464305409727229342733),(2425,997784500822728020500),(2426,33612203679),(2427,4295673070035752614),(2428,9293627405898246),(2429,9293627406424585),(2430,19661703626254),(2431,3481179854147332663388),(2432,128660),(2433,25140474510),(2434,24458340918),(2435,6867784797507851290),(2436,66650744),(2437,25550470798),(2438,4060605176832922758),(2439,66650745),(2440,4187445528637297316),(2442,2310108438968168468),(2443,4511930544058388),(2444,31316855433),(2445,20080727443981),(2446,34274631341),(2448,57770683),(2449,55636061),(2450,34150089337),(2451,4258094769580038669),(2452,33199580821),(2453,12006684051421244),(2454,4041356159225977887),(2455,16105367754383),(2456,51168717332),(2459,69713),(2462,21237907993),(2463,30106267768),(2464,2179820092847758012953),(2465,605636407174237379394619),(2466,14592593963652),(2467,8951423489310239),(2468,50682516),(2470,17618139444895),(2471,6062173491320863),(2472,6062590109205036),(2475,32928516740),(2477,21388970456631),(2478,32928516757),(2479,6414433838246534),(2480,25277581357),(2483,4602340057162012303),(2484,32140284584),(2485,1035020965675075127821),(2486,58786425),(2488,54632095),(2490,8812203233877139),(2492,6625946055496231),(2493,7048439730082438),(2495,6063273139278380),(2496,1755761185668823014953),(2498,62215845),(2499,4259644135578359460),(2500,55915673),(2501,28628561029),(2502,1182883430601354148919),(2505,24206461149257),(2507,13766483585673),(2508,16383071587465),(2509,62773988),(2510,9020486851571343),(2511,34140124784),(2513,13449173917819502),(2515,25949978266),(2516,10492233734966797),(2517,3947871807229455),(2518,32123213455),(2519,2021521471535075338),(2520,28103232137),(2522,3948284123828237),(2523,10280714513697289),(2525,16103487917711),(2526,24206461151824),(2527,56732355),(2528,10351839440555529),(2529,20218434833935),(2530,10492576929961482),(2531,27837297071108),(2532,9291426235683332),(2533,12530342776457),(2534,15828877659785),(2535,7893273884278830),(2537,12530342776463),(2538,1958964517782580133918),(2541,31317904009),(2542,67485376),(2544,8211108992733351),(2545,4204719951785036932),(2547,3356741605425482884),(2548,14179607584389),(2549,30254925972),(2550,26267917517371),(2553,2236279510273802961521),(2556,8316179028400652),(2557,27970078361),(2558,14183106921041),(2560,16243074030117),(2561,8176613294420616),(2563,4295746327935242320),(2564,121539),(2567,29583836825),(2569,4620287239284384364),(2573,25953123993),(2574,8743643556372),(2578,3396511228766843607600),(2579,48062111),(2580,17553723334319),(2584,30256766665),(2585,4476741740692027),(2586,2310108098322012745),(2587,34290362002),(2589,605636461779557018800699),(2590,27836125871),(2598,17617452565049),(2599,14183089102408),(2602,31870769320),(2604,16934844335766),(2606,2254760660663847146026),(2607,469962158677922367705783428),(2611,13273320775538780),(2613,7507624615810182),(2620,13414058129674296),(2621,57767597),(2624,12527377637433),(2626,64072345),(2629,96277),(2630,55933081),(2632,30249678509),(2637,64346836),(2640,64349349),(2641,55932589),(2642,31865277077),(2643,17551300312730),(2644,54345366),(2645,17626462255291),(2650,8811377389573274),(2652,32805046932),(2653,17626462255279),(2659,32927468164),(2662,12393708110519885),(2663,16311526185131),(2666,4259568602386029097),(2667,4295746324714018872),(2671,4259572107079348777),(2674,8949360035687976),(2675,4403829408107868693),(2676,4403829412404975641),(2680,17557080081079)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30904,get4 s30904 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30904 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1391b64e78a924eb938e0c48dae5b691f245aa44242e9e564c840db4b492f221692be4eb811226392c62528c4248080da47e52c72cc92124f793be3898b1e903829e6af52bf01393ae2c9a5ea008803e084a6014aec31e46f51d70c791d54aac18e94c529b0398ebe4dc528b2a6a77d4a1cdae4d952839f5a6ba83846df0a786dd49fce528b6a41949eca6e8624ecf8558ece86647ff1df87fd127e80212752770b1a219279ccfe38e492f2c789ba20a8a7295d906e425892e39189e549ccba62eb8e422c9a5e949bc71e39bce2a33f8e6d499ce36496cb3e2c982ae8b0520b1968dd26a351978b696d9446c43298c50f325ea7f69fe50af71b9ca21299ce13f1d86a1c59a053a1def61a99fd538ec85a20a9119385ced2a1a4b772499cfd294c42aa63462b3b4862928dca723108e39191ca723a1a47d171cfa60b445831de85825fd877a171864661b49bf2cc89bd191c6462a485c61dc877a1e0870e625864e28d8eaa1fb98724aa92ae367956a407985528dcaca61c850e61545c75bb87721de878228d98166038eb26048b26171980928dc77a92f97fe191877a1c38a921938ed228d8e1e68f8c425f94a371de878260049bf21689ba20a90ae28d90564238b75191c77a0609469160c1821de946a1e0877a6008a861de85821c38b123778eb6387a53a45e918e25e90e69b897eea6697e917eced63ad9875160c7721de97d9143ceae36743ab4a4898a4a641bf06f83aa1de97290eac1be178972a0a3cb4a063a44e9d3887e07e8af20ad8a4a29891022e48c26120858107ec18e913a74e15d85860ada1c906fc1fa06f966a17885060df828e0ea85fa143868a7a5450f59a81be0a3850617e87361d4975e92085e221e9e0a064850e0ae8a528c78e369d686e636885d5143c3ae5e097865e2977e2c48dda311850d0d1c6fe9a6428f59a81be1c387821d983460a385fb19194490d1c3ae513978e087a342401918694e428f1e0975e1c3966a0df81be0eb8dde902918640185fa087944907ec1be59a83ae465821e191927237690f2496837e07e870e1e0876617e927a9ad926507ed0f2496966a06f919619183420ce833e0d183ae07e92660a38e1507ed0f2496966a06f919619183420cf83460ae86e607e8ffe38d87f69c092790a3c28e1cd8fc61fd89bd43cc3420cf818e1de85750a3c37e1cd9ea27a39e727af86a21fa9eb507eca520cf966a0eba44e93b8766496927a1d49c2d06fd26259aa83608a887e5ca837e8c0847606f81fa0a3925e926450f264a33d0a3c3ae31e966e79b9eca1fc9eba1439e7d07ec22a21f85e29e9a53106fd66a07e822a21f972a0df83ae178a3a631e966e06f8aa6497a03e7a68efe1e083a907ec64a5d641bf08aa3a659b8c7a21f966a178829203da7960d9925e0eba836178822a0a3a27a49b829203d887e8c081fa06f88e690a8dba064870e3bf90f2370972a1ca9f0e482526f7faa03e17a9ec906fd6f606f524b2e683ba870522733f8a29488c036512520b0eb97d65f397b29c697a5476c85a2638cfe768a7450f1c3c67d0514f5f380ea5e8514b19da571445c85a25f859a34199da929917d442c9863318e1e5c390ff33f8a2a4574f6b98381293b3c18e1ec4ea71ea8f1939eca7636b94c139ae1ba5034dc392f9741171ce1e3318b1e93791828b685c50ebcece0eb4b7722780c21e943af0eb8b765f54c9737787524af4b773ac97cd0ebce6a2dd83ae3708eaa32597ce9198aca33997a639e8ea6331882a8088fa6931910a6aa9461325c3ae3708eaa9198aca3258e7a3a9882a43f8f6a2a9a3e22b7911631ea2b6041a53e186a1c1445cdc20eb8eaa9198aca442a3e22b78aa62dda01e59b810694f861a112510b3e9a4c60a150ff0eb8eaa9198e7a2b28ea6325882a2dd8dc243f966a31e966e031a04143fc3ae3aaa46639e8aca3a98c9620a8ce62dd8dc282e9f3a8088d6e5d54c973b497a12ddd75a3b48dc23aa8b76517864e32598952ddcb760eb45377a69d7214d9ef1438e23295a40d729c882a25f885a035509b1d4873e5cb438f015838d424de9a0fc9e7541ec1c206c895a06a500b79e9d5614d9ed53edd7523ed94493f1c37e1cd9e6a1a89ea5385c37e3854fb70c595713e9c07e2114f731de9ba5370cdc20ebd75a3b597510eac3ae9e983aa2e680160c24e171cd9e89370ceaa3708e1696886893daced25174ea75ef8ed25ee4e7b5e68ed25e54dc339e8dc23aa8ea63b3ced25d54ea730d97b139ece7a5d64e878af826939ecdc23aa8aca385966a3b497ba91997963138e7a25e8d3139ec85a0369745370ce7a5cf8dc25d48eaa37b87763a68afe0ca86763b5a6a1385ce1619c8e6b39e973d385ce6a2dd8e1539eceda3b897cd39ace163aa8aca9234e1739a97c63b68e1539acee6385c4365cf4dc33708ed63ab97c9370e5ce5f14d332c98b6533bc3125184ce32b281e52c1c3125604abf14d809687681662aecf663f34a7f334948922acc0e22a49db01da59d) (ReplayFast.packedGroup 6 0x33a81e64f892ea22b93d64ed92464e48b1e31380d522bc0da48e93ce0ea8cea07993e26a292ea18d90f23b5927e43790ba4938e050eac8ae036403703680364f383aa237936e4968e364a6937d237c03686e93cd0ead3ce96180e600d40db03692c900dd3ce0ea80da23791ae2a480364d491e60a88b2697a8e1a262933e19689ca0ca93ae4c78eda4d28dda98a8b1a36b9a8e077a5fd272c0da23791e600d92724d4498b47980da00d88de4d48b260a88b4a272908d237c8de00d9301237c3aa47993ae0ae802200f8b2686743ab4798b4a08a83aa237898a2a98f05262c8de47983aaa0d822a00d8b4a4f3936e4fd8ec61e2a3ca4cca22e1c3864229a8a9e36793d5237d1e68f383ab479803603693520138b262e6822a2d28aa6a2c8bae37c8b5e0a8822a2d28aa6a2c83020bf860e06ba5250a0d08a46191d900dd1e62d280da00d83aaa0d82824d08aaa0a888dd0a0c0da0eaa836262887608a8b4a4f392f220682a28d5938a8c98cea237934a2c28281262cc760eae3224f380da4bc83aa3b291ae4d0a3564c78dda193898a2c4a33e3109355466d9aa59a4ecb8cc8a4a9df87661e2a48e8d643ab4f383aa4a292e90ead28a0ea93ce4bc86fe3b291be46e898242ae91691e4ecb8d5a3224f392f23b2932a376864e2c4919a42a4ecb0ea93ce1bfa3568c892f22c28a82a4589ee317913e436a14ea6693250eae3224f380da4bc91ae0ea8b128d5931e376864e42a89824d143ab03693ce0ea8dae4d243ab36a881a46d403747980da00d933e49b8ec900de3224f392f246a80360ea937e3748b129df8a4a2a6935e24ea15e4a34f071e2a22d0eae44e00da77e2a68a4a46a8b2a206938a475a5ea386a3224f38a824bc8dd22c48f060eaa45e45e4f0724e8c524e0403746a8b4e3c1921e48d93ce3748bae2e28db24bc803647ca44e4a751f331493b100de3224f38dae47c831e913803646752374f3921e2eb8b8a36c8b4e46a8f068c8936636b91f2913928d487d1aa4c651f34bc8ba62e685063428d3684e51eb36b938d46acb4e8d98a623c4a4ed464e31e298a36536fcdbe47a4ecb0c791ad38ac7628d64dbf0c79191312cc4a8fc40db03693cd004c0124844a233748a2131dc22a21f4a232a08e2a3b09b890a0c02e2e683ba0088b8a19f828231da23a4349236495921ea728ec224e48df237878290448df8c28ec9036d1f236f92ba78d92be4ae91f236f80da4bc92c62888a823aa8ba62e28efe33683160a791ba46a873a0888e2633197d2237919e1df9b79288d2f24b189922a092be3aa92ba47c8dbe0a780daa0483163bf91ba1dd8e2633188ee3df88de4358a226de908255252c74af8eaa4ae92c236f52bf4ae91f236f9e363b492be4b0c0ea4ed52bf4ae92f236f91f278d8ed20a78a82a04831638991ba3319b9a23752bb36f8012036524f4ae8c42313924d4aed3963119235486cdae4f651f336f80da004881a4e280da33a867618d92f24c0828a4be8b0a4c292c22648dda909519b26093b1462c42e764508f21e9a9536fc0da1a589ca36f8b3e2c9918a21e908d462c0da36f93ae4bc8ba62eb8b9a2e2920e4808db23b48dae23491f24ea8c4284a8efa348921a33fa12136fd1e6036a35649b92be36f87829df918a07987fa1ba828a4b093024698dda1939b81462c0da36f87828d5918a1a28809462c0da36fa8124afa77e1e0869600f8bae8d585de2e9803a86a84862e28bae36c80da008a0fa49a836e7b987f68fb828aa749e024664dbf0368b9a36f8b8a4af8ba63488bae9df8db24ae4dbf4afa77e036a3562d292be88b8ba62e68d222eb80222e2802e0798dbe3bf8cda86aa15a0eea73a49aa20a462843a06e88ce31a52bf036a3561a580222e98b9a2e2802e292a3268558d221de83ba4af92c62ab81e6043843a3bfa15a88252c7292a3260a88b4a27292c54afc2a22d289ca4af92c72ca9a954afd3c24aec03e00882122e28b9a31ba3562e9a6923bf8cda49a918b923828a811a1c6a4040db036918a2349301462d18a2a092d23bc80da4bc80e649b92ba4afa99a26493b94afca823bca5b20c791b94aed2be4a292b94afd0da8b68ef22c296bd49fe5b29de93b149bc182479462318896bd46dca9a859519736b927d188c6226a3518b4b4918a4bc80da4a293de4ff93ee2e98bae2ed8b9a2e2a7e6264a77a436a2da90393bd462e4be036d3122eb8bb62e280da2e98b9a4bc92d23c4918a465a7e636c93aa46d9bd28db93d546dd2f24b480da46291962649a8a2eb8bb62e28ba62e6a7e62c48b52436a2da0a2a30d465d3964ff93ea4f6898a3bca77a36b9196436518b2ca918aa0791a5462c31e4c0445708784553dace262cc88ee3da4ecb08aa22d036cb3e1a589ca2c980da3b2908f0a89a953b2c0da2d392d23b2920e4ff94023b180ea4ee4ecb03692d24bc91b64e7940a3b2926e462908e3c993bd46dc0da4b492f23bb91b647c921a263a87647e51b725292d1036d2d2036939e4e58eee)) (q (ReplayFast.packedGroup 6 0x79953376e89cf64089c91124c4927c184c272c4493125849273f532b2078822259803546ad1aa4ca9cb61319ce14cac4da1309f4546adf3273684ca80244bb10a880d12bc4ae78884b61309c8912bdcfe79084ba7dc449b12b849a4ca849646a532b1269efe1309cad126c4c6132849a72953271479e654c8d69a0c595554c7c36601c81b10a3e84e0a3818e6d952db0d9999a03d41ef12381ed467c73e1d595a543cc07210583650ddc47a11d8b820dd44a746790f107bd2da12984d607b44a771a84a6727531b106a2014c5c0720d9465f23b865d12fd31612f84ca6e753176f184ba6ea530390784be12e9d21380cdda38052fb55b9566a0e955d4bdc07a6788b8688e4e933a492525c74e934948ed25c640f703d82852bdcaf63a489753fecffa0fd84027844ffb7d083ee78a443b0418ffa10e8bea11252f322691694bbc19278252eb23992e70a8a43d4b8e4628f58d854b6c48e7859ede1289cc54b1cb1a3878eba1968dd236ba4226a344b34b192da77e84b271d52db13584a672a52c77409e461289f0918ed2c650d8639194d0ae12c84d677c463b194863a52b52d7838915a66d52d33318ee239346db1e686d94b2cbce018882d4b1d2c650e943651152c74b196aa19396d54b1c63e50d96b530bc0ca30ba7814aed2ba6098ee261852bf3e082cd182c60a29952bb3b99829375c03634a8dd634852b36be8f3629b8a7a54f529f3b7929d13cc4f277d83ad38cc55206c4e2f54b8ed254c45f738b8e328c485f54abcede5a652a794192a656845eb17a94791a9e0621a99fdd4a9c73a1d097d91a9c6a67c1529f2679f8a04a529b3319a554a5c9063365293a5097254a3c67296f528b834a01a1fda05d18bc67218b4be72f98be22804817310881539cc23239c527f0e4863149ec4ee9b083ad0dcc07a0dc454b79e854a7da52736f983e67d849f326b89f149bc55a8dc502740986ad496da663ab9a61335c8ba9314c873518c862498cd5495cc26155a7991adc3da48744e315784e21ada3290f1c43e0f19669493c7ee8a045732568571491c606159a7a50eecc2615a83b948dc4169e64f173c58517145a789414d0523d78151488c42e0dc521f303a5a947cc07654a43cf2f283ce3038c55477c0d20028145408c52240851db5d68dae5d351d713b966946fc08e03451b70c7831a4889571150caf22b582d90e0c096150838146bcfce3d9816d46ac49273c44af46a91ae72784ae72e51af13684b27b551ab7319ede12a9f65467dcde9fc84967bd50f37379f45123c48e12e84ca1259dfd123d0f271f848e72b50f312684be719509312e84ca6cc508f8818f82280508b19496a13eacb7e2e08d253e2c9c6a5a4f073ae8ee26c64eeb3ba994a3b898dd3baceda1b5ced263646cb1b587ad1b1c6ca1b14ecb3b29fb23579fbd3b2cd3e3529fad1b6c2ba1b64ec72c48a828be8bd119ecdae19e4e1b4a58e1a4ab80364ac8b264eba8624a7862a4a44e1b4a98e1a4a380360c7831a4678e764774e1b4a9803638691de3b189aa9fd83164674ec74a48e1a4778b9a2e28ba62ed92ae2eba7e64a992962068316467938a4a7828a30f4e1b00d81921609e090cdca620cd4e033ba8e01262c99a2624d9f012a791252c7be2524c8b2a5a47531dc4ba9744a1735e8a1530fcb0e49e43d312683d12f4ceae8e04b6b01ca599108c4229f04aef7638035294d3a600d495f2bb895d23ac072294413f04f88e92d2c55287a8b929dd4a4f795a27d205ca8e20549cb32c96e1262ca76883494729da1f51acca761ac48df2cc8c3d22bced2912465f2c5a5e5195c656197485308aa71623943fb2ca88510f8c56e7ca43d3144812632242778d3a64a65041fb52694a25279486523885a251400f1c1800e1fa85de07e8475003c00e0ef87060f483c609d83e211d8026006a30208a88ad0f8c77a07e43d300383be1c183690f1c3fa0f19e3e0f483e278443fb23790920fa83fa79f48df7769dd61019de10f1c3c20f383c5068c34292085de9f3847600b81a20c247732d28b022938301177c342006803a04c83090dac36a0d98b8200684810ade37211d82b60c143572f4a76d003c7060038277063a371003de0a1c187be160877a1dc87ea1fba99e11ea37211da32a2e08ba20068032177800e88288dd003c00e09d84be1359c8e732854a710427709d9e827ef854a758427712e9c961489d19003c3ae09d800e7f1852284c400f2f4800e76d9fce75b80660d5427709d9d9d003c52200348df23789ca26283ae77a852279849cb7759e1a1529d2d262c4ca718852272048df7859de61479d3122bc1ba9f181b116bc3c216b8ff23ec8f1e84f8b6a96a47673d88f4d09dc0667b39c9a09d9d3d0eac562833400f0f08bd20039c5e7399cd601985ea096a13e89d8661003c3c2017a6363ea8fba3eba22a3e28f5a3fb85be35b9ff2814800e05140db1d9819298540d73b8872e938403700d80d603686fe008803e92c82cd035c3aa03693ce4bc923a) (ReplayFast.packedGroup 6 0x392c33a42b463b1ef8639384ced63b14c4b2c68c49143ca761434df349ba6cd1aece361ae4c7724992c92b9cbca31d495f2b9895d379c3be70b4dcf3b896f9188ceda1884db72c68e7932eceba44246030938601226c89a3f14a373b48a35312ceda5af4abf3ab9209049c1262af4c2b3bb91152ecc04e2ec4ba34bc81292e5c65a5044b3719095a12ccc31256b4acf32b92810aec2ba32e4aab5999632442963d02dc81e20880b517dc5f63734a272b392d1280c9c6241a22127ae70e13c49c33b98ee26b0437f60f997e0df96f1134ccc613449438878cdd23fe2f692448a700d90f9228c82a81b489b1cb871e6074293064a60508bc22e03782910acc1b286180fa27a8f960ac43b70ed95b1219d702270479f1e7a45520fe65627b47f320a96211c4c85a25fa42d1bcc6f2658872260846f31c5871260446e71249f71152c54a755430f93b879a298830d1aec79a0ae86e5185cb96185461f2898d89185cba234a40c726380c5134c99e36244cf362911e44890828b6916625043f72aa810a21943c70cd87b684c439b2a0929d0cdc39a0cd9ada34098490e6c8a66c143373428cfe61541e32a08ef62c48e261bb87e640d903a410a2da42e90e63958e123588b51040c12e40a86f102dc97600d401f48c8a962c880b6283801d028c0a20409e3a1369c79040c4d21359ced028dd1679484ce820401f48c8b2202d835226b897a2b28eaa9758a960e680a2006914606c801e078828233999aa040428314083f613b41e32c887f607886fa4f2a28e13d855212141e331e8ce62d281ee59a966e3fe9bf670283ea6f0401f2c88a96028914606c801e0e6923202d8c7a0a0835226ba5d62b290d20cd87f61fb861633983c607b861e1ae81e1187e75a8a3a5ed185caca1fb87f697586fa86581e318781e10cdd08a0cd85020fdc9063dd43373399199028c39a9529232510839a02d828297580a20cda72e04580a65c5a1a50cdc0a248c839a02d82820d489ae97581e32c893ca31e8aca3aa8a962718b3e8a38446946971634881e244090d25a796a220f9691028d2320e68b229758a520d489ae25e8aca3aa89c62cf80a20cd93ca8a3844695fa5c604086160fd88fe0ab8bb90cdd2320e680b60a08a962718b3e04591423798db5028d2320e680b60a0835226b897a2b28eaa9758b7e2e08bee34880a20e68bee2df92322c880b631e835226b897a2b28eaa9758a962718b3e97181021fca35e1d786fe18d83365a796a222696a520fccfe6f696ca50f96ae193a0350e6c39a0d489ae9758b2248c92d62a5890625e8aca3aa8b3e971810299087f32e089c667e83f6185c2aa6578f3207b43f712081ed0e6c35226ba5d62c892324b58b7e2e08d222a5890628099b601f80b60a0897a2b28eaa028c116028a5c604099aa07b87ee1bfa5ed02dd23210da0c69758a522f980b60fd844e112a2064a0839a1c1901d0fdc0b648c8b222f983f64a383524f28436831a5d629489ae25e8aca3aa89c62cfa35e9718e2204081ee9568f31040d7465d5975e28a974902dd2322a58b2210d8be61859442831a5d6294835226b8aca2718b3e02d81ae0fd843e04087f23699e0a1fba3051fcd0e230a8df1040ca962c8861651089c62cf8b862e592d6040a6225c58a663dc8da50fdd2322c88436831a5d6294a2064a08706092ce220b640b748c8a962c884362f9861651082820d489ae2718b3e113844a88192924a0a0e236590e207f870602da30609242838f68a962b283522c8a5d6294923221487f22f993ca26b8eaa283828218d86764ec83f665499166538cc620f43f72f98b224f2835225e8aca3aa83f62268b32644489b2a58b22283835225e8aca3aa88a26f6a4de639889a46148a35a499023318c490fdd69e65295c263d98963138e1e2a2875668f428348c8a962c88a0e2b283529758a5221487f22f993ca26b897a3aa81e20a0990e648969e65295c263d88ee2168c4e2a28ffa392428348ca5d62c88aca3aa835226b93ca2f98a9628381e22cd897a0fd99125b298e66408dd2387828233f885a22843f748ca5d62c88aca3aa835226b93ca2f98a9628381e225e83f62ccca2a64943f748ca5d62c88aca3aa835226b93ca2f98a9628381e220d9bda5a48cc680c8cc6a6f41e3654992a078991663f994e5a98cc62a2a03279483ea0fd905d185df2e93f43371fe90d20cd90e218593a520fcc4a5ba9706a7296ba55b8a8a310885a2cc822220f4c4b3119fae70d83ee7944be72c88a9645d8be64b54a2b33f8e1e2c78cc623b8a2a41b915e52a40c72a380c63124b0304f8b01283df2e423a98e28348532e3a54a4b547f321487f25bd53cb2a5a21224192d5475cd0638550af0d0a6c213b925d422e6c247546531949ef642b84a278b4657195949e42298dd4f0cdda8cf4ec35a696a23b096a54ecca9e09e8a054e9cd9637c539b19fa5454e3e7a69e581b1487c3da147a14648750f70248c0e43d4ae32b68ae2050537f6f59f024cfd022))) (q (q (ReplayFast.packedGroup 6 0x76143472e595c5011cce2203400700196c201143333f6941d011c046001878a01180060d18046001833268c82ae696837e91ba2ee8f3870e6929a5e2c58e1e925a2c6772437f6969966539864e1814333011818218182b3525863e624423f29c89bd05cd99a0b3405b139a2fd011c0060ab86966dd87321229cfe7dc817214184628f19a1e7c18bf604883323f78f5a0518046016804a0189dc2709a06e456a94a22f83fa28041737dc817208f9f7205c837e03a82b2619437f3dc9a310c8c95a95842b316b859a6c3423f5949596166960505cdf72001873273f82ae9a488060b6876a1d78b2a0eea3d24e39eb60df81720e5a07e790850226a83c2458970a22896e505cc91a247a06ea52a099001c0060a8a4f605c423732da65d05cc00608f817208d82b20ee818e06e42b381f82a20ac80363a9861a16a9a566b09ae625f9a9a92682e60c845ab3a9a07e16a9f721668f72261984d186cb9e0cf83422ea92a234a879516acd8e68c423700182a205c82360acc79e0ca83b908dc17226d800655a803608f82a20ac8ece0ee82360639fe20b681b21cc80fe01084662b842b305c800600d82a23a985aa73f82da7dc8b2a1cc82b23dc839620445ab05c800626d803608f82e694c82b20c8c87618e83be0439c260c8825e18143233c883210acd56a08f936a66e901e0b39a4a0779166389a50a6964173001823e0a882e655aa9520648306297822a090a25e932896a25d861a05c87364f993ea15782b218982cd05cc00606482a20c1870e761a95208d824208a821655a893608f82e66da9b7226a861a1cd85061d1876622698f22a3a89a7dc85aa21881724d4934e21796c5218d56a4cc932e5ac885f40782ce06c80fa0844173377a40a461900642ca566217886296a8aba05c489b47191c2407a296330a06d1d9d3f62dd474768c936a4db9a22407a296244461b26a9d862988a5e24d9b762bd861a3a59eb625380963e2a2961cca06e1229cfe018811e051876605a47371eca06222687361d1982508fe1aa08fa37a0eec3ba1eda09e2bbcaee34090ad2bbdaee341986908fe1aa55aa3560a88192a539e0a2bb8d0a26a8b7608f993d2ddd3f26b2901e8a58b7681b4d0b064a952297896a2b6a3050eedae66c487b68278d0a618423f1608d02827895a76182fe08f83ba7ad851e7dc473768199a21cd98693f6d076542468f53480ea52f463b18e868e8044cc354490ca5404c836b280ea6c54b776bf882a6a84b676ce96a12acc0ea64247f358c87f2592492b53780ea53b49132289a49181c68680445973298f9e8a28485001c006181859696895ee1cc892a38996569a481de081a50a59045971818006244a5a216549131818006968990a03a9b166c39a021d2812a457a2f694e880e19d999d181c006181a5a256f4607001a5a203999410e5e33a81b80622498f16826400718180060e595bd001c6060018396165c91203a9b0e1cc88061df9f72856891203a986616584365a849136b087328569f72201877e60f859610d96f11cccce6330a099181c6061cc95be2b2a4668a5891281b9422509882a50749139198aca8a5a06e2448ab22dda0992accacaa4d8e7a828491358b95e2641961258c8c4a310865a231cdaea3c473318180e60c489122ac460718188c6581460723185af68c80ea696400700185ae2b2a4662318b6630d86062aa8732591965e4b194292aad02a59347331cc8b1e32e8aaa1849639181d636181963218499052d9c0e60c489139198aca8a5a06e542951620a9531231e4662b2a296231a06e03990ed231e4662b2a29681b9a2a68e882a69447bb2c7a39d1ccccba1c795e5181d91618195e21c795fd181c7321d299b116bc0060e5df72203801e079a4662c9a5962d988c68238c7e0e580ea5a8840a0fc83da7099e422da9eb5001d1462448ce62019f7212287be9a49cfe181850616ba70a2fd8f167c18cda764800632083be3f645af1419cfe7dc848a79084ee017855a1539d8616b9eb5181c80e2019f7233987ba19c860680b9c727ada08e76183da1479671244d1468268912330492b5948cc658a49137dca09a6da9b72856a5c69a4a0fa73f880601e84521c392228238d666b099fe594a73e244892a0a790253c5cce6122a70a2fd9f069cd81223c5a09d451d1462ac51674a69a31451c0e656f51433328cd26b4502b40a9665448cdd23879195445d9c203995d9442c0e650650ef9ea95fd438ce1e29c94625178dd23109195250c90625050af33f984d417c48a417508f1d4a539422e43219e506f689882a68d505f66aa6c2241a1dd410d18640190ed1d1c7461d4995940ed03a5fe8cfe5fb503b3408d0a6484a2b3878e266844a1f2618a2923fca1e23f915d40ad66258d862a5894fd36988cc668e4fc71359fc53dcdac2166983d3ced7f6166993d343c0360648aed323cc8e0248c1214e838a3f48d0d3ccc9c63ce9ee22994ec72fda735373c98637346232c6862132ecb1e32e4e7b39f95c5) (ReplayFast.packedGroup 6 0x7418ea208d8e95128c006124c07e1f883e1117c7a296443734968eda3c1406b0cf911a0cf806a0dc82cd01ac33e10b880e124833e10b841a001807e01aa4be22d845e1f783e1124c33e10b880e124416b05a9eb21479d81124c0060cf841a10ba20611787de30c807e68d9a2601a897a0b381de0f88c362b29a4230e9a4d117dc0273691aa8039ffe7a4804a4088cf6054445b76482cd08dc55a08d442313e849a0eb406b10b80061018b262d6912e2a8a33a935872a01aa07a708888e81a44070f887de2709cda802891e800406b838872a73ea09601aa069100c2a608443ef5b48eda5c843e315f9a550f4c3d270583da6f343d310283d67aa43cf6188ed661b43bb17ea79e61a4397992a2150d6e57e3788e950d5dbd67079bce14285b23fc8fea3c7a1fe258434f0d39c16100a0050d3c40a1019c010cfc09a00142c3153880505ac52214b9d39046ce467db40bb21d8849026d9aa14083ad01fcd6e355a09101dc48a0d9405f09ea6f5016cc2632c895a0ea8c1a8a98d35002dbca3df400773f807e21d800a81b835600188ba01da02a81fa08e0168ac27c181227dc8d7e0d686e69d7a09e01785b63fc8fea0b0a1fe1178b6e2dc8c55017c5121429d867ad84160f8405b002a06e0d58bf273f9e42016848a128a1de7c1405b002a06e001a02a8238bca73f805e01f88ba81f835647c8b2a01d8bf220688766dd9f720fc8d7e2b9a6d63ee8fbe3eba09e3d690c63fb8c9a89381460f38c5616d9d8604681227ad8c06141809a2579f060cf8d2e8648bb9001c00a81b835605a80827dc8ac21249cfe01f8356002a06e2fc816a0208ac27c181227099f720d683fa0ce804a2068876001a07e22da08e0518f563cf83d20348bc2022a0a227fa1f9001c356709816a002a06e020a33a7dc835a73f807e2a68bf20fe833a012881a21d800625e80ba0d38ff6441a08e238805a35f886a3d58c5a87e8f3e27fa5f237da23e024a0121049eb50d6c3be88f434f7099cfe7dc800a81b816a020804a0d5807e21d800602e8ff60168f563cfa5f2024a23e1069eb5016c152051899e046812216d9f06141805905adcfe709804a01f88767909f7212b83ee05a9e420d39cfd02ec04a02e4357002a06e01f9cfe826835622ea02a0e5835a043a2250d6e08e826a07e3589cfe79084d614097a10d5e09a002a06e206807e21d9cfe709804a0d5833a0208c028ce83fa7dc84ca0d69d860eea07e22da08e1028d662ef90f67ad80ae87ea8d604c84fa32b43bb7099cfe01f800a81ba09a0d59f72132835a7618c0202083fa8ce833a012881a21d891e0548f563cfa23a32b83be13ea5f204c808aa35a1f90dfc48a32b435b002a06e300808273f804a01f88768938f563cfa5f60efa2390d5dc26012887679084d67dc83ee0d5816b3ee80bb3d68f46477400b01f9cfe002816a01c9f7216aa09a0ee807e002887605a9cfe7dc85aa826835a233a08e25e80069c29f060df8bc604880ba2438b0e0189b6a6dca24e1448f563d38f1e413a1fe1ad883211785161169eb69de8c928278416309a79a435856a40b86aa818435b7dc9cfe81f8422246806214981522db8bc63d3a08e87f9d0a0d69f0516ac87601a416b0029cfe018807e21d9e422f69f7212b852681f88ce8238ae63ee8f5a05a4527018891a96b815102ec06202e882d108e70a1b943d310282c23cf8c0a03491be8278092761a5b67ad400b73f807e7dc8876709800a01aa09a0188f150d6c1229d4845e7ad85061448c1e106a1ea761406b01884ca249905231d400b73f9f720189e4212b83ee01a99ea3ee800a9e3408f01e82cd01fdcfe7dc807e023a06e881a02a79084ae823805e0d68ae50eec48a953438f04786b602591ad05ae24e0df408f0239cfe018807e7dc8f1673f80627dc9e4212b816a0d6cfba3d6a24e761835a06ba07d0d6c3ba054416b01a8ae60ef83c28239eb62f7a349023c16a81f9cfe82689262f39f72132806201f81ae0549d863d58f4e3d78fb287f8f2a0f48c867c1a09e0d6808e8238d669d59eb61059255023cc16023435b73f9f7282684ca0d69e4105adcfe82689262f39f72132806201f8d7218181528278f564138c76222a08e30597a2140808f10c8c7101fc08e81b85aa7099f72023a06e8819e420fb84ae2069cfe0129b6e6dda09a14083563ee8f5a8938146761811a0489f060b3a2960d0807e2ca81fe43e8295023dcfe7dc9c2699b816a826a07e01280062d389b624d838e9c29f0612481220518f4e87f8f62145a09e2569d86023851205b438f2099cfe709804a7dc9e4212b83ee2f6a13e3ee8f5a3d1814600281220349f0648a8ca6899a08d05ae07e01280062d384ca2f389260548f563d38f5e4138f3e3d88f2a0e38c86823a09e26d89362569d86023811e05a816e141851e1499eb6818842280484020c58d9d186cada7b44607054910e6ae45af1228ce516ad1620b8a59d0eec91e246a09a276a06d0e5c91e249a07e22ea06d0dfc1ae)) (q (ReplayFast.packedGroup 6 0x266885a45f859a17944d792f8b26135816a12b8b32252865a18a899a56995ba9038a964bc44d71ef8bfa92f8b260ab870277182d20778312571834656ba1ae56c95721ac899a16995ba3648a9669c44bb1ef8bfa2c9994a52680e657082a20ca9896376956a196930a4c1835662e86220b4993205de8d605d81b112bc31256c44a3504a1ba52743c30a882d255aa3020f0449341ca2da33e41630588dcd11ec6c22c0445b39a946110fc2421ec43f331fa0390fbd14e55f43d333187b90f0ca02a35833a0d084f50e5da826b7a47e6ac409b06589ae026438b18386090d5c2a238d879a46487722579e090cfc0e657e960257f8e1e0cf434f535950e519953642293390cfd08a04542c32c7990509dca7636b8b1a20f424b9258e1e460a2da04598d108dc92a506416b0c495c5046cb268558a4a2d741172c69dc9026c97225b8a422b68b5d022cb1a36b8a763f04007011800501fe2420e2404701f808a011811620392462014047026811a022807e011927a3cb811609d83f285c409b01f8412026411b045807e0228566201408b045811a022807e05a827689a938d05ac07e0b0808a124411b01f808a011811a3b19279046cc26155833d022c07e022809b2038115022c41e06c407f045807e011808a026811a9b4816a0d3411b128809b022827601f811a49e880614581b9022c04601f83563268396011807e09d83c234583d2026804601f83560f083d22568bf69c2824a02282350f4cec610d843d0f3cbf633643c3326a2650e5d7b634a4357a5d8275075c1d6174416b05a8d8235d9f6105adf5e35ea071046c80e10a81c1022c45a0f0407f011808a3298276045a1720e584e601f8f2e1df87fe3a88e9e2918dea2b7809a079a77e2418355026ce928a683c101fc08a0118276045834202d816a046809a0f3807e161411b2f7811a2de434f0f0834d0e5e5ee1df84790d5cca60d0a37e2dea4c2703409b0fb8099022d27a022811612e8491026df6a3529f61022c08a09d8e620e583d20fb81161ef809a0d5439779e9ed67da9be67d883963528c8d0fbcd5635ea0850d5c3d20d583ed022d27a045808a80b8045026c09a3559f021259cf5046c77e046449312892790d5c5be0d58ff23c784927ac9f02821850a0cb44a30118bf611644939da933d026c09a16e8ff23c79336125937d026c492026849612843ef72e83ee72444a379985227c0423708d9675124de7a7b5853a7da43c30f09e7a9bc9f61108cbea88d4407365a9410fcc526306433f0cfa2a901fc07e09d43ef128a1466e8902273d43b3305895a6d3409f0279135092c24a402416b05a85490e5d2720f683d6705411b04683cd0cfcc2694583b2009a2a634b42f754e8ed655142373b79671046ced23b79865045c1161448ed23b89a59026dcf6724853a729406b02588a9011c046001806a0bd82360269f660fb833e346877e3478d120468dd50cfc2360269f660e58d5e0cf9f610bddf6608d82f602684226d18cb23919f6e8328bfe4f184863e7813a36ea57e3e242f70ee8faa0bd83963578d6a7d89f5e3f285ca106900908dc09a13c823613c809a7d984920bde2aa0e58c163579f61026df660fb81160bd8d5e35a9f627d7a262305809a2fa8c6a10183f217d440710889aa6d343f31578421046cbfe04643ef0ce834213c43c30fb83c20f69e390fbddde0fc9ea90cfcbea203842e3f240470cf8b4601a8006026842201184ae10184d62c9a59630d82da28e8a4604f8afe0fb8e99135c11620382ce20187761da868a0ea8ca9011c00613580463ba45278a983a9135c00601a833e108809a1498116135842e1014527203842a06c8806145c76a0ea45133bd857d135c11635ba00a1f7857e3b49a59124c4f232ca95627a433f01a8006108809a12484ae10183720e582360cf449312484060dc80460e5449332c8c162faa2aa31a8d221578562219849112bcbea3f2449320182f5101cd6e35ea0810fbc55e1b189c90f8cf96866435b22c88ca299433f2cf8b269658a3a74182da2bf89c9092c24a751850a74e424b144932508dc55e201406b01a80060cf82367d98e464af9f6d08ddf6609280467da8d3e08d8371092df667da8d3e0e582373919f6e2ff835aa5041170f88eda3b99b0d022c42e203407f1df83cd01ac0060cf806a01c823601fa5a292f8aca101811501fc23601f824a01f808a0bd83ee0f885924ae845e1a0424b092880d101e4520b3424b0e5a26a6fa42370ce842a203823630d8b2600d824908dc42a022c07e0f884061f789c29d89ffd01ac06a001833e022842201f82361168b8206c82ce2018132156999a121876a671839508dc07e08d84910d3d2525c6423796883ee1a4834d022c236001833e1ef83be108807e0ce880e011841207981b207082ce20182e22caa0be07f855a741a65e11d8ba68a3848a0f3901e05f85be02289b63fc88763cf84a297c9c1a3919c21128dcf61489c9108dc00601f84220dc84a29658b2629181b2) (ReplayFast.packedGroup 6 0xd18dba39e806e9a282120728eaa03081de09b82fa1c2a14a2c986ea1a1842a107826218ca8521c3924e2598f9e13d8cbe393a3c245c859a4199592562898a56342fb1c08ce6135a0461a1841e37b878e18c426f597961e591962e98b8a32191421f040a4be04f831239e824e0d1812a3aa95c20be870a087962258c964a331899a09b421f2c982d292f8dba39e95c2093821e0c989ae00d8e2275e86920fc43272c982d292fa4c639e8dba09383260d3c3b6809432706e869210a8e22a04932a0ea84f50becb26514426306e81aa1e8927d087d1f647b862a47f413f04a8f02093a4be2c981020308eaa2cf82a2046956a5bb8ea6910924e1e68e821a1815e1c282d2077a6f60ef82620ae93ca0d48be63e281aea6b813e33184f68818b6a8388daa0879ab26108d061669f49087c21e602996a31085350aed56a9bda0c601b80360a8a14a08483e2274a6ea06b8b822e4a21e31a9f3d098cb260b4806e077824e1a1a4be0308b3e62582ba4f28f8a04f84f6881a0e236a994a087c21e0938a9209842bb08482ba2748b010aecdba1ca9f4e8139cea9da9ef9098c26a8a78a4d082d53659386026c241d72cf89c62b3847a07b41775718312527414711988f904dc17657f412b04a86fe3be87ee0408eaa1baa73e046994a653801e64c8b4e045915e8bd84ba2ad95c104ac12a1c186fe3be87f63aa86ea04d81d692f801e9008dba5d78cca3939172429993a36682eaa738145075c13604a87061bf8efa1fd87ee04080c23aa86ea934a46e25e951e9008dba0758cca92f810606b8e4e2aa820a75e8a2e230420b45a88ae63f41d7370978e5f088ae389916a045413704a8efa654412b04087ee046801e36e87063aa8b4e1ba81360ba812a098413704087ee046801e92f87061bf8eaa1ba975a33282ea931a6468e7915e4208135046de0a06b811904dccca04d99066a499f6592899a3c9874a6b789ae82b413764495c662f813663e412b3878a762c68dae04591224578c428bd8dc22f48cca3549fc1040c12a04082fa3aa8b4e2fe8f02054a442021417757e960e18a960104ac1023aa8b4e1ba87ee1bf8efa1c1a4be00782ea08282ba04a81d686381750aecb4e0c9989e86382b90c9cb4e91b82bb2aa80ea645412b18d8b4e0c9a18e04a834e77182ba6ec434f50480ea522432736ea4be2d383260d396ee3c6811a78290461ed82b625e815614a997619381f90d3c34e193988603a95a10d3c8f238794922c68116448915e86ca2f62ad868d0c9c6362d3a46e0a182bb0778276098d90603a95b9082d9526528636098949e92f86ea5d68cca6ec81de07081b225e89ae082426392f86ea934828625e89ae07781b2082c15628aa6465d68cca395915e45ca51e4298395075e90291b81770e7990d054d76e8544147553834e546412f4388dc104acaa695c41239988e4d040c2fa04098da92f812e04082fa3aa81222a5a77e04a82a255aa472214817504ac35225ea4be71589c60138b262cf86ea0828cc62c793ca04a82ae1c0847a0ae973e2b3960e69181d61238686516878e33c84b20bc84cd04ac20a0d4897a92f9c562a58b261ba911604a915e42081460398515051da2a1e99a45048e4be04b804e0408b260be8b4e07a8dba09882e60a8a4421a19c120c98fa23d48356171870a809848a0159cea0518152249812281184ea7be426304b8eaa0be810236e81ea92f804e2c98b4e1ba854e0828cc62c78e4e45c90a615282ae1c085c6339a0ea70e90ee098825603a89ee694454b44598de389a4be03995fa1529601153d10a53b454b31088c6045453b154a619149db564249b25144e4be26b8871082da3a03995fd075c7022b389c60ab8b262cf9c5611e8651071c9c6250412f3c081030078eaa1fb87f63be81021ba994a653808a64c410300785261c186fe92f810286aa35685582b607582ea77184a61449739040cdba1ba810223c812e36b808a70498c25d794a20958e26082412f64e95ba62ca3ae63b4103654975a52798be57199363328b1a1d2829e04b9f52040a016701915e16897fe0719e32095a2f631989f28e38e6e96e9889149c6fe1ba8aa691b914a0a1820636e8526625872a4a295c21ce875668345270a182061bf8aa6080914a91b870692f88460ba8dba771a022805a0460eda68e982919e96242bb2c889c62cf80e60ae95a9145d5fa2e895fd144ce868054493331a2da2898491142cdae64144f352e862a53144e7534a1ba50544d73318cca55ea1ba5e944bb68299e603a95f10bec7be3aa8f02033c4ba1ef8bfa92f8b261ba80ce527948a128948626682a20ca96ee3a98356310815e523946a40f947d033c4ba1ef8bfa92f8b261ba84d60a8832a5bb8ea60d5815e1c280ce0be98e662997e663a8cc6261a40e1668d0618742fb0a88b260b481de1ef8bfa05796ee0be84e618a991a30a97f1139d9067fd98850becb265bb803692f8b3e2a592e621483c223982fa06c40cf63e991264980ce5ff86f2)))) (q (q (q (ReplayFast.packedGroup 6 0x6a78c966ba43b3595965a1439641088cc82088999e14399910e7cec20b7439755099a26c5923a376890a6bf83de400437361983ba99642df2d99561005c6fa0d38016033c4621d88f9a0b7a3fe01e84ed005c01600ce356a0d8371005c6fa033875e0058efe20140171be80ce1d7867638d93c65168032173a69292c801601b90790dcc34e1a2433f0d386fa4f1a6928508b86764833d033c34e1a2a8f62ca8ad62b4a69207786fa15e834e18da5da089827209e827e07da3fe07081b211a897a0e5a22e8b8817e02c8a6637280ce626997648b40cf0338ec25a8a62e5a540cf0dc80ce3ad839e39e964a58c8c3e588439f3ad8e1e2c48756088917a29b9859033daae5999b0a6b580ce6bd43974f1a86e26da8b205f43732c48ed6376a62e8cf8c4e63b42bf2a099763118b528ac8e05088c222410a38d00cc03a009801a00c82bd0d5cb2a944434fa5181e50d1c8365a8847265242bf3ff82bd0cfc4ee140846e3364337508941e0c9c9969c9430334e9fa50bfdc7206c42fb3b78ed665242c72918de252c411b0468a124a7412b28f81290b0c986489415f1068421054c15e05442bb15883b1016c56e01640bf09180bd0a5c08a200428f117a4e909dc08a0b3426f1de828d098cb224f2425b0f990f5092ceb24b8423f3ac8a1d069c67e10e419b069803606642379b085c266a421b3b784d1011ceaa01141370c68135082d3029078fc673441e34058f4105de19a10f9e0904dc31e505412f1908dda1c5859a078411b2c78f69040cc9a943400f43a800d033c22208f40c71ea8d1e0698a59022c08a0408b4e0338706975887a36e8ce603183ae47683ee771a135031c0ce1c18ce6022a5d636e81021bf86ea04681ca334812e05d8c3684d8ed221ea5d6919a5a20318e2e50b94d2542823654940c784d8ed297581ca34c887a919813683a87f208299f638980c5082c82a63e4177334a13634c887a975a4669688c366e49b96072820a05d942a533950608d952105dc13605da0e9082d64667c9ada389829e23b8e5905dc82a63d41373e98cd6773412f21ea5d6919a5a22d3872a39e8c3604f98be389812e54c80c7975a4666a48c366b7829e34c897a9658a4a291821a1b7985a1df8ea22ec8cf218b88de5c49056031412f0a789ba649812e63e411b033870602281029758ce636e9912975811a6438ccaa09412b28e82969569559046d90636b9911033c0ce05d80ce046a4be04a81361b580e504ac0ce040811a30da4be36ea5a20228eda86e8e7a2e5a0561a19fd21f2a0d21e895b256d820a5708c2a56140cf046810234ca596292a19a06ba5a2022a2a236e8eea04a80ce0224177040a5a205d98dd04dc136582412b07a8129082d5ae6318312521413f3b480e904bc2363da41233ac83d1022c122022a611048c1021ba808a34c897a2b28c3692f81221c1995204b99066c09ade38790fe04f412f644994a63e89e664941236549912637994a32e9925022c12298781022b28dba9658a4a1c1a5a22d386ea30d82ea04b808a900975e450a13504bd90603aa55284d8e7e21f83c5022caca36e81ca022827636ba1360968a7e04b412387581022b28122040a5a22d3824a645820a03aa4be40a424b36e81222c9810296886ea92f80e60cf88f22e58e7e970913a8bda7da56982ae17183b683c41230a88b26040a59629282fe0b481de0638c362a88a9617186ea36e824a645a1d61eda40283ca13a74983362498121092c24a3af8371092c2a2040a59629283021c38a961ba824a0a88b26040a59629282fe0b481de0638c360c0870e2a88a961ba8262184833664c98ee3859919098e0a6641423723b897e24b42173338e09075c256227413f2c78e1e8e78e5233491d904ae48e054a055046caca040c10204a813e0758bd692f94da5378eaa2d3823653b811a5bb870e538885a0858ea653a91d651b42175bb94e23aa94f23748f9253a41d704f812a3aa821e04f812a56a812a040826e0d4a4be7158c8a0b182622c993ca075870a077897a2f9824e2a5a77e04f98da0308b3e046a4420f0924e0548686085a9ae3f48cc6685881668b426f04a813e09898da92f824e2c981022cf81360a8811a5bba4423a081521a182ba0b4426304a8f01075c13e2c9812a1c081d65cf421f03998dd072cb1a0b0416b26ba0d504fc13e04a8bfa128812a3c08bfa040813e05aa4be2c98b3e0a8811a5bba4424938e821a1815e0b482ba4f28be6a6b8cc6522416b2fe949904fc312093a4be2c981020308eaa1ba813e0d181ca2a59c560d48a0625e81de08795b22c78cc61248f7a05a8a92098a43a6b8426336aa0e256b95b286b95b62098b1e371421f04f831257041cb04f816a92f821e040824e914a6f604a8f0204f83120d18dba39e806e9a28212072a4c6098834e26b8b562748b262cf86861078dee18c8a663a085122e4a6e9098c102093813e0c4834636e8e7a92fa4c60d3a4862918a4292f821e040824e914a6f604a8f0204f8312) (ReplayFast.packedGroup 6 0x5d483732c9808a74143035d4826a36b834e0eb8dc20c099165e3867a90c94750c0d73a1c786ee0c0434f5d4834e5cf82c2013845a17c8b06370826a86e862a55e435b022a4f50d3d7520eb887a5d6957203a974508fc23e33f8e3a5d34303184826b5d3826a0c0433755a901d0c0d74e0eb801e039957109acb2209a42f7022a9190b0cb2609ac08a8c141cf0738221089c2267e79fae3509fb1089c2263588d4e7ef42270c09fa1088e80e3568d7284541cf3548d7e84041c73558d6e84541ab1369fc5040cb4607189062bf8102337405f2faa1cd005c706005805e1fe878220382a284b417f2a1a38502cc9860b08cfe4478d85029c196229405f029805e99f80b2005880e0178eaa9a48206077994264498fa92b993502cc0161fe880e3bf8e8a1df87762d182f69a4822602c817e914a14a0d640b300587fa1df80b22038e8a1dd8b4615ea692271a0be06a417f150a4529af834d017c05e029c0169a4857a2038efa2948b260b68afa2bf80a6073a4be00782f61fe821201e806e97182fe662844d029cb262a9a346295405f09a80161fe880e3bf8e8a3a3877e1dd8b460bda69215e85420178b2a0b8a0be07f82da06a80a608881b207089b6062924a05f42232be8e22207a73200d40a771c82fe8ff81ba9bd848626d80a623d41ab07f8a9a66ba77e892a8d6369a31606c405f017826a15080161fe880e3bf8e8a1df87762d182f63aaa6921ef8f36914a14a64ba6be0d3835a2ab990629990b626788563df90de90581aa030a3ba63b41ab06c81c225581a9017c26a15080161fe880e3bf8e8a1df87762d182f69a481de3aa87be275a452852a6be0d3835a088805e39e8b1a3668c5e44f90da56f83368d4a14e573422300587fa2038efe1dd877e09a89d69a482f62d18e8a150a4529af834e852835a005880e3aa8ab29a481de36690963e389d60c5a47a25e81ba055822297e94790d6c10e20e434f71c82fe06e835a9bd426b005880e0bd87fa3bf87769a4820609a992e0898e8e2c4834e5918e7a5748e0256b434f9a4820607d801633aa5da1fe857a2038eaa1ef98ee0dc82066a281f615e9c720bf990606e80c28e680ea42d8f7e26789b628b90de2d0a4168cd426b9a482060899a8a00587fa2038efe1dd82f60778eaa1ef8dae3668c5e44f90da0d3826a04181c225ea38656f426b555805e09a89310d3e6920819a8a07d801633aa5da1fe857a2038eaa0d383730418792070817e26d434f71c81ba25ea3862ac42f700599c60f242dfa45a47d048c12223f929d0afc99e9de42730be82dd00cc032650426b568864a5714247022880d07ecdd236ba0aa925405f42d962d00ccab256f40171c18016060a3564ada48d005c01600c86725a881fa00c867219d87062c99fda9a4801e92f857a0b6a3ee9148c7a864805e01e81b207084ee14e90d107ec01607ea67a65041fb00c8676527801707ea692077870615e803219c86760058b4e0078b2692fa14a8fba4520b68c7a864805e2bf807a0bf81b2070a9e213b880698685523aa90d223580ea4be41fb07e803219ca6da4c881fa9a481de1c180321508672005863609c8b2a0b8a0be0b6a3fe2ba8afe091a5c609a95c20c5993d09acc4609a424707f8672889a98e76490be4bda1662e0824629184861db83a109aca9232f85961db88063bfa50e33c83aa06c81ba030897a36191324498f8642ea3fa09a427f0c598b509cc1fa9a481de1ef827209ed0b6643427309c95be56e95b2267a47909cc31604f990907ee69200c867219d870609c801e2c9a4be852a4520b6805e2bf81b2070a9e2055a61a065897a07e427300c867219d827a09c943109eced20bd42739a481de1c1857a00c867219d801618d82720b8a3fe5269412311947e2ca82da2bf8aea82f854246994962a08b1276694a21dd8dee94384260ea89ca52181b234789a28d480c2397948d09cc67618d949a5248dae09c8d9900cc43600c868909ccc5e44f893100cc706a46867e1c1801618d82be9a4a5da0898e4a07781f609ea3fe31e83460bf81b204c859e00c98be5a8827e62640330d18c7a09c9892625988e013a83a00c4273392833e3768272765804e2948c661c6a3f6941980214397f10cfceaa96882df9b6994109cd8b209c95a601398c21d5850d0afc67e1c1801618d8b120bea692976822639281f609ea3fe31e83460bf81b20708132167897a0b7989659f82be62642df4f098be5a8827f4c4a3f61c697fd09cd9fe680995a67b8ed20de422353384f252f41d350c867659f40ff7f986a27c440cf3138dfd02cc0fe06c81c226aa7d1005e922005403363f994e645862a654401700c834e1be80ce00582ae0d386fa9a4a8f602c875e19da3b23e6880607485fe11b8eaa89b82de01b807a140a26643440b30d380161be833e0e7a8f62ca8ad62b4a692077857a18d868a093a5da08981f609c827a09fa3fe06ca22e11a804205f80b2299a6528ec870e0ec83720e582223878eae6679ac6)) (q (ReplayFast.packedGroup 6 0x2928b2a2e98bae0d5a326390a5e9004c0123b58ed24fa93ae00240130028ba62eb8bb62e68b8a4ff93ae9f9400b00d800a30da812002801223493a9004c0121ef8f02002808a2eb8b8a36c8036665802200b93964e78cc647a926682586ee4d0402f00280121ef8f020089266004800a022881a00e86ee00b8cc68daa06620a93dd00bc00a0228bae2e28db220693da00ba1bd00ed3564d6862a4d240232e2800a00d9996004808a2eb8db202d93be4ee9382310a08a1bb92664d140132e98b8a008803a00580ce00b8cde332803e0048ed20d3401300280365bb801100fc00a3be8a5100ec0224a19375008c00a294803a008800a2eb8b8a36c8ba64d88cda0058efa49aa13500ec0224ef8ed24ee4023002808a2eb8b8a36c8ba6336803a00f802200580ce49aa09674784c27f0403f2e28ba6336800a022803620889a685d932a158816900ec00a00e88d2008403b2e28ba6336800a0228bae36c803a00580ce49a847e8259f2212a9d1d008d3764d9935e18a9371002c02200293764d98dae4d8a2622eb8b8a36c8ba63368f128cb9371002c00a386803e2c480228988bae2e28db200d881a2e98cda3c481124ff93da00b93ba2a0a1ba83ca1362458b5248390de031811642e94022af91c9044c0223c48b8a2e98cda0028e1a8988bae36c8036208828a7f4a136359a12aa1e93a902dc50a4ef400b1418ba62e680b63498cf20088f122e28cda00f81be2a08b128988bae36c8036206a1ba00293da00b93ba483a0f284d89162d4a112436895a8b6830e3129355002e1ba2a08036166831e00291fa39d91b9002c00a08640b702d932a0088f122e28ba633681be8988bae36c80362e6819226a8c6a04480e68718dae48041bf00f802289880362068ba62e293de4ef8cda3c493fe9168cc683b882a26a939d00fc02289893d64fb803620882d64eda31a4e4862a4fa40230058ba62e28cde0c080223bf926a0d3402f48693fd008c01600e80222e98b8a3378bae00d803e00b81be11fa7ce34793c651685d50decdfa7f0434f2eb8b8a36c828a84d43032eb8b8a2e98bb62e6a7e60c08ed64ff43032e68bb62eb8b8a2e9a7e64fa42ef0b582ee0398dbd0bbd1ce48442d74fb92c248142c70b187d21f6a0090b1df661f39f4506fc01603380222e2a20a07b419b66a80cd05ac49a13e80cd049c7d60114117008803e2ed819a94c40fb0bc8125036c4fe12780cf033816a2d383ae5d7925e49880da5d6973e0458fb6512a4421e0a42a5cd92ea06f8dda1938b1247680fa6e181c1045c18255c80da5cf80ce5d78b4649783ae0b586ea1bf973a045974e2718b2a081a90a2a7a3b60b189de4e684465cd80f659a91021ce87f61fa8de5045ce2605a8b125d683ae26e8dae045915e45ca57643990a69dea27224097450b5d75a497816a08f974e5d1975626790a909ac0a606c423f0b889dd033d75a08f816a2c480da5cf80ce1bfa1aa5ce972a288974625e89829b89749033c0ce5d380da5cfa0be2ca8e620a8956a86a82d6343925ea35423f05a8b4e3ed80da5cf80ce5d3923a8ed823e5d880da5cf80ce5d382064e283ae4e6966a879925e081939aa428a9e2ca90c227792de28182e21fd87ea92e9c5108fc0ce5d380da5cf8f4a55c40db46d8169033c16a033973e036831e51241fb18487ce14340db0609572033973e0c68169033c0ce5d080da39c81fa05a831651241fb036a35655c40db27583ae08f86fe5cd80da435a2f68e3a53a1c387fa07e81e606f9581036c3ae05a826a0c5a77a08f8a6e0bb8f7e264957a036979d0bbc16a0eb957e5e880da0c0426b08f80ce09a834e0eb816a9de8a6e3df89925e486fe27582ee5e7434f1bf816a29b89d60eb97960bb97a20c0e99a5eb42ef97683f509ac3ae05aa77a515899e517423f5d59736033816a29b8b0a0eb8dde08f9776387826a55d87560c5917a513897a04281c109ac23e377816a29b8b0a0eba1aa426917a267977908fcdde05a8a6e2c283ae1cfa6862679745033c0ce05a8b0a0eb97568d490de42e8dd228d41fb37490d643690de8bda2da42e82ee18d9a8d033c16a29b8b0a0eb8e1e03395820a8a30a86a97725cc8dde1d4917a24e897a9b897b1033c0ce9a78169033c26a0d380ce0c0816a29b83ae5ca823e1d681de07e939a9bf434f09a89d605a83ae18d86764768c3e5e9850e1d59769033c26a38a80ce0c0c9d605a83ae5e991da30f40cf05a8a6e0eb823e36b81de30f939a5de80ce59a42ef387a4966e3811509ac18205a83ae55e8c3e36b958108fcdae3748a6e2c289ba2cba48a829894691e82ee220909505ac16a5d48dc229c8a8a2a3974e0bd946105ad7520c0973e370834e2c983ae007974e0b0816a08f83ee36b80ea31097aa37fa83a454977908fd752370958255e826a18a957d05ad7520c0973e37088760d3808a0eb97d600783ee5e98ce68a5974e2668cc608f882a05a97b10c0c37a0c087be5d48bfa33b437b0c095820b097510c0c302) (ReplayFast.packedGroup 6 0x3bdfae7d884da730401b00680cb00580ce66a80670058ce5006c3be00592da01940139768365003e4821e285d61ae40030a2801603380b677180660ba808a1ba800e36a8fd69aea6ae10d8072000858e0a18252525948a51a81b23938196055915e45c948e42090e60568a1a3df40030059dc632b808a1ba9f467f19f9676b9bfa1fb82560a19f7e522949600486fe7eb947e0e68001003c2ea019801602d9dc632b87be00687f61fb800e7d19f7e7e59fc20049fae37e800243c93167a083be30385ee199900e88a83820e19d6214c85467b7a75a7ef40031ef9bfa10388920978002078866d004dcc60058cae7e580627d187be446931a8faa2026fe9e8209483be02485ee03281e2198400f0ba806602d801a1fd801203b800e44680f9003c0160338496168858e1fd9dc632ba0328379f1a05f800d03ec01602d9dc601982ea02286ea4c6a3ea88081a6094949652286fea5c947e4ac929d03bc01a1fd80167718cae7439d1e745911a8fa9c5a0948286278a972524401302d801603385a20ba806600687ee1fd9dc632b808a30c8d7e354801212980ee7479d027449d1a72b8dfa0469c4a03e9c9643c81b103ecc0e03e411b25681ae26d811a6ea40ef00580ce0ba806602d801a1fd9dc600484a63548d7e30c858e1fb8cae0228496993a8ba7c59f1e03b895a06b89b66f7811ba01825e52740ef002812a75281b20bc90f201c85760c29585004c0b63548c3200580ce16382ea019801a1fd9dc60d2808a03b80127cfa9ae9d681b24c79d7643c810e0469e9d03bc4521fb80160339dc602286ea7409d1a1378cb29d68fe63f886be712830641f916e0bc95be56c8b1203b401302d8d5235f801603385a216382ea019801a7718cae022800e05fa0d6839a75a06c931e76290f2043811a7b0400f5fa968e022990a1fb812a003801256c8316522417f00580ce163892224382ee00580ce16387ee00580ce04a86ea1bf800e0dd836a0048342099a4a24a7915e284a575046c9b624d838d006c0160339dc67f19d221259f260059fc60468a168478bea446931a8faa2028829c3e7b39dd210d801a1768256812880a0a19fee92d876e17a411b00584e29d6880a10d931d03be2e639540670a2827a0a580b60ba801603381ee08287ee022800e00c817e00580ce07b820a1fb800e1bf812a1ba806656995b2860929e56b8a6e43095b9019c0160338b1205f86fe07b84521ba806662a829e389a4a2457917240690e61aba3521ce98e639c9885019c17e00580ce1bf8b120c381ee77186ea01980ee95783020b598a503bc1de080820607d98b292b98a604280ee00e81b1019c00a093801603381ee114812a1ef829e389a4a2860929e046915e29a8a6e2a0901a08b86ae1ce866a4048f6e019821a081a2e2646a2de63b406701981f1003c6fe00582a2782a35617781be0b2800d05fc6fe00580ce08287ee07b808a05f81a209b95a609f947d09bc01677187ee7df86fe022826e0bb874256f426f771834609941a300582b609b81a10d1c3160bc874a1ce9d62528947a37b8df1099c6ea56c9412099929d05fc6fe00580ce08287ee163817e0d0c08a0d1430f1bf8016033820a1fb9dc614981ee0229e1616385a20c383420d1d47e62d97de0c58f1a569434300580ce7719e1607b852608287ee16385a20c3817f05f82ef1fb808a5fd8f1a00c417f1688b129289172439a35205f98e65a3948a043825e12f417f1ba899e4a7817e0bb430f79181826cd80161bfa1e204a8302080927607da55a029801274c82f2555430300580ce1bf808a957939a5a2969a5a3a1825a042ef2a0949d0b5c3ea901427b0ba80b60a580160339dc609e99567d1429700580ce0ba87f6082828b022827109ec016033808a78b827a10d9e1616892ad09ede2e1fd9e5d086d15671341bf878926e8a4877104ac12a4b381be0868279035c59a1cb9032035427b0c691e1086c1be060831e46841bf4bf81be013821a46883120b091e1086c12a4b341bf04a92ce4bf81be0b0812a478a52e4c341bf04a92fe0b092164de8312474a5a23aa80e6501412b2ea8b8e0058cde00580ce0d0833a07b41179b080cd041c01603383420cea6c102dc10657080b60b0993d041c10665380b6652990e3ab80e9041c0b664f81060b095c1041d94a0418eea039410702d993e02280160338efa007a46664c98f6643882a04182963398dba1ca8436334a0ea0d18c7a21380a1041c0b664f8efa91998f60079932643882a005994a022876a1df87769728b26013a5968a5a51aa40812a7bb40c72df9ed902dc0c6636810602d411398e80cd041c0c663681820c695c1031c2fa1ef8b4e09e994902dc31e526403f0c7941100ec00a0d0a5dd00dce0e05a402f640992622195b5008c7020334013002939a04181f6080a251002c022004800a00d881a4e2a77e4eb8a4aa5482ed008c02e004800a4eb80220b5402f002881a4e291a6002a77e292831600da9524794023002a77e))) (q (q (ReplayFast.packedGroup 6 0x7c0020494013007946a00497e20609586074831a5fd41d3007946a04a800208f97f2934804e92f80b65fa89ae60097e65fb903a38e401f07497f607c97e200797f20268efa5fa8b1691997e620a8a7a0058c3602d89525ff82165fb41f307497f60b0831256141d3074831e5f841d307495861608002060a35694687f9074c316004946906fc7d236240e78e880e5015c056096419f25f865d063c51e0e340cf06780cd05ee6c2072414720a8145056d9aa074414f04a82a2053a14a056417707c81d101acbbe01a40d30cb8fce3d1809222480d1051c97e836412f34b828d039c0e63568d7284c40e78428d46843403f00f8db9035c9f636e400b3fe800a0ff9e0500fc2061a4402337b8631002c40a3fe4003002808a650800a022802256f800286e98d5008c28a022800a00098d606082a21ba80b600f802262d80e65fd8f3a1c5812e0ca81461f980d640d412f022800a00098d60398f3a5fd803e00880b66518f0a05d8d0206487b67f340e7022800a00098d600f802262d80b63a98f1aa1399461c3989294e9182035e2da903990900fc0b6022800a00098d606086ea06f878a91381465fd80d60039945002c17a1bf817a04b80e600f878a1ba987e0088b12002870e1e698e22b1a53a460a2da8ea80b5002c17a039803e04b802204a800a634818e003c00e464418f05e812e039803e008878a6388ac608940e705e812e1bf98de3b580e505ec00204b98a204b98de2a086ea02d929e632412f0a7818204b831e527412f0a7818e05e81820c7947e528a4423a9947a51a812e02d418f05e82b200f818200882421e2a51a0c7a44e1e2818251e946a5288722162879a7cd417b3bc818e00882b200f878a2c481790accef20e9418f0c7818e060829d063cdd23bc8a821ef947e039871e933803e46390e60ac818e06e897a96c94890acce621ef817651a81920ac948d090c7be196829e0a881820548242910a9521e794a2523946a37482b331494890a7c31a00f423329b8a86524400f1e6800d089c6fe61f8b0a1baa44e5f8908e460a2da8e78cd2632417b0c781821ba947a1c991828b68a7e8e7400f3c6a61608b800d00fc002022817a08c81be1ba95be56a95c600f82260a595ca3c4a2a50a5cb12374a2ae1f1a44508cc022569817a00f823202295be04a86ea49095ba29b80b64a795b100fc00256a808a00f95bd088e47a571417b02295be56c8b0e1ba817a00595aa00895a63b9831e5048222436a2da412822736aa90a39e422302295be00595aa3b9812a0c995ae43095ba0af80b505ec00256c8cd256a95a202295be1ba95c63bc8b3606f817a36d82ae9c495b905eced605e831e128400f064800d073c2260738d66088425b2f18892096414702282b263540cf05180cd08dc48a08d410312281010a1c81203342830bf80cd005c0160334173122817109fc48a2b3427b122931509bc48a0dd4267122926d094c48a666424f122a371092e8f6033411704580cd08ec48a9ed422f122a759086c48a9ae420b122a1e507cc35e03341ef122836d078c48a11d41d71228481074c50203341cb13b80cd06fc48a1c241a741782820334047011a011003c61600341a31e8a3dd066cbfa3c44197011a099002c00a4ba417f0028335056c00a0f8411b0028e21045c00aa2f4107002823903dc00a40740b3002a541028c00a86440430028041026c01200580ce022801e92fa29602d8036026990602c951a6b58c423398cca36b80f66ad89ae04181e6028a4d6841a09683a9fc222384b670ea7b679640a300580ce83da11a0288e3e9aea681041c0160338c7aa6a96fd03dc09a02c9ad6007990636b80b63b480160338cca33982c258d8b3a00d8c42004951a26ea4be022885a21b845661199861dba25631e8dba84640b300d801e02680b664180160338cca0728eb26448e1e3748daea338a35026c03602d809a18a808a02d803600580ce333809a037905a20a899a007a4be8a5801202c954e03d9af626b8ce683540f720a8a7226680160338cce075865d02cc08a03790863c9882a26680160338cce02c40df31782dd02cc01e022a4be8a580163398c22835409b007993602d80360b0801e2d3809a04f964d026cc4226680160338cce0b0801e2d38dd23af80ea387824a02c8cf2340963a026959100de4be63982c292f95ae02d8b4e04fa4be63e4013004867e037401300d80125a84037004824e00580ce037863604a81d25a7803603d8cca5a58db60d89ff503dc00208f40df00580de07d820200080f6339801604580cd03dc0021fe880e08b8aa600980de080811a0058efe1df847605a8016033a54e08d40df002828603780f6056808a041a49d056c2ce4e680123a48301046c2ae0d686fe0f2411766a816a4b6803a1e440fb7eb837a7d140370be833d006c01605c401300083be0058012a2a83be00480168808199004c3be005801200d801a0ef80166d790d22d281b100dc3be0058036045401b0ef80164b68019) (ReplayFast.packedGroup 6 0xcc8e623c08aca080820658895de584a86658642270b08123080804604882021bb99dd048c20201198f26a999de1c7812269d421b0c68201081c312080c01663141fb0808215076c31a0819621011d8f20c681fa076822aa54804507ed8f20c6831e46c941e05f81fa53f42130c798f1081c31e1e2950a65e92aa0a48dde69d983a31481e5011c04656b41db47b81fa586831e06e941d011c20663c8046081818208281daa278e11082c31e54340470608206011a44265c831e5294047178864208282121bb80161a18f120114213675831e52e420b005879a1a1811d081c2c256b41e70799a7e08182c258542070059a1a0799a7e2fe831253e41e700582066739a1a3b981e658593866a0817e1e29a7a65b86420159ff5081c0166868ee607996166a08a820059386686817e69e9a6e3128daea19916a6a190ba9109e5665b41e7005831a68641e302c8215073cade2bf8095044c0a673440030008111026c00202641cb00082e1011c002011411b000811905dc00205d41c70009fd9037c00203741bb000823d05fc00205f41a70008619065c00208d418f000828505cc0020a0416f0009d0505ac0021a9416700086d9057c002150415b000a29504ec0027fe411f0009f5503dc00203d4103000a2f1036c0027d640d30009f69032c00282140c700080d9030c0026cf409700082d9024c0027d8408f0009f5d022c00272e407f00086e101dc0021b440730009b41006c0027dc40170008016032801a023878601d406703e8089001c0020014063000a919017c01a3c0405b0008169015c002a45404b000815a0009f660179eae01283d60f69c1a446a081012c0027d9805a824804a356820681d806275e8055018c432015404b000804a75f805a824a78688a8fea3049f6614b90ce16e8062019807205c9c1901cc0027d9804a75f805a8248c1205b90cd019c04a08e81b1018c0027d9805a8248c120129d7e43381a6000804a75f805a8249f6614b9cf230490ce082a06601880d209e9c19017c00201680b60578205016c002074805a7ab816a309855685f92362d8405b000815a01281b2446800205a800282080020169c1a7d9804a75f86b63f38f66147809673c81ba056811e063807205989360bca05a15787b60318e8e065a09a2b289b201981021f88d7a04e405b030805706c804b0009f6601781ae706816a015804a0c882ba15c822e256a17e301a0828169eae10287ca024851a01f404b000805e06b9c1a73c804a0569f6682480b60818bea0579eae016825e095a00a4629dbd016c3d6024852230b4057000805e05a815a06b9c1a7d981968268aca8cea066015a09235580b5015c00282682ba016a0827ab8d7a015405f0178116071405f000a07602d81e68209f66356a09292f805e05641c70008d32065413b04e9a4d069c246820417310a82c505bc00282080560dfa06504ed06e81941170068f11043c002023400b00281c903ececa35e81c5022c08a849a11e3519fb903bc13a069408b2859fc634e8d667f3406b01a808a2fe8b26023809b0b384020b6406b0408099019c9b2212401b01a8002019801a056406b05c8002019806a10a815901ac3be05c8212000806600587be1fe80ca08e84160788506156855e0a2810e045801605c823a01987be00091aa08980ee03e82ce086806a37e9cce1369f6d01ac24a1369c4201a9c8d03ec002005817208e80661ef822603b9d627a080968819f962f188aa0a380f9045c1ce08980ee0459cc67589e827ef811e025a7863f38f6605b893626d411734e9f6a1368115092de7a755806a7d9422708984ca1319cee7249c46359921d089c22613082067aba0824879d7d089dc4a7259d1a7458d5248741e30328016084826e000801608481e20f240cb00080c905cc002019815a0898172005422710d8225091cbea0964227084800200587fa0a281b20f28265084c0020198169081df668208d5282441e73588d7e7d941db09f80b5044e1d20b6405301481123598d4682d4113044a0b1072dc0a6f89bbd069c1da121411734e9cc9044cd5283041033be81e5035c0a20b440a702984ca130800282640a774884c60009cfd00fc12a035803e081868636e820e07f87a227e80020298112086810205641130e487a237b8112045911218c40e70399fc67f38d427ea41070418631009cb260228b3e09282da2bc8afe046808e0228b260b682a609d8bfa0098211046c1ca1658159009cb2286d82e204a80f6009826200a94420bd8a9689ba4b2069816a2839292046826a89641d72e081d5081c20636e41e709180160a58226079825209d4297019808a05641fb07e8dae1f08295027caf202780a10a7c9c68ce414305080410a3c21a0b3417b00081790a2cefa02641e32c9835a74182aa078427f09f898e268991d09fd8f226498e9096c08e07b424301b80a101ecbf601e81ed089c27e00541730008171085c0020b341f300492a6569874e61e41d30008159049d4960c495bd)) (q (ReplayFast.packedGroup 6 0x45805e2d380e200b81220c48085009cbfe273a57e8a3a51a00981a2418812d018c062049404703180b2011807e025809102cc0b201140af2c980fd013c04e02d404b01280b502ac13e02d40a703e80b5027c62a02d409b90380b5025cd7202d408326680b501fcd7e02d407b16680b501dc1da02d406704a800a085835a0709c2a09040531a5809900ec696046402f1a5853e00c402b0278095008c00200a813a053802205e8e3200b40230608b260718002008816e85a817900bc442002402b0088bf202e81ca054402300081d1007cdee9464003300808202e8002053a02a070400300e8272008a70a0ce808230083fa8ce802a02e81028899dba4a58ca23278052000801e03480f202f85d601f800e032802e019401f0288141000c05276e80f604080d203c80aa007827205b809600080ca2ba82a23cc8192019c11601d405300a814601e403b8ce8c0202080ba0294023300808202ea33a029a226016814a0ce808230083fa8ce802a02e81020a78272035803a061818a03480aa02b8022044814e0459b4e03980b5008c05a04c800e11280b6019816e02580522d180ee0e28021035c14a06c406702d80de019402b00a81fe035414b8ce8c0202080ba889833a051c0f203d40671ed806503fc16e032406f01b809d01dc16a03f8075048c6ee04840ff03f869e1a69ee9014c02e07c8d2e014413701980b5038d45a032407701d80cb052817203240a70298351032c13605180e262d82c203240e3038813700395a606f98b60c68149038c00e04d404301b80e201041730c4800e569409f2ba809d04be2a604b40ef1b380ed054c876210401f238801d053c8b6007413b22e801d044cc6200741032a6801d034c86a00740cb139814502cc0b270c40a726c801d006c11202981aa00640c7236801e03180d20329bf1034c88a2259bed031c8da0079f9e6fd888e7e440b383f8892836400f003833a085814e02ca442946800e08582a20258b2a0ce80b2053a4420d68272045815204e8171003c0d20538ea60038102063400f00385ae09380c5034c196069a19a297896a03481b1065c2a20d6909e002414f0a8835a0378005034c2a20258b2a085806e06b814d01fc2ae01f409370d888e837404b0248049032df8e2249f9d006c0a6006409302480d235980c9018c06236e400b0028183045800505ccdba060a055055c1d22fb81e5026c1d2703817901ec12a09a400b06581d20028b2606f821601b809a079400b0d6807a0ab8196085817207981960748bde06f8126067811e0028155026cbee2fc8099065c2160438f8288e810e06f8b26300809b838809901ec2ae0aa8216065810e01e81ee0758059024cd4634e8091079c1d23dd817903cc0f200741e32a8801d00fc56205e4017005803d06fc0162fe40870058085067c016195419b0058199054c016054419300586c9060c01607a417f005a7b9059c01663241630059a45056c01669441570059685052c016628414700594b5049c0161a441230059481042c01663740df0058f0d015c016580403300595a900bc0161eb4007015800600b831a0c795b2060948900bc00600b9909001c02e015812a0378006018817e049400700b80de09c8032037802e64b810a647805609c80b6048a95206490a2297912a069896a25d897a33c800633181bd037c10a00b805609c80b60c6831e267814a051a77a4368c5e0378182048948d037c0b6267814a051a77a436941256d81fa0fd80de007414b04a806205f9411051d5ba0609491042c0b624d802e015812a0528216055818206e81fa07d95be64b8146042826a0588011055c0b6261893600b805609c94960c495be33180061f486ee62d810291399462bba84a3878e65052c0560c7831a00b80b6261814a0a882ae14f8005052c21607780962ca814a060822256e414b527a47a5244057005802e09c80b604a98d601595aa05f818263298d208c8f7e4368c5e08581de07aa489051c27200789b60568145048c1a6085a31a077a47e0074057005802e09c821d00bc0162b2a466007802e634801663780b618a98c900be4660078d322b28b4e02d82c226b802e048814a015804d052c0b656e888664d412302d991225295b1013c19e24f8d3a1c4402f00b80b5011c8da007402701683ce05e401f02d8046007812204095ad007c0160788166048804608095de00794ba3a98026084401f04881665778046080804e052923e94c98f2007981a674815629b99ca3df90d6420906a06481e5078c202076ccca1bd85ae012416704895ae04a820205982c2084416705982c263c416705f81e208094f653f8a6e1bb929d040cea638d879a05992ee3688101048c2020c6820201198f201381223bb8312542412301198f201382020b983120cc4047005804608081da04898f1076c0464e88202086962608580b208241232fe950e0c482c2589404701182060dc8121011c206048820263c804607642073ae8201048c22600581222d38bfa) (ReplayFast.packedGroup 4 0x38012000807a060802202386ee02b401300281820208035001c00a03680c201ca5e202240030038012060812a00580060069e4a06c8002028811e0438051006c35a060400f002810a006800e0608b4e03a8eaa30d401b06082c200c400f060801a2a5800e058801e056400f00281820788a9600380260278055009c00a0608b4e02a401f002821600d81de013401b006800e0608b4e021401b9698181005c0ae060400b002800e12b8165002c01600695120b08009006c01606f9909005cb4e060400b059942286e9515001c35a085800a0aa82a601040030018116001801601d8002007801a019400300180022a58115000c002001a1660088b2a282820e007817e04a802a27180f66d881b5007c19a007805d006c1ce085817e04a819a045805e057a51a2c980ae01a835a2d5803a01b81b200f94c9005c00604581be2d380063aaa51a017a44202140030008be21118c6e10b8155000cdba0058352005a21209c811605588ea0008045005c12a36e81ba9468b2a8a38446884806200b801609c811605584068328412006817601680263498d22033855e04140272d18025005e28e11189ae34a8d22005821500bc12a36e81ba946a21200380a604d804a))))) (ReplayFast.packedGroup 1 0x2800e000807a0608b1e00480ae00686ee0268e260a680064574013))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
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
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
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
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z997:=zu 19 0 [18,27,3] (by decide)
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
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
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
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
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
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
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
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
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
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2171:=zu 41 0 [43,57,9] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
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
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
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
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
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
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3470:=zb 15 1 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3572:=zb 26 0 (by decide)
  intro h8 h16 h26 h62 h70 h72 h78 h88 h90 h102 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30904 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 1 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1006,(R (zp true [55,62] [32] 0 1 (by decide)) u120 120),Z1006,Z1006⟩,⟨(R Z1674 u80 80),(R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z181,(zb 51 2 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z181⟩,⟨(R (R Z1147 u70 70) u88 88),(zp true [11,35,47] [] 0 0 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1944,(R (R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1944,Z1944⟩,⟨Z2796,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,41] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1390,(zp true [14,31,41] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2202,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z2202,Z2202⟩,⟨Z3073,(zp false [17,20,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u78 Z1553 78),(R (zp true [19,38,55] [] 0 0 (by decide)) u120 120),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2328 109),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u120 120) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(zp false [20,29,54] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 31 4 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(zp true [11,19,47] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1778 u102 102),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2645,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z244 u70 70),(zb 59 2 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1165,(zp true [11,47,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2020,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z2020,Z2020⟩,⟨Z2843,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),Z2843,Z2843⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [19,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1420,(zp true [14,41,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [31,38,55] [] 0 0 (by decide)) u120 120),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3153 u126 126),(zp false [17,29,63] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [28,35] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1586,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [23,29] [46] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3355,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1093,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1093,Z1093⟩,⟨Z1843,(R (R (zp true [25,26,35] [] 0 0 (by decide)) u26 26) u90 90),Z1843,Z1843⟩,⟨Z2681,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z331 72),(zb 62 1 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1198 u88 88),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2051,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z2051,Z2051⟩,⟨Z2860,(zp false [6,29,54] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨Z611,(R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u90 90),Z611,Z611⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3241,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z3241,Z3241⟩⟩,⟨⟨Z957,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z957,Z957⟩,⟨Z1608,(zp true [21,28,47] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.1.2.2.1,(zp false [33,63] [40] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3436,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,(zb 44 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z141⟩,⟨Z1109,(zp true [11,28,38] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1879,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),Z1879,Z1879⟩,⟨(R u62 Z2742 62),(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(zp true [11,47] [16] 1 0 (by decide)),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88)⟩,⟨Z1254,(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1254,Z1254⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [9,29,63] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [25,26] [32] 0 1 (by decide)) u26 26) u90 90),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1501,(zp true [19,28,41] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk45.1.2.2.1.1,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u102 102) u120 120),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3270,(zp false [18,33,53] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z990,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z990,Z990⟩,⟨(R u16 Z1628 16),(zp true [21,41,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3498,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 27 1 (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1017,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z1017,Z1017⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,27,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z187,(zb 53 5 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z187⟩,⟨Z1151,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1151,Z1151⟩,⟨Z1953,(R (R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u102 102) u124 124),Z1953,Z1953⟩,⟨Z2828,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2828,Z2828⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1394,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z1394,Z1394⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3077,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3077,Z3077⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1573,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp true [47,55,62] [] 0 0 (by decide)) u120 120),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(zp false [20,30,63] [] 0 0 (by decide)),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 5 (by decide)),(zp false [27,54,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1042,(zp true [11,21,35] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R Z1782 u102 102),(R (zp true [22,38,55] [] 0 0 (by decide)) u120 120),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2650,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(zb 59 5 (by decide)),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1186,(zp true [14,19,22] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2028,(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z2028,Z2028⟩,⟨Z2847,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1430,(R (zp true [14,47,55] [] 0 0 (by decide)) u120 120),Z1430,Z1430⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u62 Z3181 62),(zp false [17,51,53] [] 0 0 (by decide)),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z906,(zp true [28,47] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1590,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1590,Z1590⟩,⟨Z2456,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z2456,Z2456⟩,⟨Z3373,(R (zp false [23,27,63] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 4 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1097,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1097,Z1097⟩,⟨Z1853,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),Z1853,Z1853⟩,⟨bk49.2.1.2.2.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨(R u72 Z335 72),(zp true [11,14] [32] 0 1 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1206,(zp true [14,22,41] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2057,(zp true [26,41,47] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2866,(zp false [6,51,57] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R Z616 u80 80),(zp true [22,35] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk43.2.2.1.1.1,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3252,(zp false [18,27,29] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z967,(zp true [35,47] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1612,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1612,Z1612⟩,⟨bk113.1.1.2.1.2.2,(zp false [53,57] [40] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3462,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(m.conC 4 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨Z1113,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1113,Z1113⟩,⟨Z1884,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),Z1884,Z1884⟩,⟨(R u62 Z2754 62),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1301 u90 90),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [28,35,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,53,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1513,(R (zp true [19,31,55] [] 0 0 (by decide)) u120 120),Z1513,Z1513⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u102 102) u120 120),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u62 Z3275 62),(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),(R u62 Z3275 62),(R u62 Z3275 62)⟩⟩,⟨⟨Z994,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z994,Z994⟩,⟨(R u16 Z1639 16),(R (zp true [21,55,62] [] 0 0 (by decide)) u120 120),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3506,(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 28 2 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1024,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z1024,Z1024⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 55 1 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1155,(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),Z1155,Z1155⟩,⟨Z1961,(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1961,Z1961⟩,⟨(R Z2834 u120 120),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1408,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨bk43.1.2.2.1.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(zp true [26,35] [32] 0 1 (by decide)),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1577,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1577,Z1577⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3325,(zp false [20,53,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 3 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1070,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1070,Z1070⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u120 120),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2664,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z320,(zb 61 1 (by decide)),Z320,Z320⟩,⟨Z1190,(zp true [14,19,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2041,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z2041,Z2041⟩,⟨Z2852,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z583 16),(R (R (zp true [21,25] [32] 0 1 (by decide)) u26 26) u90 90),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1434 u26 26),(R (zp true [14,55,62] [] 0 0 (by decide)) u120 120),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3211,(zp false [17,54,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z922,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z922,Z922⟩,⟨Z1600,(zp true [21,26,28] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R Z2484 u80 80),(zp false [27,53] [40] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3382,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 3 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1101,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1101,Z1101⟩,⟨Z1862,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90),Z1862,Z1862⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z343,(R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u90 90),Z343,Z343⟩,⟨Z1214,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1214,Z1214⟩,⟨Z2066,(zp true [26,47,62] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,20,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [22,47] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1471,(R (R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1471,Z1471⟩,⟨bk107.2.1.2.2.2.1,(zp true [35,47,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3262,(zp false [18,27,63] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨Z979,(zp true [35,62] [16] 1 0 (by decide)),Z979,Z979⟩,⟨Z1616,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z1616,Z1616⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3470,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(zb 47 3 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),(R u72 Z173 72)⟩,⟨Z1126,(zp true [11,31,38] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1888,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),Z1888,Z1888⟩,⟨(R (R Z2783 u102 102) u120 120),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z463,(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),Z463,Z463⟩,⟨Z1360,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1360,Z1360⟩,⟨Z2175,(zp true [28,35,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (zp true [25,35] [32] 0 1 (by decide)) u26 26) u90 90),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1517,(zp true [19,35,41] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.2.1.2,(zp true [38,41,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u62 Z3279 62),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨Z998,(zp true [41,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨(R u16 Z1645 16),(R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3531,(zp false [24,30,53] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 0 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1031,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1031,Z1031⟩,⟨Z1755,(zp true [22,35,38] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2628,(zp false [3,39,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 55 4 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1159,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1159,Z1159⟩,⟨Z1967,(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1967,Z1967⟩,⟨(R Z2838 u120 120),(zp false [6,17,53] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [19,35] [32] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1412,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1412,Z1412⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1582,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3337,(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1082,(zp true [11,22,35] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1833,(R (zp true [22,55,62] [] 0 0 (by decide)) u120 120),Z1833,Z1833⟩,⟨(R Z2677 u120 120),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z325 u8 8),(zb 61 4 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1194,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1194,Z1194⟩,⟨Z2047,(zp true [26,35,47] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2856,(zp false [6,27,51] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z594,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),Z594,Z594⟩,⟨Z1444,(zp true [19,22,47] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u102 102) u120 120),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3236,(zp false [18,20,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [31,55] [32] 0 1 (by decide)) u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1604,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1604,Z1604⟩,⟨bk49.1.1.2.1.2.1,(zp false [29,63] [46] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3417,(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 1 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1105,(zp true [11,26,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1870,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),Z1870,Z1870⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(zp true [11,35] [16] 1 0 (by decide)),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨Z1223,(R (R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1223,Z1223⟩,⟨(R u72 Z2093 72),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1491,(zp true [19,26,47] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u102 102) u124 124),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R u62 Z3266 62),(zp false [18,29,54] [] 0 0 (by decide)),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z985,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z985,Z985⟩,⟨Z1620,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1620,Z1620⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3491,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z177,(zb 48 4 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),Z177⟩,⟨(R Z1143 u88 88),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1913,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),Z1913,Z1913⟩,⟨Z2787,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1371,(R (zp true [14,28,55] [] 0 0 (by decide)) u120 120),Z1371,Z1371⟩,⟨Z2179,(R (zp true [28,41,55] [] 0 0 (by decide)) u120 120),Z2179,Z2179⟩,⟨(R Z3047 u124 124),(zp false [17,20,27] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u62 Z1528 62),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3283,(zp false [20,27,51] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z1002,(zp true [47,62] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1658,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1658,Z1658⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3547,(zp false [24,54,63] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 26 2 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1007,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),Z1007,Z1007⟩,⟨(R (R Z1675 u80 80) u88 88),(zp true [22,26,28] [] 0 0 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨Z2575,(zp false [3,27,30] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z184 72),(zb 51 4 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),(R u72 Z184 72)⟩,⟨Z1148,(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),Z1148,Z1148⟩,⟨Z1946,(R (R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1946,Z1946⟩,⟨Z2797,(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,47] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1391,(zp true [14,31,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2203,(zp true [28,47,62] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3074,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [25,55] [16] 1 0 (by decide)) u26 26) u90 90) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u78 Z1559 78),(zp true [19,38,62] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2329,(R (zp true [41,55,62] [] 0 0 (by decide)) u120 120),Z2329,Z2329⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [20,29,63] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 11 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z35⟩,⟨Z1039,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1039,Z1039⟩,⟨(R Z1779 u102 102),(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2646,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(m.conC 8 (by decide)),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1166,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1166,Z1166⟩,⟨Z2021,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),Z2021,Z2021⟩,⟨Z2844,(zp false [6,20,29] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1421,(R (zp true [14,41,55] [] 0 0 (by decide)) u120 120),Z1421,Z1421⟩,⟨bk107.2.1.1.1.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u62 Z3169 62),(zp false [17,30,53] [] 0 0 (by decide)),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1587,(R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3357,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 38 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1094,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1094,Z1094⟩,⟨Z1847,(R (R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1847,Z1847⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u72 Z332 72),(zb 62 2 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1199 u88 88),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2052,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z2052,Z2052⟩,⟨Z2861,(zp false [6,29,63] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R Z612 u80 80),(zp true [22,26] [16] 1 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk43.2.1.2.2.1.2,(zp true [35,38,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3242,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z958,(zp true [35,38] [16] 1 0 (by decide)),Z958,Z958⟩,⟨Z1609,(R (zp true [21,28,55] [] 0 0 (by decide)) u120 120),Z1609,Z1609⟩,⟨bk113.1.1.1.2.2.2,(zp false [51,53] [40] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3437,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,(zb 44 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z161⟩,⟨Z1110,(zp true [11,28,41] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1880,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),Z1880,Z1880⟩,⟨(R u62 Z2748 62),(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1267,(R (R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1267,Z1267⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [28,31,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [9,30,57] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1506,(zp true [19,28,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u124 124),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3271,(zp false [18,51,57] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨Z991,(zp true [38,41] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R u16 Z1631 16),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3500,(R (zp false [23,53,63] [] 0 0 (by decide)) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 27 3 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1018,(zp true [11,14,28] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [22,26,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z191,(m.conC 3 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z191⟩,⟨Z1152,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1152,Z1152⟩,⟨Z1955,(R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1955,Z1955⟩,⟨Z2830,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2830,Z2830⟩⟩,⟨⟨Z512,(zp true [14,62] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1395,(zp true [14,35,38] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3078,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1574,(zp true [19,41,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.2.1.2.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3318,(zp false [20,39,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 35 0 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1044,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z1044,Z1044⟩,⟨Z1784,(R (zp true [22,41,55] [] 0 0 (by decide)) u120 120),Z1784,Z1784⟩,⟨Z2651,(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z300,(m.conC 0 (by decide)),Z300,Z300⟩,⟨Z1187,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1187,Z1187⟩,⟨Z2029,(zp true [26,28,41] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2849,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2849,Z2849⟩⟩,⟨⟨(R u16 Z576 16),(zp true [19,62] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1431,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1431,Z1431⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u120 120),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u62 Z3182 62),(zp false [17,51,57] [] 0 0 (by decide)),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [28,55] [32] 0 1 (by decide)) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1591,(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1591,Z1591⟩,⟨Z2478,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z2478,Z2478⟩,⟨Z3375,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1098,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1098,Z1098⟩,⟨Z1856,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1856,Z1856⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u72 Z336 72),(zp true [11,21] [16] 1 0 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1208,(zp true [14,22,47] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2060,(R (zp true [26,41,55] [] 0 0 (by decide)) u120 120),Z2060,Z2060⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1466,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3258,(zp false [18,27,30] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z968,(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),Z968,Z968⟩,⟨Z1613,(R (zp true [21,35,55] [] 0 0 (by decide)) u120 120),Z1613,Z1613⟩,⟨bk113.1.1.2.2.1,(zp false [53,57] [46] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3463,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 47 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1114,(zp true [11,28,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1885,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),Z1885,Z1885⟩,⟨Z2757,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),Z2757,Z2757⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1304 u90 90),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2155,(zp true [28,35,47] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.2.1.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (zp true [25,35] [16] 0 0 (by decide)) u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1514,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1514,Z1514⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u124 124),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u62 Z3276 62),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u62 Z3276 62),(R u62 Z3276 62)⟩⟩,⟨⟨Z995,(zp true [41,47] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R u16 Z1641 16),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3517,(zp false [24,27,53] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 4 (by decide)),(zp false [27,33,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1025,(zp true [11,14,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1731,(zp true [22,31,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,29,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 55 2 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1156,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨Z1962,(R (R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1962,Z1962⟩,⟨(R Z2835 u120 120),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [19,25] [32] 0 1 (by decide)) u26 26) u90 90),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1409,(zp true [14,35,62] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.1.2.2.1.2.2,(R (zp true [31,35,55] [] 0 0 (by decide)) u120 120),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [17,27,30] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1579,(R (zp true [19,55,62] [] 0 0 (by decide)) u120 120),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3327,(zp false [20,53,63] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 4 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1071,(zp true [11,21,62] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2670,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2670,Z2670⟩⟩,⟨⟨(R Z321 u8 8),(m.conC 7 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1191,(R (zp true [14,19,55] [] 0 0 (by decide)) u120 120),Z1191,Z1191⟩,⟨Z2043,(zp true [26,31,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2853,(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z584 16),(zp true [21,28] [16] 1 0 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1435 u26 26),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2241 107),(R (zp true [31,55,62] [] 0 0 (by decide)) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3232,(zp false [18,20,29] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R Z930 u90 90),(zp true [31,41] [32] 0 1 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1601,(zp true [21,26,35] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R Z2485 u80 80),(zp false [27,57] [40] 1 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3388,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 4 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1102,(zp true [11,26,35] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1863,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),Z1863,Z1863⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z346,(R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u90 90),Z346,Z346⟩,⟨Z1216,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1216,Z1216⟩,⟨Z2080,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2080,Z2080⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [22,47] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1477,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1477,Z1477⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3263,(zp false [18,29,30] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z981,(zp true [35,62] [32] 0 1 (by decide)),Z981,Z981⟩,⟨Z1617,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1617,Z1617⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3471,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(zb 47 4 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),(R u72 Z174 72)⟩,⟨Z1128,(zp true [11,31,47] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1889,(R (R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1889,Z1889⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z474,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),Z474,Z474⟩,⟨Z1361,(zp true [14,28,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2176,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z724,(R (R (R (zp true [25,37] [16] 1 0 (by decide)) u26 26) u90 90) u102 102),Z724,Z724⟩,⟨Z1518,(zp true [19,35,47] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.2.1.1.2.1,(R (zp true [38,47,55] [] 0 0 (by decide)) u120 120),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u62 Z3280 62),(zp false [20,24,53] [] 0 0 (by decide)),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z999,(R (zp true [47,55] [16] 1 0 (by decide)) u120 120),Z999,Z999⟩,⟨Z1647,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1647,Z1647⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3533,(zp false [24,30,63] [] 0 0 (by decide)),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 1 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1035,(zp true [11,19,26] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1771,(R (zp true [22,35,55] [] 0 0 (by decide)) u120 120),Z1771,Z1771⟩,⟨Z2636,(zp false [3,51,53] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 2 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1160,(zp true [11,41,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1996,(R (R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1996,Z1996⟩,⟨Z2839,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [19,35] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1413,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u102 102) u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [26,55] [16] 1 0 (by decide)) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1583,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,53] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3339,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 37 2 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1089,(zp true [11,22,41] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1837,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨(R Z2678 u124 124),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z328 72),(zb 61 5 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1195 u88 88),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,(R (zp true [26,35,55] [] 0 0 (by decide)) u120 120),Z2048,Z2048⟩,⟨Z2857,(zp false [6,27,53] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z599,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z599,Z599⟩,⟨Z1445,(R (zp true [19,22,55] [] 0 0 (by decide)) u120 120),Z1445,Z1445⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3237,(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1605,(zp true [21,28,35] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.1.2.1.2.2,(zp false [29,63] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3432,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 2 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1106,(zp true [11,28,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1875,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),Z1875,Z1875⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),(zp true [11,35] [32] 0 1 (by decide)),(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R Z1224 u8 8),(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2096 u102 102) u120 120),(zp true [28,31,41] [] 0 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [25,26] [16] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1494,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1494,Z1494⟩,⟨bk45.1.2.2.2.2.1,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R u62 Z3267 62),(zp false [18,29,63] [] 0 0 (by decide)),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z986,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z986,Z986⟩,⟨Z1622,(zp true [21,41,47] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk113.1.1.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3493,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(zb 48 5 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R u72 Z178 72)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨bk109.1.1.2.2.2.2,(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2790,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [14,37] [16] 1 0 (by decide)) u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1383,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1383,Z1383⟩,⟨Z2197,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z2197,Z2197⟩,⟨Z3065,(zp false [17,20,29] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z750,(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),Z750,Z750⟩,⟨(R u62 Z1534 62),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u102 102) u120 120),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk109.1.2.1.2.1,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3284,(zp false [20,27,53] [] 0 0 (by decide)),Z3284,Z3284⟩⟩,⟨⟨Z1003,(zp true [47,62] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1664,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1664,Z1664⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3550,(zp false [24,57,63] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 4 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1008,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1008,Z1008⟩,⟨(R (R Z1676 u80 80) u88 88),(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u72 Z185 72),(zb 51 5 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),(R u72 Z185 72)⟩,⟨Z1149,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨Z1949,(R (R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1949,Z1949⟩,⟨Z2807,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),Z2807,Z2807⟩⟩,⟨⟨Z500,(R (zp true [14,55] [16] 1 0 (by decide)) u120 120),Z500,Z500⟩,⟨Z1392,(R (zp true [14,31,55] [] 0 0 (by decide)) u120 120),Z1392,Z1392⟩,⟨Z2204,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2204,Z2204⟩,⟨Z3075,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u26 26) u90 90) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [19,41,47] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R (R Z3314 u120 120) u126 126),(zp false [20,30,53] [] 0 0 (by decide)),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 1 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z1040 u88 88),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1780 u102 102),(zp true [22,38,41] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2647,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z2647,Z2647⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zb 59 3 (by decide)),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1167,(R (zp true [11,55,62] [] 0 0 (by decide)) u120 120),Z1167,Z1167⟩,⟨Z2022,(R (R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u90 90) u120 120) u124 124),Z2022,Z2022⟩,⟨Z2845,(zp false [6,20,53] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨Z559,(R (zp true [19,55] [16] 1 0 (by decide)) u120 120),Z559,Z559⟩,⟨Z1422,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨bk107.1.2.2.2.1.1,(zp true [31,41,47] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u62 Z3179 62),(zp false [17,30,57] [] 0 0 (by decide)),(R u62 Z3179 62),(R u62 Z3179 62)⟩⟩,⟨⟨Z883,(zp true [28,41] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1588,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3359,(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,(zb 38 2 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z88⟩,⟨Z1095,(R (R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1095,Z1095⟩,⟨Z1849,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),Z1849,Z1849⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u72 Z333 72),(zb 62 3 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1203,(zp true [14,22,35] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2054,(R (zp true [26,38,55] [] 0 0 (by decide)) u120 120),Z2054,Z2054⟩,⟨Z2864,(zp false [6,33,53] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R Z613 u80 80),(zp true [22,26] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk43.2.1.1.2.2.2,(zp true [35,41,47] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3244,(zp false [18,24,30] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨Z959,(zp true [35,38] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1610,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1610,Z1610⟩,⟨bk113.1.1.1.1.2.2,(zp false [51,54] [40] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3439,(R (zp false [23,30,63] [] 0 0 (by decide)) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 44 2 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨Z1111,(zp true [11,28,47] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1881,(R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1881,Z1881⟩,⟨(R u62 Z2749 62),(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1278 u26 26),(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2999,(zp false [9,51,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1507,(R (zp true [19,28,55] [] 0 0 (by decide)) u120 120),Z1507,Z1507⟩,⟨bk45.1.2.1.2.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3273,(zp false [18,51,63] [] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨Z992,(R (zp true [38,55] [16] 1 0 (by decide)) u120 120),Z992,Z992⟩,⟨(R u16 Z1633 16),(zp true [21,47,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3501,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 28 0 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1019,(zp true [11,14,31] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,28,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 54 5 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z194⟩,⟨Z1153,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1153,Z1153⟩,⟨Z1956,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),Z1956,Z1956⟩,⟨Z2831,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2831,Z2831⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1403,(zp true [14,35,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.2.2.1.2,(zp true [31,35,38] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3105,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1575,(R (zp true [19,47,55] [] 0 0 (by decide)) u120 120),Z1575,Z1575⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u120 120) u124 124),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3319,(zp false [20,51,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 1 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1063,(zp true [11,21,38] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2653,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2653,Z2653⟩⟩,⟨⟨Z315,(m.conC 1 (by decide)),Z315,Z315⟩,⟨Z1188,(zp true [14,19,35] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2032,(zp true [26,28,47] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2850,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z577 16),(zp true [21,22] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1432,(zp true [14,47,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u62 Z3183 62),(zp false [17,53,57] [] 0 0 (by decide)),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1592,(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1592,Z1592⟩,⟨Z2482,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z2482,Z2482⟩,⟨Z3378,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 1 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1099,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1099,Z1099⟩,⟨Z1858,(R (R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1858,Z1858⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z340,(zp true [11,21] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1210,(R (zp true [14,22,55] [] 0 0 (by decide)) u120 120),Z1210,Z1210⟩,⟨Z2061,(R (zp true [26,47,55] [] 0 0 (by decide)) u120 120),Z2061,Z2061⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,53,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z618,(zp true [22,38] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1467,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [35,47,55] [] 0 0 (by decide)) u120 120),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3260,(zp false [18,27,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨Z970,(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),Z970,Z970⟩,⟨Z1614,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1614,Z1614⟩,⟨bk113.1.1.2.1.2.1,(zp false [53,63] [40] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3464,(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 47 1 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1115,(zp true [11,31,35] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1886,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1886,Z1886⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,21] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1305 u90 90),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2171,(R (zp true [28,35,55] [] 0 0 (by decide)) u120 120),Z2171,Z2171⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R (zp true [25,35] [16] 1 0 (by decide)) u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1515,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1515,Z1515⟩,⟨bk109.1.2.2.2.1,(R (zp true [38,41,55] [] 0 0 (by decide)) u120 120),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u62 Z3277 62),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R u62 Z3277 62),(R u62 Z3277 62)⟩⟩,⟨⟨Z996,(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),Z996,Z996⟩,⟨(R u16 Z1642 16),(R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3519,(zp false [24,29,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 5 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1029,(R (zp true [11,14,55] [] 0 0 (by decide)) u120 120),Z1029,Z1029⟩,⟨Z1742,(R (zp true [22,31,55] [] 0 0 (by decide)) u120 120),Z1742,Z1742⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,30,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 55 3 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk1.2.2.2.1.1⟩,⟨Z1157,(zp true [11,41,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1963,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),Z1963,Z1963⟩,⟨(R Z2836 u120 120),(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [19,26] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1410,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1410,Z1410⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,27,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [26,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1580,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3328,(zp false [20,54,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 36 5 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1076,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1076,Z1076⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z322 u8 8),(zb 61 2 (by decide)),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1192,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1192,Z1192⟩,⟨Z2044,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z2044,Z2044⟩,⟨Z2854,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),Z2854,Z2854⟩⟩,⟨⟨Z589,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),Z589,Z589⟩,⟨(R Z1436 u26 26),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2242,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z2242,Z2242⟩,⟨Z3234,(zp false [18,20,30] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R Z931 u90 90),(zp true [31,47] [16] 1 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1602,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1602,Z1602⟩,⟨bk49.1.1.1.1.2.2,(zp false [29,63] [40] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3412,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 5 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1103,(zp true [11,26,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1867,(R (R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1867,Z1867⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z352,(zp true [11,26] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1219,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1219,Z1219⟩,⟨(R u72 Z2082 72),(R (zp true [26,55,62] [] 0 0 (by decide)) u120 120),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2946,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [22,55] [16] 1 0 (by decide)) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1480,(zp true [19,26,31] [] 0 0 (by decide)),Z1480,Z1480⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [35,55,62] [] 0 0 (by decide)) u120 120),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3264,(zp false [18,29,51] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z983,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z983,Z983⟩,⟨Z1618,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1618,Z1618⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3488,(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z175,(m.conC 10 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z175⟩,⟨Z1130,(R (zp true [11,31,55] [] 0 0 (by decide)) u120 120),Z1130,Z1130⟩,⟨Z1890,(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),Z1890,Z1890⟩,⟨(R (R Z2785 u102 102) u126 126),(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,31] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1362,(zp true [14,28,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2177,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z727 16),(R (R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90) u102 102),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1519,(zp true [19,35,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.2.1.1.1.2,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3281,(zp false [20,24,63] [] 0 0 (by decide)),Z3281,Z3281⟩⟩,⟨⟨Z1000,(R (zp true [47,55] [32] 0 1 (by decide)) u120 120),Z1000,Z1000⟩,⟨Z1652,(R (R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1652,Z1652⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3545,(zp false [24,51,63] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 2 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z1036 u88 88),(zp true [11,19,31] [] 0 0 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1772,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1772,Z1772⟩,⟨Z2639,(zp false [3,53,57] [] 0 0 (by decide)),Z2639,Z2639⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 59 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1161,(R (zp true [11,47,55] [] 0 0 (by decide)) u120 120),Z1161,Z1161⟩,⟨Z2017,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),Z2017,Z2017⟩,⟨Z2841,(zp false [6,18,29] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [19,37] [16] 1 0 (by decide)) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1418,(zp true [14,38,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [26,55] [32] 0 1 (by decide)) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1584,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [18,53] [40] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3351,(R (zp false [23,27,33] [] 0 0 (by decide)) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 3 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1090,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1090,Z1090⟩,⟨Z1840,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),Z1840,Z1840⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z329 72),(zb 62 0 (by decide)),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1196 u88 88),(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2049,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z2049,Z2049⟩,⟨Z2858,(zp false [6,27,57] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z605,(zp true [21,62] [16] 1 0 (by decide)),Z605,Z605⟩,⟨Z1447,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨bk43.2.1.2.1.1,(zp true [35,38,41] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3238,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z3238,Z3238⟩⟩,⟨⟨Z936,(zp true [31,62] [16] 1 0 (by decide)),Z936,Z936⟩,⟨Z1606,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2505 49),(zp false [30,53] [40] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 3 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1107,(zp true [11,28,35] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1876,(R (R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1876,Z1876⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88)⟩,⟨(R Z1226 u8 8),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,31,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [9,27,53] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1497,(zp true [19,26,62] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk45.1.2.2.2.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u62 Z3268 62),(zp false [18,30,51] [] 0 0 (by decide)),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z988,(R (R (zp true [37,55] [32] 0 1 (by decide)) u102 102) u120 120),Z988,Z988⟩,⟨Z1624,(R (zp true [21,41,55] [] 0 0 (by decide)) u120 120),Z1624,Z1624⟩,⟨(R u113 Z2521 113),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(zb 51 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),(R u72 Z179 72)⟩,⟨(R (R Z1145 u70 70) u88 88),(zp true [11,35,38] [] 0 0 (by decide)),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2793,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z2793,Z2793⟩⟩,⟨⟨Z489,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z489,Z489⟩,⟨Z1385,(zp true [14,31,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2200,(zp true [28,41,62] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z3067,(zp false [17,20,30] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z767,(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),Z767,Z767⟩,⟨Z1547,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1547,Z1547⟩,⟨bk109.1.2.1.1.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3300,(zp false [20,27,57] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z1004,(R (R (zp true [55,59] [16] 1 0 (by decide)) u120 120) u124 124),Z1004,Z1004⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3553,(zp false [27,29,30] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 27 0 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1009,(zp true [11,14,21] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R (R Z1677 u80 80) u88 88),(zp true [22,26,38] [] 0 0 (by decide)),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,27,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u72 Z186 72),(zb 53 4 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R u72 Z186 72)⟩,⟨Z1150,(zp true [11,35,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1950,(R (R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u90 90) u102 102) u120 120),Z1950,Z1950⟩,⟨Z2809,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [14,55] [32] 0 1 (by decide)) u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1393,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1393,Z1393⟩,⟨Z2206,(R (zp true [28,55,62] [] 0 0 (by decide)) u120 120),Z2206,Z2206⟩,⟨Z3076,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z3076,Z3076⟩⟩,⟨⟨Z776,(R (R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90) u124 124),Z776,Z776⟩,⟨Z1572,(R (zp true [19,41,55] [] 0 0 (by decide)) u120 120),Z1572,Z1572⟩,⟨bk45.2.2.1.1.1,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R (R Z3315 u120 120) u124 124),(zp false [20,30,57] [] 0 0 (by decide)),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 2 (by decide)),(zp false [27,54,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z1041 u88 88),(zp true [11,21,28] [] 0 0 (by decide)),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1781,(zp true [22,38,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2648,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R Z272 u14 14),(zb 59 4 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1185,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1185,Z1185⟩,⟨Z2025,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z2025,Z2025⟩,⟨Z2846,(R (zp false [6,23,24] [] 0 0 (by decide)) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z565,(R (zp true [19,55] [32] 0 1 (by decide)) u120 120),Z565,Z565⟩,⟨Z1423,(zp true [14,41,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.2.1.1,(R (zp true [31,41,55] [] 0 0 (by decide)) u120 120),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u62 Z3180 62),(zp false [17,30,63] [] 0 0 (by decide)),(R u62 Z3180 62),(R u62 Z3180 62)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [28,47] [16] 1 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1589,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1589,Z1589⟩,⟨Z2435,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2435,Z2435⟩,⟨Z3372,(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 3 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1096,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1096,Z1096⟩,⟨Z1850,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),Z1850,Z1850⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z334 72),(zb 62 4 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1205,(R (zp true [14,22,37] [] 0 0 (by decide)) u102 102),Z1205,Z1205⟩,⟨Z2055,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z2055,Z2055⟩,⟨Z2865,(zp false [6,51,53] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R Z614 u80 80),(zp true [22,31] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1464 u124 124),(R (R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [35,41,55] [] 0 0 (by decide)) u120 120),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3246,(zp false [18,24,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z960,(zp true [35,41] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1611,(zp true [21,28,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.1.1.2.1,(zp false [51,57] [40] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3460,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 44 4 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),(R Z163 u8 8)⟩,⟨Z1112,(R (zp true [11,28,55] [] 0 0 (by decide)) u120 120),Z1112,Z1112⟩,⟨Z1882,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),Z1882,Z1882⟩,⟨Z2750,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),Z2750,Z2750⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1292,(zp true [14,26,35] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,35,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.1.1,(zp false [9,53,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1509,(zp true [19,28,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u45 Z2312 45),(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u102 102) u120 120) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3274,(zp false [18,53,63] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨Z993,(R (zp true [38,55] [32] 0 1 (by decide)) u120 120),Z993,Z993⟩,⟨(R u16 Z1637 16),(R (R (zp true [21,55,59] [] 0 0 (by decide)) u120 120) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3505,(R (zp false [23,54,63] [] 0 0 (by decide)) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 28 1 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1023,(zp true [11,14,35] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,28,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 55 0 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1154,(zp true [11,38,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1959,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),Z1959,Z1959⟩,⟨Z2833,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2833,Z2833⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [19,22] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1407,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1407,Z1407⟩,⟨bk43.2.1.1.1.1,(zp true [31,35,41] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [26,28] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1576,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3322,(zp false [20,53,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 2 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1065,(R (zp true [11,21,55] [] 0 0 (by decide)) u120 120),Z1065,Z1065⟩,⟨bk43.1.1.2.2.1.2,(zp true [22,41,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2654,(R (zp false [5,9,54] [] 0 0 (by decide)) u70 70),Z2654,Z2654⟩⟩,⟨⟨Z318,(zb 61 0 (by decide)),Z318,Z318⟩,⟨Z1189,(zp true [14,19,41] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2038,(R (zp true [26,28,55] [] 0 0 (by decide)) u120 120),Z2038,Z2038⟩,⟨Z2851,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1433,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1433,Z1433⟩,⟨bk107.1.2.1.2.2.1,(zp true [31,47,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u62 Z3184 62),(zp false [17,53,63] [] 0 0 (by decide)),(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩,⟨⟨Z921,(zp true [31,35] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1599,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1599,Z1599⟩,⟨(R Z2483 u80 80),(zp false [27,51] [40] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3380,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 2 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1100,(R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1100,Z1100⟩,⟨Z1859,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),Z1859,Z1859⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z342,(zp true [11,22] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1212,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1212,Z1212⟩,⟨Z2063,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,18,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [22,41] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1468,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1468,Z1468⟩,⟨bk107.2.1.2.1.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3261,(zp false [18,27,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z971,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z971,Z971⟩,⟨Z1615,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1615,Z1615⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3465,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zb 47 2 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R u72 Z172 72)⟩,⟨Z1120,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1120,Z1120⟩,⟨Z1887,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1887,Z1887⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z459,(zp true [14,22] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1306,(zp true [14,28,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2174,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z2174,Z2174⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (zp true [25,35] [32] 0 0 (by decide)) u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1516,(zp true [19,35,38] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk109.2.1.1.1.1,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u62 Z3278 62),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z997,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z997,Z997⟩,⟨Z1643,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1643,Z1643⟩,⟨bk113.1.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3524,(zp false [24,29,63] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 5 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1030,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1030,Z1030⟩,⟨Z1754,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,30,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 9 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1158,(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),Z1158,Z1158⟩,⟨Z1964,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),Z1964,Z1964⟩,⟨(R Z2837 u120 120),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [19,35] [16] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1411,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z1411,Z1411⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [26,47] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1581,(zp true [21,22,28] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3335,(zp false [20,57,63] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 0 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1077,(zp true [11,22,31] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z323 u8 8),(zb 61 3 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1193,(zp true [14,19,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2046,(zp true [26,35,38] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2855,(R (zp false [6,23,63] [] 0 0 (by decide)) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z593,(R (zp true [21,55] [32] 0 1 (by decide)) u120 120),Z593,Z593⟩,⟨(R Z1439 u26 26),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3235,(zp false [18,20,51] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z932,(zp true [31,47] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1603,(R (zp true [21,26,55] [] 0 0 (by decide)) u120 120),Z1603,Z1603⟩,⟨bk49.1.1.1.2.1,(zp false [29,63] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3413,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 0 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1104,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨Z1869,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),Z1869,Z1869⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u72 Z386 72),(zp true [11,28] [32] 0 1 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1222 u8 8),(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u72 Z2084 72),(zp true [28,31,35] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u62 Z2958 62),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [22,55] [32] 0 1 (by decide)) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1490,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨(R Z2294 u124 124),(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u62 Z3265 62),(zp false [18,29,53] [] 0 0 (by decide)),(R u62 Z3265 62),(R u62 Z3265 62)⟩⟩,⟨⟨Z984,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z984,Z984⟩,⟨Z1619,(R (zp true [21,38,55] [] 0 0 (by decide)) u120 120),Z1619,Z1619⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3489,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z176,(zb 48 0 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z176⟩,⟨(R (R Z1142 u70 70) u88 88),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z481 u14 14),(zp true [14,35] [16] 1 0 (by decide)),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1365,(zp true [14,28,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2178,(zp true [28,41,47] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z730 16),(R (R (zp true [25,38] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u62 Z1523 62),(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk109.1.2.1.2.2.2,(zp true [38,47,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3282,(zp false [20,27,33] [] 0 0 (by decide)),Z3282,Z3282⟩⟩,⟨⟨Z1001,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z1001,Z1001⟩,⟨Z1655,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1655,Z1655⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3546,(zp false [24,53,63] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 31 3 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z1037 u88 88),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1777,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1777,Z1777⟩,⟨Z2642,(zp false [3,53,63] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 59 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1163,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1163,Z1163⟩,⟨Z2018,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z2018,Z2018⟩,⟨Z2842,(zp false [6,18,63] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [19,38] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1419,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.2,(zp true [31,38,47] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,31] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1585,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3353,(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 4 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1091,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1091,Z1091⟩,⟨Z1841,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),Z1841,Z1841⟩,⟨(R (R Z2680 u120 120) u124 124),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z330 72),(m.conC 6 (by decide)),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1197 u88 88),(R (zp true [14,21,55] [] 0 0 (by decide)) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z2050,Z2050⟩,⟨Z2859,(zp false [6,29,53] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z607,(R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u90 90),Z607,Z607⟩,⟨Z1456,(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1456,Z1456⟩,⟨bk43.2.1.2.2.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3239,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z3239,Z3239⟩⟩,⟨⟨Z941,(zp true [31,62] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1607,(zp true [21,28,38] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.1.1.2.1,(zp false [30,63] [40] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3434,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,(zb 42 4 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z139⟩,⟨Z1108,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z1108,Z1108⟩,⟨Z1878,(R (R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1878,Z1878⟩,⟨Z2734,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(zp true [11,41] [32] 0 1 (by decide)),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1227 u8 8),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [28,31,55] [] 0 0 (by decide)) u120 120),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [9,29,53] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [25,26] [32] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1500,(zp true [19,28,35] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u102 102) u124 124),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3269,(zp false [18,30,63] [] 0 0 (by decide)),Z3269,Z3269⟩⟩,⟨⟨Z989,(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),Z989,Z989⟩,⟨Z1625,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3496,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(zb 51 1 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u72 Z180 72)⟩,⟨(R Z1146 u70 70),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1939 u102 102),(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2795,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,41] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1388,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1388,Z1388⟩,⟨Z2201,(R (zp true [28,47,55] [] 0 0 (by decide)) u120 120),Z2201,Z2201⟩,⟨Z3070,(zp false [17,20,53] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u78 Z1548 78),(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk109.2.1.2.1.1,(zp true [41,47,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(zp false [20,29,53] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1005,(R (R (zp true [55,59] [32] 0 1 (by decide)) u120 120) u124 124),Z1005,Z1005⟩,⟨(R Z1673 u88 88),(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3572,(zp false [27,29,33] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
