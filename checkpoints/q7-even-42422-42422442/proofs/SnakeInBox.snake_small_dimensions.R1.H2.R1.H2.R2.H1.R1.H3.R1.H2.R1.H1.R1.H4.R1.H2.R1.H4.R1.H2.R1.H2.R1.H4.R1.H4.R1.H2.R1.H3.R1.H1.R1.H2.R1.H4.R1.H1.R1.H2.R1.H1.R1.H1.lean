import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s41242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751857) (lf 936845490656772134) (lf 57349)) (node (lf 12416589961) (lf 1597612) (lf 12416589961) (lf 12416589961)) (node (lf 8486430125394151096454) (lf 15033794656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 140751649833016) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778631) (lf 3178789) (lf 8707718984583891894322) (lf 10268778631)) (node (lf 16174686381) (lf 16107044899) (lf 16174686381) (lf 16174686381)) (node (lf 12322920488879339945998) (lf 109963377180726) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846282987) (lf 1153019370268934152) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 3342667) (lf 140753864622196) (lf 117108257235091)) (node (lf 66524279136281) (lf 9298086838244058185752) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777863) (lf 116561655005256) (lf 1777863) (lf 1777863)) (node (lf 13577312605488510992432) (lf 882793497424855054) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805797013) (lf 3309941) (lf 10805797013) (lf 10805797013)) (node (lf 34638307647519) (lf 1135019264605519902) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369941) (lf 134155384815628) (lf 8389369941) (lf 8389369941)) (node (lf 16443547861) (lf 1098975076840013872) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335431) (lf 3162371) (lf 936845490925207594) (lf 1335431)) (node (lf 102815948431499) (lf 918836583665713187) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 1008908577555300398) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 140750239719486) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 3457327) (lf 140751448506424) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 94568200912920) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 9150449853951027707962) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091627) (lf 1153049057083326472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080563219) (lf 3490133) (lf 2080563219) (lf 2080563219)) (node (lf 12953526425) (lf 113261241024542) (lf 12953526425) (lf 12953526425)) (node (lf 8120901717) (lf 116562057658446) (lf 8120901717) (lf 8120901717)) (node (lf 132507057856689) (lf 7010555459613533536270) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123708011454617) (lf 3506557) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389089) (lf 1135043453861691422) (lf 106115691389089) (lf 106115691389089)) (node (lf 1827023) (lf 950352989795991572) (lf 1827023) (lf 1827023)) (node (lf 66528305946681) (lf 1071961175657136190) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 1071971071932874794) (lf 4630683653)) (node (lf 129753983303844) (lf 12886237248) (lf 129753983303844) (lf 129753983303844)) (node (lf 5167996939) (lf 1117004865827602478) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 639585914816921608) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113259295359110) (lf 3277113) (lf 140753058463804) (lf 113259295359110)) (node (lf 1499191) (lf 1008889885857529880) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 123157785346106) (lf 696403) (lf 696403)) (node (lf 9298240007368016167116) (lf 114360215437324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573028832560988180) (lf 3539297) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576115755) (lf 376862) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 138553498501216) (lf 14564270233) (lf 14564270233)) (node (lf 16577896691) (lf 1153029266276384782) (lf 16577896691) (lf 16577896691))) (node (node (lf 15369347237) (lf 10201096216) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 927841590339813430) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 950352991003951142) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445854496202495295672) (lf 140753461575790) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 936853187909369904) (lf 4765048839)) (node (lf 61026049810447) (lf 13826023502) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285601153036) (lf 16107044910) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638241481) (lf 87970057519112) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422724115) (lf 3178821) (lf 1044949475913433156) (lf 3422724115)) (node (lf 135802505339063) (lf 9150422813661565763608) (lf 135802505339063) (lf 135802505339063)) (node (lf 8117540287063797563540) (lf 113262583201856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13503516619794991923246) (lf 140750239547404) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 68723839311931) (lf 927847081589604382) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 122605478772748) (lf 1810587) (lf 1810587)) (node (lf 13724918087124272316500) (lf 1062939682751217700) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11879637157) (lf 100067101294627) (lf 11879637157) (lf 11879637157)) (node (lf 125908377247941) (lf 1080973873275338824) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 140748897542186) (lf 1925351) (lf 1925351)) (node (lf 68726792364093) (lf 8707718976887310499876) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 155655) (lf 141304224686273) (lf 1071947978161750054) (lf 155655)) (node (lf 828759099600830600) (lf 376867) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 837769590141796398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 129756532932668) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3309861) (lf 1153055656971763762) (lf 110511187370117)) (node (lf 1466419) (lf 16644595832) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 113261912113206) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 140746615652360) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253525) (lf 3457357) (lf 1153055660595642472) (lf 1253525)) (node (lf 1405189058262908952) (lf 9150539907251877609496) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 2023635) (lf 138551887888456) (lf 2023635) (lf 2023635)) (node (lf 132507192107241) (lf 1071944681774759950) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765260954) (lf 3424633) (lf 14765260954) (lf 14765260954)) (node (lf 105565935583414) (lf 1135020364117164062) (lf 105565935583414) (lf 105565935583414)) (node (lf 16980386013) (lf 1004392886386851854) (lf 16980386013) (lf 16980386013)) (node (lf 8121147495) (lf 101165807665208) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597579) (lf 3227907) (lf 1153019372550635562) (lf 1597579)) (node (lf 837764100167843978) (lf 954870335869190202) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595131529) (lf 918839882200645678) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 116012436979780) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489029) (lf 3211569) (lf 1153055657374416952) (lf 5167489029)) (node (lf 12013838485) (lf 918828892184739864) (lf 12013838485) (lf 12013838485)) (node (lf 132505178595529) (lf 9298059835337991585850) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127639725) (lf 78069352218636) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893331) (lf 3424599) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 136350985551902) (lf 16711622809) (lf 16711622809)) (node (lf 6510288921) (lf 138552290541646) (lf 6510288921) (lf 6510288921)) (node (lf 141303419314385) (lf 936846588557803534) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 352291) (lf 94568939978776) (lf 352291) (lf 352291)) (node (lf 141300197744801) (lf 102266124582958) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348696) (lf 14161674400) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543862660726840) (lf 1062957274937262148) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 1153052357899960362) (lf 13221568645)) (node (lf 26941189349391) (lf 1008916280780783688) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 1117005965339246638) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860044900) (lf 140746615259144) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 113259295359110) (lf 3178813) (lf 140753863868476) (lf 113259295359110)) (node (lf 65424767508519) (lf 10200924184) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728659) (lf 136351925076026) (lf 1728659) (lf 1728659)) (node (lf 9298226494919463764140) (lf 114360618139660) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520954929301) (lf 3260771) (lf 88520954929301) (lf 88520954929301)) (node (lf 94905178124557991190806554) (lf 954863182198259742) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007709) (lf 138555109113976) (lf 1007709) (lf 1007709)) (node (lf 16577880243) (lf 1098992667818098702) (lf 16577880243) (lf 16577880243))) (node (node (lf 15369347237) (lf 109964249595934) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 1135007173199233078) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 950356289807319082) (lf 942181) (lf 942181)) (node (lf 8389615675) (lf 6567806592340562624548) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 1044949474571255856) (lf 13355786375)) (node (lf 61027123585039) (lf 1135023667417153620) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510062301381) (lf 7084387493895012302902) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016073) (lf 1098966279136378888) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013707411) (lf 3293509) (lf 9003056050843736145988) (lf 12013707411)) (node (lf 100617327796375) (lf 7600923333064909127704) (lf 100617327796375) (lf 100617327796375)) (node (lf 729159) (lf 8855446067257749012544) (lf 729159) (lf 729159)) (node (lf 131957436268774) (lf 129756331606028) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7969822190145161560200) (lf 3309935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 173731159187514) (lf 1116998268757737502) (lf 173731159187514) (lf 173731159187514)) (node (lf 1728715) (lf 116009885581324) (lf 1728715) (lf 1728715)) (node (lf 16712114419) (lf 1071947981517602854) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416589991) (lf 107214867365946) (lf 12416589991) (lf 12416589991)) (node (lf 8412670170696942895236) (lf 1117004869317623884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1004403883784994864) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 1153029267752779812) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303956119745) (lf 936856485773213734) (lf 77978150488493595035746308)) (node (lf 1044936280432230536) (lf 918841538581725238) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101460469257547055112) (lf 954863182198259758) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676933) (lf 17180647484) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3227943) (lf 1062950674377441336) (lf 1138699)) (node (lf 11289920815357025861650) (lf 94568200781848) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 113813078204559) (lf 116560447045686) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792478797) (lf 1153025967338799112) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295441557) (lf 3440975) (lf 14295441557) (lf 14295441557)) (node (lf 16711622839) (lf 9298167903037351002136) (lf 16711622839) (lf 16711622839)) (node (lf 1826967) (lf 8855446073854818779212) (lf 1826967) (lf 1826967)) (node (lf 141303419363561) (lf 1153011674090078222) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960965571011592206) (lf 3539321) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 1135023662652096542) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 1004403881503293454) (lf 1810645) (lf 1810645)) (node (lf 16712130743) (lf 1098979474886524984) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 872488965) (lf 3293443) (lf 1062942977796046890) (lf 872488965)) (node (lf 1053944578863022218) (lf 13087752250) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 1080969471201902638) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 17181597904) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154239499) (lf 3227955) (lf 114362363183164) (lf 3154239499)) (node (lf 16443187365) (lf 1080958478770372632) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353741) (lf 9298077849736501100602) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823917) (lf 91270202834956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159239) (lf 3391835) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399027) (lf 109955994992670) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 131955623329876) (lf 15101272277) (lf 15101272277)) (node (lf 9445818464107210014896) (lf 1153022669206519822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1400995) (lf 900827138058944536) (lf 1400995) (lf 1400995)) (node (lf 141300197630113) (lf 113261241024558) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345474209) (lf 17181597856) (lf 141302345474209) (lf 141302345474209)) (node (lf 141303956283625) (lf 130855843659886) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 882795696851320965) (lf 3375377) (lf 7010591507102250238000) (lf 882795696851320965)) (node (lf 61026184060967) (lf 13423108168) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1080980466318344238) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 639585917903945736) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288440841) (lf 3350935) (lf 1044949475510779966) (lf 3288440841)) (node (lf 93696104703966975552176150) (lf 8264961083723387158552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 109964048269376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856929839) (lf 140749299908620) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88520954912905) (lf 3211625) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610987) (lf 12214255646) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007691) (lf 950352988990685192) (lf 1007691) (lf 1007691)) (node (lf 68727597867123) (lf 1153051256509267982) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10847144912193109418018) (lf 123158389325854) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734412128261) (lf 954865387127341114) (lf 46734412128261) (lf 46734412128261)) (node (lf 876579) (lf 950363986388828202) (lf 876579) (lf 876579)) (node (lf 16980599019) (lf 1153018272636338212) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208417415) (lf 3522841) (lf 140751448440880) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 1117015865977405536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132676) (lf 9297996782744185028662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742795) (lf 7231871349203642138632) (lf 7315742795) (lf 7315742795))) (node (node (lf 46730922074131) (lf 3293511) (lf 1153055658179723332) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 7822320290746845429784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974931) (lf 131954281152576) (lf 974931) (lf 974931)) (node (lf 131407344877774) (lf 140753326931980) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3959676955) (lf 3441009) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244527) (lf 1008916274136809502) (lf 35738356244527) (lf 35738356244527)) (node (lf 1663131) (lf 14965768204) (lf 1663131) (lf 1663131)) (node (lf 139104933028069) (lf 801737501433020464) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15637880999) (lf 131952938975299) (lf 15637880999) (lf 15637880999)) (node (lf 4899528711) (lf 1008922876307046484) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 122609506582576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105067245805) (lf 1098992669294493732) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1335429) (lf 1157563659344150720) (lf 140751448358950) (lf 1335429)) (node (lf 10994520702000933650442) (lf 1135014320695902262) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595147973) (lf 12214255662) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1044951124778221630) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033287691) (lf 3244331) (lf 1153025970560024632) (lf 5033287691)) (node (lf 12550824083) (lf 927825091356770328) (lf 12550824083) (lf 12550824083)) (node (lf 8191291231262545068174) (lf 131953610063926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630988) (lf 1062963870396416008) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14295408773) (lf 3375445) (lf 14295408773) (lf 14295408773)) (node (lf 12416639129) (lf 136349643374616) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002143725928598) (lf 9298239989218691383372) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419363505) (lf 7010528438015769264142) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572064459407374) (lf 3391869) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222010417) (lf 1135030259721961502) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 1044957718626762766) (lf 794719) (lf 794719)) (node (lf 2039929) (lf 129753110380604) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1153025969620500522) (lf 1409392645)) (node (lf 130304007577765) (lf 1008913531800387648) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 1117002666804314158) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1071986467847127148) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301854223) (lf 3424567) (lf 129756331606076) (lf 5301854223)) (node (lf 134152768077988) (lf 864774695634190360) (lf 134152768077988) (lf 134152768077988)) (node (lf 1080987069898670284) (lf 113262180548666) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 139104127590605) (lf 13959954444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759301641) (lf 3440993) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064487963) (lf 123151745138718) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272265) (lf 9150666047623862812768) (lf 15101272265) (lf 15101272265)) (node (lf 9445818463007429755056) (lf 936853185627668494) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 160535408844834) (lf 1116999920173121560) (lf 160535408844834) (lf 160535408844834)) (node (lf 1153027619828400288) (lf 1409070) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345375905) (lf 1004399484933111844) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445854497302812360888) (lf 140753058922600) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4764803079) (lf 3490065) (lf 855780690384879664) (lf 4764803079)) (node (lf 34637770743847) (lf 1117004870861127756) (lf 34637770743847) (lf 34637770743847)) (node (lf 51132458639373) (lf 1117015860944044078) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803301) (lf 936830095480487944) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 149536802717704) (lf 3473729) (lf 1153049060707205182) (lf 149536802717704)) (node (lf 101717107957911) (lf 7379535382582227583000) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007239381) (lf 9150503900445091135552) (lf 134705007239381) (lf 134705007239381)) (node (lf 13503521126143666995246) (lf 129749620326412) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119307280490633) (lf 3342697) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004372998078618) (lf 1008908577555300382) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827037) (lf 114358336872456) (lf 1827037) (lf 1827037)) (node (lf 68727597867093) (lf 140747420958740) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282290311) (lf 286750) (lf 12282290311) (lf 12282290311)) (node (lf 117111747322053) (lf 12483657786) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1044951123436044330) (lf 1925349) (lf 1925349)) (node (lf 1135045111048913082) (lf 114360215633956) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1677795333) (lf 3440927) (lf 1153055656837546032) (lf 1677795333)) (node (lf 7583703087) (lf 15033172035) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472097464516) (lf 7822284278442500816950) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 792708305234821128) (lf 16040960235) (lf 16040960235))) (node (node (lf 1243039678052057092) (lf 3424585) (lf 140753059315816) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 9298077831044803428376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 9298077857433082495048) (lf 974871) (lf 974871)) (node (lf 62129856913457) (lf 747685508603494414) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269899) (lf 3539313) (lf 1269899) (lf 1269899)) (node (lf 35738356146207) (lf 927853678659469342) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 14161674252) (lf 6510321749) (lf 6510321749)) (node (lf 16712114389) (lf 882802294725836848) (lf 16712114389) (lf 16712114389))) (node (node (lf 15637815461) (lf 136352529481848) (lf 15637815461) (lf 15637815461)) (node (lf 15503794375) (lf 14228488276) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 140751649767472) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609606975708) (lf 1153052357497307172) (lf 1153060609606975708) (lf 1153060609606975708)))))) (node (node (node (node (node (lf 90117) (lf 141304224751841) (lf 1153018272770555942) (lf 90117)) (node (lf 15637881009) (lf 102265520603182) (lf 15637881009) (lf 15637881009)) (node (lf 1646665) (lf 16107536496) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 140752455139384) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 3195173) (lf 1153025970157371442) (lf 110511187370119)) (node (lf 132504104607917) (lf 16107462768) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322920488879339913230) (lf 8265060179407863906358) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943819) (lf 936849886690082824) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220755) (lf 3375437) (lf 8781713156148537688168) (lf 1220755)) (node (lf 66524816023577) (lf 113259898847256) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023641) (lf 123158724870216) (lf 2023641) (lf 2023641)) (node (lf 1657386792662171696) (lf 114359947870222) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14832378005) (lf 3252619) (lf 14832378005) (lf 14832378005)) (node (lf 106115691405495) (lf 13690830878) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369933) (lf 17181597708) (lf 8389369933) (lf 8389369933)) (node (lf 9298276040563618513108) (lf 140749300826160) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1597575) (lf 3187075) (lf 1153018273038991402) (lf 1597575)) (node (lf 129205167038635) (lf 918836589504331834) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 1116994970222805038) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 140751649882174) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3506479) (lf 1153049060304551992) (lf 13624500363)) (node (lf 12416606373) (lf 819749700382408728) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573325) (lf 9298023806540972556346) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057873101) (lf 1153051256106614792) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691175955) (lf 3539285) (lf 3691175955) (lf 3691175955)) (node (lf 16711688377) (lf 116559775957022) (lf 16711688377) (lf 16711688377)) (node (lf 5973385241) (lf 123159127523406) (lf 5973385241) (lf 5973385241)) (node (lf 141303419347153) (lf 936845489046159374) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 123158188531864) (lf 3539325) (lf 123158188531864) (lf 123158188531864)) (node (lf 141300197744825) (lf 16643981342) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 116009886548010) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466164312) (lf 140750240350270) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 1098992669697146922) (lf 4630814725)) (node (lf 129754184655012) (lf 13087801408) (lf 129754184655012) (lf 129754184655012)) (node (lf 99740291179273090748661770) (lf 1135019264605519918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 87970057125896) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113259295359110) (lf 3326265) (lf 1071986461069115452) (lf 113259295359110)) (node (lf 31339772796967) (lf 1080947480969199640) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 9150666026733141884986) (lf 1745107) (lf 1745107)) (node (lf 9298240007368016167084) (lf 140748494503948) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84628054252196339615170568) (lf 3162467) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 837769590141796382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 9298276037806919712880) (lf 16711884953) (lf 16711884953)) (node (lf 16846332147) (lf 1044949472289554446) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351813) (lf 13087473688) (lf 1351813) (lf 1351813)) (node (lf 1630403) (lf 954863188104085558) (lf 1630403) (lf 1630403)) (node (lf 9445746397715736690848) (lf 1004399485067329574) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2056315) (lf 140753864228980) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3293461) (lf 1153025970023153712) (lf 9597689991)) (node (lf 34637770711055) (lf 1008922877850550356) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 1135043453861691438) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 855771899257929736) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812127763) (lf 3195205) (lf 1062963874422947908) (lf 1812127763)) (node (lf 105015642841255) (lf 9297996766251510611992) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 9150539929242110165056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192090831) (lf 114362363183116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 173727132655674) (lf 954868679756480542) (lf 173727132655674) (lf 173727132655674)) (node (lf 1827019) (lf 14966587404) (lf 1827019) (lf 1827019)) (node (lf 13724936101522781798484) (lf 140748495519780) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416508069) (lf 100067102187574) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172896167502018) (lf 1135017068803883080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 140751649718314) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347548) (lf 8781505953182282924068) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548871) (lf 141304224555201) (lf 140748628918310) (lf 548871)) (node (lf 1044936280432230564) (lf 1597486) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745221) (lf 864791188308672558) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 129757338239036) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3326245) (lf 855785088431390776) (lf 13490004101)) (node (lf 11289668611578869858322) (lf 16912449571) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858267791) (lf 8265096208204882935862) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 7231979435594699227144) (lf 1941613) (lf 1941613))) (node (node (lf 14295441557) (lf 3539277) (lf 1153052362329145452) (lf 14295441557)) (node (lf 12953526455) (lf 9298113859841822457880) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 113263388508236) (lf 1728663) (lf 1728663)) (node (lf 141303419363565) (lf 1098966279539032078) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14765211796) (lf 3449251) (lf 14765211796) (lf 14765211796)) (node (lf 12886466746) (lf 13825064990) (lf 12886466746) (lf 12886466746)) (node (lf 1843421) (lf 1004393985898496014) (lf 1843421) (lf 1843421)) (node (lf 8121147447) (lf 855785095008075832) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 3252619) (lf 936849888971784234) (lf 1335443)) (node (lf 1053944578930204834) (lf 1080971125435793466) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311039013001) (lf 927847081589604398) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 122609506746436) (lf 16040927463) (lf 16040927463))) (node (node (lf 1207006482449645572) (lf 3244337) (lf 114361960480828) (lf 1207006482449645572)) (node (lf 16443138213) (lf 927836091439497240) (lf 16443138213) (lf 16443138213)) (node (lf 132506252353743) (lf 109963645616186) (lf 132506252353743) (lf 132506252353743)) (node (lf 130307900154029) (lf 114358738862092) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893319) (lf 3473751) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 1409054) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 9150593983432754987092) (lf 8120901705) (lf 8120901705)) (node (lf 141303419314353) (lf 1153019370671587342) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 417827) (lf 107213927677976) (lf 417827) (lf 417827)) (node (lf 106115288670369) (lf 105564659515438) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818524) (lf 14966980768) (lf 193520556818524) (lf 193520556818524)) (node (lf 13872496542763149099064) (lf 140750643003460) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 1153055656434892842) (lf 11074183301)) (node (lf 61026184060971) (lf 1080973874818842696) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 1135020364117164078) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960349040712) (lf 720654014831771656) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1006739465) (lf 3195197) (lf 936856487383826494) (lf 1006739465)) (node (lf 93694038668630720082395158) (lf 6863008534118911098904) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 138550948364346) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 140748897206284) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84122774184073) (lf 3309923) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 1008906378532012062) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 116009886015530) (lf 761883) (lf 761883)) (node (lf 16846315699) (lf 140751448162318) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368103) (lf 112163272884254) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 12215222326) (lf 55531042054213) (lf 55531042054213)) (node (lf 876647) (lf 950357389318963242) (lf 876647) (lf 876647)) (node (lf 8255332411) (lf 936842191987621924) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 1062963873080770608) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 14228414548) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 7527109351664846848054) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 140748226887688) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013723795) (lf 3342661) (lf 1153049061109858372) (lf 12013723795)) (node (lf 135801968418983) (lf 7822284261949826400280) (lf 135801968418983) (lf 135801968418983)) (node (lf 974937) (lf 9150593972437638709312) (lf 974937) (lf 974937)) (node (lf 1080995317913796814) (lf 130855843250188) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269787) (lf 3342703) (lf 1269787) (lf 1269787)) (node (lf 173731159212093) (lf 1135012667535654942) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056403) (lf 122606955347980) (lf 2056403) (lf 2056403)) (node (lf 139104664576213) (lf 1098969579281874982) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879637129) (lf 107215270019136) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 13691617356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1004407182319927344) (lf 1925283) (lf 1925283)) (node (lf 14020088509751603462204) (lf 1044949473765949476) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1106053) (lf 141303419248833) (lf 8707745999584586399782) (lf 1106053)) (node (lf 1044936280432214152) (lf 954870335600754742) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12101532535098123534344) (lf 1008906378532012078) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906676901) (lf 17181696060) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3326247) (lf 140749836877880) (lf 1006739467)) (node (lf 12550856883) (lf 83565970964504) (lf 12550856883) (lf 12550856883)) (node (lf 131405532717199) (lf 9150593966940080570422) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930661) (lf 936856483759947784) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220741) (lf 3457359) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 123155503644696) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 9298167931624653324364) (lf 2023623) (lf 2023623)) (node (lf 132507192074449) (lf 7010510423617259749390) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399830) (lf 3187075) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260921) (lf 14227767326) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980353229) (lf 1004407180038225934) (lf 16980353229) (lf 16980353229)) (node (lf 16577880247) (lf 140749837697080) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 140748897353770) (lf 1409359877)) (node (lf 97318390292645) (lf 900827140743299136) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 1116998268757737518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 17181573215) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080497671) (lf 3277107) (lf 1062957271447273532) (lf 2080497671)) (node (lf 16443187349) (lf 1116987275789402136) (lf 16443187349) (lf 16443187349)) (node (lf 132506252353737) (lf 112162668904506) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091597) (lf 96767761055756) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 819738705199775878) (lf 3318163) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638710399019) (lf 112155286683678) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 9298276022413756923988) (lf 14564368585) (lf 14564368585)) (node (lf 8892402629997261095088) (lf 114358739238926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1466531) (lf 918841536568459288) (lf 1466531) (lf 1466531)) (node (lf 869299194036617376) (lf 116559775957038) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345441489) (lf 17181179999) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956283577) (lf 134154378543220) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1105927) (lf 3408145) (lf 936849889374437424) (lf 1105927)) (node (lf 34637904994319) (lf 13423370312) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551710789) (lf 1117009263874179118) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 7231763262812585050120) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1225005487863463944) (lf 3375425) (lf 1062963874020294718) (lf 1225005487863463944)) (node (lf 93696104730989123407757334) (lf 8855256894083166552088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 7600977398250670227520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856897071) (lf 140749434142732) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349909) (lf 3228009) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260109995) (lf 864793387331960862) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 1004407179635572744) (lf 614427) (lf 614427)) (node (lf 66528306159701) (lf 1153052356020912142) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10847144907794593103878) (lf 136352529055774) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 1008908582655885370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 1004407181917274154) (lf 942147) (lf 942147)) (node (lf 16980598971) (lf 1153019372147982372) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7305658333200028598407) (lf 3162395) (lf 1153049059767681072) (lf 7305658333200028598407)) (node (lf 1450033) (lf 1135030264486920288) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 102266795671606) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315742763) (lf 936839991085285384) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 3342663) (lf 1062977069367787624) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 109961363914776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 136352327729216) (lf 679959) (lf 679959)) (node (lf 1974385) (lf 140753461166092) (lf 1974385) (lf 1974385))) (node (node (lf 3959644171) (lf 3457393) (lf 3959644171) (lf 3959644171)) (node (lf 35738356244511) (lf 1117002666804314142) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 116011227922444) (lf 2056347) (lf 2056347)) (node (lf 139104933028053) (lf 828759099197292592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15637733513) (lf 136350985551907) (lf 15637733513) (lf 15637733513)) (node (lf 6912860231) (lf 1080980470345105492) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 1062965522348212272) (lf 1876069) (lf 1876069)) (node (lf 141304224719085) (lf 140751448342564) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 1157563658807279808) (lf 1153049059096592422) (lf 1597573)) (node (lf 10994736881380318601250) (lf 12214255651) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 110514274869385) (lf 864793387331960878) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 1062965523287736382) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403045515) (lf 3309867) (lf 936856486981173304) (lf 10403045515)) (node (lf 16308986035) (lf 1008889885857398808) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092566125297806) (lf 136351656640566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408036) (lf 1071971069651173384) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 138548666662936) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 131955086458956) (lf 1777753) (lf 1777753)) (node (lf 132507191877809) (lf 936842190511226894) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12953329817) (lf 3416479) (lf 12953329817) (lf 12953329817)) (node (lf 1441187619047702584) (lf 15033171998) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 1071979316391034894) (lf 778319) (lf 778319)) (node (lf 66528440393785) (lf 17181179964) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 936856486041649194) (lf 2483134469)) (node (lf 96768634470564) (lf 1080971125838446656) (lf 96768634470564) (lf 96768634470564)) (node (lf 1663051) (lf 13422362670) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 140753326932051) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 3506487) (lf 134154378182716) (lf 5301985295)) (node (lf 134152768077972) (lf 918817891967942680) (lf 134152768077972) (lf 134152768077972)) (node (lf 1080987069898670280) (lf 9150539925943575281722) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 139104127590573) (lf 130852622024716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 3473761) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232307) (lf 131948911902750) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711950553) (lf 131956428636256) (lf 16711950553) (lf 16711950553)) (node (lf 1990771) (lf 8781505941087655018510) (lf 1990771) (lf 1990771))) (node (node (lf 1315106069256880132) (lf 1135014318682636312) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 565315) (lf 837769597792239670) (lf 565315) (lf 565315)) (node (lf 9445746397716005191888) (lf 116012436717604) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445854497302812229816) (lf 1099008062188847212) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 114361020940336) (lf 2617368583)) (node (lf 25841409253391) (lf 1135019269370642508) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 1135030259721961518) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 738678308946083848) (lf 16175145189) (lf 16175145189))) (node (node (lf 149536802701320) (lf 3506497) (lf 1153051259730493502) (lf 149536802701320)) (node (lf 135802102669491) (lf 7600896311467144855576) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 9298077853035035983936) (lf 134704738771141) (lf 134704738771141)) (node (lf 110620845065368920025317422) (lf 17180360716) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715631349897) (lf 3178861) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998013082) (lf 1116994970222805022) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810643) (lf 122609506254856) (lf 1810643) (lf 1810643)) (node (lf 66528306045013) (lf 140751448211476) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15503646887) (lf 1335326) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 1080969475228827712) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1062965521945559082) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 1062939679261163556) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852209157) (lf 3473695) (lf 1062947375842558002) (lf 40133852209157)) (node (lf 7583834161) (lf 15033983072) (lf 7583834161) (lf 7583834161)) (node (lf 1062970472298815684) (lf 9298023804341949300790) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16846266603) (lf 936845488643506184) (lf 16846266603) (lf 16846266603))) (node (node (lf 1243039678253408260) (lf 3457353) (lf 1071986467645800556) (lf 1243039678253408260)) (node (lf 1515577) (lf 112160387203096) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 112163608428616) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722695729) (lf 792721504877281294) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1532059) (lf 3178869) (lf 1532059) (lf 1532059)) (node (lf 34638576148527) (lf 1008918473160097822) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 14966980620) (lf 6510321741) (lf 6510321741)) (node (lf 139104664461525) (lf 114361021759536) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416491657) (lf 1409059) (lf 12416491657) (lf 12416491657)) (node (lf 13490512007) (lf 1080987067414872160) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 140749300293680) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609606910172) (lf 1153055656032239652) (lf 1153060609606910172) (lf 1153060609606910172)))))) (node (node (node (node (node (lf 155653) (lf 141304224751809) (lf 114360349851686) (lf 155653)) (node (lf 15637815433) (lf 105564055535662) (lf 15637815433) (lf 15637815433)) (node (lf 57729259987013) (lf 16644407416) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 116011227922492) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004103) (lf 3227941) (lf 1153029268692303922) (lf 13490004103)) (node (lf 16174817457) (lf 16107724912) (lf 16174817457) (lf 16174817457)) (node (lf 114912858300615) (lf 9298077847537477845046) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 114358336585736) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408787) (lf 3391821) (lf 1153051262549065832) (lf 14295408787)) (node (lf 1405158271937331224) (lf 8265096191712208519192) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1777815) (lf 131954818023496) (lf 1777815) (lf 1777815)) (node (lf 1657386792662138928) (lf 1044923084010487822) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10738679956) (lf 3375481) (lf 10738679956) (lf 10738679956)) (node (lf 105565935583414) (lf 1008919572671741982) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305045) (lf 17181696012) (lf 15101305045) (lf 15101305045)) (node (lf 2023543) (lf 114361155977266) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 3195139) (lf 936846590436851754) (lf 1204363)) (node (lf 129204227498123) (lf 918836583665786938) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668906181) (lf 1135009369000722478) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 140750239817790) (lf 7449927751) (lf 7449927751))) (node (node (lf 909820593553129611) (lf 3522863) (lf 1153051259327840312) (lf 909820593553129611)) (node (lf 12416606357) (lf 837764098891923480) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595533) (lf 105565599039546) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057873069) (lf 1153055654153191432) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080563207) (lf 3359063) (lf 2080563207) (lf 2080563207)) (node (lf 1515673) (lf 123156845821982) (lf 1515673) (lf 1515673)) (node (lf 6510288969) (lf 131955220676686) (lf 6510288969) (lf 6510288969)) (node (lf 141303419347121) (lf 8781442890692871716878) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 303139) (lf 3383707) (lf 303139) (lf 303139)) (node (lf 106115691323553) (lf 16912449566) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348696) (lf 122607358967856) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466164280) (lf 114362363936836) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 140751448391722) (lf 10000343173)) (node (lf 26941189349415) (lf 918844288233209928) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893214411) (lf 13690830894) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227529) (lf 74770817318920) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13825597578) (lf 3359035) (lf 140753326932028) (lf 13825597578)) (node (lf 34638441930791) (lf 1116976278525034520) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 131953878499386) (lf 1728707) (lf 1728707)) (node (lf 8855504637150434525356) (lf 114360349671436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573028832560988168) (lf 3195235) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558541550600218) (lf 864791188308672542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187708924056) (lf 136355548954736) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16443662515) (lf 1062963870799069198) (lf 16443662515) (lf 16443662515))) (node (node (lf 1876133) (lf 102265520603166) (lf 1876133) (lf 1876133)) (node (lf 1663171) (lf 1080963977670688822) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1004407181648838694) (lf 843877) (lf 843877)) (node (lf 8389615731) (lf 6272640672762163413028) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10134560903) (lf 3326229) (lf 936856486444302384) (lf 10134560903)) (node (lf 61027123585063) (lf 1080980471888609364) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323595) (lf 16643981358) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712081641) (lf 114359947821064) (lf 16712081641) (lf 16712081641))) (node (node (lf 10134659219) (lf 3227973) (lf 1071971073677705284) (lf 10134659219)) (node (lf 105015642841239) (lf 102264782405656) (lf 105015642841239) (lf 105015642841239)) (node (lf 9002984002601856041108) (lf 9298113881832055013440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192058063) (lf 140750642249740) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969822186296669536392) (lf 3162479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1423205656265465914) (lf 1008911876090232862) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056415) (lf 122606552645644) (lf 2056415) (lf 2056415)) (node (lf 13724936103172250566740) (lf 792724804620124198) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11208532105) (lf 100067101401142) (lf 11208532105) (lf 11208532105)) (node (lf 7822338331541218279556) (lf 13423181896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 140748897640490) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347516) (lf 1153025969217847332) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 155659) (lf 141303956250849) (lf 936853187238281254) (lf 155659)) (node (lf 1044931881714614408) (lf 918834384642424867) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 918834384642424878) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 17180549180) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490135177) (lf 3162407) (lf 882806686598266936) (lf 13490135177)) (node (lf 11289920815357227327522) (lf 16912449603) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405666967695) (lf 8855392018564662329398) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930667) (lf 936853185225015304) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268876933) (lf 3359055) (lf 1153055660864077932) (lf 10268876933)) (node (lf 1515703) (lf 116558433779736) (lf 1515703) (lf 1515703)) (node (lf 1827015) (lf 8265096220299510841420) (lf 1827015) (lf 1827015)) (node (lf 132507192107217) (lf 140748226936846) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14765260948) (lf 3473785) (lf 14765260948) (lf 14765260948)) (node (lf 12886466742) (lf 1008922871206674462) (lf 12886466742) (lf 12886466742)) (node (lf 14832804045) (lf 950352989393338382) (lf 14832804045) (lf 14832804045)) (node (lf 16712130803) (lf 114361558630456) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1597587) (lf 3260675) (lf 1153022671085568042) (lf 1597587)) (node (lf 1053936882281627786) (lf 12482723875) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 954868679756480558) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 129756533751916) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3162419) (lf 1062953972912341052) (lf 1171471)) (node (lf 16443138197) (lf 954857689203769368) (lf 16443138197) (lf 16443138197)) (node (lf 123709085556937) (lf 7600977394952135344186) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091621) (lf 140747017928716) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282175639) (lf 3539287) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 100059182383134) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 123159530176596) (lf 5973286937) (lf 5973286937)) (node (lf 132506789224625) (lf 7010591488410552565774) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351843) (lf 878301993096364056) (lf 1351843) (lf 1351843)) (node (lf 141300197695665) (lf 109962706092078) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818520) (lf 130856850292846) (lf 193520556818520) (lf 193520556818520)) (node (lf 141303956300021) (lf 127557308776552) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 936846590839504944) (lf 13221666949)) (node (lf 34637904994343) (lf 1117002671837872200) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 13825065006) (lf 13893197963) (lf 13893197963)) (node (lf 13282196222757368004680) (lf 6051171642093026263048) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3288457229) (lf 3244349) (lf 8707746012778725933118) (lf 3288457229)) (node (lf 93696104730989123407855654) (lf 7600878297068635340824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 8855337980866691924032) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 96761050169356) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 3342691) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001528610995) (lf 1116992771199516702) (lf 138001528610995) (lf 138001528610995)) (node (lf 680011) (lf 122604673400840) (lf 680011) (lf 680011)) (node (lf 9224480056519836713138) (lf 9003056021156922195982) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 56628540203047) (lf 116561319460894) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734143692805) (lf 864793394579767354) (lf 46734143692805) (lf 46734143692805)) (node (lf 942183) (lf 950360687853895722) (lf 942183) (lf 942183)) (node (lf 8255266875) (lf 1153014974101405732) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208351879) (lf 3473689) (lf 1071971072335527984) (lf 11208351879)) (node (lf 91277957880799342247591950) (lf 14228676692) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960662733) (lf 7822257256844736544822) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 936838891573641224) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 1153051260133146692) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 9150449835259330035736) (lf 105015642742935) (lf 105015642742935)) (node (lf 729111) (lf 123158187999296) (lf 729111) (lf 729111)) (node (lf 131957436268750) (lf 17181573132) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 2080595987) (lf 3375473) (lf 2080595987) (lf 2080595987)) (node (lf 1564735) (lf 12885426206) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 122607358050316) (lf 1728667) (lf 1728667)) (node (lf 16980549875) (lf 114360619106346) (lf 16980549875) (lf 16980549875))) (node (node (lf 15637815463) (lf 112163273670732) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 1117005968829251662) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 114361021128752) (lf 1990851) (lf 1990851)) (node (lf 141304224768245) (lf 1062963872275464228) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1138821) (lf 1157563659344281824) (lf 1153029267886997542) (lf 1138821)) (node (lf 1400875) (lf 1135007169977434147) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123517960) (lf 1116992771199516718) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443547845) (lf 114361960652862) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3162411) (lf 7231979461982978293816) (lf 2885787659)) (node (lf 12282388627) (lf 837753097467183128) (lf 12282388627) (lf 12282388627)) (node (lf 131405532684431) (lf 9298167919530025418806) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722662989) (lf 1153029265873731592) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14295408773) (lf 3490127) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719513) (lf 131951596797976) (lf 106115288719513) (lf 106115288719513)) (node (lf 1630359) (lf 123158993305676) (lf 1630359) (lf 1630359)) (node (lf 132507192074417) (lf 936839991487938574) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399822) (lf 3219847) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356260913) (lf 1080987063388209182) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810637) (lf 116012436537358) (lf 1810637) (lf 1810637)) (node (lf 16577781943) (lf 104464342564924) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 936853187506716714) (lf 2483101701)) (node (lf 130304007577771) (lf 918841539252813888) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 1135012667535654958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 17181696208) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239495) (lf 3326259) (lf 140750642249788) (lf 3154239495)) (node (lf 16443023509) (lf 11543969816) (lf 16443023509) (lf 16443023509)) (node (lf 1008921229322191048) (lf 7822347331036307374138) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104396091565) (lf 10737909772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 3375457) (lf 1253401) (lf 1253401)) (node (lf 67624193466427) (lf 113254932529182) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711885013) (lf 136353669906516) (lf 16711885013) (lf 16711885013)) (node (lf 9445818464107209818288) (lf 1062927584633257998) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1351717) (lf 954870333587488792) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 131952938975278) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709622460577) (lf 17181696160) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956185273) (lf 17181573280) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1006706695) (lf 3440913) (lf 8707691961886615994416) (lf 1006706695)) (node (lf 61027123601455) (lf 954875284275494988) (lf 61027123601455) (lf 61027123601455)) (node (lf 42336231399437) (lf 1135023662652096558) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016103) (lf 936826796945555464) (lf 16712016103) (lf 16712016103))) (node (node (lf 149534520999944) (lf 3408193) (lf 1071971073275052094) (lf 149534520999944)) (node (lf 105015777091763) (lf 9297978751853001097240) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974708232082422267924) (lf 8265060184905422045248) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856700463) (lf 140749836845068) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119307817394325) (lf 3260777) (lf 119307817394325) (lf 119307817394325)) (node (lf 855786745484361882) (lf 918836583665713182) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007643) (lf 114358336774152) (lf 1007643) (lf 1007643)) (node (lf 68727329415253) (lf 1153055654555844622) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10847144912192639614982) (lf 138549404860446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 1080966176693944378) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 950367284923760682) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846315707) (lf 936849888569131044) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122313) (lf 3359007) (lf 1153051258790969392) (lf 1122313)) (node (lf 4362477615) (lf 15033172003) (lf 4362477615) (lf 4362477615)) (node (lf 1062963875027697860) (lf 7527136373262611120182) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449960491) (lf 936842190108573704) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243006692703223812) (lf 3375433) (lf 1071984268622545000) (lf 1243006692703223812)) (node (lf 9076653869361651925142) (lf 7600977376260437671960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 138551351017536) (lf 974919) (lf 974919)) (node (lf 62129856946281) (lf 140753863868428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10404224882845061103626) (lf 3482023) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211759) (lf 1135017065582231582) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956932425629850) (lf 122608297689100) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980582645) (lf 96767761154096) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416589989) (lf 136350985904248) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 1117009267364134996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1071979318672736304) (lf 7315726437) (lf 7315726437)) (node (lf 141304224653533) (lf 1153049058962374692) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1138823) (lf 1157561459784024256) (lf 1153051258119880742) (lf 1138823)) (node (lf 10994736874783047434250) (lf 13087719478) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912455614601) (lf 918836583665713198) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 1071972722542493758) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3326251) (lf 1153029269094957112) (lf 11476787339)) (node (lf 133603213631667) (lf 1134990677302820888) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 138550679928886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144652) (lf 1098992667415445512) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297241) (lf 100067101294622) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288981) (lf 136353133035596) (lf 6510288981) (lf 6510288981)) (node (lf 141303419347177) (lf 1153014972625010702) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15100813465) (lf 3441021) (lf 15100813465) (lf 15100813465)) (node (lf 1441187619047702576) (lf 1135039055815114782) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778271) (lf 140751649488910) (lf 778271) (lf 778271)) (node (lf 66528440295481) (lf 114361961283646) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 1153029268155433002) (lf 4630618117)) (node (lf 1062946280693907620) (lf 1116999922857476160) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302231115) (lf 927853678659469358) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 140753327775852) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 3178809) (lf 17181573180) (lf 43433863667727)) (node (lf 134152365310100) (lf 927825091356901400) (lf 134152365310100) (lf 134152365310100)) (node (lf 1080987069898653896) (lf 9298113878533520130106) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 130307497500845) (lf 17181179916) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064422427) (lf 136347495284766) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272217) (lf 9298276029010826690656) (lf 15101272217) (lf 15101272217)) (node (lf 7986913395) (lf 1153025967741452302) (lf 7986913395) (lf 7986913395))) (node (node (lf 1315106069256880132) (lf 10200834072) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 581699) (lf 900819992575541302) (lf 581699) (lf 581699)) (node (lf 8302034753247350751392) (lf 140751649669156) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9187586568371679461560) (lf 140753327358060) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4764852231) (lf 3178773) (lf 1062946276330930224) (lf 4764852231)) (node (lf 61026049810471) (lf 13691543628) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153092) (lf 15033172014) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835899593) (lf 747685508200841224) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1204243) (lf 3522881) (lf 9003083069142965534782) (lf 1204243)) (node (lf 105015777091751) (lf 7822257240352062128152) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 112163071557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 13503521126143666798638) (lf 114361960480780) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 119307817394313) (lf 3195245) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126002723126591642) (lf 1135009369000722462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 140751649439752) (lf 1810635) (lf 1810635)) (node (lf 68727329300565) (lf 792723705108496420) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 127005875298439) (lf 548894) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 12886310976) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1071972721200316458) (lf 1876163) (lf 1876163)) (node (lf 68727732084797) (lf 140748494700580) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4899151881) (lf 3490079) (lf 140749434224690) (lf 4899151881)) (node (lf 1369155863667154990) (lf 1117024662070427760) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1695823) (lf 105565330604086) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1153018270757289992) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876947) (lf 3490121) (lf 140753327751276) (lf 10268876947)) (node (lf 35737953558553) (lf 8855364980474223640600) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 113263120072776) (lf 1777875) (lf 1777875)) (node (lf 1657386792662171752) (lf 87970460172302) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12550627475) (lf 3195253) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148511) (lf 1080976068271767582) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389402717) (lf 127558314950668) (lf 8389402717) (lf 8389402717)) (node (lf 16980549861) (lf 1062946279820984368) (lf 16980549861) (lf 16980549861))) (node (node (lf 15637880997) (lf 1409187) (lf 15637880997) (lf 15637880997)) (node (lf 15503843527) (lf 1117015864433901664) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 140752455073840) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054703836) (lf 936842192121839654) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 90119) (lf 141304224686305) (lf 1062940778772791334) (lf 90119)) (node (lf 15637880969) (lf 107215269134382) (lf 15637880969) (lf 15637880969)) (node (lf 40136939708425) (lf 16912842876) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 14161674300) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268778629) (lf 3260709) (lf 140751448457266) (lf 10268778629)) (node (lf 131954281685164) (lf 1135043458626453624) (lf 131954281685164) (lf 131954281685164)) (node (lf 131405666967755) (lf 112162400469046) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 1062924286098374664) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876933) (lf 3440973) (lf 1153052362060709992) (lf 10268876933)) (node (lf 1405189058732695606) (lf 8855392002071987912728) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728711) (lf 136352864600136) (lf 1728711) (lf 1728711)) (node (lf 1657386792527921200) (lf 1062937482520002574) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 120957017735316) (lf 3408249) (lf 120957017735316) (lf 120957017735316)) (node (lf 105565935583414) (lf 1117005965339246622) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305037) (lf 122606285078542) (lf 15101305037) (lf 15101305037)) (node (lf 8121147507) (lf 140749435043890) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1335435) (lf 3219847) (lf 8707664936990316838954) (lf 1335435)) (node (lf 129205167022219) (lf 918841538850160698) (lf 129205167022219) (lf 129205167022219)) (node (lf 119310502109321) (lf 12482723886) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 140752455188542) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489035) (lf 3178801) (lf 1153052358839484472) (lf 5167489035)) (node (lf 16443187379) (lf 900814493675225112) (lf 16443187379) (lf 16443187379)) (node (lf 123709085573321) (lf 7822320309438543102010) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127639757) (lf 87970459795468) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691241495) (lf 3408215) (lf 3691241495) (lf 3691241495)) (node (lf 2039993) (lf 131952938975262) (lf 2039993) (lf 2039993)) (node (lf 8120967257) (lf 136353267253326) (lf 8120967257) (lf 8120967257)) (node (lf 132507057660081) (lf 1153018271159943182) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 319523) (lf 107212584501272) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 100067101294638) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348696) (lf 116011228725310) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466033208) (lf 1044942876427747396) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 1153049059365027882) (lf 11074084997)) (node (lf 34637904994347) (lf 954873085252239432) (lf 34637904994347) (lf 34637904994347)) (node (lf 15772262603) (lf 1008919572671741998) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642313) (lf 114358336192520) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13825597574) (lf 3440955) (lf 140753461166140) (lf 13825597574)) (node (lf 31339772698647) (lf 1134990677302951960) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990867) (lf 9298276008120105762874) (lf 1990867) (lf 1990867)) (node (lf 9298240007368015970476) (lf 140748628738060) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330573028832560971784) (lf 3228003) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178115550791936065562) (lf 918834384642424862) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 761931) (lf 138554572243056) (lf 761931) (lf 761931)) (node (lf 16846348531) (lf 1071971070053826574) (lf 16846348531) (lf 16846348531))) (node (node (lf 11611185285) (lf 107214866432030) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 1116992774689718326) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 140751649685542) (lf 876645) (lf 876645)) (node (lf 8389615723) (lf 6567788577942053109796) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 1153029268558086192) (lf 11208302727)) (node (lf 61026049777679) (lf 1117009268907638868) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 16912449582) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 1071944681372106760) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403094675) (lf 3260741) (lf 140751448604740) (lf 10403094675)) (node (lf 135802505322675) (lf 7527136356769936703512) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002017000365523092) (lf 116561118134336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1080995317913796814) (lf 127557308317708) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1423205656265465914) (lf 1080969471201902622) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1826971) (lf 122606686879756) (lf 1826971) (lf 1826971)) (node (lf 139104933028083) (lf 114360350670886) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15637733541) (lf 107214598930486) (lf 15637733541) (lf 15637733541)) (node (lf 8412634141899923931268) (lf 1008918478260535372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 140752455024682) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 936856485638996004) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 548875) (lf 141303956250817) (lf 1153025969352065062) (lf 548875)) (node (lf 1044936279761125512) (lf 918834384642531382) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532535098123534404) (lf 927841584031383598) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16443613413) (lf 17181597756) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 3211559) (lf 114361557811256) (lf 900803497552822404)) (node (lf 11289920813158002606098) (lf 16913031292) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532717255) (lf 9298113876334496874550) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722712141) (lf 8781505937789120135176) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 117108257235077) (lf 3408207) (lf 1153055660998295662) (lf 117108257235077)) (node (lf 12416639129) (lf 9150593950447406153752) (lf 12416639129) (lf 12416639129)) (node (lf 2023647) (lf 116561923440716) (lf 2023647) (lf 2023647)) (node (lf 132507192107185) (lf 936838891976294414) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 34636696870935) (lf 3506553) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819316918) (lf 1117009263874179102) (lf 12819316918) (lf 12819316918)) (node (lf 16980353237) (lf 1004399483456716814) (lf 16980353237) (lf 16980353237)) (node (lf 16712130791) (lf 1062950677867495480) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 114360618287146) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 12482797626) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 1008911876090232878) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 17181573203) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080497675) (lf 3195187) (lf 140750239547452) (lf 2080497675)) (node (lf 12416491669) (lf 1008900884732313624) (lf 12416491669) (lf 12416491669)) (node (lf 132505178579145) (lf 9150503897146556252218) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823949) (lf 90170691190796) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282159251) (lf 3359067) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 105557411610654) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 9150666041026793046100) (lf 8120901657) (lf 8120901657)) (node (lf 141303419117745) (lf 936849887092736014) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1368227) (lf 878307490654584856) (lf 1368227) (lf 1368227)) (node (lf 141300197695649) (lf 112161729380398) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709890896033) (lf 17181179987) (lf 123709890896033) (lf 123709890896033)) (node (lf 141303956299961) (lf 129756332032108) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 1153019372953288752) (lf 13221798021)) (node (lf 26941189316623) (lf 1135017070347386952) (lf 26941189316623) (lf 26941189316623)) (node (lf 8634004080183119200394) (lf 1008922871206674478) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 6272532570977943535624) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288457225) (lf 3277117) (lf 1153029269497610302) (lf 3288457225)) (node (lf 93696104730989123407855638) (lf 7822239225953552613400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 9150485886046581620800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856929871) (lf 114361020841996) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 101715631349911) (lf 3178857) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911211163) (lf 1135007169977434142) (lf 105015911211163) (lf 105015911211163)) (node (lf 679963) (lf 1004380791356112904) (lf 679963) (lf 679963)) (node (lf 2007157) (lf 1153049057485979662) (lf 2007157) (lf 2007157))) (node (node (lf 10846928735012479320070) (lf 123156241842206) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 900822191598796858) (lf 55531042086981) (lf 55531042086981)) (node (lf 942187) (lf 116009885728810) (lf 942187) (lf 942187)) (node (lf 16980599027) (lf 936845490522554404) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355835527) (lf 3490073) (lf 1098992670099800112) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 1080987068958376032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629957) (lf 9150422830154240180278) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 1153011673687425032) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3211591) (lf 1153052359644790852) (lf 1220629)) (node (lf 135802505322663) (lf 105563317338136) (lf 135802505322663) (lf 135802505322663)) (node (lf 680007) (lf 9150666030031676768320) (lf 680007) (lf 680007)) (node (lf 131957436235982) (lf 140753058463756) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2080595979) (lf 3408241) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244535) (lf 927851479636181022) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 122607894986764) (lf 2056395) (lf 2056395)) (node (lf 16443662549) (lf 140748898172970) (lf 16443662549) (lf 16443662549))) (node (node (lf 12416508041) (lf 123158389948512) (lf 12416508041) (lf 12416508041)) (node (lf 5302198343) (lf 13825835086) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 116012436815920) (lf 1990819) (lf 1990819)) (node (lf 141304224768237) (lf 1071971071530221604) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1204357) (lf 1157563659344281792) (lf 1071971071664439334) (lf 1204357)) (node (lf 58827831894059) (lf 1135007169977540662) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614661) (lf 1135007169977434158) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 116012436930622) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3195179) (lf 936853188446240824) (lf 2885804043)) (node (lf 16308953267) (lf 864774695634059288) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092566125297862) (lf 123157516910646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 1044949471886901256) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1745045) (lf 3539279) (lf 1745045) (lf 1745045)) (node (lf 136902151184567) (lf 9298275989428408090648) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023575) (lf 9150666036628746534988) (lf 2023575) (lf 2023575)) (node (lf 141303419363537) (lf 1153012773601722382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960982613777367054) (lf 3375485) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 1117015860944044062) (lf 35738356228145) (lf 35738356228145)) (node (lf 2072797) (lf 122609506304014) (lf 2072797) (lf 2072797)) (node (lf 1117028513516142774) (lf 13959954492) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8707718980185845383210) (lf 4630585349)) (node (lf 130303739125925) (lf 954870336271843392) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 12885426222) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 1062977069569114216) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 3359031) (lf 127557308317756) (lf 3154370575)) (node (lf 101167016476820) (lf 837753097467314200) (lf 101167016476820) (lf 101167016476820)) (node (lf 1080978823360118984) (lf 9298086856935755857978) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057627309) (lf 104464342564876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759301653) (lf 3408225) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064487979) (lf 116553870065694) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 138552693194836) (lf 14564368537) (lf 14564368537)) (node (lf 9445818464106941382832) (lf 140747018305550) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 160531180961796) (lf 1080971123154092056) (lf 160531180961796) (lf 160531180961796)) (node (lf 1153027620231119008) (lf 136350985551918) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441441) (lf 950352990869733412) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445854497302812360920) (lf 1099005863165591656) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 1153022671488221232) (lf 2617319431)) (node (lf 61026184060943) (lf 1008918479804039244) (lf 61026184060943) (lf 61026184060943)) (node (lf 59929625468997) (lf 14227767342) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257865) (lf 1152999579059339272) (lf 15638257865) (lf 15638257865))) (node (node (lf 149536802717708) (lf 3440961) (lf 140751448555582) (lf 149536802717708)) (node (lf 101717107957927) (lf 100065759117336) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 8855355995265201438784) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503521126143666995278) (lf 13959135244) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715094446217) (lf 3309929) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998078634) (lf 954865381221548062) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608356753915930) (lf 116012436488200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727597867109) (lf 114359947919380) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88859811120685952352403462) (lf 138551552344094) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 1116994973712973882) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 116012436766762) (lf 1892581) (lf 1892581)) (node (lf 16846250171) (lf 1153022670682914852) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1677795335) (lf 3408159) (lf 1153052358302613552) (lf 1677795335)) (node (lf 62126769446959) (lf 15033720928) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472298815690) (lf 7600923349557583544374) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7181262891) (lf 1153014972222357512) (lf 7181262891) (lf 7181262891))) (node (node (lf 10182981044251920580612) (lf 3408201) (lf 1099005866386817128) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 8265060162915189489688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 8265060189303468556360) (lf 581655) (lf 581655)) (node (lf 62129856946225) (lf 738678309348737038) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 3506545) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 13422362654) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 122608700391436) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 855780696961564720) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879620745) (lf 136350985551939) (lf 11879620745) (lf 11879620745)) (node (lf 13893181639) (lf 1135023665873649748) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 140749300195376) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975724) (lf 1153051257985663012) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1204359) (lf 9482761497348356702400) (lf 1153052357631524902) (lf 1204359)) (node (lf 10994736881380117200906) (lf 900827140340645946) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013061) (lf 954865381221548078) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 1071979319612260414) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3359023) (lf 1062963873617641528) (lf 13624270987)) (node (lf 133603213598867) (lf 10200793112) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 8265006138411358617658) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590604) (lf 140751448113160) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3691192343) (lf 3473749) (lf 3691192343) (lf 3691192343)) (node (lf 1581241) (lf 109962706092062) (lf 1581241) (lf 1581241)) (node (lf 5973385289) (lf 138552156323916) (lf 5973385289) (lf 5973385289)) (node (lf 132507057856721) (lf 792711603769704462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15101075617) (lf 3473789) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047669808) (lf 16107044894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 140752454795278) (lf 1843423) (lf 1843423)) (node (lf 66528306077753) (lf 1044939577892864062) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 1044949474168602666) (lf 2483200005)) (node (lf 129754184655018) (lf 1135014321366990912) (lf 129754184655018) (lf 129754184655018)) (node (lf 7181279307) (lf 1008918473160097838) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 140753461993582) (lf 1908841) (lf 1908841))) (node (node (lf 9597698182) (lf 3211577) (lf 1062977062656868412) (lf 9597698182)) (node (lf 134152767963284) (lf 954846689523777560) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728595) (lf 116560715481146) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 90163980304396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573011789929414664) (lf 3514795) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 67624059232299) (lf 138546786975774) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885001) (lf 136354475212896) (lf 16711885001) (lf 16711885001)) (node (lf 7852679219) (lf 936856484162600974) (lf 7852679219) (lf 7852679219))) (node (node (lf 1417381) (lf 10939990040) (lf 1417381) (lf 1417381)) (node (lf 614467) (lf 918834391085056054) (lf 614467) (lf 614467)) (node (lf 9445746397716005191840) (lf 140752454975524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445854497302006923448) (lf 1099009161700474990) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 2617434119) (lf 3195157) (lf 140749300006960) (lf 2617434119)) (node (lf 61027123585067) (lf 13691805772) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249052438445024641036) (lf 1117024657037197358) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16712016101) (lf 792721504474628104) (lf 16712016101) (lf 16712016101))) (node (node (lf 1543675923) (lf 3547567) (lf 1153052359242137662) (lf 1543675923)) (node (lf 105015777091735) (lf 8264979098121896673304) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406084) (lf 9150512907644345892928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13503521126143398363182) (lf 1071961172301299724) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6789122479188201341064) (lf 3244397) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227823600260169882) (lf 12482723870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 122605076070412) (lf 2056413) (lf 2056413)) (node (lf 13724936103172250681444) (lf 114360216453156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1035927981061849222) (lf 1597470) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 954873083708735560) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 1098994318964588586) (lf 1876131) (lf 1876131)) (node (lf 68727329366077) (lf 936853187104063524) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9740205143286557491204) (lf 3522847) (lf 936853188043587634) (lf 9740205143286557491204)) (node (lf 12953460909) (lf 1135039060579942512) (lf 12953460909) (lf 12953460909)) (node (lf 12322848423038629232654) (lf 8855337975369133785142) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726059) (lf 936846588155150344) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876947) (lf 3293515) (lf 140753461969006) (lf 10268876947)) (node (lf 66524816023607) (lf 9150512885654113337368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827033) (lf 9298113886230101524552) (lf 1827033) (lf 1827033)) (node (lf 13577312605488510992432) (lf 855771899660582926) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627467) (lf 3277173) (lf 12550627467) (lf 12550627467)) (node (lf 34638576082975) (lf 1117004865827602462) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241820749) (lf 130856849883148) (lf 6241820749) (lf 6241820749)) (node (lf 16980549845) (lf 1071953479075741744) (lf 16980549845) (lf 16980549845))) (node (node (lf 15637717129) (lf 1409091) (lf 15637717129) (lf 15637717129)) (node (lf 13893165191) (lf 1135030262943416416) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 950363986925699122) (lf 7315693637) (lf 7315693637)) (node (lf 1153060609204256988) (lf 1153014974235623462) (lf 1153060609204256988) (lf 1153060609204256988)))))))
set_option maxRecDepth 524288 in
private def p41242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c14748639cb239fc0708623034e355c6ad822d045217a43448685065e0d3c74d828b115e209c44781d10872099c0298e55005e03b428a84970191217e74c804f1c8e3a4c23a845b17d521063928e9e907322b44c988bc8d330a145d544579d3e465422b45a5855639fa164ce730d320b240fc8e968aef17f442342c9a32a07d474182c51d1a3a1416487df1d323a7c22bc3a710bd0b260fa8e830c461e7c2fb847b1cb2218c3268403235e1d944bd8823111a07d4741879f0bee11ec72c862310c6193420191af0eca25fc41788e70c920b24163874f2362139422b8e9289cb0f04027861907cd115e23d8e59080646bc8ca81f51d061e7c2fb874f1ab235546ab83bb078e0104205840507ae13ec4928929108220e449a891109ca15dc5fa8e9908ae16945fb8e9f10062fc25fac9650de6188c6ac86130d8a19b433c867f1d3639d48b5918f0dc210f423f4577a32a2fd2272c4e709ca15dc2c785850a6a169c69e51b188f6396422891b11d260eec02083d6a36307d474182c51d1a11ec6ab83c1009e18641f4858d09c614d429886f31d3e0e9c40e51af89961334749897d8782013c30c83e890c746540fa8e830f3e17dc23d8e5912a2209c465895d12fa1d943af84cb099a173c74983c1009e18641f5845110c61a7c74c495586961bba431ce8506d60e4474f885f8e4a0a1a34cce7308f639648ca81f51d0607e474b85f70f3e188c42f84cb099a3a4c1e0804f0c320fac1f4845108061934742895112aa209c417895d11823a7c8d886f30e4a1c6474c8e9b0fbe19bc34c485f9ce607e474b862303ea3a0c3cf85f70e9e11ec72c8d5710c63a4c1e0804f0c32217c324864d0de6100c1f483e70b1a138c29a8531235e0c1c45f882712fa1d943ed8e9f1cca0ec440f51af8de60e4440e8e9e90bf069c4a789511046209c446885f087200048d7486383f23a5c31181f51d061e7c2fb81a708f6396402088630de619244a789511046209c446885f087246be00480f890c711ec72c804103f23a5c311919503ea3a0c3cf85f7034e218c411888d03a246c445f882712fa46bc3b251b19d060c1c1c88286a35f46543ed91af1d321f7c74251af8c261b0c33c867f22d5218e1dd85f711c2253c4bd83d70c921d9422886970fb61b1c74c48339066218a2fec993112911ee8ca81f51d0617f474c861303c207e415482b51ce63a5c7428e7f1d3a069c31182c30bee1cfc23d87db1d3e1c9436186790cfe3a6c73a825d066e074414691ad911e469e4ca88ae88f71cfc0d581f508f63a0a2fec1f51d060aa415a8e851cfe3a743ef81ab0e7e17f423dc1e103f239cc74b82c30f3e1d7c4bd8823111a22b421c8009051d11d623d855d08e946968a7818aa32b4654749861904723a647428e47046639d40e380950ce6469472c91a71cfe0aac74e85fd1d3a1f7c72c8039012a19cc6ab91ad0d3e02ac4b0884d926621328d6c3c108a20f9c1f591ab8a6646a62c884e2a34f00e41e0809503520cdc070821f112a208c423885d015603e422884cb07d5469633981a9055e0aa415a8e831cfe3a7419b85fd0fbe1cfc10f88951132208c41588c912f622c41b2875f05fe0a328cace47046639d404a82391d3219cc0d48e850bfe116c01e91a51cfe0cdc10f91951129469601e83bb05520aac72c8e9d099a02ac1eb91a3909623964c188e4a32b208c8ca51a1812a02aa8cfc0951c8d4676143919b874a39928ccc95f232f260c4425195908e02aa4a3c82b128e17528c9ce551d3602748c8c68504591b2e2c285310b791b1e36385d90d95463e0d4805b04b6074a8c6c851018f269443a40c5818a0074063510fa21e44228c5c0570c46074a8c4c1130319443e88686f5221d461e33581f90c0e09028c2c1c702260afa8c1c1792303028c2ba517f8e8a18243c1517d833e45ee18f83b8a2f313fc27e809b013e15d28bbc179031545d604e867f046145ce31b86790de126361cf883d9312262c46b483b931a263c41d883d11f621bc20984f7028545c64c6916f92ea23ea8b6ce731cf6091473a516b9cea097474d51698b3e130c2988518a273167c2518445093110962d091388833109420c85189aeb1a143754d739ae635d428c516786960a842f38230a2cb179c11551638d0e08b28b0d1550dcd457e1ae915d8fae1f542f8515b87f20fec0ef44398c460752219c4390a0210ca8acc3c109ba18541f55157816e45428aac6830d0215d28a9c54102c9454654980bb1531453e0bb8179005d45362a08166a29724dc8a4c99b1235451e4cd8936a28b10f422f5143889a127a8a0c1ad035e083a48ac83d122944ee29c84a707ee44dc89d8437089618ac33386e8a27f0c940888164a27b16841fb84450942126289dc59f094e44e61fb849ca26f0fdc2cf84a7093144d62cf84ad0b0e16ea899c7d30ff944c622284708ddf1a1411846ed8dde1784376512f8b2e0632896c875134a219a1abc31d0a86059a0b4c229045a05ec34386890ae9057e0b4850502bd0d561ab857306a91ae60e0866104151a9e35386b90be144ae35486bb0be144a60468434a24f14bc18087a6a23f0ddc88f5125864a0592891c5990a3a15e42d451218af616aa88fc1270325447674d8e990dee39ea88dc5990a5216b288cc57b222f166488ac5290b49444e0d4825f0666086a888c1a50375) (ReplayFast.packedGroup 6 0x6cc0058e6d034a0b5415282a71cb23a1474e88af10be39d45ed83331d1a472c74f485f801639b40d28e85007e06dc442898312be180c8ed86850cfe217c8eb51db9cf6391c0668e55013a08c28ebce991d3644748acc66f0d3522be0058e6d034a39ec72c803f036e22144c188cd1ce60cbc5ed8bd51ce90b5644a888d001639b40d282c1115e0b540e7861d0b8a172c3138e8d0002001c74d81bb043a220c73a89950d0a22a47428395232a09f25edc895111a086c10c85cb000e074a5eac32f06963a341ca8362979b22144c188cd06c52ed60d28218975708c473a49eb8de61b02457c00b1cda069416082d703a239ca453c5330a31208e00584571cd91f06440800b1cda174e01d8457834a06da10bc03b03c706942fd81bc807301348ac400b837e115c5ed81e31d06002c73a80391cf61f0410b8247115e3a345fa8e850732174a3e0cbdb001639d422b86751d3618dc3398e990cda46544488bb488af2f6c0f38e9703c63a0c01c8e7b1756187c74d8e850732229c22b82ab1d1a27ac171832f115e208a3dcc7b90a061f025d5ce8517b6079c74b81e31d0600e473d8399114e0aac74e85f70f3e115c74682e3115e208c19789eb1d361be413e86491156254e4c1895293d72f6c17188af03c63a0c0f38e971d3a1e7c0d6863717562edc0ef801f0542179c3a491950f72203c5da48af97b6002c73a80391cf606b48eb4457801639d401c8e7b048e115c41148a7807239ec5ed81e31d060e640058e751cfe0cdc41182470ba63a32411c1c5007239ec5ed81e31d060e640f38e97001639d40d4821b112a208c45388c904fa0d9437986f90df61f6c74d8e990cf21b0a2e9c1c503862f6c0f3800b1cea00e473d81ad0496092474d8e550c6e01b40ef89eb179a174c5ea8891115d174e5ed800b1cea00e473d824b1d3618dc0f38e970df6174c8ca49eb870627ac8af91d982fe05f401751d78496092474d91cd9caa18dc8e3c06d03bd464e31586790e121ba28b2c1a9111a22540e98007043921264ca884897b706fc01c800b22da2ee2459c5e70dd1217e3ef8e9890432084008400b80163a0c01c8e7b10be0e64742485f807239ec8e6885f1d1a22cc73981e7037e00e473d81ad23b608a4116867f0d0a3a6c3998bdb176a0e0c12b91d91ca922ce42f8e8d037e002c74181ad11660b0c73f834b0452217c746800b1d0622cc1618e7f06960b040df81ad004a459415048b3807239ec8e6885f1d1a06fc01c8e7b035a08a411686851d3609445d58383174d217e0df800b1d0600e473d81ad1166208c446885f1ce6069c12682c503a2073c313805b2325217e8e391d7037e00e473d81ad23b6217c5da51db83ce3a5c0df80391cf606b437d84391d314766036822d0bc2077a8e3c0391cf647344598823111a471c0058e83007239ec33f86851d361ccc12a81e71ce6069c162862703a122ce0df80391cf606b445391d711661bcc13e885f84aa217a459c8b323af00e473d91cd813a27c2459c8c9114e00e473d88b3238e1a1474d911d04aa09f28e3c1bf23ad27c672a80cd1c8d22ce0e281bf035a19fc11786c30fb60cbc1b28e84915f1ce41d48e64915b3a7c413c62b0e221ba20fec1a705860a32005c1fd0d0a002a0fec1e31ce6069c0fe8e97007239ec74d86f9037e0ac41518e851d3a39fc2fb873f001619fc74c87330fbe27c48e3400b801606fc19781ad045520964128010801747340058826905f260c466482783c639cc0d382b1055e3a7472c873f01c20a42005c1e31ce600e473d81ad0016093c1288e551d36027434281bf0459002e00582b11d39002e0f18e73115e209c44781a703fa3a5c31181d300b6395404e800b116620bc4a488ad104623240d685f70e7e1754336822d046e3a1474c87df06d1475e0d6822ca3ab1a1c2ba51d388de119c2ba51d190ba473e4c988ac90e3051441fc83f10e147361518e7ea3970e8c1c349818ade11da419c76301f220cc4c051c99162260c44c51c388a2470a8e3c66f0c3e1a6c2ea895b1326250a8e2c3871d191fde3fb855f0ffd470e26584cd23830fac74951bf80de14628dec3c107d546ee4b3897ea373265445451b79d36395404e86ee92c70e641b14837906e258a8dac993111946ce2fe821ea363114405548918e163a7a415c82b112125362ea8837129946be339821aa32b1bcc374516b8d82356633d867d0ae9355633c86e897eb39d473d916d048e0b8c746497b911a264c45348bd8be200bc0ee85f1005e1e5409882f88ba719e474c45a5911e11ee4ca88968073078401c445786663a1221cc67f045900e601c8e8485930384145403980723a341648e9d08720cc42d24439a32a00e42e98e7505923a7445e8e7303ea3a0c01c8e8d058a0b2474e81a708f6396404e8e5503f20aac02d8e971cfe10e4070845691cf20bc45948bd835a08a48b182ab10c705ec1ac485f845a1a1474d45d383ea3a0c01c8e8d1ce60b141648e9d034e11ec72c8259066607e41558e971cfe188c07081d108af46b4145403985923a7422b8e851d3200e473a86731ce6069c23d8e5903ea3a0c1558e7f01c20b0c19b828b116220ac44c919f043d00e61648e9d08ae39cc0d3847b1cb246540fa8e83035a217c0fc82ab1d2e39fc07082c310c6024404e8e551c8e016c01c8439111e209c41288af0022)) (q (ReplayFast.packedGroup 6 0x37415f82310dde03e42ec866d1d36132c39d869f0d3a1f6c37a87831d3e1ec474b473b88a2116c8e044db801639b40d28601007606f4443896712fe22144c1884b0366176c2f385ed0e761d141188e9d002a02443ef8763238602aa1f5c2c11c8e002c73681a5046a3a64300803b001e06f44428983109622044c9888d0366355c6ad8765002a00a4048822501560afc228845b1d2618541f583e70be2136c30e879507f210dc28c86310c560b947398e9b12aa3a323b2c2c11c8e3a140078e83001639b40d282351d32180401d81bd1102264c4468883132a22fc0d982310dde17642f085e90cda3a6c3b287db1d3e2eac7468393001e3a0c18387991cca0ec4140881697570b040058e6d034a0b8c739862703a207541338053017e39523b2c00b1cda0694300803b001e3a0c74281bd110e259c4bf8885130623344af8d571ab60dac34f869b17b60e4c74f845108b61bcc74b8e8d1d260b94173841907c619ac26587990f621d9474e48e9801639b40d282351d321804723803b1d0a06f44408993111a1fd4443896712fe22144c1895f036603a41568e9d0fbe23a48ac8e8d236639cc5da82c1052e2eac11886ef0bd23a6c017862700a607525d5c00b1cda069411a8e990c02391c01d81bd110a260c4af8881132622340d98029044a2eac30e85cb0c4617c434f8e9708b6182c7494bb581d206cc6ab8d5b0542459c39d874b014602843af85750f323a7c2cb858b176a0e9c40f51b383660b8c15091670bc600740ef51598fbe002c73681a50c0200ec0078e83037a22144c188cd07260daa4aac1a504ca0742474c00b1cda180400a804d1d26116c34f866d04611fd60058e6d034a180401d800f1d0606f44428983119a0cbc1a58e8d0d430e4c1b142d5813a08b20ebc88d112a075a007ce85001639b4723803b05aa3a641538e9d0c06003c19781a50fbe475a16bc5fd11010b5600782d502f60b5a1a9c013017d0b56007832f05aa06cc0058e6d034a0d4c1a68e751d1a0a941538e591d3a00fc30181bd1102264c44a8e470fea456410c42d785aa06cc0058e6d1aae356c350845123a63a4c723860500861fd416b4841926623a216bc00b1cda069405582d710951fd604880951cea08d421c46a1801e0cbc16a800b1cda069435082351d0a39d4723803b012a1fd4420821f0cda19d474d91b31d2e25544428983119a0da43ed86c10bae1ba28d9c20305a921060058e6d0076069444c8983110a0a9c8ed47f5846a39d47238095001639b401d81a50e421c3c74b8e9b12aa19d48d988808d430b540d98d571ab61a8433f822d014615d442086c70fea3a7a8efd1b51101476e74e86030379255600581e31cd91a8673a8e47001639b4007832f05aa069401d80950d421b1c390870f1d2e3a6c2fd89548d43002c736803b1d0a003c19782d51aae356c3ed86a123b61b1433e85970ae9476e007832f001639b40d285f323af06f48e2c885130623341b446a1812a002c736803b034a1c3c35686a11d3647144aac67512aa087a8e2c00b1cda355c6ad86050bf63a4c74b91d30e421b128acc25903d239ca0ebc2590666086c10c85cb000e075a007c00f1c8d2f5631685f0975706cc0058e6d034a08c4012809d05423954160805b03a9003e1528e591d0a2f540058e6d034a0a9c74e8603007e06f4443896710c222144c1884b110626544a888811326250c16a81b3040607a41868e971ce60a843118017005a037407c84cb099a3a4c5d585d90cda0fac1f48451080602ac326800f0ea617525d5c4cd1d26132c311800b1cda0694301803f037a22144c1884b110626544a88bab015611441f583e50bae18442018e990c961f7c379915897ab002c73681a5054e3a7430182a51cb200fc0de88851306212c4af8e8505aa176c2f185e704063a5c74f8bb523ae3a648e287db0d821b0c228823517a947160d982d5054a396474282a71d3a176c2f185e704063a5c74f91d71d32002c73681a50c0600fc0de88851306257c5da831f052e23344258e4706d22eac05584510d8a08d48e28e749757024404a8baaa3af002c73681a50c0600fc0de88851306257c5da87df22b3002c73681a5007e06f4442898312be2f6c3748e9a97b71bd48ac4bb5801639b430186f30e321c945da4bd59c8e468473a4bb59d363a643ef915892ab226416bc983110a06f216ace7b05aa255419782d70366002c7368bb503be07c431b8e971d3617ec37c8bd51cea0d2c7428e8d04aa476a5eac00b1cda06941258675043622644c1888503712ed6197800b1cda01b472a8e8517b622044428993130622544668bd51cea092404b8bb492ab0b5416b8e7b0366002c73681a512aa475c8ee82311cea477c2f1874503be3a7403686031caa0c7c04b81b91d0a22044c98895176a471619991c4a3bf06cc16b89550542007c74281df03e20c7c31b8e971d361be48ed91c4a3bb06cc2f085e703be007c15051138cea444a8edcbdb072a46e644191b904f9475e16b91cb8366472a4aac1b312aa472e00e802503be178c1504955836625540ef801f00da0a8472a85e704922eaa4aac5e10c6e08c474d824b1ce90b5673d81b31ce60b54127916d04a2093472a8e9b1d1a02744aa42d585aa264c4408bdb801639b442f82a71d3922be0058e6d0076391a42fc1a50c0606e216ace731cf6) (q (ReplayFast.packedGroup 6 0x4240b1522d8f221eea915c587096216ea914c4f7027d489e03e813e8b4f14942d351f58b1e138a49ec8d311b6269449f8875127a47d40c95225a22a04744a0819310ff237c43f52238ae61fe245cc98b117148860a0921f927221ae4c5886aa43b1a5c886521b8f1e48663c685f0a42f162c9074105820a00ba90ac59724271f4c3fc51e391a6236c4d2893f10ea24f40c9854b0b5147862cc81710b4e24d44d2811d06fe47828e6d1e310e921f643e91cd07394846261858d09c5483e26184e289bf0f6426f520d824e4562905c8db13e20652904c4c309bd481e2cb87f8a40b24fc49e52038216138a900c3110f7547fe8968140a3fb04748ac51fb8b121fe28fcc2fd073d47de3668704a3eb13b42d451f38c7e0bec3df51f180fa10428f7c7690eee17c28f6c277073d47ae1498354a3d31f241b087e6a3cf0a4c1ac51e58a86058a8f1c9a51269478643a8192a3bb150c5da4e9d8a46130474e51dba2460e6c8ebc93d239b24fc46d49558b3e06744aa51cb8a7e198c3df48118b3e14ec40851c78cc61ce28e1c7d32383164c35987faa3730a4c18882f4a36f03bc0c3519f8212061a8cec10b030d20460cf8810820f2694469839a81fb041c07e802ea337167c4aa516d87ee10da8b2c99b133145662ce837302e2064a408c58b102216fa48dc41511ef246c4cd88f6923b262c48e514789821474269911da296448a74ec4d31d2f0504736c91b133621a272cc91b133621da4aac53b12a92fd63f385a9179b451c4cc4bb5825a058a5d5c29305e91dc605c80d88ecf1d9c3b885f093e324fc43e49558b12200c2df48ad927a24fc4c7489590ea2694469489186ee0bfc7c546cb8b3e1b2a0ddc04303752236299859109c122162c683d909c121be181852f02891f0631d86390a31091e34286e8836f263c007c93f10dd000e0058003001e08240db87c11102264c44a8003001e06cc0058e6d034a091c74682e323ba472c44282311caa39d40de8e9b115a084a442c3650425091e0018e7b001639b40d288851cea091c3e08881132622544468e9b0cea467c10e488d911a002c73680031cf6221473a82470f8222044c98895034a224474c8673043a025c72a889780da02fa448c637000639ec4428e75048e003c74183970f82220c4ca88a904fa1bcc6aa488d800639ec4428e75048e003c0058e6d036e1f044408993112a06cc0d280290122472c10e866d0ce619d474c8e9b0c6e084c30382970be122160078e83000639ec1cb888513e206dc0018e7b036602748ba86ef223a46e43e04885836e000c73d81b304aa094c8db41b7801e3a0c0018e7b065e06dc74683971d0a2f343e04763858a189c4aa43658c62471a0dbc32f001639b40018e7b034a0d2c73a87c11102264c44a81b71d36092c33a821a836f003c741800b1d0a000c73d8e7507321f044428983119a0d943ed8883132a25444408993112a1d8c3398e99112208ec0db47638006002c7368e750366069410f821b012e45b45fa91cc836f003c741866d0b8e172c3398e990d86175c30786071d3a3a5c3cf91950c91000e0058e6d1c8e00ec44b8003034a1d8c197834b1cea06dc04a88811326225410f86730cea3a645da8e9a8ec71f044408993111a2eac73a87631d3d2eae44b80030366002c73681a5045208ac012809d0bce1a1415091b31caa3a6c1608e7304ce016c0e74763912e0e9c3e0888113262eac38c8e9b0cea1d8c73982e307092eae44b83a7175502860508574976b1c3c8ce482f905e221244bc8971d1a000c0078e831d0a0e4c5ee4bab80060a1a457c67f0455225e73283b11d3d1a7e28b816485d70cbc1b141d78cf209020dec67504c2025c10e4003836606f473a80031ce6075c036827f05d6225c0ef42eb85d6000c73981bd1cea003c74182e31d1a3a141c983330526306a175c1b3000639cc0eb806d0d3e06f473a800f1d06355c6ad8e850f82220c4428995130622fc466827f0502225c0ef82c105c60ba41758e8d07260ccc12f830706ca3a6c3cc8e9f0fb61bac40f84950a3216dc732489780da1f044408993112a178c0ed86371d3619d444b8025017d225e0d9800b1cda0694150832f043e208e04880be83af000c739869f037a39d472a81d704c23a6c31b82810dd1075e0de8e75012e000c739800b1cda069474281d705c61f044408993112a0864197827f07091f060058e6d034a208a0ebc00b1cda06947468333043222544c987c11c8d000e0de8e75001e3a0c00181d6904f016c12d81a5104e074c2e285cb03720b5c3b24827834a22344478993132a220444b81b90b8e1d920ebc00b1cda069474682c51d0a075c4c98881104722bc0db4003801e002c5d581bd1cea000c74d869f0396209c74f4003801639b40d2867504ba189c3b181d11326223c4408995112e087400188229757466c4bfc2c10719209e413820e91d302fc467c06b0a311fd64b388ce8d3f1a7c7234765812e096c10e476384ba189c8b2469f8cda06f473a800b1cda069401d80950d3e3a6433c8e851d36208c4408993112a087c10e9113065e09747468e7305c6477239dc86112ce221a34fc00b037a1a2c12044db8f220fae29f86690f7906f600781b3001639b40d282351d0a3a647238601007606f444288871306259c4af88610fea23a472c84db07d60a840128017005a) (ReplayFast.packedGroup 6 0x18fc3d552c58c7e084a8f1c29305e1478628987bca36701341f351af8d1611da8b3c4650ae9451e3348432a27f182c1f15121838a070c8de4bdb9052212a4d2c7910f79266e1fb842e932b1d3c3f14993808a0124270498b826226260348518930716142dd4975825e00ba4b5c59b2589259e2cc912092cb16648f1493d8b3224f241dc52d107505a60d8816892bb14a48f049598af2451a4a5c1b322cd06ee30281ba92930d2c8d949458bea2f6a457c1b1115d1d960d38764859306ac1644943835246ba49fc537227d06562ce8194839f069c0e745ad8b3216b2147c1ab051d0a360d5828c852306ac148428b83560a2a0e9c1a703a507460d381d0843b06a410e42198352086210fc1a9043d086e0d4821a87a70eec1e943d587760f521ebc3bb07ad135626084d4837306940dc447f8b3611fa269c4c109a5133e26084ce89af130426b45ab8b3216aa0ccc59d033106462ce8190832f16740cb44838b36120a240c59b0901216649f885891fb24fc47e4829930620a2493c995124d20964ca882491c7265447148cb932a232a441c995110524ce4ca895c921325d4484485792ea215a479c98b11e524164c589889203266c48048ed933624122abc9a50aad23164d288c4913f269444f48d191a223b241ac8d1106924c6468896a925f23444ac48eb91a223aa221c933088523be49988ee908b24cc42248c192ce2302430c96710c124ae4c9892a87eb264c1fa4175932605d2410c993104124b64c989648bab25242ea492b92861752494c94b0ba9249e4a285d48aaf24bc2ab49019262155a27dc92b09f523fe49684fa91e724a427d48f1924e13ea221c8ff088523b6480844287eb23b41fa48ef91e20fd2439c8ef07e920d647983f482eb21cc0ba4011906a0042416c82d002120a64148010a5ab188c0eac1a703a9169e2cc85a6a5a7049c0c9c59d0325137e299858d09bd449e3c59126a23f167488f529d8a864a72931c19d24c5477618e91dc911b130c446523d8b3e48f21b2c1af06c906f60d481bc85ab06c416a44db8636136a8bac1b122e9456e0d7915aa2c706c48b151438b42450a377c1b10ddd0f8e1e083e287d30f041f4474d898e1d32076c4c901d9077e0d781de845306c411445c18b3e17022dfc59f0b7d16f62cf85bc8b77167c2dd44e78986139a270c4c309c1113e1e2844e87cb0f041f243e787820f9a24cc5a10931170e2cf85c288030f0c2004231836208c2115c1b1045508be0d8822e845b06c4116449b8b42126a24bc5a1092d12762d0849c893f168424f4e7f800639fa150c1b305410d5e0968356a52714e494951358a7244d2968c02f01fa04a40b052cf809211ca966c0150181138e29a85910986045c27152cb87f21462964c3c908214b1e34b90fca58b06442a9847ea58710f422e44e38ef2138a960c529222b16640a2921f22294afe2948871224549fe222847690e321c44a052679002165c3ba927f0ff21ab495447ff8b22130c08b92668d5b1ab43be87fea57b16841fb8518a5771d3c3de52938b3e161c25685bc91f34a4c47c52b991be2682915c59f24554ade096816491f725d427a88fb082516a62cc85a8a56b05140db87a8a5670c3c93652b18b3a04740c952af8eea1eea956c0ef241d4aae2768874a5531f443e785f0a54f1584952c5730ff94a8e4c588f8a543487c09e52878b124a1a94fc59f0b12201c2df48b1930622c2900c7910eea480294ec791063a1efa94dc77506521ee294cc78b0f51480e29b920291eb243447a44d1898213425d8c0b9176149862ce926090eb16741cf88d311ae26944c588751312064c27c87a8a52f0fbc20952958e0e2624949c98b12e147d629a91f4906300444998830a44b167491252038efe480a8c8c1b123214a4608e8140a49b130c2c7924ca51f0de45dc528d898203bc2694921a2de21b246fc93f1241216e46f885a921b2694486528b8fa64a263ba87f8887318ac3734147836210e209ec14709da04f2943c80724954a1645b88d2a50721ac46b51f5898647d226fc4c309bd2216261888492e725d44b952818a0a145c3dd527f8f1e193c3db51f58ee647d2901c4c30b1e480a452c8df1149266603a8436884b12a421248a192ea2282179c2f3133149f61b9811d073622548ac520b8b3a09d405b920b073949ee8b288d4a4e314bc9384119a4b21e9a082c11902090bd628a851305e949e62228574a4ef15c423c52758fa6479a927c4c30b22493a939c0c51b1d49c60a081b70f4d49be09d80d885e7266c4c342f185e2145c1795231a4621e8a936c10b025a14dc0b1526b8abe15841ac526989821d6426952678efe138a932c3610735498e29e922f825a0c3c91752618326497e44a839ea4bb1234062525b85260c3c15d5259a292261a5fac5990a4e15f45fa51ab898646aa92bc4c10792133a45bc9a5116d49564c387a6a33b16448ce5253821248360bd9244924b269449284fa820f0ddc083920ca4a3475c1cf51a9898646a2927c10b249b14dc271524b8b3e12cc29c85ba820f21d41b0810691bb237c46e51b790ce46dc0a0524982124912923c275073d49162cb8186922725d4489524380fa0512920c77f0b1e1fe291fc32102bd48f640585890b7d48ee29586470f5148e61c183b2a46f131c2ba52358dda36b2919c7cf0ff148c627a8412a45f)))) (q (q (ReplayFast.packedGroup 6 0x133c02083bb22ca23b4201830113e727cc7388be927ba2fb65f6819693eb10d4042808b13e927f62c084d301e203bc2678041078e0eec37989fb17e2021404589fd17d639c634b87eb0fc615542a887c9032211841b1809301664d925f8c669228e084c21a81c307f60fdc4fe84b893f31bcc4fc881497db0df40c885550d2527e6891893910d624d448680c7126e19a459585812292133c1e3811d028a01d421a83ed07ee4d4c5f749f797ba2ab418f8bf117961d743aa87590e9e448c49c886b126e452449a890d018e0ea4556831f023e423459491e113f218fc1f9813f01de133415f81ff03ce4b9c2108e8b058a39c21f9d123126a031c48691e1127625cc49b914911da160403a8079027613441e3843107e62fa434b93d90e0d0fce4fb89f30806114425083d317da210405c935307e6064449485530d9e12024fcc11f0eb21d3c2c086f3271204fc07784cd057e070c0e293e1086a02140f289f50d8e404c5f449f593ea27e49f153e193ea27e48de859527b64f8421b53dd815a02e489e8beca7b71654250818b27b62fb29c4c07502764e228f0c3ed07ee4d4c5f6508d823e1d3c891893910d624dc8a48935018e0ea42c08aad063e423409f80ef099a0afc0e181c51656160455686f327ba478404281e513fa1b1c5f590138d2e4334162901293fb28044fe93e38b2a46929eeca0113fa19a48de859527ba451c9f0c08523494f7e05c8beea7bb1654250818b17de4f6e0b5938181720642846c07502764e048f04bf18eb21d3c891893b12e624e443583b117e22f1c08f8b29028213349ed863f211a1f7c3838279176d42368468421211d4f6e49c886b023e050407782bf038a070c0a28075126a24340638aaf09ea4d4c5f683f7086a10dc25091bc97e30ec433487bd0f0a2f2c557c93910d624d445b811f0282051407780750576084414481cb05a11a4e8b291490b02133c26987e70fc601041b186970d26233447283d2955b2abc556852917e12abe291851d155d4f6606880cf270611829ebd11127ab23ac44553d38cca1ee29e8c61107cd4f3e4ce87e2a79b02e495d53cb899e496692c87a2a7931f242ab53b9920a4a8c47987a90826046c17d93b8a78f0f1c23c538ba71606429e2c0c703294f0e30a83e2a78302dc79353bf889211e29dec87f13214eee192815ea77301d40b353b7825a059a9dac3f7092d4ece2a88460a763241495192e0a75f1a5c9b4d36908b94eb64d092050b554eae040812b27194ea621e8556a74f15c423b53a58c2a0fa29d1c5430cca0cb43df53a18af214741e49306a73f0fa43088476a737165c9cd539d80da077a9cdd2a524894d461f79350a7334d7c3fe5131894a44c29cbc29d0e994e56280851502c94e4e4688010a723197c2f851f7815a033c8fb849ea71f1d3c90a5319a546241498c538d8a860cb40b2517f856e45fc15f5389a71213429c5c4f708fd4e261e38434a70f0df40b892d2a5a304ac96853858906120427b93838aa606429c0c3c709a14dfe033820aa65701f4995537d8ade1ff248dc3c90afe246c268537b8232134a9bcc74f09a54dde95c87e2a6eb164408b830d241e13843c083e709ca264c1095373823a02e409f937190d64cca9b7d2a308294c962549324a6db12cc2c585390b794dae1f780b926d64cca736ce6d09a54dae9518412a453105420984cd24514da62a887e2a6cf0acc0c353658fea20b29b1c3c701de1382997c52d0e9e139c1e38415265e10429b0c4f702894d7e2b78478a6bb076c3ca863ca6b71e443df53598092023a9abc0a710414d360bd87d326994d56031808ea6a704749a8c0b912d54d3e489887aa69b1fec3fc85750c1e19f4362528d8e9e4a329a5c63f08254d26299811711094d1e27c87a6a68b144c3df53438d6626048e053418f260a5c3a6533f8a621ffa4c1c53113054cf62f8933b88961b8c24b49339266254299cd31b21cd23c6260843708660fb41e388f12292133a0dbd31d036e4a6299bc045011d4cd61f6892491ef105447b84ce852b04bc14a533390f224444b55331a63a06dc893532f89ee1e7c0a2532d89ee1042995c5290c8e105420984f709ea04fc26687a2a6531a2c38152ad8e9e4ab2993d1550926113a94cc30125314c961fb8498a64714cc3ff532187924c3a98fc44908e54c7608f830102894aee1f7847ea28f14fc8a38437078e144c95d84cea63701241f253198eb248c63239230a62f111c2ba4975826225d298ac53b101a16ea989c53b100616ea988c0c7126a16a2987c5790eb2452e891914b099d4c3649a930b818e0642984c3c909a21174484891ea60f13448a489370b51245648a8976a60b045c3c153038d2e1c0a8f0c53f0cd2478421a530186fa064a97fc63f0f790a5614a80eca5fb18541f352fba4b2133a97cc445092d495629187590b02134c74e914909f2495297bc53b25eb162c2de44078f16148c26087590b02449c4c28987124a452420384cea5e710f423f52f18aa611fa977c5790eb216a48a584d2a5db139c27282bea5d70cec2ab52e9a32e115a973c00300160ae2736ce6d027d4b8697087a2a5bf191c20a52d9920a4b6496f83c70e9e139a972c82110b94b8e3ac9126a5bb051443592dca5c313d420752df8c8e1eaa96ec9390b594b6e06389350b594b6695189050c8e103c27a87a8a5af) (q (ReplayFast.packedGroup 6 0x30045958bf9180e15e4260811d0b32448c49a8937229245946028759261e134c07780f301e24c641dd80c713f645dc5ec531997ba05ec1c1830b05260d6415d82b70faa185c3c15289956a300434c8bf9180e448c49c8c05120a4b8c5e543138626451a8bbc1710f9206442ab87e3015e02e4059867108a64e4a5d8d2e3115a448a34ccab516562fe45ee83f30d322ec48bb8c00a3970f1c2395177980645dc2bc93dca2ef203c18b8383228f0a141da508d9282216c06c4bb196562fe46008bdd0af2300c5f2880f00fa169c19589351282031c42d811d17ba4f8c5d8914707692ec6139908d01b11a665ee83f317621a625fbc80f23952ec63c883171762472c6014bb1901e300a34ccb2b17f22ab460083f31806198c5ee880f0af214fc1958bf723961ee449a89370a261d3c0639149099e0f1c21784a9179604745ee8be90d320ed41b68bb1032d2fde2bc85a89767473489143f397ba067c1f98c008d1b195495443f3956a0fcc5d98bf917ba0fcc3468aad224624e44358be500fa2cac4028597023a2f8e09f80ef031615cc9444bdf82f6062a5d9cbf9224624e46028905254621ac9958be4975b165c5d5c80525152ea632f87b88d1b1a346004b2384f227fe05b80d88d1b2ad45ee83f30d1a15144ff8bf9062e2cac2bc8baa93ff2fe459593e722451a4e9c38ba88d1b1a3455a8bdd07e62ab44ff869317ee2c8c5ef857d2236047403e864712722414951886b0626104c09f84f501de1e8c3a78bb28d272ab41f9912312722414951886b26562f8c58f912312722414951886b265624dc49a8759018e04743498191016e2eb24ffc9ff17be2f0c738c07d0c8e06da4ffd12312722414951886b13fe4cac5f149ff920a4b8c5de807d26311a361f98aad156a4fa45fc8b2b180a448c49b893910d64a8c8b288ed126a15e42cc8bdd062e1e449f0811d121a031c2608be5180e27fc4fd8bd900fa4d440b887c9027e45dc0c885570fc603cc0788e71015e02cc3469392a7c31e445ee831727c14fa69f48b2aa603031c5ec817126014fa688d93e7926a031c5e593e3823a2fa45dc53e18af2446c49c886b254624dc8b288ed126a031c0bd811d17ca301c4ff89fb00fa04fc07780f301e245dc7388beb25ff16540c551778e9e4bfc9144be987022f2605b819693c305c449a80c725a50fce5ee83f313c22ab46008ab5063e14fc6028bf90a7e2f245959123126e45242bc93e10e9e134c07793dd0b2e13fc27e817b0fa60e0c1ad857522ee1a241164bc99656448c49c89051792449c5e54bc98af2448c3a78be927c52f0634480a3045927866008ab5155a0fcc5ee831f0a7e27845fc8b2b0af22f745d5d3dd13f314142818383175527865fc8c051656446c49c890513c24b8c60349e586fe06524f0c11d224624dc8b288ed126a031c2bc8403179227844f28759261e4bbc349804101e206447388bc1177d0fce6008bdd07e60c7c5568ab517ba2fe44fc93e58af247849ee8b2aa7c34f849f1d21527b94f861d493db27bb2f644ae8bb8a7b705ec93a53838cae19842f851e182f60e0c93a49f9a23624e448291e113f24e0c5e55389906a00429c1c775270527e688d8939120a27e45e59383a24e30128f0d11b0e9e27e449c886b0b2e47843fc85731796047c602830102824b9e077818aa3c3446c3a789f917d30ec45e5874f17d230124fcc80513f1451e1b68197211b02dc5d34bf1854e0d621f9c3f317f12ece15d829317a225745d943f387e6301a5f6c2f103c20ae25f4c939120a0c043c589f5a53218fc55743f3956a0fcc60049f3802a4f8a1f9c9f317ba2ab41f989f51656160489189372292134c07884cf00820eec8b288ed126a031c201811d17d127d618f874f0eb227d49168b2893eb1d743aa87590e9e448c49c886b126a24340638aad063e1bcc08e8bf113e90fce1f98b2a93fb024c05543f397ba0ec4891893722ca45244768935018e27cc2c08aad063e100c08e89fd07e6133c26983bb008203c45f4c693211a06425dbc0b9270612021f9c11d224624e443585810e9e1d643aa875d17d20fcc5db813e97d31d3c08e9123127221ac0a08bb781de0aec1498bd712ba2eda4fec11d224624dc8b2914911da24d406389fd0e9e136a4f9c9f3180127de33487be93e72cac891893722ca45244768935018e27dc2c08bdd155a0c7c201811d17da2fa426784d30776010407889f313c239c45df8bc103221a4e2aa81710d2527ce2c09123126e452426980f1099e01041dd811d127224148b288ed126a031c20192e313e52fa608e9123127221ac49a890d018e1bcc3a787590eaa1d744fad1e1228e0fcc09f80ef099a0afc0e181c513ea1b1c5f491210d2e43b24fac9f503fe4f6c74f49f5a7c227d21f9d123126a031c48691e1023a24dc8a48581271218fc1f951478e9e448c49c886b0282428484980ef099a1f7c15f909d214a070c0e2846b23792fb65f88bcb0b02448c49b914909a603c426780410776100c49a80c7023a45944768bed211b02b405c89fb17de39c489e8bea97e31d3c4fcc6690f7127de6008bdd155a0c7c8918935126e031c4fb89f9165616048a484d3026e03c407784cf00820eec8b288ed17ba0ec44fe8bf113c239c45df85951782404e0c88e8b82d6062a5e0c0ad017244f45e04bf18b024524269813701e2) (ReplayFast.packedGroup 6 0x1434287859f0a2213fc6b58d6d1ac222048da8dd31ae625fc6b38d85074e0e3417182dd057237a440d8775103937a63978d7a92ff1684a748d5f00b6379c6bf94f70dda35f4141897f25a9379e02d82672a11374e6b28d6d1ac222042fe8d6b0b42379c6e98de91c3e06f40628d929bd3168437687191c4d379e6b28d61110217f42d08de905060e941d380c5246a379c0de8d9e9bd353b41c64da59b4a0ea46fe4d6b837e159c2b2836d1ad60d6c1ac82932a1e49cc60c8b4106ee30dc18f8de9058a370ca6f95051b1d49ce939838106ea2db418f8de9058a370ca6f94f91b1e09a46fa527396a2168464480bd24e5543e11a950f2a22544c1bc941318f9544e5a8951187020dd4a89550f98322d041bb950e9ad706fc6b58d6d046a5444a8a8c2706f2504c652551596be5446a888b4106e2544ea098b6caa230dcc1bf950fa82630da6b5cd6d1aca543c6b088810bfa35aa889c283102935ae6b891131ad535860d281bb08ae06e401a803f0bf6180c6be8d771a9a35846c084dd297d543e6bf85a105021bb2a86c0c51b3d542e41581d2aa13189c0e955078b421c2437654eda9da0e2aa82c5a11682540e05c8c4ca98f1bcca6355018d5617c2a7fc6b5103935960df8d64a9fb016ca7dc62303a553e62d094eb8d0a53aaa7bc5a10d0a18ac37854f58e2e1bb2a79c09d0ddd53c66af809d29c953b62b3856529d953be0628d96a9db0a4c1ae54eb8c6e1bc2a74c5a10189539e4978892a9cb018c06054e38b42538637986eca9bf168404e806d0191537629e85be859b0dfc0b894c88597150c3df414b859a13e416540e582960392a6dc2b909ba0adaa6cc0352221535e3098237295e202436442d58cfe08d416a54d58c0253448cc869ca9a7187c2fd946329a300ec88854cf8b8a172c34e54cd812a091410e54cb83360612a64c0b925b60652a63c6790d81531629a858f0ee64822a61c6e507fa125aa60c58d088a129435783e108e152fe214860b00920fa2073c0e7013600baa5ec52528e952ee29285aca97313a427b85a9239a064aa5bc52b0c8e4ec2a5ac243045552ce32f87bc83fb1cfc0fe54b18092182c21483e6a95f19fc30982370d8952b608584e0a95708c411d54a992e624eaa53c4030cd5529630886150fed528e15f94a181d20a82a4fc09b017d527653886471491526e18f827f0769526646691972221525e19b9038a92b216c4a05493894616ea0d0c1a1247952460d681b11f99523e040802ea73b18dc9ce548d8b0a14c42df548b885e081c21854898a4e16a2a43c5470b5152162bd85a8a90714a403e85ad243e4c72a40c9392231255e1de862111de255c32553eba7d60f52a3fc739091a1cc2a3ec9352235012e025804f09c151ee2ec86eaa8f31644904540d80664ac40cb854f02de05b402a88f301f20ef497252ad920a21ac95648858a66137c442874f01de5032a3bc1a703560b42a3ac57d0b51153643d891310f216742a654738a5e191c03e8145124210522a6c0b907de23cc2a6847ea8e314bc0a0546f8a5e39c2a36c17b03114ab62979127255a0502a06c78b281951ae2af856106b551a6226802ea8cf14cc4424f698cfa113a0c6c24f1ed106160c2856103191f9e3e487e680b3153421e843f124a24a402c88eea8cb41c40688eeca8c7192ca30c92f1115517e2828515086951765d992d2a8b717ec88891df03a5516630a8434a71318849c4545790124702a2ac1cb05a5514e2c994518d7e1feaa27c84512ad513624684b8890310f4240544b8d6a1fea578c5210a562bc2a24c27f0d8d511e69086d518ad51168ba823a82331d6408c540b8b0e502aa21c6970f921fa2a20c3c91f55046608c84cea5134a240cc543f82f6061a9b9c3ef26e550f63c5940ea877465c4255439847645d412154378f163272a1ac6b5048503960728132a863149ca1851ff823a47fc9585433809a46f29b9c07d26e550c6290852f160950be2bf84d28c5f18bc3168518a85b15e4269542b961214a46955429894211caa13c1b9105f20bc1b55221a4424462a12c11f0281508e1e484d0a19b0f24866542184fe458aa0fc78b192150763c58ad6a8371e2c64b537b8eb24deaa0cc52f120a21ac3d484f90281505e1ac916306a9505625585c0a82709fc1215411844617c2a07c5210eb216049bd540d823e49c2a05c4b10b81502629c85be9d4f3a9c72580d11df5501e1fb84a9086d50161bb812712ca0e6a8a6c08d063204b48a6540385e20aa41044aad955a10baa00c8370d394ffe2fe821ca7fb1acc89853fb87060a4c93553f9862e1e445fb53f78b261acc23853f587060c4a9f9c7590f4d4fc629f8663085d4fbe13c837f20c54fb600a808ea7d723ac00853e9813a00ba9f3c085005d4f961c183b4a7c709e406c53e18d2e11821f9cbdd033e0fca944d34f09051a662ae85ba87e70fcc5ee86992512300455a93e517f14cae0b892b106fe2ee2980c86b027d4a266008ab517f24a24595932b18062024891811d126a031c18f8285076a0db4958817126022eea995d32b16522c7459388092246485449c93dd8e9e2414893532b8fa6165c6018809242a448c49a80c726560db408e9393832e02dc5dc532b82f60d6498cc2ad03154a2660188050eea0c8c9e951778b2e4a2a556c049237927ee1e285748d332ab434c9289156a))) (q (ReplayFast.packedGroup 6 0x43142dc90b8a0a7414c2dc9056aaef0dcc08e8d9b225a21ba84fd0a50b72427aa98c58b0a6254c2abac52f06061ea2ab9c45b20c9358e2978d62aae3423c2dc9092aadf4f7c5954e398f460bce17987e29c6f1e2c63e4df39be638dc37c8e38aadb044c0c2508182f2062281bc30d037e0822813d027206e420419b90aca04f55b48188331204d55b61a0833320f555ae1e184c50a3155a68908212a5f7148497d5553a95a14dc97e9552a5a314149685567a13a429422d8ed481db0a6409480ecaacb06cc0d782f6aac7165cab0c5730311557e7ac90b5099a4322aaec3fb00e5556e21b84312ab3182c8de47a5898215fc48044eb8f4a13ac3d5491b8c8e246a97dd2fb0f554f260b893c8aa3b1484a8e49d7857e0adc3a282a093ab27544eb802eaaaf04ac0418160aaab05ec8cf5553821646a2aa8d1b12a9f03bc0c2554d8b2205ecaa5c117030d552629c84a70b79551e2c183c9023155162c58531022e483aaa1c57f2845050e08f878b0a5e241443588b92532050c169863f00ea072c0df820ca887160ca2153318a5e4cc2990c525264106de29781b6a64f1574993491b8a3e246a905c3792415537e33f94dea9bb0c7ca6e4d6b819e35aaa6bc67f29ad50ae2fd81b8a63b50c4a154be9824e2fa2987c51d261d4a66297929891a314bc98e4443877e110a41ac3bf11a10ef61de883487eb0ef41fa4873877a21ca477c3bd11dd49ce30a9272a927161ca4940e580ca0392aa0c59728d92bc62978af08453027411449f9861627e298fc595263d06ee0d281baa60f14742bc9306a56b14c495a51e7833a479a0d0c53d03414c4e2c49312aa7f21f40ca5469893a126c1ff9468aa7b169ca9dc93b272325cc38341c5852607140e19390914f130c4535539818e16743e4915902e213cc2ab5327813e4c9aa9bc2bf056e1d143c1553580fa4f8aa99c3c10b2254c608b84e0a57710f495d552f86c2510aa96c8052a571dd43fb5529901e0ee2a93c50305ed54962cb8188a3bb04248ee5523a2ca1f8aa56c591295954861b683b28b0b14c42c29208aa3f0f04a56551d8eb24ddaa8dc5a129fd54660848184aa2f43cc83486f721e95456374849eaa2726e432389b0aa232a14a87c6d514155276a4e8a6eaa1b0f041e185410869541e14283b8869f0d3c2ba5505a96a08f2894c54107820f0c3339128a9ff165c1e284c529f305ec3e98574a9ef12949fbc3c1078a4fdaa56c537295953c635a87f6a7e30f041e193f0a9df150c90054ed8a6a53a62c884e0a9cb150c26283c30f2204b428c4bb39766064aa6fc2350d8953760df827f0425518e52f8a53079229b29ffc30328e14e4617881d903b647648ae8358a52f06fc15c48f9a52e23e438353778b024ddc26952eb8952266a95ac58509c149ce26e83e8a46b1dcc90a47eb8caa4e423f2c7e50a921faa8f3c58b29b946c629392eea3174b6c0cb51738a9215549124e278e321bb2623c0b9188d387e05d8b889beb06cc0d8835c9bd7069c8c548338e7e20ca6f4c1eb05f1086e33a821a9ba71cfc1484db9854a36961c683589afb477c0e745598ab235f26cdc17125613666149838c8e7703d439d85d28ab30e442ac4d93908a2222287c50f0b3e13fc40c881b0e561ef26c8c8cd11620a326c7c7f929fe1ff26c3c0b91b0d362e6c08d8b1ae62db26c5cd8118f936268e4828e9acf19cc10e4d63823a4ad234dc88b106e1a6a6a6cd4d186d22a633a825d27fd0a8e15183588a1b14344544d53817230aa6a7c66f0d3922a6613837316810b762b3856523cd09a61348d8505ba06fc13f831f0476362c4548d630752361a454c0cd1b4909a66c282dd037e504c13f831f0476359c6c588a904d236e40668d889153366c6fa426985ba174c44188a9110246d40df8d8504fe504c11d831f1ace362c13483911aa6526c6a785d3019a2224426803b1bd2374a6c5c09d1c3d353e6c88d8f1b321d8c6c580d103e6353a6a9cdeb1aa602740668d929aa716840668d9301a203040318d529b3703346cd4e1f8b42537ca7282089bd31c8c6f84dd3812616842cf8df1236212e26cccd8f1b32366c37c827c9b8b477c6f3426984d237126b3d50729f2082a134cd6704aa09a26b3cd671bd537166cd8e1f04a637d26e1c2a503150ce619c92ea9b0b15646be4d818a1a2d041bb8c188ab3159c2ac818b0b3e35fe08481a29afb15642b3818883bb077417b4d7780ae54226b9c37d194909a613482651b1e537c6e14d6784ae09446c994df1b8935962ec82309a9b0dfc5b6450d86f20dc45af42dd85ba14346a685a1019e35ac0628d9b0dda1c5c6cf4d5f80ae07526a6c2dd04e606fc11d850d05ba35946b98d7f1a9a541c6be85fb037222048da8d771abe53e46b34d5f8b42188c0e9805300b6357c6bdc09d019135de2d091731ace093ca784d7385ba09cc0df82429ae316843764d6f861e068a6b6c30d071935ae2d094ee9ac71684a864d618cea08724bfc2d708ad22ae2fd86f90c3e518c0dc45118df2187c325450d85ba09cc6b281bf048635c411d85110a1a1bcca1a897f1156465c6b0497f8b3e09f46c28391073220646b78d630652068a286c50d0372222442085a10b3e35ec25d84b908d6100c2288d7700860f4a288c25104ae359ca6f8d5e8a1b167c2fd86031afa36046c287b10fe6205216ecd65037e) (q (ReplayFast.packedGroup 6 0x2b2214ac17705291a4608e857b0a4e16a449a80c702e61a442bd85270b52257449b916502e628543e487e30d1656a45dc469198a2309a05ac0590b222f7c2bd8ad718e6257460c40598d222e4c02c869116ee02d454f4691924e15ec64881730d2127663a794f0924f016450b805913ba249c4ee85270af616a449a80c713b22fd4404914707e62bcca78874f2295451e08e952110120c4a5facbf5228e02d46844bf5a642483c6554a17861627624eec17313b3320456b80b580fa56fa02cc059016a0612493c5270af616a449a80c7124e05c44ec836d256256924ecc2850765249e49a80c715ca047414283b306da2fd205ac0b502e62e4c2bd8691961a32fc4ae8c5682e70e0c1b340b5942e0fcc54f857b0a4e16a449b91652b920e0c1d48b5f168202d45d285970d6a04de3fd80d58ae6062a05ac9d913ba13042bd85270b52250442d8939126e459420185990eb246c498787c90fc603cc07883cf08a6116c3488173016a1e243c38927125625444408667037e192c8888ff4816b241429385990f4e1e8c09d813701aa23cc05a80bb27115726141830b06ce0ed45af8809174a1d643e495c78fc6570634595a8942f15ec29385a9126a031c50b83f32b820db41c195a595ca569456455c185060c2c1b383b51012451e572920f1635285e142811d0af6149c2d48935018e0c2c1f98a17228e2f141da952186da4d5e6cd8bf4a28f0ea440483671429285e3ed8a1697eb065c05b8c26942f0c2c3cc81bf2b521ac4a9b4a1599962574633436782f60a4c935818a80b30164648857b2aa22b5c2938c9d241a0d9c142831f2a41016602c84f50af6149c2d48935121a031c50a941d193a2d44404935319120c7c33384a921421e7487c4a1587e60a0c3ed8799063e199c0df94dd2a6e082c04285d703bd01666488bf500b2327456b88090af6149c2d48939120a0d9c1b68a150f4e1d3ca7883f2942b0bec8a3436798e616a449a80c71b362d4202ccbf5098215ec29385a9127221ac482893711da24d4201859906ce1e9c3d4874f0eb61d4caaf8ad5169e285450b811d25224b0447984cd01e603c403b86210c9601644a7935708bd0d9e20183670e9e3274aafc80924290d9e197857b0a4e16a449c8905126e45243d18959099e0f1c1e883cf2b820ea456b84c10a4e166409b88f30c42192c4a78951239e220c46582c922220d9c7ee955f2b8b0aac83e55c185f60fcc14183b5101232725fac4c10af6100c3ac91b1261e0eec1e795c117ea483c5a84bf597ea2b2aae1c11d17915706197857b0eb24c3c1e783bb09822b5c5fac5270b5224e448287a30f4e166409b88f30c42192c4a7895111960d8c5fa87c50f8e286c49555bf8a4e15ec2d4893910d64a8c8a583c9245210443cf84f7258156f608f9220ab77068c90655b98a664ab235cccf129961ae291fc19b021248faadbc611286537a66f483b288a745948a485830a421d6426784530f49452e1e4914a8d732e7c35c8d3aab6b126c24f83f70979535e03e932e98ff0f1c27346b98d72535c29385830b5224dc8a48c7f2b6703bc08b92691a6131fe63f8b14ab5306fca09520f8b06149c2d484c1261e1d645834c7f8b06149c2d48935018e1f6c3cc8815178a56a2561cac3241d314605b9012978b0c2c1c18293076a0bc40f082b6960f24dc8b289350b3a160c0b887c90aae114e22987e28d73535c2c185270b5224e443586b901de045c8d88b07191a2b4e18092908d730c7c2c186b9162a164429385a912722414228811d19320c0489392ad0e9e2b0e29992ec8d73160c29385a9126a031c35c8c8d17d2314235cc5830a4e16a449a80c726421ae45698be915851ae63ed8799176231fc5e2827f037e54dc8bf85d70d725374ad8c06703bd535ea6b8d46ab5f139427354d7a996535aad6c1ad056d532e08494caab4b05c4ad354d7973e2c54ad6811d0b2e1144ad2817b0fa634ec64c9119060224e4482886b224e4a6446894710e9e18fc03a80ef242a1ff490683a9075e0ec41ad94d7042556b68f08b151a76446449a80c72b5156ae08e80ef202556a66628d9b06fe3182ad3c0b70329569669d9119126a031c66293871931568e2cb81170efe4bb2ad0c95d18c1567e948959da43e445aacdc37706e631caaccc17106c2482aacbc7fd295e0ae2acac36124f94f16290942f2a3a24642aa93c484d702dc13b8379212e0e7c27684f9024e049446988d711b2031c44f890510ae06543d4923b01ae03640b78641015201fc42191b50bfa357c138826b0da2087aac9c79f073d564636a958d122b2454381558f8daa563448a9302ab1b1b54240555b8b060d84a97927ba4f60e7289dc5392276129c1fb955b2b17004c00a80bea5af0c0c297886f028201d407782b7057e0b8c3a792d7041d562629c84a722d9497e7ca85b92155425e05b837924be065a7c5cf8b0b72425a955c17106e64aacabc5587887a02e40c89585a69e11fa94ad2950f51560e077874f057d3df67be9074a0a7414c7b95285873e4a141675571aae23e22ac0c377023a0c0c9989127130a264406388dd032e033c1cf4143837e047c3c589051172050c89382cf01de1d3c14482bcaaff41e47c085b920dd55e60b8837324c13df67be85b920d5427e84f8f8ea76755e47cc45498a924ecaabecf752af7417c2dc905aaaf3) (ReplayFast.packedGroup 6 0x17642f085eb0bd2252c171802f0412082c042866aac17204cb00c28307714f7e9ef8c0297db0e0c91c829317d94f7ea83839100b2162c0cf8813282a17041dc87270e5a58049ef879f2182581e3ef9104a7bf03149ef8f549f230e4402c819f1f21541e3cc87db022e0ad4af6839100b2162c0cf84512a0e5794601908128da581ab04cb1506023262b03c27f2c0b08c411e55f5abea547469856038a0a140c17b95652ba5541e159839100b2067c4099506ac0303149ef8f30abff02e423f55fd961a0f2457955f38eb234c2af6c5d90bce1e0a0b9d5f702e557861d38fbc82e70c7c0b981852bda5782af7c2390d8d57861c893c9857e06fc1f94173863e1e64af687db08a24f24af283910d5a1a5caf090a52bde05ccaf955ef8f3211443ed95e50e9e57baafdc20b2b62084aae8c7992bca57447de55e5aabe5792af6d5f72bd957e608e9380abef067c0c255f58f923312172c2e705ca1462974d2e9119957b618f95eca357164415891aaabdb57841c886ad0d2e16449e4858308a22b0c3a787812bda4294af78bc52be72c4caf8c301192d57be34b85832bd6483c86d55eb86da57ac0b88cc0abdb164426187db0d8e1b04134867d0cf615d40b5817b241e57aeaf589970fc61f2466055eb818e4ac458955e9a0ae429c37c90a289ff13fc2ba55e1a79257463ed87991029573614482b6aabf176c2f386c0a9e309e47b953c987221bcc02c819f10260c7ca8353b18eb22c32938d3df1e1927662ce93c880b31ae402c86ad17362764938537987f610da938c0ef022e2e4c5d2880912b21d3ca788b2a93b303bc08b91b117251ab602c80ef0d721ab44ec927126f24ec408b8b1b161a557cae4c74f12b14ec602c86ad13b203bc93895c8a6f303bc9bc9271824e4464180921f28e1276658986b900b21ab493881270f1603bc18093b113b235029d8c6ad00b203bc9bdc301024e33049c3912d28e149c658981270f1603bc180940f022e51c450ac867018e2fa462746ad80b21ae43568a1515ae1ae402c86ad142a49c49bd91e116350bce17987a6a6f703bc9bcd1b1022e2c32938d3b1142b149c2bd80ef223224dc8a48a1524e24dec08b8c9d19224de4aaf537b8a4e03bc88c893910d64a4417d8937229215ec1c1811723c20a4c1aa81b11a6e2a3c0e284d30e9e0ae2938ca150a4e03bc88c8937229215ec9349271022e3242938d119126e4524293857b01de49a40bd811d127221ac09f807525220bec1c1811705260d641c1829306aa06c41788a6d038a0a140ed82b9042618248ae4bc984420d6a50acbc9223224d4063852701de24e44359291023a0bec14295210af60ed44048a149793446449b91490a4e15ec0779269126a031c08b8cbf1b360dfc62b46ad96261ae402c86ad02f6047429780ef022e49c49bd8c951916557c3e9857f0e9e0ab426983591232304c1b680c717914dee8f08d40a4e3016435c81170d5a05ec08e80ef0b0614bc9bd8c9714f629dc696829307061d641ac82f11cda1f543eb81db050a071403a807d0be2084c3308d0293b349c43a7955e8d5b573407781171982483c6a0859710121ab408e852f192e29ec53b8d2d13b20c2c6cd857f10ee21e48a4886b09a604fc3a78075240e0a1433392a903b60842ae6c1172ba14dee17d830b28364dec645520fab9a330202cc0591736483c02c95e1162556be2c891aba35656baaf0c1272bc60c7caef88792bc1579e0638be8abcb183c3c155e387023172af0cbe918b9577e180878b120a22e489382cf0e9e0a2415d55dd87fe127aaedc63f00ea5372aecc3a11f35483e02c920f1735575e11e87d1296957562c88574a41f01649078b12ab9f0fbcac355cb816e3172907c0590d72483cae58c970a5e05cc66089d9861611446a08d031012568c696857f07920c4c1b68d9b10ee452460089d9099d572e64b95cb0f920c2c2c195cf132e30040df82bf2b8f1d3cae355cb82e63302907c0590d72572c64b828506163504404932306260ee490783f2aba7076401755cb80b2572c3a78759235634b2ae5d5cb1982574c4cb95cf818e573aae9c7c90b061f8c34595a9180157462ce8cc102e21f24696845310ee573e6cd95cd86fe3172ae5c173192d56e62c895b8955f1644273405980b21ae4ae58aaf153d572e55785270af616a449a80c725d95726293857b0b5224d406395bf97d24e1c55b52ed97d22b22557d1191272241494c91270a4e1e2c180863f0e9e0a1418f8aae942f285c1094cff86fe366a05ac07d19fd016605a8a9f0d7202d4ae480590b2211445a8830b25da568c3a7817316be2e943e4857b0a4e56fc2d455c980b246ac3a7932316a205cc2bd8b5f174a1f2488c95bf926e4594ae38b2aa41f199c0df82b713bb0b8c10540b58d72016405a89dd241e05cc9d8c527271315ec2d4937f926a031c493520fa23224d4063811d02e65484142911908a2164418592ed0e9e568c0b985270af60ed450a920f0c7e1c74ad48939120a1e8c2788bd917ca2c1c9d8520fa6fe25740b9920f17b14dfe5dc920f8b220c2c976876f0f0206fc5fa820b0032006cad4914783b6314635285f097eb53740df8a17a6fe023a4eec5270af616a449a80c70b222b5c08e90130d2302dc60c40b580b216448d593230e9e02d40b985270af616a449a80c70d22249e57295a506fe))))) (q (q (q (ReplayFast.packedGroup 6 0x248409f4e398fc638e44d084f511fa104a487c0ad226d0bce2c1811d0a5e02e448784f505e61e9c2aa930b1309243e05c843d0b06561c23f85552a46243a278d61d0b06047429782f30fc613c44cb89a1194a031c4ec800f02e2064421d843d028a02b4670807d226e3342b0ec7c9194946068c0816880bb01740b6816f2c3320b443080f4ab771e2c17f87a6a36f2b4417f810715bd050e0a18b1293230c0c482886b11724a6489393ff10de0b3c169873f01c258aa0a1d1b702861f6cb108303023a0164b0e9619065e56ec077947110ce21ac41f80c7116e235c4c892b1073605b41b488cd116258cc3c582cf1ba6449ab19d61b182546de0a185972c420c0c08e852f00b258cc0bd93db06da068c8db80c72b96065ab19d62100b2586664f8303023a0e2c5ff957904e6586462e562b852246b46f54c958abe03520a1d6210606047402c962b0286068caa68c952c5e304c62796318eb25602b17c3032c5b0474b0d4c95ac36316a5e9c2bf0c1e54da0a1d6212c565874181811d00b21e641c28bd303463e8c40f828117fe0c0c08e959522b232540a18878ac57588418180590f32068cb14c8192c4f0c347c94bffac3630825e9cbff2b2a2f4a6ccc35d1b320d6ab12c5710315588e0d1954cac430164676561f86ee219c43580c7116e235c0cb82d3049e0e7ab0ec37906ee304ab0dc275212d58660d182751eed585e1bc8c5cac2b1dec35d87fcac1302f4ac65605a83221e2af8c0bd03324d3cac655eb8dde4c04af1c1790ae95786489891e993f327c1bc83731841327e64f837f185d55a61819594a7bf175c9ef55158bba179433554f18c5e19aa1b2c20906ca084a4c5c1790ada04b4ab2956b131603f2a22c5e5078617a41e29514a883127c38b8498a6f7578c64b4059a996016291ec2bf231306fc6004f79825a0be2229c59d02e21f242294a79846a1b1a2a8c063017d039e18f827f0771016602c855101ce29e418f819f247a14e44058a7508a22fc413f8bf928822f9253cca7904fe301a53cca790b16067c7bc95491a52462405c80c51df5484e21184212ad13de618f845117c2342469b83c91ef2462613c8c6697c30f941f184e50092182c1094a7994f2067c8c4923d101614e42288bf1050a09fc5f08fab07922fca8c4ca79050a351a53cc31f14f1414603e8e6a97e352941f14a7994ea351c409917c94eb067c40583b88bab05ec2cb87d32a820ebc1d08bf12425039e18f80e704fe3002073cb1301ce57c407385d507221ab464b937b18ba0e0482b83a920a1039eaf091e101cd175607383910d5a48e4af894f081cf46242a880e700b20e4435686f3286211446968a7514f23304a22836d0752366c9bd8c5d10ee21ec82f9071016e452442b8f2701b2513409d907706d650bc36886d30fea1d6c3a985d4a88b0e44356855101ce0e44907937b18ba02dc79083f3037e5114ad4518987221ab48c4905726f709e462e518981ce0e4435683a9241e317413c905081cf0ecc1b6937b07221ab41d995e114ee0db42cb8a7b198231746cd80b704f221ec77d885701b201d40c291890312300481b81d901cd4dee08e8cc1192e4dec6cd80ef2bbe21e2a78d4f118b9578602c8d40aba306fc15f54a3a9460ae2ab7c5d90bb61f62a50c59103154dee9bd8c96a893285c0428212a77b164408b8ac28aa34c242a85217822e14c490b92fd25694e4608b8184a613045cafb4551822e1542980c0a304613e3e0d681b104752526660837d192d154618f8550918f4ef49c345518b22016422885511a811e8632390f88aa31dfc56141738a06141417b405982e61544b0494490b16067ca36819f0eb21d3c02c869701de0c7c9848103294209fc0df83b3057208f414482151292082403a8f8f161a1e841b68759118e32fc0b887c90691231e08e9301118d267e9c8899ea9431d645fc5309863e162c0cf874f00b21bcc3ed84510f321b1caaf827f21024c241d954498aa21d64b048d2ca7cf583430885750fae1b027ddc0cd032115460b996092892067c02c86970aa23eec22880590de60c7c2a8858b033e1f6c363827f076651b42c586f308a21f6c36390812abe1e64984c103022606fc15c81b329420b8c104820b0c0e1b042f085e927ce19aa813c52124d1154602c86f301de1f6c228879900725794af682ad056a15442c5819f28d93d861808c908aa3067c34b90272bc21a5c0cf902706da162c2a890812c09154634b858b0aa2100caa48fa91ec257ccab793c48aa31a5c57885512a3a2fe22a8c6970b0615443e48cbf261232aa813c31f076609fc115902717b15126a24960907225744ad483f2aba305cc02c96092892574434b86f30b061f6c22887990d8e205413f831f076a57ac0df92972c270d2c11d55d18de61f6c1c884510f32579415a941307e551260b980590d2e1bcc22895d128921e643ed96118de62052a24c31f0fb60ee4a24910caba358240b980590d2e1bcc3ed84512ba1583e05b827901ad5836308867d0d81582608b8172abeb14ac91855f3808618149eb83d4aa0f19fc36053df8bc21b027c8c67f0461016618f8117072201640cf93df2c16541cafa95f31f2157d6afa839100b2067c9ef960b2a0e2fb4b0455f5a7be045ca8380ef0206044c1c88059033e582cafa868b0b1642043cc827f037e0eccb02823d0572) (q (ReplayFast.packedGroup 6 0x133c89b84eaa8e709d45644afd86e613bc57e827b2ab54f661ad93cd8d12113a9b4c27501ad243e0b8837323d2265c063890f2a714b5e8ae8574921f10ec4878194a26f0f1c31f92ea89e7120417987ab09e62bca84bc0b31041267613a82ff024e425a2a4cb0d160657f447895e1099d13ce27993b10a922c52279d3b109e51f96149929689e713cc3458e39156913ce5788583161a57f4267891f123a24244ce936889df02e421e85830b3a05c41b987c9032a13bc43b84f312011eae89b84808a9309ec34b86470e0e25c4482897711fa25bc8b288ed12da031c29585830fca1f8cafa87ab0aaa15240658393032944de1799137199a2b928a3c379159144deacc8ac892370f1ca9848f1887a4f32240c2f315dd0b6616c851885e70bcc24088f1123644dc1978303023a586c13d9147250e30643e9830302f64f6c149836d06ba0e7c18688d720a62414435828704664b5a97dc39f25064ffa94ac53907ee129c218513791e2246c94382f306063f5608e8fd492370bcc181811d0902586c66691371236319a89bc48105e63334181811d2c3614bc89b80ef27fe21a48a4942f18ad44de240892182f6248271bcc9d0eb23242491c17b124523c61798303090205ec08e88f12c3644dc61d947318ad23c61798303023a586c24088f10fa6162c71b926f86063a7608e961b177138de6308d63900e512a478c2f3060612040bd811d2c3644dc6338303023a586c478891b8eb2315a478c5830a5e23c443491491876495c62b48f1955a21ba179c91b090223c41798e3706020bec379817b023a14bc2c5845119ce31f41498d630fa64f6c1ae836d186e565c05b82790e9e065c43b887b2292215c937942e9ac71bcc29c8799102e33d42dd8697094e358a71bc2f306020bec97d84808fdb3d4c7a385b91e110bceaa388f1123612042c58ce705e63a743a791330d161fb46b1cce1017230dc483c2792b211fb62c58ce705e63a743a791330d1615fc29c811d0a5e11441fb84a7118e23dc31f95cf1c6e1fb46b1929510f2241c9ec55cf82f604749ed836d186e062c05b80ef2c0a065a74ec58b19ce15fc0bd811d25ce3a72179c6f30a721e6440b8cf50b761d64179554791e21bcc48d85390b161e649919545102e1d3c2dd82f3894e33d41798ce0a1ef0e0461b48f192361204aa39639060231f417d830125f6339c2bf8539023a14bc2ce845119e233d425987590cce47c40778e6d00ea23c4219879d007243da97dc11725f5551e48d84812a8e58e4673817b0b1633d49739254aa8f3334240542798fa4e3e5f48c36999b05ec89b4923822e062a48dc48102f644dc2c5892317be03bc6738cd100fa246a491c48102f644dc66682fb0602248c07792fb98fa47c614982b71d2f06fc5ee4923823a14bc6688ce70afe508c491883f244d3336240817b0b164b9c8f8848102f644dc08e8ce70afe3a5c66692fb1d393a5e2bf811d0a5e3a5ca1152fb900e4e3a8f8c48102f644dc67a8ce719a21d642c1852f0792551c26784f5123e45bc8f85137822e248272cc17b0b16167c8c08d989243162c0c544f187de4d4a240c48109e20c0c49044f189020c0c08e957904f60474240830309e239649438fd5ac36318272cc48106060474abb961b155b01f461d48f7894e0fdc29c8aad2b1112062408ca4918f1844303842e8fdb14bc482886b0f52051431f80752b111206278848106024cfc17d8171023a14bc2c595cf118e14e463e87ed0b76129c47b47ed82e21fb447bcce10172064443d89132c651fb6673857f1486290429c817108a20fdc2538bdd037e1fb447b82bf0ffa4d0435486bb270650cc21748f797ba06fc3ed87f3071630dc1bf90d321563f7c34a94268fdb129c1fb85390ade1f3c3e887ed226e4e0c15f80ad085e03bc0c883c71cb21342463c52f19ce33442bf83c90c8e01f448d88f717ba03bc3a795d0890305c4278811d0a5e162c99f95cf2c76339c2bf88c7087a02e4ac3819109ea21dc43c887b11da241443589130f521e9ca388481099a1bd422e48c799ce15fc0b887db0a5e114467084a717ba58f47ea8e3718fa231c3d44fd5837e0c347ea9571284e1d6c30292faac7b129c1fb8539023a14bc31f9589085e01d40458145237a219c3be8611018e1ff40c8856f121d58ee08e8ce719a251ce1e49472ab9f573cb1cd28719e1573e0b8811d08a233c44038bf119ce3344ae783c91f5616d487355cfa50e201c66885bb2b9e12ac6705633ac1230da8a3c303023a58ca278d14709e258de1819635823a586c6335147a28e13c2b19c78b06ee2644a91c8d7073d536e03e80b907de4dc4437537586f2309a179c69705e5451e181959512430474b0d8c2689e313c467a48fba31a035a278c4f1124121b60a28d6311f621b2490cca519ce114c43b95231b3513be2ce84ee89e304743cc84f12c3a5514a9887810ede0c045ee82fb078214c42c58a4118fa06fca6d8921228e205c6788983094e338437680c5186e02e4985c6d51ea5451e0df8667050238e48a3820a9243160c22892fd19a2264c03e8003261633c434b8920a6170a04985871f26e913be21e80b92b0e0644277962b920221da278d5450e9e13c4345869717ba38e4678552386fe30da71cc1bf1c714c2e2728e398502090a490c52f00fa191c71c874f241246a41e380ef082a) (ReplayFast.packedGroup 6 0x565408e809917fd2ade5da82c101322b04293857d28ea24dc8a48adf156e553c8134adf8a4e51d44a088dd126e459449a88c5018e15f40b8837306c24d9a55bcadd0b22045c55b8935018e0de40c3816b2b4d2b0656f959915812ed61608099065e0a4ca3b8f871626149c2be9475126e4524a2c930f204e01045da547781320e443cc8818a81b51dca06547381de5062a2cd54d1619506e1819626822304440c24099aa3202629b3c7c923d254e48ac8345032a0e741a187e90ea219c409080970492516414751d191ba0e724c2c27b073904662c384b10b7901763ac85810a4213042ce878b05fe0ddc09395bb0232503c4c283bb0082031c45b8925223e065ca3b805c9ce3217407a4bb581c20a2c8e880f493830c3c5da49bd8b16555246fc22106b90f3614982b7037e0a1a04cd41b252639c425886cb26ce02641819595197e1d64ac08c73061a3e3204ccaf1138226f45868af315ca16043ac817106e647a44cb89a1018e54e446f9159032a026481384cf024204941e69618a6cf506c2c3946c9ce3506c2c3929307221e64afe88170b82128c738936706065654655947319714d9e58a8b03291a2b92738caf12c720c0c7c9830d2c7639c43ac93671f8539c66488e711a0158ee6989631193158e658180b9018a3c32567cacf020e2b72afac605222154fe077943ea91b02e413d817106e60d84a9f541b87221e64a0d8afb06065654659948d102e57d4687925501de162ca1f55f58d9612ac25995f4a91b52347c98d0f0eb23f0c2c5936782f64d9a43ec87d032558ce2939474ac431604813560587b252b2afec6cb291a12c440b55f599f651cc68555e18a0e15d293ec30324f9041e17f8106aba309ec05c953e93ff09d44ff55cf82f615d2ae5c78b024e0b3c45d920513e2572aae6d5bb130a263c06392052b97447cad2c54b0b51565e621959182f656162ca8188aab71adc23b554786f20ddc60b54db817214ac3c58377024e15340cb5473823a536a9a3c4ed268d51668e4821ca837168c02c53cb823a0642923c379248d2b5617f830315a94f1629382ff2809243e085819d0309050e1f7890e80b301640a19395833a54629c1c32511214aae1e48c9e8f5715fc1e486470f5548f619295d0a313162c84ac19d2aa9327e290857f099d22e645c84ed2af122e61b9945880b358840a1805908a222e48c48c9f1a06330491e8389192e0bfc09381072af235041399203272a0f241928be1212948f645c814308a204b491e830f255548f645c8d032312330402c8c9f028634b42bf83c927061d3c084830f24794e0e0b8852b099e246406395cb03294aae0858e58a31358849e58143278a4aac17d81090526462415b52ab9172340c0bd962102864aac7188d2ca55714ac2bf83c9099e45244c387a709f24aaa718c5910216062a53bced11cfa032c79348b9ac42050c02c8a77193e38c4a0d93831982325c0939387021221e445c8c01059e06fc19295cca2a7046c8a94e319c62050aa2cd57909f2263253bd62114ee4f2e64b82ff024e4aaa9e2c74f24b7042492d4a77828604b40bd8a7b14ee0424076830f0526454c6008089010600bc110835d0abe062a9cad2031a59243e05c843d121d4e0e17f8c96a5c309ec69d52abac3631728a3c039242944ee2a0808d064a06fc9ca9537057e45fca2c4e598b2214dcaa9899302c938c608488a49ac718441f14bf18b2e2f7a3d5c52b0f552af68a79248914b04b4046831922a515262c191e889e7042c113c12d061e05920a1c059044e050a240c0b7157909ae3be876d0be1089e970848109e60bcc2a48bf11ac609ac17d82ff0b1611444e189bf15ca2c545798ad702f61f4c13d93db05260db41ae8ac9042a565c05b876d044e2c0cb0486d5122e229413742278fa64f2c253913b270608140428227017e3c8a135cbf104d5358e2c582f309e61204970854917e24a1c56c87d31ac62a9a5f8cbf106e60cbc58a8af304f61144ad28ac910f602dc48988572c120364581807522752fc69438af28a934b8424084f305e6162c955854904d60bec17f8ae50fa605ec2018451161a57f458a8ad70afe191c9ed829306da0d745648ab52b2e02dc0df874f228e4f1427c81968a934aac29592e109e60bcc4038bf109562b9490a874f0a912fc6403858b1c6239645f8454988062c342bf854897e3100c2288add07922fc487352aba5c21204179832f28e64aac17d8b0d162a2ad40df9147124d4aae58a827b0c8e4aaaa39c48106e60cbc20192e109e60bcc228880717e251cc1c590cea8e7100cafe4abd81722af2a11c43d2bfd09ae58a826b15914f2e1fb84a70a7223dc2178615118e1ff29e2c52127954ec631f874f0f454b8699f84f29cb31f4c6b18e58a28f0f242bf852110ee21e48a494b72b06508a89bcad5024e586c5634afd8a72129c2dd44f389e60bcc58d490fab0a065a3d5c4cf123e45248b7898725c113ce17987ab27621eac24082f30b16243c2798afd15ca2c345818b1502f602e434b914725ce4f12279c90f09e614e42c58799094e205c2dd498d931a1e9a487c48109e60bcc259890f160602e455a8281018a2b2413a8f22921f13cc3d584810b060bcc228890f15ca451c89b82fb05fe14e456b82930cce4bac47b91210c2a0ae289bc5830a722c342909473073e235446b9149120a))) (q (ReplayFast.packedGroup 6 0x16740c5816b24ee064434580b90166032c38381450c82190c3ce83d3124a238c4395669acd20ed2b35c0c726af04749ab566981de1fccb32d2ff24ef165493b40ffa23624d406380ff2cce25640779663acc64a962ca86bf254a4bfab31c19b07220fca8d7c6cd0e0532de88d8935121a031c08e8d092cc246bc65b566193ca319a9e3c77f01fd0f862ca874f07c2446c49a8939018e4a8c43593c7022e137ca6bd4d719564e1c64053c787c2446c49a80c703360e442738a090ade15cc9e3924199224e1c65f4a098e9e16540cd83912cc5139e06384e702e2332a273c11d032202dc63343e18e9e1654504811709be03fc88d8939254621aca6b8d0881ff165408b84e707c24844282850306160aec0d980ff05f20ea406a924081ff0f042ca80ff03b64aa207fc3c103b603fa504c11d223624d40639521223624d406396610ae62824b32966798ae279465f56658ae615bc0cd8391278f0fcc35f92ff0b2a03bc9e3930694130c2c22887990b4620541da827325fe03bc5048d36acc31d3c2ca819b07225984b31c7fd0d7e0fcab30c19b07221e642d188152397526c1f94a098ea61d6c260911b127625cc49c886b126a2434063811d0a4e1674948813f260e1e7c3cd807d00ee01e41dd83d30e0a1c1c49288e10c4a19bc1fa892b2ca62822268c59501de472c268565f8afa149c2609269261e249402085f90c42101432583d32cbb238c4a846e1818e167449286e1032125a62939475126e45242be926911df03bc97f46e1816e02e405986e111de25a29c2c0b92709596e2c88922acb31654491429582060a52b2bc30b277948c603e9230acab1114250964908ee1b349945653816e1b549c255abab5604fa8d7c445023a149c2d6893b12e624d40638595094244f4b2480ad0d9a06440b5854b0aaa594c6128279235e1c0ab29c5270b5a24ec4b9893722ca165497f847701de1a2c5da87e30f3e1bf2b28c0b72a6932de65b8c25176f1b545db564f8b2a1af4121861908f1593608b94d6a35b46b40c5564b8eb21e8a4f2c17113c9592622284a12769591e0cb80b7181154fe22285970d7e1fec3fb8477094254fab22c07d01b1590e2cb86b32c8311142528476a90f21ec0638913126a521c23f563f8b42530c91b563d988a579eaf38934ac73165c3e987fb0d6a47045f55389a71202dc56481712c7a4e1c958836d062630629c4c1710a4e58e49c48afaac73149c08e9639032158f62939639818e24d42d491230af658e2b1dc56f08ee12bca9fc5730ade54fc0c55639ac4e343ab1bc57b0b5224d4063890d27155306a6092d6a46f17c48ae9236a71710f405c938aac6b16541ec847293cb02dc4f256318b2a133c26983c701de58a6b128472ac4f045c92085732941587e323953ca4b349642694cb1864a32c2b0cc3fd0a3157f6187810902bd567e31f86fcab2f18448de558182f637d26b9cd7318f95576a3b8f92aaab01d4209541b86ee506aaa5c601037154fe23c9273809a49caa6dc1d900e5529649e839ca8ef3e0c1cc8f9aa8b347fc948854b2b391a9e1b9937481ff4d0435387fc81db03fc076541b86f23062a06c12706ee065a19cc339059d2ffe1bb8bfea7e752a438253af86e632aa9cbc76b272d4e7e0ec955ca6cf06cc0d88354a59f52948de52b386f247b28b8c40f22e248ea930c07501de057a912c3ef08214826308860f241146de1be9026a35b16542b892cf229d44de2b88188919f01bc46750278afa48927c3c72b103d2ed62be959e95a314849f949bd8eb21eaa448c221047505f62c193ae81db05f4076405d80ba0e444de832f15a232741c48891064a2ed2654d39f08e52b46568805d24c62ed6b1b8b1a95ab50ac8ef92d4937b2b4402e8bb505fe32a456a89bd18e132c6043810d02bd32a65da830315a201749318b1a989f0ddc0939260976b2b446278bb5137a14f42d1805d18e2162c02c85bd196212b42518ca929b632da5dacbb50b46017402c913700ba0474b0d9596976b01746388ae3024e162cb0d8bb510f2447c686c16b0311313e568805d24c658d458d4ad180ba350402e83910f322b4440c8c9d06ee0e347d14ad18a4e01741c8879915a22064627832f06e6322e1c58fa2989f45346848ccb256634dc2bc925b156e1d3c8a58d1e960b463406c4adf8172312a568c05d07221e6440c941b163523ee47d8194959f0dcc2938acba5b6366a560c5810eb247a202ed51900b90a46083852728ea250446e8939120a24d445b80c70f160bfc1484ab78b2a5552148c377024e572cae6911f05a61ea41cf81970ea205b402d8623049e0a448d681d2820f041c56f409984ea036202ecab701322b045658acf15a20174aa68b04959f0474181954d00b22b3c3c58c8b01de4954a38961f189d322e02c954d287e1654b188d0c959f55346458c8324aa1654a9f4acb95822adc5658ad700ba5162565c52728ea24e44358935116e031c5608ab701320e443cc8303252203bc56588191f265534a1f8e371f860a9c1c6926a9597149c08e886b06060514948859d0f160ddc5d8940c95832adc04c8acb158246da565cf87159e2b7c5654acf8a4e51d449a80c700ba447c567816b0b22552a7c3c527023a51d449c83032b2a586c5da8c0897ff0de46044bb5823a1e2c1bb8990956f02641c88799156e0c0cb144ac18606) (q (ReplayFast.packedGroup 6 0x1bcc356852706161a3c68f8a5d14be15f4a3a8935126e031c8a4940302f64fec149838305ba0d6417881db038a15bc3eb923705720adc3c080ef24d2343a347c30b00221e6434789f907061e6e1498355036205ec1ac87d50baa1774014953322c61e0c94b468f8b2a047400885270d1e15f4a3a8935126e24e40638cb722924a8c18986e1184e02dc0c8816b25fe03bc08b9269197d1b8608e817113ca064405680b9189a111489e84a5288230ec24d83ed00fa1c2c20883c722611a3e29385ad239a21ca2eac29305e205ec1ac8595038a076c15c915d0c1e58ea0bed5b9127100460cd8011162a168c0cd839100221ab40be8d1b1932520c1808d05110a34c48918935018e2fa4630417d802205f42939475126e452449a80c70f32168c3ed88150afa31844f28cc52b662f120bec01102fa351a1f0c445094258d21e7c07d25b905f62d1819b072200443568d1b23c233149e38d310af2568205ac5270c8e16b449c947325b100460cd85270f32168c00880b502fa1f6c2be9475102a24d449b80c722920d1c5e280ef022e49a4586417d8f3200440cd80b502fa149c2d68935018e0d1e9768ad682fb168c1c191e105260c2c40a82f1178a0ed40f080ef022e0ae4ae48b0a816b00440cd87990b4602d40be83470fb62054b2d852728ea24e4482893722ca15f41c883cf224e321c34b87e307e645cc1b6949a868f02d41f085d50e9e1dfc88d8939120a0d1a2eac3e102fa0c7c9de43e182fa02d4008852707c2446c49b89392292241489385d5193918961d882128bab321c648942f01de2fc21f0c17d016a0474008817b0a4e1d3c88d8935126e24e449d80c711da21ac4b980ff0b2e1f4c2ea921522660ea4345835b295e0afc0779291027e0c043cf870704f2033c06881910a96154c2308c0c82fb02d4008859502fa248c1f044e7a17a1f7c87e43e18a4e51d449c890502f60f3c893896919210f3e29394750fb61d6449a80c71c6e2fa462b417d802259640be43bd82f64bfa0bec0b50022149c2d68939120a05f4893817b192223bc4ac417d8a4e16b405a801101fe1f4c50440ff926a031c64e8be918cd02d6008817b0a4e1e642d1838323c24fec14989f9061620541ac82f105ea2f141da87c30ade1f540f080ef022e0ae43a787830c1e18543048479016a15f4a3a89372292459493487e30d2e343a05ac11d0b5a24e4435813f00ea10d44ac80b48023066c1f080ff0a4e0044a3a8935126e24e406388ed22ca241495183bd063e0f3c92093bd022e1d3c89392311902321c44683c702f90f3e9718c8708a631ca1dec527002251d449a87990b461f6c40a80ff033632dc1de96570e9e24dc8b288ed126a031c3ed949b28061b1c34b817d1c762c1c5ec43bd8a4e51d449a8cb72395004607f819b0722446c49c89051daa0c7c1de801104fe0fca1ded3bd0e9e1dfc1a3d1271939004688d893512723b5448280ff03360e44273831f0c4a449cb36836d076a446c49a80c7248215e449b91490a4e133c1dd895901e203cc49c92a3120a48c489384c1023a21ac462859d190e31cc50d83cf279205c43f981912c6e02cc0578821105a004446488e7068e19041de88f30f0e1e744a681450d1e033c82a434794360d1c5e58215037e08f2312d11b126a031c92084c10c4a0e4418f93348c4b446c49d8973127221ac49a80c7023a149c2ce9291027e0c043cf879b00fa31cc49281710322033c38287070c4a19bc37053358e9e4f2276ad11b126a03fc76a93350efe595a99ad11b126a32dc0cd93350762472e1c891caa66b446c49a80c7196e599c18583b5266a535c4ac53c981de4f22a6bc0ef0616066c1c883f3037e0afc3f995a8a66b165c88d893b12e624e443585270e9e4cd413983b10fee1fe434585730e0e1e7c9739290a66b1d3cb2b830b03360e4499a93c8a80731144f28cb2a66b446c49a80c7023a24e44358cb70e9e595cb3384c1052a24ec4b9819b0a4e16740778113252204fc3cf879b266a01d41859403035e07641c894d7184e09e41f995c10e0d535e0b889e50322282c05c802f189a11348fb43478f461e243c3836b129a0a3c3e683469dab031c439d661199503fe0cd83e10a4e03fca3a893910d64a8c4828935018e21cc76a912718e648464f28c189dab16543ac9241022e519ca6b48738a4e03fca3a89392546241449a80c70f32168c3ed8815061632dc1da82731daa48c490888732cce519c655966393ca30ea439c52728ea24e49518905246224ec4b9894110b621ac49b9149126a15f42609269261e03cc43952118a4e51d449b9149126a031c2be80ef022e49a4b334ed58616149ca3a8935196e0ed4063874f0eb2599c08b9211057e140c28281e105f132de1b6966a81ff03fc0cd83e18a4e4dfc2d640ff8a4e0f8488d8935126e24e44a0893b018e452448292a310d6216c4b99127246203fc2738cb7063e320499192412cc613042bc8959099e03cc76a5663a23624d449c8905224e59b41b68527126e452406392410af2256426783c72cd2598ab36c0c71b3631ca65bc0ef022e256492040ff8a4e0f8488d893925462414918893b12e6250442d886b126e452449a80c7061632dc07f877f2cce13042bc8959099e03cc07783c72cd60db4b348ed584e60ec4439c87301b604ec76a4873878e031c08e859508a2) (ReplayFast.packedGroup 6 0x15ec2d4893517fe031c6388c7322b20c940469152991b18cc3cb4c71ab36149c3ed9203181215ec2d48bff192204241c485970f32168c64083c922961d3c64a87f90ffa20746b187232195305e05b93689813343c8918c8717ff149c09382ff06ee4f14b0d8c7090cb2a0400880d519ba15ec29385a910ca24d25e1c3c925bd2a06083887318d127ee2a0945f02c91e8e0658e90820f004408385a31afd1dbe1bc819689b30c34109410781aa00442d181a30ede041c26c852718ce1e8c68f882d8af616a449a80c713ca332a3d1c30f05260adc0df8c068f1315ec98889e489b313644ce8c9c89b3551c2938c43182e15ec17f93c518e216a2083c76f09b21e24187812d020e32cc8e088a52642396465f47898a4e51d44a0885b126e45948a48935018e041c148857d18d630245ff8275016e06540cb80d701b2155408d8075127e20b43d144d98ede13643c4492986f209d405b8f2089b304b42939475126a250442d893722ca4524063857d061e0a4c92d8367056e1d3c1b6892304ea02dc0ca85550fc624a406b80d908b601d45ef8c9f02ca13640df8bf8925306fc5f54923837e2ee23d1c7e30d161a5c22d8c9f178638e464647898ede041c14887990b462064643838d18321e241bc827520c60a045e5476f8a4e1dbc49a80c70f4621960638e3719491e8ea13830f23e11e26148857d0f321e2464c817b0d2e09eca50961f179644ec6404789852231ca3c3c2ff06ee0e7a3b7d4750b5215ec66d46ad8256059205ac303016919de22480a487971afc1204349898a27ea166c11d060655e206ac76f059a31a465b86ad00221e642d1887301aa207418781090b2a1144293859d1ec213042bc9123126a031c46286a707961d3c3fb87f905761a2c3e182890f0e05c44f294c9032a155c1a480af0cee110e221889b04391e1e662892304f6587a1e5d1231272241449b9149126a031c2bc81350a4e134c47383bb00820f2c0b89159032a13e40928121015e1e8c07a85f910ba219441088eb1502191c1e943cb8a4e448c49b91490af2134c4738041077624ec4b98939120a24d40638cc5145a09ec49186472c3e0f2c3d1870509f21e243c3866f1766065c494816f02da02cc4184f61997e05c41b994c91a4254fc5fc40d58ede1acc63481090b2a3d843a780d50ff93d862938cb70ede31a40848873059a1acc7b09123126e452447391cb878e59927b0c595197e05c41b994c92c823482439c10917e11dbe1668c69196e1ab49208527239624dc8a48935018e04242ea876f10e6165429385a30afa041c9088cbf11ce09ec1e389230806587c3458f60a4830b3465b8c690a4e472c49a80c70baa21cc0838bd90d6e38e2908c1070eb232fa8e5d475224634da8e0c8a51a12041c6554923914a32aa351c10917bd0b366348cb7059a480c29386a30b5a493c3a794ad078e24e4a5b8d47020e5964662476f998a041c6a346a3ac0a16546848107124632aa166cc692406149c2d68cb718d2042cb02924f295a0f0435691c10c2a1654b2c82cd2396111425294c308ee1a8c187876f194617c2166d4ad078e042c16651cb9972041c69442cd92724a8c29b8527025a0fbc208830f059947066848107077a32aa8b9c74f285944c60778bdea0ab18d437546fd8c8e1bf27b0c47908ea111425d4ed58102089a71dd277031532de29385ad002232dc49a80c71c6f279461b4cb798d204242ca801117be3292651c1b32b59323e222849a98e31e2c09389351272031c45b8905270e065c16987a906d2016c311950b119931a60088b078b46068a50dc47508ee13749be477f8efe4a92504c11d27fd26fe0df82b691cf15e4267482d98e21d6463646e1899a323a356c0110a4e168c47386ad05fe0ddcae695cb0e9e0a240d1810910591ab637080110b46068c3569203192231cc8918935018e4842473c8e70dc200442d181a32406339c8918935018e4e3a473c01118f91b862d180110346042429386e10d5a26fc64e82ff06ee573447395ca937f31ec6518969a5b64e1a473c74f051220b619282ba8dc3004435686e10522041c63946e18a4e51d449a80c70dc24e1c65246e18a4e51d449a80c718d2279460546ad8022168c347c1a30bab05ec08492fe859b01d40b2417d8cce10ba008c5a303360e4400886f30d5a149c0be85d510122bec8e096430fa62c0c57282cd159117560be85a303360e4400886f30d5a2bec0be85a303360e4400886f30d5a149c2ce8595138626fc58d9475126a24e4063890d120a1754a0e8ad7024e56fc0bd868f161a1b8458180b926a225ac57983ed095e137c1ec8533276210ba370c4c30b42111425294c329811a3e29394751272241449b9149126a1d6434745d582fa066c58d80110baa1b823c0c5a124f117561c1819b137e270c18585d48dc3149c9bf94748d1f597c3d1417d8b46066c1c880110de61ab40be88090d1e58e4404938919651a3e0be85970022202435987f72c7647020bec11d0b46066c1c880110de61ab4293868f0dc2321c68f948306022ec4a3a8cfb02fa343a370c68f0022149c2ca878128ea24d449b8939018e4524951882d077a0e3c142831f076a1b84446cc2717d231ca357c5a1088a1294a6191310d5e1a8c91b482d8afa149c0778117176a49a47b047818d1e149c07f85ac8d1f168c0cd83910022)))) (q (q (ReplayFast.packedGroup 6 0x4b741918595023a14a42d689351272031c43589e500f620145568be280f703542d181a325ba0c8c2718171023a14a42d68935018e064405980af270e24e44358391068e051409f83bf1a122a345458d3700f603c437143bf81aa168c0d192dd0646138c29485ad0afa047449c886b028a05c449a80c7032202bc05c938713ca0e442288c57098227641df88250ba220d44618306868f27945564323868e4b740e2859506462b94662811d0a52446c49a8937018e45244108cbf0af223bc65c8445227a128426880ad202523be49a811d176e309a410c93910d624d448680c70a52047429f81c507c20f64a338cb901de4d4c09f83ed00ea19a421a43238b46068c1c881c50b2a2b6449c886b25e22b945178a2d197e32ac08e852900fa01ec09f80f1064602bc05988211102211c464845107e60d8c055845711dd2096294811d127221ac2ca92bf027e0c8c07880f3015e02cc371c825117e0c1a278c0af212d0d1e96e85a303460d1c49a912309e24b7c2d68529161913c61a389352976448c96e84e31a010d1e96e85a30346071406392f1068e27949c384f127f23062278c4f1224652ec68044f1a70e27940b8880f12724a8c493811d0a5213c40c88445094a02b424c8c3b1832140428983ed00fa0c5c9a587be89e327940b8811d2a0606421a3d2f125ba168c0d181c509e212bc33193f10a7e0d1c22294c3227a592497594070dc60f6c2a8832b004e48645fb4347868e448c88d8adc868f12bc2d181a3101e0d1c56d80b9018a3d2a1a3c0c7068e2fa461343478a5224dc8a4832b0a7e198c4078bf70f72144c3c8874f085e0d1c63644f1a5e2071427891232976329a278c1c515ca07142d181a325ba13c425284450b2a14a408e880f195601f41e7832305f602b424c8665264b14049a252f189c64b7296fc535101e12bc33183d9085e144c19587be95b352ec2d6852915b113c648680c715ca32ac2788cb8a5bb035496e893522362c6296ec0d5038a43de0638cc91893279463249fb817202dc62446b38d7e11da2a3c4450fa637d42a346af8c6e091a2a3c6b3094a27ec35787fd0c2a58fa274c0b921ee16b42a5854709d206549a795fea4f3027444b5269821647d260ac37706f230528e8d1d1128149061f79486a46b1adc23c5211926a031c8f8cbcb17d22ee28e0c10922e543de87b85aaa2e7150c096831d02ca1e4414982b722a7079417b41c58baa071289dc6b7095e11da87bccb7126925ae87b8c7c8b4f02e429285a707de24d4a43890d12d53d8614e87ea9d7f19943df4e5981aa2c6264fcbe918d347342d54c0f900a48d25e2d21f027d2ede48680c7176d2eae1e283c108f12c1e75580d11e45227e3e994568edf02f43b741c5913e07124f8d20528e9266629482fd2809227e2d18391034509b6433886b018e24e4136479b87fa126232cd5e722450d1e1e388e686271114aee42f58afa15e469942dda40a27c4136d1170a964ac20e2c1c50b2a03542d181a323c22eac64d8b1918d251f210ac5291769071618983470b46068c1c1817b05260d643eb830b01aa196410a8b191386071210ac94110b624e44358937229224d4486889f018e168c0d1838305260d5410a830b05e2072c2ca80d5023a1e6c13685a303460e0c16e89f906160a4c17a817b06b215ac3c8851902621f5c0e28029150a02fc583944514c109b605b8d4504f2594ca9a826d1a4e341c36696488f3714a44cc8529070605ec14983590fae0d5418581c50052505ca10879b037e526c94b80750f62084a0e2c29305e2076c9b381c523de0ae24ccc38305260c2c17885a3102a2f141da80ef022e07846299173057101ee03d80f3027d23be0df8ebe868f035432c8935018e0d1c2d181a301aa0c4c32c893910d624d464f811d0a52031c566879b00fa16545838935193e031c2ca88ef181e2fa461d853f0cd244f41fb84a1015a10dc03a832291df320464488ef0a7e19a41fb84a113312c1e294811d09c624d448680c72ca602e49a88c3b064619a403a94dd07e52b366308be9193123be08e893910d61e6e0bd88ef027d0c8e08e893910d624d406395aa86270c8c2d181a307061e6c40783128f370e0c18589f90f350c8e06a83230cb32c1c27191230b5a16ac294857d16150c8e2d181a302f6165406a8935193e203c19184e3159a11142528e3713f619640108027003202fc9928ca893f71f5c37189fa9c6f008c01483c3017e126232cd4c32c7e47bc32c87b8959b168c0d180c51599303e0638be918992b36407890d018e2b340938be9189a02e49a88f4b095e30ea566cacd06da2a0414183f2959b031c65b8c0f2b862b3265bc90d018e02e40cb819509ee4bc264fcc69193531c608e819698d3031c604cbe918c92c5e2949474960f16b42d585290afa2c5a540c80f06460ed24fdc5a1088a1294af092f8914b02344fd4865a3ae16b2353d61b1889145628a82f8881f191caaa40d59502219408380d5160e31a408488a5061e480c2938c090af616a449a8941018e237463886a7193e05c48ac819509ee598c1e4840e993f149c2bd8cab22961d3c15f81bf17b131c6293857b0b5224d406396669813343c8918935018e500a207d12312724a8c49b91490a4e239c208840f019e564a5ffc37319652c1e5408865020e1f6c06a80110a4e2c1c08492031812) (q (ReplayFast.packedGroup 6 0x23fab2ec6790e1e1b1204dc09b2cb34b6406256538c3e192c4a791b504ba37aab1dc32f054156be497864aa69b03849a64dd381c2374aa27c04927a1439628987b6957b1934a27807e91df045cad748b99f8621d67dc879f1f2521b6201808e9067038441946a7823a14bc181864700fa21b20afcbeb2ca658ec659956d21ca2e0c3538d1f14be29741668afb02122af443a82fb0102057a43ad63b196643945c182cd15f60424b298a5f2ada29743538d1f157a23bc67d92490ae64e44687852102e20dcc2cb88b910ea1d3c32387fd0d6a346ab1dd65317061a9c68f92532c75594e5c1963b01aa067468a525fa4be42bab21c07d0606191c1cf88d7254621acb20d3112485041e3ed81068d4f1f6c3538d15020e2e0a353c6a715f61f6c0ce96408d4f0c0c3538b82ac8301745c1563b95f60c0c353c11d0d4d20d608f8834a1cb09d46224e9b9d3610348725639aaa60f9297ac19d25e958d629c84a70d324ed2b06c53f0f220c6c4fb53d5a7aa06eaa25c8092895581e0b8836110f957fe085853702c9120e1f78482abcf09d41ce47cf8f9e4d02af0d283027956e633495b8a65f4cbc077813d027e1e7c09c4839824220e2aeec08702c94d3e9a785aaab9b569c8c68c1682c7046c9a382fb02c5572e1e49224ab4f0de4ad355c980fa036a346c7750fee481ca02868d0f711a0e08b91a8889f1a0c227552390d6548aae0c81723cd56fe2769474a6fb4df424c52bd8a7e4af28f2c12923c94e662c986bf273156e629f8436ab6712343764d218b2a44dc23c41378b2e04da178c1b3035e0bc2147c5f91a410036006800705860a3cad6c5cd03a94ee6313867504ba4ee28c7cee904723b023b2d1b50bfa463c2e58764ab573d0c72a840d1e7d569681d840d1ce9568606a8058ab37181c3605593a18e40cc12e900aa5434a842d4555b83c20ecaaabc7752aab0c9c9e94de9833637a21afc1b303620d7aaa3c279165d317e13a8c5e99df016467753bb82124eea759ceb30196397a8d1d1a30155550e3ac8b56a0ab14648aa9054aa7f04b41c25539a2aa121c227552f8e5e0a1a8c0c17b06a246026f4c12d064248bc91f85031bd154aeb039108aa1743243cf90c0a9af4f5c1e94bc9805e47645e4528987de02e494453bd8a860cb44fb4839861220e49de54c1806617dc20684cd07aa59743264005800a0a2aa4ac0351abe477e8ef9110a90f1804a685473a8e63fb42ff8fe6a8e7181430090e28db7094436d545f844200ba4f8c9f11341502e409940aa8af1ad4400952aa85f067402e528b900616249455317a62e17c28dcc791237150b619683ea956f071455b52f58a7a4bd2083c10700b9509e400928aa84b14ec4019200a8431c1c4bb92050b5950763fc87b90f7618b49545417823e0c040a05415895e49caa03c53b24cd50163bb86070f714996a4292651269170e29e85c2a33319cc10f4ef9a33244426e2cdc52221063677c8f7f031a3c2277ccef904ae099c7b24ef99df6094477c53ff9f063c340668ebca7931bdc6a753c78e821d2415e53bd8e7e0a3a9a6c2c32699224e449889d2773074c003821c9f4343547d085b921bd4ec617e9424a75314e42dd52438a5a490a9c7c81328294e264039414a70b044c0c540f581c203d29bfce89081a42d29bec53f0a7612f29bac44b093d4da637c86fb22154d4e22d94d4a6a3259c9a7d49501ad4d368da91cf1abe1734147534b843216940e85345a0e61e7c83c5343a0e21be487c53358b2a1114252955a91c717e46f583d311c6223a993c09d04614c4627684f7082504e629684f70272104a980c5270b591e9e29783030f4d4bc60cd831524d94b9629d92df8b1616ea96ec67f0cf60d6a96cc49709360ffc05f424f80b6093c0e952ad8b2e49a63e987fa81ef4b9407b499b8942266a932c59b0af64ea28f6c37523d949069888be8a45324d480952198b16067c2df513d806217d422d8d21881a0f4a5fbc34b0ddd2ede1b792648ce3059c0f583b289d305c41b9819480f713a403d819b2976448c668960519cd13a649a80c709d2279403d819b186d13a60e2807b03363292221c373194d02be03d8bb709d202bc8918d2124d2581469494bd19f902be0e2807b033613a45fb8bb7126a24dc8b2913d19c2031c0b88195015e27942288bef088634a408487752549110e0b888c50afa1f241b095390fd20d143388442a27b07142748cb8a12f150c9334bf799720dcc67044e980f6066c5db8bf72246425c274837309c6339a84bcbf722462edc0e284e3197d404e0cb819509da56925fbc07b033624d40638cb717ee27941b98c3697ef071403d819b126a2fdc65b4e6d921a031c9c24bf7a6ea32925f1c57d0b552ede03d81c501aa33245db80d51a4d2ede06a819b176e2f8c5fb4ca7996e2fde49a84e897c732dc5dbc37319e52b6e09a807a95b3008401380be955b15c499348e78a3a239a546c4672c192a2e28f954291df1504aab48c38d124c02442c52b277120d618092ac904b14b491448218a564b623b9c5972699101e08f84068dc7165c9a145d18602221226fc5231cd913462c1952e877f149405c924086473254903407b838a4b7403d84e3161a4dfc891407b864601ec0b8811d223624d40638191017202b489e89e518990d1e3b984de80f7071403d8af326fe52ea03dc5a30346) (ReplayFast.packedGroup 6 0x277c1df8a61151e58cc49a8bbd13852b3e5308acf13be0efc4e19301126a2ef6063919a959f29ec2ac92010bda17745de8783159e49c65368759151d490e532875914fd3c2e3ac8a4e977b110c4058443033e15642c594092a2a3ee4542864714a52b3e221819f14c217a42f286e72a223efa1dfc3bf13be110c53085e90052179401180c10dce02e40cd95111e112a1e05c8f0a877f110c90c8a7b13be1bcc1e094ad02e2110c53085272c6e0efc1b6837d17790efe5308cb7126a448c1df8a549363287453d89c3176229b2221c443159e2a1c4d88a4313be29ec921819d150a09ec16689c2a4874a4c8a5c05902bd44a613d839e9e9b0bfc1cf44439486298422189de959f26c489489c314862a1c7a68acf13bd3d364d8817d14f5274602c8a569363294c4e889b1150e1564a8a84bb103a1e845424b1f86065062543c5591511296617e924293a326c454285591512277c52189b10ab254545308a530a5627445308029004603044e18647033a02e478249d384f60b324e8d1fd10f6215c08e817106e601f405c92892aee4dac06c86f914f926de2f685dd0f0654544dd89b9134e26dc4da80b92a261d647a649b1948627444e989b093ab0fbc8a549d394c20fbc2ac801b005a00a40118b1f100e49c44e9929f24fa0d8452d914b13a9274e52c8a8709de274a94fc9df0b46016402e819d136549c62c583c1078a49c293ed27d13bd2c7e2c583c100360f1401191e7011e2c7c938c4b108e52c7e58f91e713852c7e2ac8a61163e0c0c9389287a6e2272a938c3ef078201f48a58e95079254c44e64b1f87de29648a589d2936327445218559149a168c4e48059148a2c7c2588a4f25ea55a44d849d194a62744938928714c1284e1e089ef14254a1e2929485126a243495d92838176282a938ca430ab22abc0af8a58955f470c50044718e5e1c9423849ef822e2aba4e8c9d114ae470c4f752358b1a547a4e8c55914e201644e8522b8a6654ca90fc759146d48062989532a38716541e083c5246905f61e083c30a7212cc0be514b82e20474ac349f78a7e0cac4fb4fd38a3a452a2acc5591fa6290a8cdc1712bf13f4e19785e90052280413f81bf295537a60b5902698d30234334950c977b37a450e4b298782006c016802900462734a6289d48ab32ef42ac8b29138625545474bbd8ab2277c5948a61177a0d840b8837309de26cc7e995d1136d2ef62ac89df14c2479ca46880d1509156653d89df233631a40b883730b460f0454794c50ab22ef2634c9df18d2049c2ac8a1c98d315f46349158a3372ca44e14db3a2de48921dfca610052008c05c83bf015e03048918f03148e12bc5324b299b662ca27e9c53b101a48aa6d9c9df023a0dcc0b895952c0e409c17e8a7b143a3afc628c27b15092ca64ef91fd018e24d42718b2914f6448c5364bbd94f629b4a2e8a1c96530dcc5308391065e00a4011853b151e200c060920101720e2479e4b2781963a22238c3c1078a16542384b218b3e162c0bd8348963f12c49fb45598ab2539258ec59f29fd2aae3f986c0955315ac2b28518954f2e7c05c8d248dbf338436a8c368dbb1b742e586de95230dcc66249e7823a2c9a4f1c6b118a126a63c8881c933b19cca664991819a3cda47fc51f0c8e592a47ac0cd1c8511fe1f783c9087a489447a847e8f9f047c1809471243e52223c3c1ad03663f4c0d68fdd066e5242371c11f11fd068617e82ff1565050e0d0819f165606843e78c0717ba06743c3899106ee049c2d1899d15624a1c55386e31552016455993130956050c55546e3900e12c4371499d95222f724c8c19d0b46279c4f18c9915464a1c4038bbd00fa2644a038bc693230164abb8bbf23862eea3c3cbdd13522f2c5ee82ff0f160ddc093827b133a1e1cabc88d713222ad24d4c9a917952a869419242935326a4548c2fd1d3926a64d589a91566200c54882fb0d192a46093961b154123fe03e852d05fa20fea918144907b067454841a1980e1f3c41f8bcb165614f494f81a117ba466c5f68c0518061e2c17f827b247620f43c3483f980e1f3c55a8bed0806466c2c4852d00fa49c45948b1d023e23440db878b107e2c7c40393891b6636bc47f8b20a4e359bcb35858927120314938566b97da466cb35566fa3362fb4403966b980a2f2c55a946f18051f3e60387cf0b462ee4b358bdd0342067c55a8b2b17da478402c8bd917d605c41bf940b0332300ab35c7cf29eb2cac2a7cbb90a9e58bc55a454f8b4601645f5839117724bd40ce91e70962128c13a854f17dd1f3ea128c048edb1db43e753b78b72418275fc79106363afa9c0c7910cca0c6c3df4315862a4eda90cc53d10264862338c67123c53afe29d880d1d7d2fb65f68be4a6db09d45dc4beda6da14e45f6858b281255242de8bef17ba09ec379854f977253d4143854f1efd4db69b68c0297db2f94595929317d6168c4088059180923ce1858bec8a9f1b54601454d8a9a23cc2a79380a44f14b4913537181720fbc08e93712485066608e80b72cd60662593c52d00fa4daa58fcb271652191c58f5669835e06b410553fd8b264ff2914c5812cd10efe05c83bf196e48a2b36c78f0c9e1efab35d18d2a6949062bd9240851f00dc147556b804600b4099956aacd3147c269566782e247fab31c04d07c9598625493b4acbf487c9d848ff87de))) (q (ReplayFast.packedGroup 6 0xe948bd856b1b3145ee1d281f9050e090430385a10aea3c642518f1313a24b641fe802722b9458e1d281810ade366271bc2031c6d404e1d281f9050e18ac7e9c6e9048e075a1e6c3a504060e2c1e6838c9e93007401380292349364e01a84571b2601fa78cc57522d61f4c1c54f13ac920e9414385a1092e128c0d18155029214643178e2b230d3c2e31394949e03100c9e84e6d9106392e01a84569c6f182494b49438cde53522d2c45b11e5073e0e785a51285365e33a825d1b2d38ae3c8838c9b5b19d412e80951b2f35dc2d2821c869f0d441a74bd58f262f5256fc0b715bd361e03e8e949acf0044628c4ab0b164c525fac75925552f0e2068e98950f00a401180bf150d2ef60df95fa976b546c0084a0798a228ec13c8a06905f20bc88849338bea187c4a289330c95238e38d944c806f00dc47145478b26151a1e7c52d079d280613c8a0091e7010c4794bb18a5e505a594c09d0aa12c860cf960a963b14b49b94ad3a646568a556c57b1fa527a601489e887af18141eb49d1878a27424e3c7d5138d26de09889b680bb1f6c02e4a87a88a0042530c5691559295605193cc948f14ac91843cd87060f3251bc11f2bbd28a613f8bf4917b0bc445e498b8ace262a513c6852bd5286e2c78a1a943f14845e14547a9ee151a50ec52124b128662949220942714a4ade4a1180265122500c0bb2b1d27ce2949458920f02ec48349eda4262f824f4c02713e5274671b80108eff045c3bf49cb8a524a424e3c793272d26de042939e936b045c8d543d780860f5a4d9c4af101e471a432c85110ae031c49d9012873b09ec43e839d09da21924d8c1710afa0d84a5249ad827601fa4bdc5950b2246f2479c60529ad227e30091108d1f092404b8d668b4f3ebc22d8fa489631804a6c44718c02371213ec27d12f60742200c4030801110e5b58b630eb22da21dfc293252e08b2117c22f14e505f60df917e819343e487e86f521fd004600883be817b3d142dc8f508023032422189df017a298401480230962532c0be80c114f616542938011287e03bc2d392ef08e255344da4471ac6624e44358595002250fc077852725de1e642f685dd260a2ed4a0b82fb142648e41c183b708e220522d3c5270f3226ec05c93731e063c3452784af102905f622189df017a169c008954d019217b405e87990bba1e0c4ef85a700222984014802301822a1c4ef94cb004600a406080c90bda02f43cc85dd0f06169c0088527088629841e088f302fa521449c886b0d1e29a44dd8a1901722b4c2668f008d1f02f4a6580c90962277c2d384430bda1e642ee8783002223cc4d845a78962277c4e880bc8963110c8c489df017a168c02c89df017a1e6422185ed0bca03242ee92010f06067c2c588f30f2e167cab585390a3650fc0778a61096226cc9b98a448963067cac843bf8192277c05e879914c217b401485dd00460efc2d38a3f147248043c18a370eb201640608a3501723d5440b84b11e91169e1df80c90886277c05e85a700ba01643478a568dcf1a8c0d145a7877e03244ef80bd00b250bc01189df0052030422180bd0f320324900858b0b3e29842f685e514021b9c3cb89ad2ad614e444f89b72b2216d42d349b7a50e291244fc9b3238626da373c5ed0f3217743c182930dce270c08e961b14151b9e17d9296877f02f43cc80c90b46277c53080290046035406080b910323c32064c44313be02f45308029004603241df89c70dce28e4a7f80d50182361a373c809113e1b9c4f695a11b6a53fa373c8090d6a4ab21dfc391077e110a064c5e90bca1b9c064844314c253fca888dac938f2c7422140c9938e1f6c2218a7b0b3e03224e3c9df01aa02f24d6c30305fe26b22acc78b023e24920c7cf0b148d05f652d8a1113662ec452a40bd93be02f45218a891022063a05ec17d14622a240c7859f017a539453085e90052177401185590de6030458e80b9151e271c52f86c10d2e3d147a885b91e0d271e4e1801b0046161c2d384ad14a6023c03e8e4b0b72395a2d3c3c1078a11ca2accebf150902f605e8a1c819353fc54740bd9416008c2f281df005203241bb839114c217a405e8559070a08c47898f1904ba1bc479d455994c202f41bb8391004617940ef80290192063c53085e90de20e3479d8f132a1e094412e8b21150a3c8478c828122c5063e53d8559151229848bd89c7151e277c2be8a5f1416272c6538381143a4fe452985250b4e063cb1b49cb94860de465349c7a2f6008c01480c10b4605f453083c10786272c25a853f0cc610d403a928313d2287c4e349e990020f04a6289e9143f20046cf94fe93d328a48918935128239b442d86cd01b209cc5de89e893970f04a6293f1139602e479f8d9729fe289c51483c9143d272e3ed83c11396271c59489c9079238aca7f517b8b4612e40118029018229842f485e50dce4a0ca888f4695e314fc21a4acf80fa572a540c27506ea47e24d5c2831501204e8e68be28ab3110c2ac81c513bd1566ac8844382fa28c21dfcd8529fd05f62ac817d151108be3ac8a6282fb110c53089df077e2b3c1178813033e48040be8af122f6067c141818501de2fb49b989aa977b1ad4398422f94f62b3c4ef844314c22ef4404859701aa149c0b88daf045e512c8e187c324ca297a117cf9b02e20cbc2f48029045e3dbc19994c8977b) (q (ReplayFast.packedGroup 6 0xec46f142718e32205a137c287040a37642fd8dc51bba1c646f141c189fa13fa0aad34d1085034e0e482b88137458c66e400582aa026c06283a504e60db405687150382100c1fb849308a211141f084a12c92471c366871903460a1c1a495b907160e342db8bdf0f3238ac26d831b100601d4594855103d607dc197817b0582266c23b80ef0e9e02447e98293078e1a2c6cc861d05ee1f0c08d826f08f6135c37f800501a62144138885289af2c546a3852326ed11ee4b6896f04e3031c8a4819709ae16045d2400584e219344a789510d66473c4418849037202ac0028fc684e3171c2e485fb08f6223c13880ab000207547e38fc5051a472410f42719096211c45885fd04e111ee8d3847b04e30a3410f8fc884df315c5c98d31032e21ec42b88a112e6034c138826f0dfe1acc32685c7043e226444d882b109a1752359c94f12a246d442485d5a5aa00040554493818a07041fb871502aa026c2d083a50d66068c25395890b6e10bc8b68063040207dc2498719293e0e2c5ef85d5118e56dc2618f188d6703140e083f70e2a055404d958b0b420e940ce8541238e1cbc359808d086a33344538aa9237a565c30a942d0ffa207a666ce2b1039271e39784bc8d6704b41c6434d88b638a21a4c2870d66205a0e0c3a5071a05548bc83a5018a07040bd8ccd0b720d344e387250e32371c2b7835129864b64013915d06922f74a7a8c049b8f05540bd89c70e321c5406283a52356366424b82811781271e0aa83a5102e0c343e99212869b562c0ce935502aa16dc04d83a5101a38ac143831b22821ef41a682ed138d0d361d2828702f60d3490948a38bae1764374434da2f203141a8834d15520bdc1fe81e111464572666c155074a068c66688190a860c74084812d0e2a404a666c1c117e20e946bf49c7837e083a38ac155074a162c2cb881b074a15842af855d02aa0314397871925b202746e346e7a31a2c8a0aac3a502aa0e321a4c1c9048105560aa80c50b420d242448ccd0b5e0e9438a8799071612ac4e38e3f2b821b9a71fc4c32b9d271e04d834924ba031424583a5199a12ac9ae82870b5e05541c5848922f216849348e3f0986271c2ba912b0042527a71fc0c506923334255819d0dcd35be26195d4999b33341d28d6e999b0e941a48155034604b41c5817b018a12242d08ccd0aea13f48bf41c1874a0e2a0aac3a502aa07d40f081c10a06141417b834d071507061d2838b02aa07d40d6809b06924974062848b26ba157c8bc83a522ba070414384ab034604b471f5179804600a405f4e3fa2fe068a0aac0c50692122c04d922102aa45e410782ed05de2aa20aac3490abe0e9428185050b6a068c18c81551c7e0e2a910c3492b160e9406280632442057406283a52b160d24031922102a204b4100855f202548860d184a7011d484e1d282871b3206fc16a85d4a3f314749204f138a3e495a71bd25117c533361498e368e2b0e941c5817b071a03141a484890916168438a84c30b2215d47898ccd034545e616f82e115513c4e2c8812d021614dc55482e120251c561d2838d0692026c38a85af0b2a068c94e8f1322f212f2789c28118091c561d280c506921c5425581a302120e941c680c5069212ac0d1812d071612242d08319202605ec27e85031c7e15d238ac7150dcf0d241d281a30b6a0314251838b050e0e3404d8293037e0c3494b86e70baa3c4caf245d5874a17541434715874a1c528bcc3a506320a1c062848b24ba026cac59649011a150421a91212b2e1756120927922f10d261d2836d015a0d242ea81a30b164b942dd853923f22da45768ccf023a065c43c886b244e03bc5ef838aa3f30e941a4838b071a47e45b683a5071617540d1858b0b7614e44c1834919ce2bbc67a8cd10eb204742c0807d2262137a2eac3a5069217545b651f985261b9a2eac19d06920e9404d838b071a4a7467980d50baa568466a516da76a45b42268550a38f1504046916ca2f30e94143809b04822ca41074f498b2a32a2789ce2b0f7d228e30782408693562c1d280c504e60db4056838b071a0d2478981a30b164b942dd85010a06141414982f70396225c04f91791e92125c3eb80ef0d9a18dc3748281177209c4451800f156a30145048b2a9c7f562c1a68e3ea2f745ec8734f13874a0e341c582931e2546ae2d08507092215d2789c3a507160e341a48f131c6e04b48bfc109202545ee87e845b1dd9458e0af8d1ca027562c0b28f490aa13c4e71b812d2b16140c0aa8e3f85ee3d2444b4e3782f604b42af818306ba027459488972a4e05926b6c09d017d1b9e0bd87d3255a0b541ae4349874a35b204dc3a506921cb439581ed0136162c1c5838d0b76140c282829304060bda04dc3a501361574373838a81370e940d1809b0e2b1a8c1c5409b818a0d2438a872d25b202741d2809b0abe371e6cc838a97ab11141e6c59508ed0d261d2838b079a06040c183a504060a1c0f680c50b420e346e381b1013a0d441a58223017e0d2403582f71c6e2f526e3c3a5071a404c1e68181030607e41018205050e07b406285a10482181c8b1917b034605246e385751e320d34789851305ed371e2848507098a131cab284971b8e38fc33487eb0d5612f271fc81d1bc602546c14dc79c7e12f4334881d1b8d38fe35f881b1b8f357471f8de31b2e371a8bdc1810306) (ReplayFast.packedGroup 6 0x5c48db43e1979a1f8a1d6c5270a3a34ca1d5d39d20150d3612d826120110d2634b899f09a10c161a68e2c8593180477c869c855f0c9ca59428b865e45d2137c30303422a8a0ebc25103ad093e301911083af0b0c31381d0839719d40aa86f90c3e227449886d882ab092c6b0400182aa072c0008db70ada156c0df831f03ca07fc0c58dd91b8237340008db70a12142c27e82b50552377c3de8dcb05ee1e7c1618bc682ab055418241cb82aa37246e780011b6e03841578dcd07323a5a0aac0011b6e06fc0e58d51000236dc0eb82b51b4200cc0f081f503f237046e68dd900ae188c0aa8dd5081a26b442191b503aa0b0c1558dca82ab015c0008db7056a368401984c312fa100c15589ad02aa372a0ebc1cb000236dc2b584c30a0e156c27e8ddf03ae07840fa81f91b8237346ec85f70f3e093c890897d086e11ac6e7847b1bb5093e6ec86231aa2015c0008db71baa1034326894f236a075416182a91b95075e0008db703ae07d46e641d7839635446d08033000236dc261813b03c207e46e08dd900ae188c2fb879f298237544be84031579072e00081f71b6d06d6311824e80130124acb40018012072c0008dcd036a080411d41cb83960a2c6e48001040637320e5cd51001206d46ec81cb1bae075c12041f18f321cbc40e41cb9bb2354401a8457111624bc2fd828b1b92072c0008dcd1bae07c46ee861f0c96193437987991bc60eb440e41f19aa207c46c680cb1ad107c61458dc90e36072c00481b50a0e13f4246944d097610d423582408397375c0e58de283af130c201840d1baa11ac6b141cb8b72368a004cde3001213fc00481cb050d00de2068036839700240008dcd0756368a070c56d0ab6062a004cdc9000237341938dcf0002373418f8de30ad6156c0e58ddd0012377c07087db0ffa050c385881c81c3378c60388170fbe1c2c6ed40099b9e378c26180011b9a00246ec831f17ba072c2fd81b9110e218444091cf1b46352c2b6856b098e141c27e874f03ae301c3c1881906c2185415982a70b723754a458da11b960d740218bcf01c22f5a0ebcddd1b9a0c7c6f187db0286207438b8dd6839700246ec85fb1b9e00046e6831f17ba06e4445892f106e221c4308881239e378c6a586f90c3e22ac324830d064a075c3a782b3054e36846e5803f039603860708c0706c203d407c82c9080e4cc20ebcdcf1b9a15b42b584c30ab6377c0eb8c0706c21d645e88dc306b9075e2958de31a9615ac25f84c30ab61f6c3fe814303ae2ac45f98c9917f6047c89192bf126a10242ac41d78e46375a0e5c7db0fe625146ed40099bc600046e687b500123704103831f1aa200d40e58ddd04a235dc447888308ad072e3888817103a1f6c0a14009800207c46e64001800237040eb80091b9207cc14540098012368c1378d5103ae37246ec85fb0372222c4978837039600046e0826f1aa2019c0eb8dc91b9e37642fd81b9111221341cc81af05f606d426284c3099237546b4823b07e6378c0438151114a00bc1f08091015509be0eb82fb036a01d410941d78692124c0008dc104de377431b8dcf036a15a428385c90726368c6e88de3000a1c6424c86e903ae54ba2e4c0011b8209bc6ee81eb1aa218dc0d782fb098e1314283850909fa172433c85f10c0e183c3088dd91bbe1ef46ea84350f3e103466745c9836a09045ee44938926378a26bc6790dd5124e1378e271bb909be6f186cd0b92141c2b4849f092609bc6e7856d0ad637441ad8393194a135c1bd8c368b93378c0008dc103da37640f5861f0b921bcc37a8dd71bb6368c28384fd0b7212e425d846b086917266a8803503c6222c49785fb05f606d4261850b09fa1924325879f080610346ef8dd71baa1cbc9e1927308d636840b2824102762ac227fc72f1bad135e0008dc10ad2141c24b81ed0e5e37642fd81b9110e230418387991b4616e440e44938762368a1a4c3491b450f86228845b1bae376c2dc87230979072e0e5804909864e9498d83e91bbe1144308879f1bb61beca678648860b3724145cd6901a235420e5c4231bad000600084c3039618142fd8dd51bb252fc1f08d6884df00146d141cb9ad2072c1458dd50086221c4608881236a00040da84931b9e13fc6ef84d70582368c13784c3060e0c143cf81351bb20fcc102823a89af124c00081cb110246d44438dcf05f606d427f84c9098e135c6e582a1065e377c3fa850909fa0d8c1b4839107321f6c3ef8dc91bc6376c39282050f7a205a27fc1b50002072c44091b50926373c26b8dcb0ada156c98c426f87220e646e480051b1a016c6e2826f03aa3774120861d0e1e355226bc2c309ae36842b684c30ab6062408484ff047637241cc83f289ff00146c6805b040a4b546ec44d78ada156c973449387c2000223dc7fd0fbe301a145cd6908f6222c49784c31bae0a2c6a894bf08464c6c6ec93a507d211ac3118ddf0bae17646ed879f0c921bcc37a86e91bb90a2e145800088f7000402483e19aa20a2e06580d11b1a368c0028dc88003000444788830397174c6b44009807635a2000cdd1058a130c00491cf1102000496a81d51bb217148888043006a3754a5f8d508003130c00080572222078c6a886051bb252fc6ea40099b9e3744162850905f6142c0e582f90ada15ac26384c906b60a846e5833105160a3400495ac8693)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bb246cc98511b225cc345827b0e052bde5878af6958b2aec02c8ac4a5132e0c5c983c916ed34e6ad08d149a23344402c8d389a23344413c8c3ea3bf2e5413c8b3884930914124824b0755370633f80a1918602841184be7a3ce370492b41d1a11607448f392568d8f1b1c5f390c49f7712f485e4b6b8bf6477a4dec4b72179265e4de8b9283a3422c0e8905f25122a4413d81d120be2dac9448a911db6551c5ff8cf52c3a160c3f48997018e32945778171023a3eea8bac0d11d11171602c8d4483a32dac86286c727be57bc53c90331db602547ee803b07164a1c7e990af0582431c12f8675043a22648cb882b222217142fd81d1218207b48054b6b96d64a24548cb9f152233c25b5c38b215e4a34947917516d54a3e34b8b82a51b2ffc34b917519e92ffe5ff8cdca5130e2c85752878716362c857508ba1164a160cf8f9aa117495c7cd908b20be34ec76d80cd01a242f479b8e89097a513421690c70df243028eac8c323a94a0e5ca869716f5422e139908aa4fb3b6c11f905f019a034479b8b291d112f9e5f38c06a4cb068c7cd45778aee05525fdcaf715362c3e02c8b0e97cf2fec34b8be6a4af0e2c93249bd937a2e8a889c07d0a5a4a8c4359256a1172af46e44f8993ca2ee21d1c3a31f1122964528a8a9b97444c1db43a39b960e8caec4f899f12424c1d4908aa4d302dca815265957a42ba69ccd3904f231626e5cdcb215d471e8ae91c6a4c3203c9c05259a622489a92bd32d244d48c6141880f0769488605d92baa4270a0ca9449bd974a2e7c5c189bd16ed10263ca8408a417585c5cd52098dde08fa903c1bf0502083278fd19728550eae86383ab1e6d1ea63c582ff0f51378e1498de29cf339e40658f1e9b6f0bfc6db4d9380ae364a8e8c27b04ea31824c6c78b05fe26328e4c9e3050206fc110823ca2c3458443d4f9fa1b243442dc8f9ea38f50441ad49b186e626c2499c6f512651b6e31386da931715a44c5415982ae05628dbcbd128d10abe3bb82ae8d3b17d434e51ab806a078a2eac45b0ba924f63ea893c93d300744f44a618ac62982759c52b265d28a618f8a288d1b0c9c346498b8aba54e20acc1591315156629785589d4f09ecb2148f59d4e3acc06788f48bcf09ec2f3516d8f2a45b28d3d28f165545fe5728373153d45d66338371199545b62898793267905fe0bf8449246d458648992baa253033472b4b79966602ec5bc50e593f62cf659e80bb170d2f3683180cd1e7920e641c834286bf16843ca961884230d7c108865b1799370e1e183c51b851e063c0916090fb0dcc43e508d8262076417b5059837e0d9282bcb5106ea2d026c0c3891b0242ba811c7b12281404e4009556a013457498b4fc98dda02ec9854fc7998a309c36a8cb89f8b1e4418887bc9f2b130c904916a9e331aaca55447f8a3e11fa1dfc30d077d3c4e1e490b48fcb0c343f24d8f8ac215cc6c74ddf9bbe0ae20eec223044217c4017879503b9034e3be80d29df31e3c3c689e29bb70dd46ed4e9786ea579a71fc6630a7e4baa714c31b27a537363c8812d1b99389e81185b92041378e0df92971bbf4a3415b4ddd89464be26edc36f184d3766554835c91bf04c44ba91d911bd317e0ed820a96e71af4a804b3b87922dca45ac27b18bd2286857839721252276086889c8dd7161c251927e85a7178c16945e784ea2cea09cc139244d0b4e2f386ea839b09d4297830306ea047c3c586e3073e22844c688d311ae22dc482886b05a655d49d881cd0bee374cad788b489071b5405d8482977b19945de41678256059a6ebc6fb1f593756a238d308ce315bc2b8835886430c841c186709ba3562c9aa4dcf9b9e3e526e4cdc920be0e948574dc9875237226e7cf9b074e3dd26dbc5271b6d37362a1831d0f7a05940f982f89b47368c2d54a6d8abe15bc2394a6b94da29ac0174dcb875e3e526e4c3b120b1371e96d8be8915b22b4add46178c1a185c3de4dc3893e0042151c30b100a1dd49408dc284230844151820c9b870c2c40287910eea1ee41da81ed05f137060cd8f9a9b6f16b48eb91289b4709ec8e84da182e2482a6c6ca55069d35a669486d518cd0f5e9ea83d69aa3067ca054d4f8a524a826a5c56106b934ce28085030c792fce9a2905681d703ac0994bd78aba15840524bd187860f1424b80108de31a143784bcf8a0243925e6c6510be12f1e2bf8f1297831ad4aeb944a957b483c5cd4ab19ff2097c7e64aaba8ca3a7a551c273019e2c1a51bc27f0765287e0bd835a92a30dfc4a849f9a11a446a338c9f9025a19c24d6c57d2c3d267eac2899b8ae61584a2848b38bc622ca4a8c0b702e206548e69300928b1c8c555493d85361d322e0c5bd0b8214ec40b49318afa4eb426848c79ba637ac16848ab926a259a453d119023a4c32452d261143d228613a8375250909be4358a3701de2ec2115c22d178208ac0bf8574834309bc0d08bc6913b0c94aee485382e20dcc49e839a9093165c899426b84d64aa4903484386561fac3dc47158a860ca495746ff8a5a4a8c435936108211ace031848d1af51a7637a8d4e8bab17fc01e83d28b933dec73280d11d71169e61d837916ed142e425919703c5106630584190a3219ac27fc53507d112fe29a851885bf0b7c28c44938b4e3ae223dd31d286214742918b0e868342bc83e8341206510260ed82f8880f) (q (ReplayFast.packedGroup 6 0xb8c18b8edb050a01cc82f832b110222242fe884d217a1c3486380cd1e6e0eac053815506990eae01e83a3819a3cdc0558095069b2ca4819432b9fba181401e9110862f3b6c1428073217a0b8c18b905f00aa168c25a899103fe51fa18bc2e31db601cc02a8fdd218a116c82f86f3217a168c25a80cd1e6e12344a190c6850b01cc12bd05f22ea3b6a039c2e304ae01ca12dd1a307a501ce17186f304b601542d190c5217a1c6c25a90c70cde07dc7ee8317216a0124b1c92fd26aa4d641408285040201cc5ee909327a6068218bd3531db5055e0ad81570309096e76d82e304b61bcc02a85a3217a1cb438d90c7062e11f425a43178cde430430f8e89065642d42728fdd09620c5c440432b8cde187c89e88e1062f24b436b42ef830a57bc15a82ed8b2e488ca92424d812a024c126903285c701542d18fba858b116c85e842321690a368638dad2015092686386b31e6d074609d80fa839f0b1496a40558492074402a81cf051a0b8c8be8bdc85c70a340e7832a851b0a347cd819f166a18a2146c1cf20be0a34450830d07450a3614681bf04750a362c58e0f1c262cd46c641cf85020a145ee82811f36073c8d390ae839f0a042c5832f1c1e384c00291811e6e40cc0e7825ba18a095e39390bc839f025c5dc919904b62264805919703da07840f590c11fba3a242fa94d880ab092402a917d00aa417c124858b039e2bf40628f3717c2179c12b960d19de22d212bc58b15fa031479b83a317c1073e02a905f140e0744124858b02f6383c70989bd07560b8c12b9367051a073c29d879106361eec3df86090caa45742ba835908963d8212bc9bd140e162c0bd8e0f1c260bb429d92e50f220c6c3dd87bf0c12195412b8f3715b2122496b42578c1205ec7078e1304ae15d41a787d722ba40cc37481af069a281212bc17b1c2615bc225844d131656043b390c72b36095c86286f718610bb60e78b6c85c7474482f428d965e09e45b341cf961e09e457340558492162c94280550e7e0744124928507563e6c0e78287062e0a3202ac1d104924a1414383ab0b1605ec7cd88d9080614e457e85bb0dda03148638f37051a0b041978e0f1c2636348198055037a3f7444c9197105606ec6f390b52016105c17182ef05da376246cd285039e42bc2d38317850e0b0418b87e523c60d9c01c896a839f479c2c588d880ab07dc0f082391d12402c862805504b6073a4dfc4850a3125ae0f681eb13a923664de800500e63cdc0bd9385011e2c9a039c2c100a604c40ec83ff201601cc10281f721822b547ee43ab87460eaa39fcafd0c5303145f08f3687570e34857896b16d90e8e1c8838d215e0e86a0d9056851b0b040bd832f052647ac83e8359046a08cc8628fdd1db63254300803b2222220444491cf10820a342ea873f216a00e48644365880612d2195d36d20bd0c5e10081f5040607a47448fdd2182402c2fd8623292909560658eda80c318a403081d2849b0b5479b424983a20d945f3905f0492499446c824d172a27b413a8252849b2ce413a8b6484932f9c126824907060ed418b8b8e84932f9c1268249215e0ed41958b710702094e61f805918b109265f3824d1f36066c82f836d07420e8c129866518ba092481980b71e6e0314594947f013a084c11b814684a7417c5b88af70602316405b82491e6e40cc5fe8b2920b109369fa8b3920be26fc8578253049a09541d549bf9672417c124903316962c941b6834b1f36066c1d083a315360c045cb8bbd037e26fc332966d022614fc50b4be7850a23647cd80051e6e2e6c05b8b9b050a499446c8c3f00b231645cace2b27452dbe2468d7493ef00147cd46c78c0252521b2c1d106ca1b1c82f92e119d209e461746c786ca23647cd80050d8e3cda46cd0af241633b2363c3650d8e02dc9328c3f00b2316485e8e2b277a12f2363c3650d8e2e5459c8b6511b24314956928317310d963638b6f20be477c688832b076a0e0c4fb8f3718ba09248198b2906ca08dc93e49f78656417c06790bd1d1212f421681bf13ee1e3cafd4b6f84fe1b1e7078e130ee61b1a59ec77723792c9e5938eda966307ac80549d5a6fe430246cc8d9046a2f9a4c2c687264d14d669186d518b907460e8853524ae4a1c75f9257250e2cc44c2838b215e2ffc1bc805918c9261675f858b2496479c4c28c291942275459ac4ab21792cc62c591e724962db485e84ab1d7e031479b9151167a0c0c8498b3501762cc403e8e890402417c0668eda966b031479b9151166a2dbc13a807d20be08047444be197c202dc6a94be196c202ec5974aa1823e0bf4550839a93ab336466789d519bd2e3e68a80591a7d2dc66418059192527b666a805919d514d60e88cd713da204455e90af071e4fe418b8f9b03360e9493086650a6a43045f090b516e230fc67b80b726fe374479b4b719a5a0f2468149ed90222dec55e90af071e4fe418b8b711f360e9493090bd0a6a27b45c74cd7a50a2e6c7cd8d391a7d2f9e1309032971f3c4c5c641d183a22f9c8459265171e335c6c09425071235cc8574d8196da335ea128d8091b30db446c4b8f97ce422c5c78cd719de4a346a2811d04f6332443ec17110f94a3658c8cef80b2458a66bccf31853016466e4b8f96da2e8c6c08a9f06060c348494b3b96fe2cec5c74b0f99de335a573cc2900b230ca4c2cae700b2) (ReplayFast.packedGroup 6 0x95e10586372bf5093621083e884930c6c9ad4245a9ce37aa115c97505ed08a66ee8501292507ce06081f3237d087610e8e45019a394210ec0cf01a23aa20fdc5a109120d3c99341f581a23b620f9c06b018105a68e6911882ab17f49dc4073880612da02fc40307cd013ea308510806f055402781f5009e114402f807302aa07cc11c81f71d121c3c30986790d8607e486081e12016384c707859302d240cc13990b5006e09641438dc91f3507ce7ee90bd02aa01cc02f804f08a2383c709846b08da42d476d8169206606860ae943b037505a633c870f046a22bc11587d311461b0a0aac1a100be05a485e8edb02aa017c07b807283433f74027805f00e6431476d803b08a2521c444884d0156024c79b90bd01ef1c6cad940df80860682039c05f009e114403980df03ee3a2407b90c103e6402c76d80cb1e6e0b54ac98037216a07d623590bc83e7017c0f080de83a300ec6e240df9fba013c22880f7218217ec06f90331db6051e0ae943b29a1037e7ee80f701be01cc7ee90c1009e11440a38edb012200ec0e5c50b015503de02f80f72066431c10281ed1d12402c6d68eda81ef017c10280f68343465cafa40f780e6017c16a8b271e6d037e03990c700be013c22882351db640cc126867502ba212c42391970bfa0874ac981ed042e4302039d0c500be037c86080f700e605a60fb8e8880e703dc863804f08a21a744af88e512b646d402f8e0f1c260a3c85a8169201637ac6f390bd2b26099479b846308d208cc03990ae82d3078402f40f781ee431a0aec03b234103de02784510d3a257c8cb8fdd290e3b6a06fc05f03f2017c86280df040a3a2206fcfdd0c02431c07b80df201503de02f94d9110246d46bb8de704ca3cdc4fb90ae81bf07b402fd0bd01be03dc12b804f1db611ac85a803d20be114402f90c703fe43040ae9033012a02ac425882b03ca402c0da925d1e6d057612b805f218e3b6c0b4905e80bf037c07b8257009e3b6c23590b5007a11b4232905f08a2383c709813b206608dc0fd805f069e08a44c8413b812a15dc05540f781be013c76d846b216a00f412b905f08a20cac444884d0745037e85e90c5027643042fa905f0df6037c12b804f08a23b6c0ae90c703ca402c31180f7206605a6359899082bb4314027825701be04ec82f90c10df61144337861f0d3a256c8da85fd125a07948058251036a4ee436d81d31e6e40cc23e80531af504ee06f81ff04ad037e06f90bc81ef19cc12294011125037e862905f1fba013c2288edb048600ec06f900b01ee430437d821729aa22243378673109a431c81980ab0122464206fc03b20be180412b804f08a2227c440888b0bfa20dc4ce80de81ef07cc12b40df819a4f24124903280e70d3c114405fa0be22841da8bdc80ab52a4a42404f80be01cc85a80f71d123b6c09d8073216a013c8908edb1d1200c447781e103ea0152027cedb1d12013c09d8fdd1db6037c744415581963cda027c073216a017c02780f7884642f2027d0c51db63a24027813a80ab045c0aa900b21260aac7ac885d269a41f2027c073216a3b6c02f80f70c32013c4bd9121035a3a241e0840300aa168c7078e13217a108486085f504aa3cdc47190c70dea05748199653201601b408b91a482bb08cc04e816882ab132c4da8117212607447ac40f79d1204ec7ee8e89080601542d190bd084243040658f3711c6431c37a94d280e7017c03980f702ba3b6c82f8155218a42f421690c100aa168c0d09033012a033479b8285218e092c0e541a1885a10743098047035a19fca5782370d9212a438685972646404c008808d010a07ec135914f21264d740c481a107e5055620182c50bfe175442081d7019a258485e80951e6e0554819415d81ee07dc03940f780e63b6c02f840300aa168c7ee860502ba431407b905f217a10b48608217111624bc06685111e6e431c142c70d289903de76d805f00e605748628fdd00aa168c7078e13217a1c9c07b9033050a431c0dd8881236a17f49dc8b30850b238c0f58f372016096e3b28881037503de11a80f714f1075e01e825a82bb3f74302803d08064f5c2ea4155885a1acc860869d218d01ce76d8e8900e604ee068905e80e73a2476d803d00aa168c7078e1300e6055411c86132cba42f439395ef0d8a0bbc2cb867b0cfa35643fc84b902f2060415882ab2b6a3d6444b909320fa402c09d934d10ba03d20aac0731d123b6c01e805f0806431422d85d511d6213c02a85a3019602ac79b8095217a3e6c81988e3000a078411990c7215e402c1328bae80e73a2476d805f08063f7403990c501bf037c85e40f78ee622ba06fc24d00aa168c06f90c1235622042fe80cb1e6e238c16a8f9b218e40cc0028675215e097c10e40df8e4e01542d1860729be40cc06584b91e6e12340f6828c80e716947ee405f9db601cc82f828500be42d498d80492aa603349aa8f3680bf0a14039905f1db60c5c17181550de642f438f870d2182431c2fc805f1096254c41590c10c3e07ec0f290930c92402c0eb95c52a15017e02380550b46033479b9355096a079423e848b2016094409a803d019a3cdc03185f900aa383c7068e111c263e6c0a8815d029a3d6428c8785069a029c4b3893500be14444a7892d0db9017e0d383bb0a4a10141e4892500be037c07b434d819a3cdc41180aa82ab))) (q (ReplayFast.packedGroup 6 0x3bc15682230696489c42182dd16ed049e4c58bde81ff049c12b888d04ae03fc0934407837e189212bc127080e15f4093803309c60c7c12b8283135614a488b8935126e031c8a48be9037e315c312d6131bbd095e0e2857d024e14a401994cb09c609a418f9117126a24dc063914917d231144918c6118ae377c13f869705320ebc61d853f0cd2095cafd8a1127be04cc6f98624875f2f1cac193a085bb09fc18f853f0cd2082c1d795fb1422456c31c808b02662aa44fb41278066532c27187e9024e071416e47e98afa532c41943d18af21a5c3f4845d06c60f449b2488d8a5225a466544078afa14a4203888c9067327c564473f863e28da093c12702e22b8a093ca9d158e0e040938bb316151a4653b82f58e7e033c0688eac85bb2c2c57c8a9d23f22b1a019c0331a7e532c0198d491632326c2948c0928e900ce0198c9700662e6c16e8033063e285462e42dd80660b3ea658b12806700cc3488b5084df532c56b403384de16442658bfd00660bd4a418b750a66174441a9481170100ce08f83010f160c7c06a8f93102a0a0c1d9836d04da0b744f988d1131e22ec07780332532449c16781870bee05ac813883297fb149ca658ca08d2309bc06a939085eb149c641426f85ea34fc17a8c97063e0bd4a658b1317fa2e6c618811f0d2209ba618ca1518b509be137887916b3366c5ac81968d23016434880ef077a30fc50ac38118622fa2348c3010f16503c50a8bb085eb1a44a65847b19360bd42d48c09926a031c6048ba294f329e468e4691a99611ec667869101aa2d4418f8c8319262e42641d475127224144358c828d23333ca65847b063e335c073881505060ecc64e836d28ea24d40638b510d2231c266bc31f17c20db41378879127258cc2d491230a964ac45c84ccfa9962b5ca65847b19432c6c2be85a9126a031c6504be1863e2f82650d2ed153d324e89184c984fe1322641d2992bb623421f0c69707c2521263fd1d5046127c6afd865f13e131660429378853f45748ec802f06b20a7c8e341678102059a4c4d4dd063e136c4c48a28986309bc43c4c2987fa450a612c3c3078a00448bc944098430afc07482b889931e2c49c93dd0991304e18f93e497fb4dec5cd4be79146127a5accc21016e2d625f0cdcb07652df62bd85791a1d137635f8d212b0a44bc26e92a68d731ae45be4bc98d72346a5e2c95118312ef60b8837d28ba34d25d7c0591a3d2a5657080d515292ea635c8d18972b2e6402c8d1296cf17d45ba4b3fa92e420a59ac49909360ff412346198c322c62598c46b048503960728518964f3d4437a8f4e89a7148c2694b25971e2e6a587cb991a26016469e4aff9cb22a7a57bcef10fbe3bd207fc1c501fd272eace89ca81ff14a407f857b1a3d2b9e014801d002a00944fb4a9b96a201646434a79a48231920e2c1c52b21281664d8c9f18c927de9b38bc893eb14a408e911493e308ec12182230d8127b6294811d178a445a4f3cbe91845275688989388e2b53bc3ba87150f1a528c94081ff271926f69f985a8936b1d3c3ef959f0f7903fe07f85a893631e2c47f499d818a3f245c5499184f203145c586ed0daa02ec79283b11e1122362d48935018e22324c5c2a904750c2e14983830616478caad8dde9313011c4c0c045057d22760d981ad1bbd070e29b893f113a523a086c10d038525ae31f929c92c306cc0d682b890132024b00495f8dea41b24adc1b30bbe06b42f78783057118963c792ca875f0ebc3124943837e0af2477c327057d23ae2ec81c90d625412463c0ef18fd22c6458882b118d070e0e182be899324e4482830113e9122e264848a91c704c4a6d41dd836207720bfc02702fd238613c870691b31afcad448b584f222be381868b0485228603e9258912b35a46a348938dfe24e2347ccc701aa2d721a2c10719910d0e1b989b102e21f242be851d224651743f38935126e1d5406388c522ca4564274834506861fa40908d890d1d21f631b873690bb203caaa484f864e1ddc5d4484786de0dc460947e78afa1f9a41dc76926811e062ca87808fcf27c43f34837810e0142411c36f05fe0e6a3cec0c717d230923b9c07d120a4a8c4358eb3148d1dc602c8afe8edf08043df46dd9da21b7483a4767a78644fc3dc4739a27e358c39c473fa2523922389ce951c92116c75146dd88b6419a36dc791190d1b5e296807d25911b169b891f313cd166e0668f4a8a9b0fbc2cd852f023a02e49b889e726661e742a6469d80d244e2285c5810a151a068cd918d0ee119ce032806922d1192605b8efa8c5302e45a24619953e016457d4609aa92031225bc4b719e517d6323807d107648ea2f3d2b3112a1dba2eac31d256d0b7e17082de8b4b2e7402c8d188aef0c0c323807d2c81144608e887c8a17160c68744bfa4de2caa25bcc2916d912d67a380cb1dd512c676480cb1e35122e2cb81770ae9122685b8e85081a42c223ec5952c51119600e93ec8897122452a44398b2e53e21e9c59523590d360d1818486570cac730426b8e260d3210ec21d04d50eae20184bc874742b40028f98869b18ac5b7432b9d6a032c77e431780ca262217bc2e30ff50bbe2af898085c7157c9af42d58ac24e9a162d26b28d90aae2ca959121021bba147c6810dd10a3656f8b3e850f130c25f42858d0a10e2135ce791d9909664f483bd0461) (q (ReplayFast.packedGroup 6 0x4bc40ac8d370a3a0faa079c367042a087427180330f2215f488b8935018e03cc18f839102d215f488b8935018e500c49d8973126e45942ce81910f9205c467f919b114e315c6308c4d015a1e9434b944308760c1c3f141918afa445c4a0885b126e45944768935018e04746138cc5197e28bc51680b72c1e2c8c1e8819086cf085410e94cb06cd0876019831f07060bc410e4169a4620db49ab40f387220ec40798168876301ecac24357816e21949f141598f2201ecac2818502b20d5a1b3c813124d0c1eada86cd136a14049be421d80660a5418f838302f648c48dc93fb23d62a1c098938528bd08562be8127099e142c267857d024e00cc160831f07220cbc1c1836723c647ac5f080ef24f208544f68075060e22fc4658363006e0ec410e450ba22e24d40638cc919fe3192267c1270066142c14184cf1632066c08489c10a3651d487b89348a17205423d80e6899f00cc18f923908f7066c57f43d1814e01dc2a9855502da0f420b4cadb0e7d049e0938d41024e05a4137c0d51749049e137812708a71e64592426f824e00cc293857d28ea24dc8b284530f9209bcae3965684df11ec2298169024e035413784cf05060c7c3cc80d50a15133e3e4852728ea24dc8b2857d07221ae434b87e30eb22e4a23dc169024e03545c1445382d203545af826f82d20354019831f070605ec178829527f6478c1b391eb270a03bc08b822123622734ae9412784de2e6c229811728ce596c1378127099e4cd423d44cf823a483c5ac887b10ae317469d96511a05049e137812702d111ee691854d1a05114e1378b9b04de05a40cd879908a61e6423d920f162604745ac88771a5a33043e4826888a700cc14a8595063e0e0c0bd91eb05264e14111822106b219c43ea84530506470cb2788bc88a700cc1c1817b05260d643ea91eb0442088c2ca9385052a0c7c40a8a87182622f411a823305c60ae41ed93a484d31d642c0859522924594134426f8a4e51d449c826f08a61adcad4445382d203542ca819b153e4d245cf877316ed09be267816901aa09bc3e484531725133e3cc80330706526cad486b71029114e2939475126e45948a4857d0b2a1d64134c2692c4109be293816928ea24dc8a480d50afa066c3cc831f152a2d5c3ac84d3037e56a40778bd284d3133c3f180ef078e1a2c71d416980660c7c1c8826f02d209a45ca852717520a0c91c8ba507d7347c4168c6684d305a43cc8b2507d605a41378033063e1e641c885270afa2f841b6838317920a0c1dc8c2508a649b42c8908104d22a7ca3a8935126e24e45bb8b8316be2d044ed890d22ca4a8c435807d1d6648843e487e3171606fc34582952ada28a4a82802f0e520ffc99d445388a62e4c5bb93211705114e2939475126a24dc0639149280616944a8845318ad16966558bf5197d0fae0b48799164a0e44019826f02d21e645f0838317920c7c141836d07d64e4413487990a172e4c8d888eb01de06fca9b42698a4e51d449a80c726ae249a0b4c18502d209a414186b70486348408b897c82d31e64ac285710b2a44ec0b443eba29a00ca137c6f304d31e640b4c81501cd03fe4938a9e806700cc07f8811193603fc64e803301fe05a42d182691536067c0c280ef16a2320408e854d244e322443484a322921b2cb108c9084d300cc07f819f0b464a4c54d416984de03fe07f8033102235240b480ff063e00cc590819f0b4609a41f585a5174a0164a378cf887d714bc180878b2b2256140c2816b01de0fac5b38b9c87d747fc1be8cca84d3067c2d19293175e2e920b4c0ff29962c6a07fc03301fe05a4134831f164220446838d45174601f463282dd8dce2fa20b4c03301fe05a418f8b210b1620440cf954904d20aa668e8d271a8a2804632426981fe0c0401981690b4657dc077943d022e343c02c8b9282d3067c0c280ef2b224a4c4088169023e2e8c6648d07270e095e896922682d3067c0c280ef060250f43c59293063e2c840b48a15022e315a0b4cb9f0bea2dda07fc03301fe20442d194cb0c3103fe019819f030a4a4c18f8b211022532c0778af316322c54323878b022e2c342c08759143900ce07f8c9d01fe00cc64b40f386da37a2078c0f301e220a2019c57d01fe00cc18f8b51183202dca658ad702d22574639827f037e56a40e293df13e105a608e831f072248c4909836d00f6065c0b48c8681ff03fc6a082dd01fe00cc1f5831f24620a0c271838f04d2142c1c78b9b18ba34b45f4852304ae21da134c17b063e48c4407828309c609a42ca86b723860ef47c789b3048608fc4be82b503920aa4111835108f21ee490d874d0ad2193c804440782ee275a1f5c03305ba03fc5cd8d3b18ba2fa405b887b10ae54d4681866929ba01d459142dd81fe0b3a093c19b162503fe09380ff1749049e01980ff29962a7c08f812705ba0e3c4d542dd96be1f2401994cb153e138c5c9857d063e2e7c88d827f037e24dc49c914922ca21ac14c8b830d2e0ebc3f18b770e9e528c3c683ea853306fc4ef89db04861a2c35e86ab0fc6486c3a782bf07d603bc9138b76824f532c54f811f024d095e8a48406824f276c4ef94cb09c62e4c28e857d063e51d449b893904fe06fc8a4886b1bbe0a640938b83075e2ddc33494dd1422022c448802e824f0a6414d81bf04fe276c4ef94cb153e1654ac883bd024e) (ReplayFast.packedGroup 6 0x2fba18acc0106ce0a640a1836b01de58848a48987123e45bc3ac834702322f740cf8bed1362291c47f8bcb156a13d429e840f06290dae08c8bdd2bee30021b3cc0102322f744088c04868f300408c8bdd033e2fb4408851f0a5614b45fc890f15650a0e33488f682332cac6008119156a2ee40a1959923122f6208ccc0102860a0c5ec8119180a2cacaca831f05fa09ec5e58ebf18050a0e5958119180a0d1c0bd8119180a30042c581430b02148c74e82fb05fa2f2c75f91a705262ee460180b718e221dc43d914910ae377cb288be509b60ad40c54119897e0464600858b212a2ad208ccc0102860a643ac879907221f6c141883d17da2ad429e95c10232458c5ec8bf525721522141cc010506050a122c2450c950d1e2718bf8863f0d84288430ba2920c2a183cf550fbe3d42167c57d06c2214a154c347180d0a8e03e889329750a665fc8b2b0a9e4c245ee428380ba067455295991771066e139819b2a2d09fe2c7961484574d0c87f4215a0d2257c835419b8df243ea0b9c1db02e506562238476832703bc4f64191855a42320b4c55d226d049e00b802d01d208aa079cf190485039e7978f2905863c5203dc0b7188d00ce019807b100a039c18f80f30b2e05a41d28775054654b411c812682d301ec0198805063e0ed40b4877528ae54b43b68961150e1aa4421416981e60e3a07fc56b0aca18bc95440f380662eb403dc0e7033e03fc69f80ff174603cc01991e101ce0c7c1c8847b00f6142c5698b7c81ff00cc07f88d9164903fe13f80330b2e03cc8f081bf178200cc46c80e701aa149c1c886b90b5a24dc49d914912e60c7c46c8ad3037e478413f8b4117062e4c45a83af0d9a1b545bb8b8b07ee06fc13f95a9047650e43549143046103ce07f80f316a1049e91994a281ff03fc0cf80e681ff03cc5d180f3173603fc297831f099216b207fc16901e703fc07980e7033e325a07fc0ff01e6039c0cf8d3e81ff03cca6580e7063e067c62e8a15162503ce07380d51936039c06a839100f611ec2948a7881cf00cc0738033063e049c0798b9b01e62e8c0198597210203cc18f88090fb60e445cf80ff05822a1c4ed8b4104f2546454f911b127625cc39f836d032209fc1b582952ada06fc466802f115e20ac02981d90da607547b240ff806603cc07f873f071e4834ac880ef17062d4454f8301142503fe019873f24a60e3a079c03301e6039e40280e681e700ccaa080f3063e319466480ff024e34fa07fc9e5018e24d44b391231a3a137469a40f381e60164019819b11b23452079c5270066550418f8809032616b40798935018e03fc08e95210e7d064e662895118c103ce07992f10a4e00ccaa0831f0b3a16b449a8937127224ec0639149254625cc10a8c2718ae05c426085790e7e0db48a68ca72972064c0ca8c3b189a13e43238885114a104c2809403088a47da10ac5270b5a250442d8b2300ea48fa0cdc80b01cd03ce019831f01e6202c1db9541071d03ce0cd80f31a7d066e0798c9b01e600cc0cd8cc9177a4e1c26e80c7115634720cdc0f32b2234742bd8a0481e700cc18f80f3024f09fc53a40f38066049c01980f32a822f1463940f3806603cc093c597171e1afc26e95912b0a558c89787fd05aa3484696894901de1d3c1e392730a4213542508919196e348a079c0330b2e149c9808969126a24e4063886b17d21cfc1b692d302d6152c0c380ef1762309c9298832806700cc5d2803301e620442d18127175e35220accb0518e100ce18f80f31642067c408956d0066049c2c58b9f16822e0c5008b8b2a92485c4cb412784fe049a019c27f02b203cc0cf8033063e2c842c5881124720ecc093836d0336085210ec3c918a508566328cc91a8a0aa40b895490332341a0cdc58b0b46016468d8cb3188a05c405b827903323bec3048cfa82b309fc079803324c620442d18619024f03cc0cf831f077200ccab6926316422a1c2c590811022167c9499585030a3e3c2b68571022e25d4b278f490b6653c451440f381e62e9418f8215024e484c0cd8158842b08540798b9a842b085409380f305062e7c5a085290afa16a449d8973126e459409a821d0afa00cc5c18b5f0d2e1f2447087e30c7e1d3c4c4428381e62e7c09380f3042a2d0413f821d00662d7c3e482790a5215f42d4893b12e624e443592a3150e04d4141829920e226742508b7700fa39f423281bf1e3256a214cc2790b2a04d418f83a913220614ab68f732caa03bc5bb81390c7e28a2141c4e31726276c294857d0b5224e4435893722ca452418f83b513221114b2781bf053256a46ef811b0d560a5c20485f0842b03cc0b4d4cb153d049e07981271745056601993f905060c7c332885d037e59a4514820b0ed2504c00d81db13c503ce0798d41006605a410e80f302b2047418f82cf24620db45ac887910d64fe440784e3026a340c62e8d2d00fa489c05b80ef042a34543b383c91e82374474a421585061adc10a89e924110b3e0798d3b04fe05a40798033043a2af462e8159198205c40cc8d03023a2d6443b914909c634b42918581016e0c7c16781bf0cd227746ef42cf84f23c840df9438842b203c14186b70cca1cc20c8cdc91b9d05a607981271a7d056616780f382b203cc0b4821d1996319c4f280c728f905a609380f31a91056609380f30066352410e83911636)))) (q (q (ReplayFast.packedGroup 6 0xb5c10c43158a861ef215dc5a719a10aa635a8118847b266c08c422f8e4e0902116c7b3103107ee7c7811883af08f408c418f8fa6560209dc5d728f502d646988db018e4814adf8196804700440d893e8803700443fb94050b1214eca0e401186ce063c00883c1006602d400d8a5b147e52b4a998591240226ec2998a730606446452783cf127213e448292a310d659343d3401b80220f04a56801b004654cc299808f240204ec01981a303f628cc0eb89ae83f700cc00883c1295a48040c781a30036008ca998533011e04ec02e89a71392075e6129050827700441e094ad002248042ee80b50066063c008822d0bca207c09d95330a66075c33584bd149e1e8453f41d7802208b41e0801b0bca1774011851b0a66023c33584bd21f2439c74f8bd1293a10343668a45149609ec016413b845a00cc40f85dd016a17a43608011147e28d451d92c7245612f205ac033031e00449008aaf05520aec34581d7016a28fc51c89ad147502d655780112a66480491a8533027602d20ebcaaf00660044a999201246a14cc519813b149d02d655780112a6614cc900858d246a063c4dd8a4f14e602d453f413b831e04ecb198a7a8277063c49c92a310d6294c4e18577150900a6019881880232a1c008836b0051015635b8118805300a40c7803306ce08b440c9271027608b41b385ed0bba1e0c00883c121e244042549462805b015498140298bd217943748367151e08b41b38033045e0ea40c7881f0bba04ec2f486c10bda1e0c00d802d0052008c5038a6b07821d64878910d14be370c056845b269d063e1168a8882772abc2f485dd06ce0aec361868b08a208b400d83c50b2a0c84654813b031e0c5453e418f8bda08b42ee83670f0617943358033103e442477a822f0752149c2d48937229245940c78a3b14fe29945258ac1245244c4515418f878243c42fc86471466075c479827b012a3fec83c8233209504ee2ee85e5045a19ac0198367103e08bc1d48011078217a4262838f062a149c1d2818f218243ac777803d0b5254f449d89730dfa1b3409d8dc3208e07ec86c8395243e28fa1d4c3670af215f45344315845e08b41b380330bda17743c18a67147a293418a89b9021248f2117c3a9057608b41b3803314720ecc537827b14e208bc2f685dd0f06207c83c83a90bd2179436182350642461ca4e910887672abc1d443b1a66a04621d4c22d06ce00cc5318a71045e17b42ee878314ae0ea440c8011078243c41e49101095229221d4ca57045a29c41b3822f14e600cc2f685dd0f0617a453786c1103e48721d2c3670c8e063a1c7c367045a490c53e43839f4e16e4875436780220d9c543836b895627421b3c9df176a08b45448a7b14622544505422d845a29ec6b38a86845b0e0c0198a8706d60d9c00883c50786294c521807d297a250442d822d288202b404c8a0a845b2a1c1b58a5306ce01f4116801b0046023c00883c11d2a3a7c25284e328c50e0e5438383045a006c011836b011e0d9c1e08a8f298a2004a318d8714a50e0e00883c127fa2a3a1b5c011078238fa1b3c22d13850d1e05b8158864300441e083c50b2a50a218ac07d04f600441e283c3224627e449d80ad12e646bc24f42bb8b2a2eaa116d51900221684a7285ed005a08b45da82a1057508b64e8819d045a0c5408483211c7231a425e4321865217a401485dd0d821c34391871f1b861544165431582120ca400885a129ca00b41de81bf13ad08b60848329078200441e285e90bba08b42ca8bab08e61294361422d8bd21774364822d062a2742116c5e9005208b412043158bba17a43648c69097a19942f48029045a309411f81f70597150c34f82ca847f08fc08c42bb865204243ba82ba86172df42d542a9940e00ce01981188483090408c41ab984e2d7c1bc8ca48287149c456963282831ddc30b82be8233050455a81430232448c4b394bb17f22facb028be482872cac49a80c702863e245ec4143926a031c0a08ab5165604640bd81432492301c0d58c05020e2f7419091f08357050455a8143126a031c59591dd23e1050e08c8b2b02862fe449b9149126a031c0a08ab501aa30148f883290a86046428e8579021204b414982270f22454c6ef414382320c54aa641418232168c09a81ab0282050cb118bf882872f7408c9123126a031c595811d234e4e4a0a0c1ab02820464294813507220aa45fc83f30af2050c89142a9835655345958315023106ae5ec81190a5216b45958935018e4caa067c0cf2315069eb2f91228297069c0d5814a82830c2c5e58bdd05fa046408f814117d6286407781350b460d320a0cbdd05fa046408f83cf17ca0d1c6028529026a168c1a680ef028221ac49c912328ea0aa45fc434797ba046429481350b460d1c5fc9123127221ac9d880ef06990d1e2c8811929062f9429985d1106a52040af430b86160d1c5e58bd906ce4e445fc43678232448c49a80c7270e2caa1a3c30b023214a4595834717762b6c5df8789174d0d1e08c8adb023214a45f59119248224d4063869286170c2c595431581aa138c602430b823214a41858c07242251d2185c1352a820e4408c83f301aa303c602429993aa52ea0cfc51d0af20f820a1c30b126d046660083670532050c1b580ef2c42247c8b7834702322f740cf8bed0b160c5460192191aa24e3c55a8beb159e) (q (ReplayFast.packedGroup 6 0x406080853702cd1bf628384c70df914ae7828f090dea3c1a18ac31d0629043e323852b22e104060878100914f165423c4893837e1f660be82128d3f1d3c35442e38d3e15dc171467b8cf61f62448c30d0541223611d8dc10485180e301860521d122163ef8894891f06ac6a68371091d21f670c8e1d0dea386a43cc109194521a69ec857490bb0af49e382a090a7021c1d44115822a0612405ccb11015210e29d922c907b1db41c748358b2e1ff2419c7910a761efa416c0351b8920ae64a886284df09bc6a447b78f7e0acc3db42cb86520b2a414c0db10ae24ec4b346298c5231da3b7c2050edd095e08e825718e1206608b92fe902b15b418b83a888131dd44b084088f2f06fc1d7463d810200ba182c3051af10296052802e8a2b1e5428a863c85cf0b9c3cb407b80f62ce405d8b84902704245e94811830a561402283a890171654405480fa4d22e2c05d8b4090170ea40c4422f845e08ea404c07d02b11cb6396871f04852016294965f162d1fae3a784de8f670dbc550479385fa49423c0c4f11ce11536b1991d70a9913d6af0839e842b258410a4389a67e0e221d3c96109e9006e401801a824f00940934271874e09c23a6c6550e9903fe0d880fe821b0c94086473983661d141b547359ae21e02388c30d0d551ac601986b0898b009c262457f8792147c5fa891f1b66247c4848919121a0f242bf914501964aea344c3c921cd196e8b08c708923157c6a5428d89220a32306c0550be30a043f4449195be387a240d15709022a4a1f0c63110f90ec63a0930487233a2475287df1d450a7e2c583e1118612ac14f809d17be0a0493c85510ade0ec453086890ae20e440d884910e6a08dc2f88db9041112460b480bf00d6154424883b114c215a41c884ab0b3e16dc474865b071a0d7c2648793081e1834121465b8ade15c433887490421123e3d98c6487c312ac14f809d2cb20a04255829f0b1606c434294f302f60f842c68800853f1ce41ff8501095606c42c585bb053e1c64247429f89561ce4280858b0b760ffc0d8829f0e16123e24d8571089a1e940c5429f8e721404255858b0b760ff41ff83910362123c388849b089a230c3f5865b236e0a7c14a838c891f12ac1fe83ff0e66123c3428805037e52d2402c1b10fd60ea42c5859f07d620060e482428e7312ac24c849d0aba1ce42dd87190e161fa23f5c1c704851fa60df82428f6733bc5a04739895612642ae88c30e7216dca36464984ea192239cc4ab0932157498a91390e72168c29e87b30a6214e43f48c411872314c03e83c926723a7a3f4c39116820bcc04d47b3958a2a4a39cc4ab093244e42ae93150a7a168c30c84ab2272126424e855d262a14e4298857107221ce4387818b2cc645ec04d47398a6214e439c87b32c5a09d494490668f670c0c3d987e584ea4f023d9cb3b04ea419a3d2c113020600ba011c1030226008a306c6130c191a6624e849b0a021a623d0c57708e903fe31580fe8eff149c3cf953b29091dce14984d48ecf1dd447743158f220c52227c487089d1a76031869c8e9b0c6c62f446d88da459a39fcf7b1d720334781436786ce343a080c101005d1cc62948aca8e2b1f4c50f470d95462c1c0658ece8a170c9c1e087b8842b13f4263850a833708540cd86fb2a2d183630687328dfb18f41b546e9878e1b9e88e88e68d9305ec1f040b586f202dc05a95e68c2f185c3bb82b88d8747ac11083c28d7f165c3ba913289bb15dc3754389ac4e138c40e419d806633c426e819d12aa2e7c8c4926319320e249c18d4489bb137408c881c89bb479c26e8d3b0d7e351492980d5173d1afe6a28b9f1522035464544dda2ee042494d83290e29046626e811889ab135408c427f84fe0462079c0f302310a7e14f81188d7b50e408c46bb9662046235ccae70231133e26781188d6f250c08c46b5a40e0462358cd8f02311aae6f181188d5348f408c44c5898a04620eec1dd023112fe25f8118894b129408c46a58fca046223dc47b0231034e06981188d3f514c08c4693933e0462346cfd3023105f60be8118881f103c08c466baa0a0462327d18f023118e69cc81188c4b1dfc08c4609a54a04622f8d037023117b6a1a81188bd3461408c438f871e04622f2c6ab023117763548118847308e408c41c7838e046211bc237023108ce1198118846b08d408c422384460462112c225023106fe0df81188ba31a9408c428185020462121c2430231169635e81188b1f1aec08c458d8d6204620e4c1c9023108ee11d81188443088408c45778d7e04622b2c1b3035a042419482b6848b188c12243cb879604622a7d5c1103d15361ba8f4c8a23165c840450b878213d621d87bc89bb04243ba923c82ab46d40aa44d5837e0c3415b40ff8d0a0daa008c01101fd0a7e008829e838700440e144cf802227da1e9c01107a51326008916c898b00448e44211802208420eec01103b912fe0088ef8894b00445b9447b8022237a21dc0112435103e00889e28813004434643f38022425a1f5c011246d0f86008963e87a30044b0143c580224b421e1c01112e90f0600887ea8773004495443b78022499a1dac01123dd03f600880fc820b004408243b3802246921d4c011229d0e96008915c872b00448af438f802244aa1b5c0110be100be008802e86cf2e3402c8d2a82ff00442ca817e8643) (ReplayFast.packedGroup 6 0x1b24019838b091e002a212d4f30b1a1b220adc08f09561c9438581bf047616340ad871b0935056e11d858b03f612ac2cf85690ade15c422681691186062c2db821300664e143d28103054a0ffc8db88e909923692047c4ab0c1a17442c6808f130623dc0df815b08ca0a040fd873704761b94377840f1242162c02285bb142e140c159893c82b712ac29e85c30b76056c0a8855d057e0adca618738811f1634255860d0e4a1c2c0fd89b1008e4e542c5808f084a23dcb308063089a04141d9408f811e4d541ff849c93631c9411d870b0ba226c400a8045124208c24d9c03319b926c659484ab084a12741ff9395011d26be02a8281048526b60198d7e93571f7c7de44e789ce44020e1c12b038513fe29f84fe934f0c9c1d348af8b2222ba26dc4db0389266e0df830d057d264621981c483eb15942ef81ad0bde1e0c0fa49898aba15bc3fd46498b721922046c08d038925ae94981c492ab4edc7bb4929888a1ac69da81c48c4b3a1474683311cfd15360df821287e700cc61943b78c8a051a15dc6130d81071601981c51a0a0fcc68193950c1a2bcc67d8b7705760bcc68342bb96ee071468283f31a06183467d82bb195629444c4853b18a20edc67e84ef1a110fce15d8cab131230ec2a6836107e634222a6cb7713120aec6558da118750fce5bb85a3057632ac2a68af3038a341452883f31a0e149c06a87890d6233ea2a6c2bb19562ddc0b88989275e409c8fe8d09018e24d489191191a02189467d42bb9312153415d4873818e12f22a6c1c51a0a15346838c51187600cc5bb8989018a0a0475f838d1251153630685a316ee016467d42bb838a341415d854d1a0d1e4e3c9911a8b4f467c9dd8cb1133512f61bc95c2838b262425e8d03272a2bcc5bb81c519020bf4b168c3a897b26240e28c8116ee0ddc6db8d0709c6340432c8c3a838b00cc4c488731a12071467d85a71a062ddc4b3893b12e6041c68386970de6206c25e827b1f6a1c1c4b581a2838b169c6818955195607145bb45a790e634244aa8cab272a2bcc5bb89892cb6340461d85a7016e31c443b9149132121ce4aa8cab10e625d601991c1284a25d2439cb7712aa32ac4c48d07187658bc4398af292ab2ddc4c489a71a0625546848171133a2bcc9018d01224624d406395a71875269e4c4827b16ee4e5457989551a12262416694251a0d25565bb817113120dcc1b0827b073a0c7c4aa8d02933f1a5c07b499d86e61cc24cdc0810751265e1ff808111c50d46361829306220d4441d847b03b91b0e36191b89323148c2c0871080371dd44b0801a931f03bc1de488f8a0e15a46d48e17111e37ba4c5c0550fd126260198cd0930f1dd4193801a8a9b153468184e3130e3424680857d0a3a16a449b91490e21261e2718d03130e2bcc6808c8105fa047c95f807511b3199419381bf11b1261e2718b771a02320455b851d19f6490461d454d8576165ca138d0685771e6415d454784ea153215dc0331a0e340c5bb817b01aa041c684920d01de261c8b1854719fa0aec6534987820e342406a8967127221ac504924915e525f62b7883492eb068caa0495f8066045c1a64955a72a2bca4a8c5b91d11252608f8a5892871fd41b447af808e090a3d6c78d0f5e1eb415082b8872b05ec1ca48ef837e23ba374c74f0dd10d0e1b08342924f00cc67a4923870e355464746b1806656143498577030a348435882d5282a207248fc37918ba0dcc1bc8c2702f60de41bb836d18ca3064083927518cd246662d9395158d24260d681b1079523fe43b91492c6123ae0a4818a88130c9c204438580660e120f4c1ed03d21efa447c0050931220e2af9560849b561469082d50c1609323cdc0f721821bd4863471b813a5962359cef11ea2032c751467798de03545a1463dab4a40fa31bc5351a750e8e22495e2870f11143cd423f82f219da0fac1b3057907c61b683551b1507866c8836281db03b431e40f781ee41740f08f35019a3b620f0d0b901ee41740f890c303c21acc0fa8e8683c308fc07bc03303c23cd40f890c301ee42e20f0ced903c2401c02d80cb1d0e07dc76c8fdb048200ec1028201217e424447f8881236a073c96a90ad05820b0c83d834b070d0996736888e83c307c486181eb1d0e42e438d81e104ca3cd40658ed884cb18dc5b7824083e306fc12181f10c4e187c48441f19db23f6c0f890bf03da080c8038265111e220c2e94265a12223ac1d18fda83e300cc475824112323a1c85c8fdb0bf646ac440888b236a24bc0f8864d0806103486290b32766271c2348463013a38247058d6d112e014c803950925aa099416090ad069e0e120f8c033276642e40f890c49233081485f8fdb0bf623ac0dc888103d6401c0aa8b292061243e1008242921342fc0f6900691ff115c7ed43a38ec60e8a475cf351db223ac12182051db223ac12181eb1fb642fc76c803b200e2dac6f348eb81963a1a473c40324e51bf628486fc91bf04ac18b816491230af415f874b1121236e749845b1d31236614082129197103482346fb880646ca37bc6fb220e441437b90728df74da483a86f50df641da45fc311076a0a5c15c48bda55a08d438a48bb9e8e00147d848b58cbe186a457d081020a0612456c93d06d522ae0658f4a8ef71dec746400b80161dee865840d21a11dae3b5877b06d5059ea0f8759286d))) (q (ReplayFast.packedGroup 6 0x33146a282cd229609cc349c1bf14790e265cf819d162a34ec4ce8cc485db1a4c2cb87f9192a1a4c1768d3b173e1fdc2bb80ef22960e2444182fb00363512441cb9f0d261fdc2bb819d162a0bb48a59215143a10246618d2f0a46599a176c693033a168c0d182ec8d2725442d1819d03461a4c58a8b9f023a165c3a78883030a55043fd80ef007228744ac8fab04da27cc91394772be608e47b1469383461a4a4a8cb9f1a7625443ba8d4492a3165c3cc8059013644d42bb823d05ee29649c293a4926705441d948859ff63fe44428ff6921f29cc74f4891923e415a080c10123c91e8e4bc87048efb254419542f9861e0be2259c6690389070e25981c4803f007c0e140ed850206fc0768221047513963458242895b12b40e244279dc21e8c79e43e79e723b740658e8c871f0ee41c7427f84fe3dfa1c7c38f0ff90b6e2d1809b0c322d7c1798cc884ff399c0688eba82af09fc084827f02ae09fc02496390106165c65183b284ff139402482db07ce4bf498d827f0fa6045c9ac801f11210b6e2cb841b084e108c52d84e52962012499191bd259e243c3be42d985b60b623bec77d05720afc50387fd0ad6176c89994a305ca3f142ef85d7080624cc40381a3210231643d24933903a090412381ab0fb6434c7cf893321a9296e0049323289d22b645681a2886710cc0e28a5b1cf529de6628d45173e55dc1084a47948e398a53ac46b2b2d29ce87c840d21cd29c68828ea3081a43b2537cee31c8e3b9c521c4331485129e25381c492ab255483149b99cae16e472a495192a23a1232dc86b0dfe4d8c09e4397817223c49b8865b122e0e5c42d96448cd70a040df866a8a8315040e247098e1225744dc48ad87163de21dac3b5087622b2535c791102d29a60bd835c94532f0c871477b8ef62642286c3a5099106ae2868a290355299e1c083e094cb2bc40e240ed810e03b2531ce571e8210347a74a5f8f4a0eca52dd065081a41a252bce8514ae3cca50dc59105aa286c0c54a59a67e045c901834c94af032c76b4435886a0712272c4e526464482257c4af0389294e57e81c494a3090c307891c949f1c8c40d4491892251b2526c0292ab9292e311945a9493157c2b98186891310cc24481c4948f3bfc0658eb6948b47140dd4a43881a0712203d2ff037e101a475c12b0b2e0ea447595249483000470b83331c0d28fe99181c4947b15dc121491d8486541c11d477782120ef497f89e913ae15b40e388df005d0e56ac481c4810b02140e24351852a0a4c1a8839489a729b423a931f08e620ec25283c30ad218ba15ac29302f616043bb82950e9e0ef49c280ef056a0d44269835d048224743e1868b279d1fae07787ea832306240c2817903221e9251dd02312c128e62c5946c8f8b1f143aa819e946f206c01b44d9837e13621fbc779249d03d61fb81c4807f3f747ac907d007e03d4430888708ad28d695e81c4946714e40e24a31a7520712517c0cb1e7518de31b93071ba928b637580c4853f01542bb88168017002c14f8a2d18a21192516c60d0b461e6425b4a2b8f32026a0f8c2bd05b60afa005c1bf00160a040eb4033806607c2247c033091d18a60198628845b00cc116438980660e222a7c0330a9d28a60198d4c835700cc0d5434d80660d3236fc0330dbd12de01984b6943b00cc5484a1780662ffa221c0330885170601985c0942b00cc6c54a138066333204dc033013528460198e2a935300cc4d44a0b80663e1a504c0332a7d0bce01982f2940f00cc6c2450f8066143a0d1c033034528160198c7c93ef00cc63d49f18066334a4f1c03318e9277e0198cd493bb00cc67049db806630aa4eac03315d127460198b60939b00cc67349c980662baa4e3c03318f1270e0198ce2903f00cc40f49c1806633924ddc03319b526e60198aec936b00cc57748178066205a40dc03310352076019881c936300cc520438b80660e2a49ec033186923de0198c1a91d300cc6164725806630ba38dc03318151c3e0198ab88e1300cc5b446e580662d92364c03316891a660198b628ca300cc5a945c380662cba29ec03316d912ae0198a96871b00cc1c64465806633ca226c03319d50f860198c36842300cc678415b806633b2047c0331949002e019808f0956002c38e87090d320e341c5829302b6125c2ae856f0ae216ec1ae850305260c343b9908d0045056e255800b0e3a140496f408f8b1612ac005871d0e1258d434c86070b76140429e933b02b6018c10393370ca207fc047415b80161c24255871d0b76140424b844d0ae215bc99d86990e4202fc036815b264e218c14d821082b700cc005870909561c742dd8501092e15bc50f853d262a58d40e2815b00fa0f848bf8aee87c312ac005871d21ad056e019860d0b46123c748408f857e1ce415b400b801615c42b784ab02b64b94306808f2b12260c6b181c50b4611946fa83e1143e19c411a87370dca0a6c20743e18066168c30684ab011e56240e2815b1306358c9728465001615c42b7838d07c2109411b823509b10f86005856f0ae2168c30684ab011e56240e2815b1306358c97284651bea162c2dd84c9081e08d437283e11a6513260198d9888cb00cc1c5848f0ef51096019835d06b60a741c6400b8956056c2c585bb0a024cec972860d011e56244c18d63038a168c24b84990e1e2b64212823b0c26) (q (ReplayFast.packedGroup 6 0x12e084803f01c231cc2a1879100ea330402084e3140e14641f680f50a4a52ec49c89412546216c20889ff183e0f2460e4041821215942a1804125fe061464a812d0f22089c41d856d015e15241af8049094a599201fc03f034e012c05a811916b902d60d3804b0232330402584e3197a448c3ce89348097069c660804b0a6e1ffc34781108097069c0848cc1016a0ddc0258597048a32ec745945c848b069c66080d52a31012e0d38109198232f466383ad009502d60d3810919822d6c5ab85270097448c49c89050d3e56ea01fc1a70582042401f92ff02d6010405a8325009502d666080b506ee0a44a2e8cba816b1f6c5ad95430169010608492ff02ee165450384e30aca150c194877713ae145c3c6878f038e07249c684a5076659941f48082807f00fc0d38135198209143ef828909c60b445128a211a1e2d5489189590dce0ddc49a804128ba031c0b6878128190b460d38543007e1f7c66082c112ce1a5c49b8145229232fc5af8a150dce2f1c65383c7085217fc65c4289998200fc12287df02861f6c6578967126a031c4f380b4848b33041228289195e0a445aa4289848a069c0848cc10afa138c6878b5522460ddc49b945d22ca15544ca86a8848b33042be8967126a24dc0639165048a1f8c2aa911f16bd09160d381090d3d069e57281a7198219840af807511b233040d382fd023e14a41e7815f0cc21bcc40280ef162e24d445b8939120a250446e8a81184608b63c581430f521d3c3ab86b70512091416841a7845a332a030c1cd0f16047c17e83cf0a5216642609123034e24d449c88b7124a2414add87a90eb61884325894f236a473c0308dd305a108b6660822d0cc22b92116c03f06d2233457290130de6330417e811f0a520f3c51f8cbf22464afc0d389351272332445b89050f1607342f741a78a3a069a01fcb5f007e199c6608999278a2b8205acb5b02862d7201fc0b50216480c927866905620a9c09a822d007d19a605a86670097330443c924f0e9e042c29b85910582062c0b5817713ae012c1d9812b2bfe020c29294bb126a24e40638905223e56ec5ad466789c602d666086690d56199c17f8cbb023232f45ab80b5183d1aae66091231282237474b8c268cd332fc66091db06ea309a333ccc115ba26645ab466391ae21ac973813c8bff10b42a9c0f5085d14ce0df874d0476090c33f8533081d152e1408144880f20d43fc82a910390cb6196854302124eac20392ff10a6089a27ac283085d118603a883e88bf1dd440d414b86ee09ec17e839f11a6031c63880b3116e052c46b886b11aa23b4627816f02da154c2a5816b0dc60b04331929109ea148c03c80cb08be32cc25683851db9117e230845f0bfe0eec9f546638b164b9a330c1450cbb09ec6ed87928caf08441c7c0f503890a660df876701de1dd43b68791107a0e3c15788b504220f1c14c46538e9e266a301c1c52ab210c22f7c7a9116256ea2e2c1bf075e084425987bc8acf03d424c4407877a101a2a4c56710291516ad589908a7f1e443d644258faa109229cd3670d8514ce2f788be83e307c442e44ef95ee3b6a25dc57714350e8e1bb8a66847b16541d141278af64b0a015c02b024d077611e81dc895317ec3014403880612ea21bc4030a890f8e20183e287d3100c1f443e588060f920e2c437038910be21781c4886310c40e243df87be0712250c4a1038910b625481c4884310840e24423884607121ecc3d903890f761ee81c4883b10740e2441b8836071220bc417038910ae33381c48853198c0e2408b8116071220fc65703890f6e1ed81c487f719840e243f98ca607121ccc65d03890e2621481c4868b10b40e242f7883e0712176c42b0389020e04181c4811302240e242cd8a66071215ac3fb03890a0e1fc81c4842314fc0e241e980fa20920cec345011d057e58b8529023e0bf44384145828a08440f49395162a057c2c5819d1a8e2e7c1418a831faa0bf464c8c612b32331415a86a48507351c6a29569060649544c78cc4828b07a42d18b9f1a361714108814500ea0a0c64c8b9f06ee07a49ca8b1505fa01f40e283270cd25624553838d018a3cb2141c1e9272a2c540a2807d038a14e403a815f0996162c0ce830d050606fc3b986a500724a5406289b7059a256c3d295e504420902166c293061a1e44334861703b70c348a0817b037e4e1410781db06a10a0e0ce8d4703d24e5458a814500fa0714108815f09962e7c68d8cc52ad213bc6a282831a490516108815f03d24e5458a819d028a0bf464c8d47173e160408e82cd198a566463042838a761e441578282859b1dcc3f586a4828b08440f49395162a057c2918b9f023a051443380c7097a31820afc211173e34c40f49395162a168c0ce815f09c6551440b874f198a47f443b9165059a44d40e2807d14ed0b368a58d170a92350a0afc1e902f6138c2d18d4500b220640af41e984220b340f48b9f1a76041c6a242cd833a351a0f4cb9f09c634c469d9123126a031c56682cd143a0c443c88211033a206c1c590af1f4642640d188ad0732150c0f49062859b0c4469d9123126e452428e85790d5507762cb857705ee44d497f92730fed06761088b9f033a2c540ee8c9905fa3f520eec2cd033a2c545cf8c612c5a0c0c4ba8d4481a71db414980d303b90b365cf819d162a0bb41c485a31006) (ReplayFast.packedGroup 6 0x61475c80cf1cca032c781806d0045033e027805504863ebc7af8eb9040a07aca438fad1ece22048da8b290c463c0c02d94fd03aa0b040804055846608dc7bd85c91f5e07fc6eb404f809e1cfc119804f0e7e08d47da8faf028a3ae47af803b1f2e1c647d8866f00aa3ecc1648451092600e40c240558c021f7c34d824e809f051402782811ef5013e02781bf04e60514121870b1f69013e0a282730b92015404e819b1f62018c0274055846e07fc067404f84e617240d8824301ba0154027419b84e61724022818482033c0c39f8eb9019639940f58f6704c60e347ce40dd9d723d7c01d886d01ba088404e873f1e0607ac1028f671f5a016c5258ad504c60b0407ec3851f39037609a8f5f1d7206c401780dd020203f47ab410180761cea02ac73f0b92018c7af8eb90c220124080814500aa52c402f94d31f590406024802f0de61be47d68fb5040e52fca5883890d9615dc4368101103d06462158144809f3d7c7da8fa50e3a1c2c0dd86051f5a013c7d841738b1628cc2de414ba9e6125a09cc2d70435033e0cd87330289023e1aa803e810f10a40a2404187f213d201fc08f0082052c660911b126a031c01f8a03097a271201fc0cf034e052c0208135034604e40c281132b0a05dc2ca803f028a09ec0438cc10322206c18d87910f721edc42782ad0ed213fc0b983d1094a4efa0c8c31b0f221dd414c86390f7a175c27f40f18aba5892043c041007e05140a58cc1223624ec4b9894110b624e443592a30a52021c067863f09661c1c03e9645082a572434593110826024c1dd83c7007a04fc1f880ab01de212ca7696651a1e2884078414b8272033c29d831b0f22021c27181bf055e052c42189610bd2136c15c87bd07d20a5c32a8cb309c614ec2c5859f09a612942dc824c8297033c27181390a76162c18d87910e9e052c12481a707160bc40c885b9011e309c0208315197e2d7c291858111fe12f20d3c0871965052e01f8087019e1ec465980cf0a76524c144403f8502021c4c58281007e033c6358a230a65021e0a580870272069c06784b30422092418d845f1349069e067831b09660a04b348532829700fc639808708a2033c259831b0422269475f87910b16167c14484a701ea10bc01c81a6810f023c067808710d624e4a5d8cc102723afc0a54087811e021c0a5c14504f6010403e8c2700822d7c0d58346827300fc6394087807e033c1368281010e18fc020852d007e033ca4289372292138c19381bf2cd20ebc09c4087808201f4296808f029609ec04382db19825214414893908b64dba16dc2db062b033c01f8314829700fc0678145029615ec13643159996509463942db811e160c0a58697010d052e01f80cf028a052c136ccc11d7e31ca0a5c1450502033c332804100fa14b401f948512724a8c20a9311078e0f24960813f05f603bcb3494ed027314cc6364087808201f429680cf04f61c1c4bb88fd010e105409c83c7079203bca768cbe807f023c0a580cf008200fc17e858b101a002c0ce8b5f26e232e20a5cb5f0082052c660803f0a52371c47b414b828a01040a5808e819f033c047419d838628c20abc42f02ae0712067c041019e3304664819d19962d7c08e813505b618340a2830309ba32e42f38c26819f01046648b5f060614a42d1811d123e2594136839f019e21ba0cec315033a330218ac315028a010409a860d05b50c5604783150fb61bcc40b8cc9008204d40d18b5f0b160b6c35384f3895a28c2208c2cd0d050c565af808f00ba33220d3c0e1031615c40bc8519093204c405f416b946612b42de40b5856a021421840af888a159a043c00f11fa5902040c04907c901065728041272a3302020c5a315ca023c05a816b01020104057408195ca02d40b5856500ea0204046808729760ea44a0885b034e0b440478b5513fe3072168c08701021654499880a834f52ec4a0885b12724a8c0d3808f1c622d5c4ff8c1e834f149455683c90e9e105431f831482d705aca8c868f033b06745af416b85a2165c0b5835f2406069c2d3435f861e21e2168c16b02120614208808d0ca62ab20b5c5a3011e00fc33b9518816b2b9405a85a3011e00fc0b58677277505ae084865302d60d7cafe84112246250446e812d011e2ab42a0816505f62d7c06a82d08823042420885770c121ba4b324411995e03545aa44019a1a569a1afd5fd02d6480c0d342d1a48e308a0d3ccbb01aa2d5a0b5c08f02d6069c65e8cbb020e2d5a0b5c2d10212448c49a80c7011e089c18795fd0a821a3c1af814504f610046578b5b25fe05acad38c22880315e4083961f261e2d5434591ca86bf132c0df82810fb10b460849123126e4524113830f0f2e150205acae505a2168c05a808e85a3150c2d180af0212089a148c145085217fa144c1ab07161bb47e38fa0848b23640a241a78a6e13ca08dc5430ba902be328803f1685012e30a83e880833304020832909c602d402591dd015d02d666080410212150c01f8227271a31ac08d8967126a031c50a9646809700fc0a68c7300963304020832909c6042450385650a861e4414a8141192a038441d851911be02d40448283076600bc1b58225018a2f5a05ac7910a86146466094bb080224dc31786350c76452418a85150e9e0db46538cad178e32d2057c03f198231ac6368967126e45240df83af0119))))) (q (q (q (ReplayFast.packedGroup 6 0x15e60bd854d8b2238c40d181888a6f0a041554525855606fc14086ba8a1705ec1c542ab822a100c1d5846b08d20aacac886a303450d8e6c18d5d01963672155c1bf04820aac1c581ab06c6004c00a804d017e109c40d876710390d8e0df8241055606ac1c581b106c6068c084825907661764095893f07d10d8e0c2818911ce4a9c40d8fa2855706c402482d110da018c0d182aa833708c44d69080822b162c1b1861108d6017c1f18013002a0124026811517be16e40cd43bf9dde3d3c0658ea086c7162c1b188e717be0d8c47381850b72162c0c58179192a03840df82410b3e289c0d5838b046217841df80130092066e05f819a89cb3a3c5178ede877f18541f4805f0c1a05143bc94a721b63e8437a8f9e86c706fcaa282410b160d8c840946d2ada08c42ec83e886c706fcaa282410b3e16e43fb8363071614940d5860d094628b40a286ed077e0fa40248426877f1764305956f046221f411e43638b721fdc0df9545048206c42c5832f02f60884111938507d20f942eb85db0c16183425186f1028a1e6c887850b077e0e34442885f110e1fd41b183692a5613943238c1520ad14961f283e3002a3592272c7df21b50c4e21e84e508b9012e3bc804a81f7107c07d422b84560512052c3a901490aae15583128a2f1ab41d94515885a051227fd1550c660daa27ac0c50335137621d881689b720641f444d38e5e051221cc439007d125e31e899089270d8410d4491822e56da237c1c30289117e0a481a288af01142a44347868e00da1a0c03f011e0d0221bc221007d10ae5e68ee0868f109c1988f2b1da6032c740408f868e023a214c11707d10cce3128a5707ce0ccc2584415a09a0cc483044138eea20720a5c8c302950fc65588fe487a3243c4c84347868e2cfa1d7d03d11e63f321c0c8f321dd0dee2fd8146862b06cc0d89367007e0d0418a834786660cc48144315836606c49b3803f167e0d02175c3c1083e10dc31742dba14a428c37a90a685af4264199902c8593282c11a820520323a7c8228eed1b5a43fa157ca330a620fa214bcf471e861bd47a24289903a1fda13fc32504fd0936044824c84ff02342a6419d8b12201c0ce4271a51600fa136cdf5076909ae51980f50c05002e005814484cb0114436424d810600ba125c1c3132108ce8b9803e83af09ec13c89da83ab276c1b08c4a83a700fc52b8e7f1aae0cdc2ba88c31ce9069e25a807d034e0d8458086d51231069e4ea86d50e1d066e0d5838b084d05ae79c8fdf206a209c8064155860618a207dc2830389037630295f51b8a220488191b529f5034619786bc804706fc47a823b013a225c47a823b009e0834135827f01a23d943138f5d1eea090c38f814504120bec31f868b00461c1c4bc88dd1c96220444391b50fea35dc6af91ed05d61af2068c8f50476013c106826b04fe090c38f81450046034413c8eaf1d6209946bb4023837e008c47a81bf24f208ea011c1851cba397c721804f11ea090c11d820d1cb61c7c135814504fe09e431385d3110246d40e98053004501564798f62809f3ed407d804f1eda3e5c02a836d066600fc38a946b0b82206a02ac16b1ef603ec06e8fa5009e06fc7af8f6d1b5236ac7ce81551f62066c1e580551ece096c7818a6108720e2a02ac0dd00a9066e13892f7103505560df8f5f01ba3e9402781bb11023db40aa8f6700ab07b40f5805482d703ec0b581a725ee066c40d41a782d603ec40b819b837e3d7c06e8fa50c0a010c7cb87db105d05ae8e880fb837e3d7c06e8fa5009e3db437982811ef6075c0dd8881125a03ec7d68fb50e163ec412586750c3e1b6207dc1bf009e0a040eb871d1f6903760df804f01f608ec06e8145009e06fc0b5845101f618fc7af8f6d04e608140f68e651ece00d44138457110222240aa884d02ba035c42d87a282d706fc027824101f606fc027816b0e4208ea0b5c0fb2962399402781bf1eda05ac75c81ed1ece36b47d8862b0d1905ae0278101837e08ea07dc04f037e08ec0df804f0482184407d93912866061207ec21f06d219b43ed86c081f706fc02782411f5a0a0407d83cb08de05ac40d8fb481f706fc7af85fb009e06fc7af8f6d04823ae430894d1110e218407d8451028d03ee0df8f5f0076017c1f1804d0092132c7ab8e6500fa03ea06ec72b1f69033e248803e80ab3eb47328a431f49013e75c804f00aa3d7c06782350e7e1af42e988870fea0374379832f1f2e0da43ed8fb5064e205a06ec04f00aa033c11a8f7b1ebe1cfc35e832f1d72174c44387f51f2e258c7c640cf809e01547af8eb91f5e521c02780551ebe090c0678e651d72032c7818faf0c0222048da80dd2a8200fca798fb10dea3eb40f68f6700ae3c2ca8482c106f603f206ec8870fea3ae40678e6501963c0c027805504863ebc7cb818502d20f3406e84930d2e01341b4832f29e64c9c7d88fb50bb21bd4a19805f1f5a1b2c2598a0a81bb0614444884d110e1fd444091cf236a013c02a8f5f0486033c7328eb901963c0c04e8faf0c0200ec05580dd1ece04047d682031f1a00347c280e903363ec478587630582252c7ce419b9f2e1bbc5fb832f0d423e72080c889108203747b3884d009e015475c8f5f007602ac0038169079a061444091b5019e39947d78f9729f644f496a8fa5058200e41c68fb31f3a1f7c1c08b8081bb) (q (ReplayFast.packedGroup 6 0x28cc1ee859f005603ec28580a587d60e2a015ca33040207ac102808508361bf401540798b2a0f7404781b1046a11dc2248079010a297a03cc08f125203140198595046a11dc461834b088e112416a82ef03620f6c51983dd272a297c04780fb018a0ad40e288e304da07b410180791caa39fc7418e730902439418182c30c5101e6062808f037e12d412a862700f23c3c07386c71e8901e624080cb00f23b042388ee880670f6c51983dd0b2a023c01981b1046a11dc17782d51186111c078835901d2133c042829b01f60daa019c3db0b2a13cc51983dd011e06fc1e58241047e119c2f282a1040207ac042841b055600fc520802b03660bc4019816a8057167c05284dd049200ac07242ab92424d9c3d242a181f60ccc01f9367074a287a147d07f21560cdc81a42898346013a04bc4b5096209546cb8097012a3aaa140c81b23ea207212acf1501963b12115c737045509264bd83b2844b0d541a042219066275a0e1cee121be3a448078dad207103ae3088536814302e42e1407180e20ba4075408f8556007c2538423014216e406283630386023c00f858b0556129c256859f037e0e2c6c682408387023c155801f094e028406285b90b16070c256859f08460d8c110852507150886308850b22d5023e155801f094e028406285b90b16070c256859f0842108c0478363084e1a440d588bd02f64f9a047c221011d088e12a8f36811f03140a286ed011e203c593408f818a442c7a9808f0d2e0a32110c145255a06ac37685d4826304c4535851881430aac00f84ad05420282107c361133d0286155801f0386051425384210dda203c062852a811f2de405b80b91879007e0df82ab011e02841ef895f048238c40d88179003e0ea20cdc6f31035028604782ab082e06fc12080a1060e066c25091bd0b92004c00a80bf093e1a1445982248337281c05083070972118c23482ab011e08840df82230482105c21182f70336062c0c4857508be1a1c55487470449066e0bd92a7103613d2050c1bf011e090c14082ab07b617640df808f048212e410785a1033632540708bdf0141066e107819b135a51b20cdc20f037e023c2ec819b0481083e15583db097206fc0478241082e156c2ae855f0b2e09245f382ab07b612e42d085f30bb20884210842305ee06fc993809d017e01b4467820f054a0a3c162886314263fd2124c221049108961108225286609260c286a903450896155808f04420c1c0df8223048206c4210842305ee11a42508259044a269c1444225818a051440d8037077e1acc06186f5051a3c346cf8f530302117c27f90548447108c2b58537106a128440d80c506c508861108249059508860df808f0c2a09040d88307028a0aac210841708460bdc3428223044a06ac11085d51036165c16f818503460d1c25c91bd06a64dd21a3c3dd064a145a16fc1bf011e0904111822103560aac211803909420d1c0628181148d0b2e0df808f0c2a090418382ab08460f1c16585e30e860b7c1109327046200540bc91bd09424bfc39a80ef035618dc27242df8e8a1d0c1108862859706fc047861504820c1c15584210846088416f817b068e00e40c28bf10346206c1658782868f56144d692fe85bf4c9c0d584270826206a124c55b0ada03844d68188844306fc0478615048206c418382ab08420bdc1c5838d04420d2c16f92ad04921e0c3a084d5061a42343d242df903625d440e428f860e023c155841705ee06fc147834705be21241c542df90360e346df8dbd05be0ae21a3c28f060e051404782ab084606fc1a3881b1fee1bd47fc95b302190d1e1478307028a023c15581bf109206ac7f086f51fc61bb4246846a851f0c1c04782ab0bf60b143ed87f7106a212440e879903560e2c0dc8887111646ec497864d0c3a173430f828f0ebe4372162c34705560314250848d060e0e44047842108460bdc0df8241013a02fc009806d237a083c2ec8231065e05ec216882b058a054c0d1442d8482027405f80c50b42051400281890ab6233c5098037221e06e444387f513560da21a3c307011e0aac211881b085a0d1c248c32f071511ae25084170482230c24f86ef002a228c8de442d806e030c8e281b88723023c3f44307811e17c2086cf111cde032c76140c3872213bc0658306811f023c15580c3085a043424881a308d6179c2d3881b02f21fcc92680bf002629d22f3c10b2b6d124623582a0821b11ac08681a3054312440c2410d811e184415580c308d6105c1178945249e043453a408f8556030c216846b0c22105c21182f7011e29d4adb8013002a02fc11786c1030a14940d181ab044e0e14213408f8556030c216846b0c22105c17b808f045e1ffc360422f8cf24dd2106cebd1cd6032c786408f841a0aac061823507be130c21180370b42108420b82f7037e08bc107854d02f2142c0bd8177017e023c467874905b20a82117c06d035e22bc1d48e310345083615580c3085a11ac3088423037e1a4435e85251239030e155842308d612e43938723084206fc348822f013a030c036820c8bab436486f86f521b517262b8855d2866062a2d3c18b0b2e206a29bc4c328660382292c597228e2f7a155c2ab0a4a14dc2e485910b4e06fc1218bdf0c221bea2e4c1bf07c6163412145a78a6e149415581bf048608bc30885d10e46017c02493270d21) (ReplayFast.packedGroup 6 0x23c22885f30b4a072409d96651a42090c0778201008a16e410281eb10da186c3cd80530e9e0b6c0528481051a03cc8858ff9203e43bc88387e115aa0b1c26f83d681e703cc37a8ff71de2074480e40f387063fd4777901b007a3712052cf511e9e1bd47a94047804200644364017806e12b4060860d028a05fc02381f7040a005c2da81b308a2083200bc0c1006e011c100820503ee05fc0618595014a005c0228993077a0884a9b40a5806e12b49ca80c1008e08140fb817f0186167c047845110da029411a80f30ede01e433984c700021e0c6de8d830952051a079c04704e605fc01b84ad09464e54060810d018603cc01f81ab07163cf411190ae81e700dc30684a30dda030c21d8509008e029411a868b018212b49ca81eb03ee05fc086859f011e11441de817b01de0ec423694790f8603cc44a8dd50a3e54749bb90e50eba3ab478881471e3903ce0ea8ff8814b030401b84ad272a011c100820503ee05fc061860d028a128c2cf808f2cca229c1208569118601e4197843b07621bb416d910f0f36221415c885f0696221c2ea87f50d41011e0bf8037094603043068145008e03cc05282430dda07fc37b40f3818200dc256939510da00742ca85b528da06fc07940a58182011c01b84a30c1a05142569395021a05fc11e859f0b2a16fc03c878508760684077818108da1d1c2528795035a3c9c24080a521c906b613c827b03ae1c3c58e85c283434bfc1de850b035610aa023c045008e06b20bfc0c1018600dc30685b90b661374ac284570309043603192cd10d9030606080c3806e023c0ee85770b723482060c1bf02fe00dc25180c1018a4e542568451021a1accaa58889109a030c240807d1c9200ec4fe40c3811e05fcb328037094606fc06080c5036e090c2ca93bf24ee09042cf88a70ad231fc197810d0d66552c44387f506d2030c15682b3095a3ab4531803b03da07d20bfc037094606fc06080c5272a12b40478451021a1a440db82f5046a05fc01f82231d5a3d040d08f1c82ff030401b860d094606fc062810d0d2208d404784ad028a08a40f6817f03aa0bd4345863f0e0e25dc47e800f12de452410183630bca54c49ca859f077a05ec077846d084a1f0c6ea88950b02147c1349229113a07a41e08b1883ab3d4c8248827203d030601b84a30c1a167c2ca808f0b7216ccac28d21210215b42d285e503aa03040f9802109b907562ca80370b7251b401f808f1a421a2c0df860d028a4e5425184ad08a223d41958273046a088c0ea823f049201f47298e4f1c9a0684720424996020d844ea423f8daa245424141d588a2075411f852d00fa23e47278e4d076e390211fc70f06c22b1a111c481051a01f41b0822303aa1a042e14223817602dc4e841f5806e128c06281bf272a12b4228810d0d66227c4408889236a473c42681f5090201f44fe8e4883eb3cc47568f171e56003405541b784461df20d6c259047500de0df81f50346092412085e50b4a08fc0d681f5069a00dc0db84af2b0a0a3c17680450a9213747b1428f836e12840d680c51cb63bdc0658eae849307d40d181b38b2a023c0d941ad847e06b40db84a1095e023c228881b0dda0e0211fc1b7095e023c31c841305c506ce690946d21023e420d6c1b708a223cc0db84a103ea0d3425780ef022e18da028c7a514be022c0284037835a06c41208909036606dc0478451149e00dc1d7823f007e1e1c19b88f3210908fe0fa81a32b2107d604794ad047e24240fa423f811e52b4084823f2cc906de2ca808f0c1a100c22284790aee06dca5681f5049109560e3805083eb04240fa42498c1a16540478403088a11e40db94ad021208fe2bb832d037e0c945e941b7834606da11ecd831b3a03346fc41b78b2a023c3068403088a11e42bb8a4f036e0614022886d00c64ffc0db860d080611142ca808f08f205142288239046a0814106cfb91ec63dbc1db8ebc836f068c11e820d0c1a08f42ca81a328da5614840808f0806111423c848d004608d40d580bf00da06da11ec595011e1834201844508f215dc527422988a20efc0e58645028e3b942068e48839740f44658e768387419c73e840d20e506de28581c282ff18ac26b40ff82760b4c31580ff09ae05fa0d7c55b0ad211ca0cac7b5053d05fe0df824082ab0bac1b540e784220102072c04d085100ae047802b015a323c40740a580fa191c0db81550be900ae0a2802b272a168c04780e502fe02944c1822903ba0fa40628049009a3ccc72a892101cd05fe01081af004e00640d880bf10da3c6c7558f471e2a36b472a40e58c22182c5168296814b167c04780fb00de03942db956d055d01be2ca8c8f25f21114283806f07fa02fc1b5809d02f208f40bf874b014a00fc0d5828e81f716542f2819481cb0314047814500563ccc9ca85a3037e0394024804d1caa096449083cb01cf069c01f40e5818a05147998d95272a167c2d183e90976137403c8e55034e0286b2d803e80f30c5c436402b828a1144047896b12520314015870d00f23c8c7a389b90df20e247a14079811e031438681bf006639ec7678fcf0712024c01d81cb20d100ce13c81d704f60282015c08f125203140198079005606bc1c5838d065e0b044078eab1e2a3d1c78d809504ba189c9a5402b837e01e412085e508ce0f2c0478929018a00cc2ca84f307b6))) (q (ReplayFast.packedGroup 6 0x5c2c3844508e6039402486eb0b4a0abc34e81bf004a0344100828b0b7602fc4f481790bca1694a71802108ee0e1407981ab08c60e9c8e982ad014900962c38017088a11cc37585a501ca012415785bd0b761a740df85e508ee03fc24a939502f602fc0128027086e0cbc11d82eb01e60014554847b026503fe00b847881cb03fc07280170b0e111423986eb0b4a0bbc0bd804d09b503962c38477002e04141d281bf070e1bac068828b000a06ac07241058dd617948ca40ff8042005c519838e81cb005c0df802107ce039424a8a3303890396010801708a2434476e9035076e3f7a05ad63b0579025e00b82888043025c01082030fd1025e0108195040600841038017155500fe248925e804304141028017007e295c062802102a900fe2ca80b5002e055401f927f08f200862ca801724fe181c2228473016a03ec23b810d035a025c2b68179017e004c010806b07fe0cbc037862b0721025e2ca801724fe181c222847301ca4bfa01fc0c5002e03ec01f80b5020a09cc086815501fe057432f87b1042a28ec1e081bf03da11dc0d6859509c617a415c83e90e96025c1f5847482bb11dc00b9611085a168c11180c5034e39520aac4b3021a11dc07980b4821b00fc00b81bf1fe6114407d8eed0076174c444884d02ba02ac822809103ad041605a810502aa070400b85950b76140427992e5272a1fa430384b50c564be40868aaa83830554082801703f62aac031881107a605440d14155820a005c0aa41ad8b3e066a082c1010fd2165405a8017020a11cc0d69193005506b605a814588ee066a082c2c5007d02d601f8145002e07440df8241058a0f3201fc03f009706fc247403f807e041411a81bf016a0cb42ca817b002e012c18381c9036e00140f681ad08e6111404b41ad8c0e179421d8235036e11dc23381c1035a178c3a282ed0a1e1eea0d6c5e50781012e196859505be179400b8a6d049201341e0856512c2068c3d8804b09e5041601f81bf020a02d20aad0710b363bb2082c1fb0bca181c32a83b4816b0cb42ca817b007e005c142847314da111405a823503da07240db8005012f005c10280ff012e000a05ac017050a29b4183859508e611142b181af05be03bc196803f0bca181c05a84b50bc618b4318820905a2011403c8505014205542db81ad20e102d600b931f05920b5408282cd01690b5613c827b07e611dc49e8017263e03bc47487a523620ad40428725086216dc55542c9802e11447e788f320c90a162ca82df007e1794303847708ce03941ec895b050a05ec2ca8017083e0e241768df11ad6356a142c03f232607b423b801700560b2201fc477002e0b5423a87e9037e09041028595031649fc14280c5005600fc5058eed11563a7a01fc04d0c1612cc01f83e888ef1a4c2a580170aee164c93f87a108ee538401544778b26005c2bb847712fa1dd40618988885f28cc21744c7856a10d2023c6f3008d0a163798284828b262c0a240ff8de603fa015c6f300550a06379828082631bcc098403f8af200fa197c6f309b9074e19781d287571bcc1d540738de601ca262c533028909b6136803e82970cbc0a544b98de612e207ec6f301f912fe197865c8977143401f41db83b600fa069c0d3007d03b601f80ed028912d637994a68497092c0a2419d833a05121dac3b5007d12c6534803e86a30d4401f44af8de62942256c32f0cd60512254c32f1f211296379891c894728e401f44a18de628da247c9af02891236197853e8903470401f447b8a7200fa15dc6f3057511e6379892288e322f401f41ab865e06aa236c32f091d11ae197888c88d321a401f4463865e19ea0f8c32f03e104ee379813a88bf248401f44578e5a0512224c773007d111e35a8144885b1bcc2a74429943e00fa213c5ed02891096352803e884712fc0a2441b8d7e00fa20cc715007d0aa61548144831f063c01f44178de62cd2209c6b9007d103e37986ae88070cbc4c243eb865e37021efc32f142d0f76388803e87b700fc262814487af1bcc7ca43cbaaaa05121dfce2902890ef623d803e876319c401f43af9b1a00fa1d4d46d007d0e9637985c087231bcc20c438b8de6228a1c2c6f311650e0e1978a148703212401f43638de61a321aec32f29e50d6e379916a869f0d3c01f4359881e05121aac6f313510d4e75f8144869b0cbc4eb434b8de6566a1a3c32f14110d068098144865b564401f432ba5ba00fa183d581007d0bde899803e85eb1a8c01f42ef877a00fa176c3eb007d0bae264803e85d351040a242e38de64f7a16fcbdf007d0b6e5f8803e85a7496c01f42cb865e289a163c6f315190b1619788c2858700fc37993e685571bccaaf42a18de6579214fd541007d0a76a35803e8537483401f4297a7b600fa149d3150289091e3798246851f0cbc37742698fae00fa124c7d5007d08fe3e9803e846317440a24229901a0512110c80702890836394814483eb1c8c0a241e98e2e05120eec6650289075e197823083ab16340a241d18e4205120e4c35b007d06de1ae803e82f705ec01f41b3869600fa0d0c29d007d05fe149803e81e71bcc40b40c38de62072060c32f070902967028001066e37fa023c02109ba0c5a01bc1ff040a090a00bc08f006e12b49ca80c1008e029400b85e5088e229a052c037095a128c9ca80c1021a01d4061860d028a) (q (ReplayFast.packedGroup 6 0x353a09dc021060655d40b384ea820b008403e886b0dfe2524370813c81f7165c9c2406f831601144368067064e01ba04bc54b03ba0c9c0df87bf03ea090a037c1bf0415012e2a581bf084d00860258021027603ec04b856500dd025e04b81050016566462e413b8006002c592410580162e6a080c0bf0acd03ee001800b01da0d0459240ed80163502037c0ed048900860258101012e002c07d80210afa041c037891f022a259c49a8937018e23148b2813b023605c4082413b820e326a08dc10908910456001809a80df000c025802101f6040404b84e300de343c1a18481190d01be025809702020084083857d01f6259c49a8937018e23148b2806f02e20dcc082c2cf22b20d843e4883923d101be07d848112ce24dc8a484e300de3242010c0fb0202025c0848105022a0d04271802109023272010c34112ce24e49518935121a031c2bd817106e645649c594b9193a34a469b84ed0236008403a92c8822b000c04b810512ce24e44828935018e0404084800b022a0aa42cb813b01aa0a6c9cd8a49248a013c8ac84e90e9e1fec2b88163015a14042a082e906c904ee4b38935018e3124099c10905b504561379518821b000c62141058006026c1a08d1e81f704040828967126a24dc0639149270e2fa40bd80fb00de315a082c003020a138c04d41058006343cb1e91228203000c5c18967126e452408084e3020904065d18527012e0424080810d06c21a7c3f3410d97460434901826f02210436001852716fa16a449b9149020b000c5c1806f17250406080810480df0c943cb806e820b042416d8ba482032e8c08484490202025c08481050d3e050a082c003168e2d24990806e820305ec07dc00b0a9903a60018c4481cb000c0058b708173000c0058252814b002c0ad40978016056c1f0853d012e02bc0528966812f14f404b80af12ce24d406389e509021192057c0031365025e00189b307c2000c29e80d50a4e025c5be85a9126a031c4f280af139a0b4c3a78aad016b150491740af800614f4293809716fa16a4052c935018e2fa4502409781aa0442010c5430a2a0082043c0030afa15ec4dd404b936a002c589800b0346152c54f8ac904ea012c7c1408180062bea025c379016e013c43284d313fe01d4011400b80064e542c5804b0526168c30c80a5010e025c2d1808100b2162c02582930172002c0628c6504ea152c79140a58b16012c14985a30102025c02c8464812f000c2c5804b0526026a040c0030b16012c149808114562dfa040c53d010e012c0058081033a28cc5d28583012e01d40c8854b038a092c1f683c7037e0c4c481890d101e4bca04bc58b00960a4c5d18303001603145a0880f1caa09d479782011e4502062c5804b05262e8c1818087009e01f404082210b6e2e942bf8b930cb6244405240818006260c74f8b9301021a22043c00b1716162c02582930016349c00180870016168c02c809713e1021e001858b00960a4c9ca800b0b462a643b88af480974e54005804b1606012c0058b8b010e012c00580af06a6322417e962d189902be02585a3015e01640058d26815f000c025800b1a15025eb178c3c8097000c04b8b83012e4e5454f846f009611bc03e80970016203c23f8b928097045c02540a5a4422d0204bc46f07de021c9ca85a30172025ca118059072e245c43f940d014a0d4c56b40a5a72a2c6204bc0030136000c043846f272a08a429d8afb26e21b1417e86da810f000c4d9800b13ba11bc04388f12442170a043c46f272a245c43f8097136a466c043409792224a8c23783ef272a12ac296807d0dae489448d8698810f2c74024c0ef08bd0086001812d01ea168404380210cae1e4418e89a500920a1c59e406f8a96064413f404b8a62162c08a84e0808f084c105806710d900ce0018f008057005c372402583aa200200bc003002e277a010c2110521005e02c844c801b0354632400782a60c3c05a40038096001c0108017001a0314037802b08ea025c11a80031e8e3c8c37c8f428007005c003806f005611d404b8235037e1654239816908fa0034062859f000601142d281af272a03ec23b8033004a0b242db804710d9025e05280970201029600b8595000e01bc015847d001a03142cf8003008a11d42d2931f14da03ec01084b108520c1c074802f00d20e340d0935d06d5025e003800d018a06fc2ca806f0b3e00ac00181eb0356124400b816a80df001c23b819b004b008400b84510456032477690f9037e08d47f9837b2089003600b80fb0b2a001c2d08c8f25f249fc1ff85a5017e009c037400788ee00940cd80a5004a001c0fd82d1012d001e00b802121f23bb40528451037e07ac1008ff32032428401d85fb042e051c4408889208a46d48e7884d01560244003800d051e073c84381b321ad02960df80a501ca005c7f9802108a23bb487c85fb028e41143428258814b029401294e1002e008407a81c50a820a22052c025004211dc00b8117014a584405783d0814b029401080e501ff0c9c3dc40e5804a0512057c04d07d218445ea813a814b00940108477002e239c0cd890e8007008400b847514da11cc2a28a6f0ae2033406581d30866000c11a81b6804b53842c38017088a1bac23985a5037e039402482af0b7a009405780d1000a0292057c0170b0e111423980490d3a02bc9ca886c814b) (ReplayFast.packedGroup 6 0x2c3a16ec35700110b560018b7c85a30b7400442cf80062c92164c41700110b1e0018618858b229400442c3937a002215ec00317f50abe470800885571b7c00442a9800612da151c40f00110a86001844a853714d4004429980060f7a149c00900060f5a148cda300110a3e00183ae850f35a400442858716002213fd4e3001109f6498800884f70d8c00442798692002213bc00900060d6a13ac39d001109be1aa800884b3000cadb42539d4e00220ccc19900110946001834b0011092e0018a548493000c227424796460022122c0032b2d08c6004800305c508b63d580088453241c0044223abe20022110d6090011085616380088427000c1618008841b000c15580088417000c15080088413000c5614207abd200220faca01001107a6ac6800883cb4c0c00441dd89a200220ead4b70011074e963800883a3002400194c6839f000ca1941cda7de00220e4c00314c107064108008836f091c0044039800600e20d7d4e1001106b63698008834f1b3c00441a18da200220cec6430011066e3208008832b09ec0044193800632120c8c003190d06360018a0e830f000c50641678d2a00220b1c6970011057e00189eb001105760018d0a82ab000c6894153800634520a3c0031a1d05160018b7a82871c04004413f8e06002209ec647001104ee0018af8820b1c1400440f384ee0022076c2790011039e079800881cb066c00440c38186002205cc00314b9029638380088137000c606409780062aea043c003187d01860018b8080bb000c5c140218006008404d404b80062cca010c00300120084108807d0a76146c280827b004a34542d689f9126a24ec056890d12e603a42418d0b093a12643ba86cd265225f2012c0031a3d00860018d1f2626000c2cb8d1514ba321c18d8775053219544d2401f93a60022005d1950013002c010813512be00244e680210096007c3a781350016068caa7895880470b34a74401f8016007c004815a803f00940048021010e017403e801f0b22008c6a788c70545008e00f81bf05f6045c15f401f837e007c012805d0046008403e80090a52021c2d4893910d64a8c03082fb057e03bc09f93110a964b12030c003004201f400492c10546047c4f183c9138d007e010813500160a24001802500ba008c010854b00c201f40058009010e007c0df845704160bec96082a3023e278c1e489ef138d008e02e809700c2002c01081350346152c0114097804204d400581a30a96008c005800900ba008409a81a3009e007c2a5809700fa009404380a5077e266c4f780ef13da110a052c0030016002401081350346013c1b2807d03d207d43d7886d00d2018c174818d0aba15c42e18193030d025e005800900ba008409a81a3009e0b0403e8fc31cd2134c0f4820d00c23e047df8fb71ed6187c128827c80c3008409a806703ca07bc4c0886c80bb00842948009004a021c2d48935018e0f8402e89e50a790176004805d0822273202ec0210a52002401280870b5224dc8a4805d07ba281202ec0030012009449380210a52021c2d48937229226cc49c890525c602e4232404b80120292012c2a9106a1f442cb84ad05ed0026025800b004204d44af8003004a00842948b7d0b5224d4063800900ba12f4633405d80122e92012c0ed0013017400580251a7e009402e800900422c5c4a088dd15023192012c009004200940af8075048900960048021023e0bf400581430a46317413a824506ea1182004c06100060774193854b037e091401081350016090c0048025008e068cab6402583ba0c9c2a59669037e09141058067004a1da412183590846084404b80e6804b008409a85e910da0844012824304620e9a05cc24503ba0c9c2a581bf0416019cb3488ef079630842e287a50f1e1e3424683da80c3018402e8c9a80c3008409a800b061a01842a581a3149901860ee83110a9659a4262405d80c205143cc80b900422c5c4a088dd0606002c02e827511220e7a02ec05d028a018405c80e5020e2cb2072c021162e24e44828935116e0c0c297811f2906151c116815e817304f403087990042002c0728105039a02e459c41058f16008408f830306c22edc1b787b311a6064445b9455088d03960a28799001603945a54077908e0e6a030c00b1a82051464e800302a604140a29437004214bc5be85a9127224143d3813b0bee34dc010852f0b5224e443588d100ee250446e89350b3213040308559028e10f44ab4153800628aa082c003004214bc5be85a9127224140a28303020a4d1c1e74147916e0084181811f0f160dbc19c8822828b1e6409e805d0a960c344494143801634b202ec13d004201740a2814300fa06442a584d8828b000c0778021060614bc09a800b03462e545be8d4f0b52272c03e89351702243450c804f09ee14545c4828d25e50176077802106060174001802100162e545be87cf13962d3a02ec00301de00841818799026a002c92a81a306ce01744028b48827b008403a8303028a03bc09e800b1a82050e010830301de050a0a2c00300ea0084181852f0f32002c0a28b0f16fa16a44fa89391722241443592bf11a24d1c3298b4e828b008409a800b034601d4181805d028a2c5c0af8939120a21ac43784f9268e2b443a7899b16910516001800b08a5050e00187990042002c09e925506cd04f6001802116fa)))) (q (q (ReplayFast.packedGroup 6 0x3344094107820e00b469f410780ee0bfc181802b005a016408382bd0fb600a45a58109037e046c4098361004642f2083c02d00ee016417f8303041e0af408d8b4a819b045c011407782b600b603b827d00ee00b40668967126a031c4f283f2819b01dc01687db0052160ca4489352b42160c0278daf011e2764051cfab08aa3af203bc02d00561f6c0148077020e058c3ed817b2b4255446da8f93009e3ef4047810d0246164405180cc824727241058301084a271a086d19d041622e4084817c820f119403bc10700ee3192083c077005a259c49b9165126a031c2c18163020e326c25e95a7163215544ca82d2820f160c64f4077820e00b62c18123291224dc8b2802b02c61f6c01687c903ba1f8c3a784430b22045c104402d8b06048ca448939120a24dc8a48527021a170c01695bb00ed00b60918527021a1f6c014802b0b86058c0ca82ed0c7e00b4366874f05ee21d485290a1040e068c04780cd0472204a091cc65021b2e8c2c19489126e45948a4853d0b06149c0ee854700ef2d4422483dd022e2e4a015c58305f600ac09180f300ee0b3ca44894111ba04341cf4077859e00ac09182fb174603cc1bc8e3680571f6c01480770056028401382fb08ca27342c1948912722414197875923622b4486480ef0f1607840c2908901aa05fc36440778fb6009c2c1807702ba00ac0c981691386493c38441698fb601dc0ae81930056009c0b485270f121a620c9c02b0f92064c3ac819e8327132c3e487db089a067c28e8789088505763ed8077004e05740c9875907e5064e3ed802700ee0fcc47481698b060bec3418591022e0b340159489038224e20aec7c90b06058c3f189a1240a1c94a4291232912146c34189c280ef0bec03b4157832a054607683e080ef0d840ee827d1346237418680768247317417d8583032a16ac4a088dd073e0c9c086c30d1121039e026834a819b51e42c28357059903060c0818304ed02ee07a84a7085d009e013820305620ce2013c32701ce02ec2c5859f064e009c4c185bb041613f415982b105be090464a82cb0191009e158808f01760c9c01382b3256a117caf6820b03ae0902013c0bb0b16007400a802705660eca05dc2b3030a0c940d1402386ae023c01140a38c1e082c26182768127129c358406186ae0182039c60f02bd01b62fc83d5125e168c1dd861f0c9a016c3a9894d00b2069c5c44047846a18fc115808f20ce08dc7e885fb20ee187c768803b20be37e46fe804700da400c10b8881110e222444591b50fea21044978de71e4e0a8404e828b08720ce483c836900b615440e1405b87aa1d643264047846a417c11b8fd10c7e08ac6fc8dfd008e005404e80a31e4e4ffc3488073093e140428980f506ae4e5403c4047846a417c11b8fd10c7e08ac6fc8dfd036212a4049824b02d20a8424280f11e4e1a440a8804503460f0c2da805b021a011c17082d90761024e11b8235095237e46fe843906721092036c63f046a08ac6fc8dfd01260a84036828b03be10e411840938c7e08d41158f2727fe1a440498073185256c2039c07300b60d52049c2351da200ec34895b104621f6c060405b812608d405d900300b63b4483b803b04ce292a05dc5af0b3e024c0568237046a08f43488ed120ee00ec30f80bb06721fc43ed9183018317eca4c8156817717ec31f957f049e222c49781ef17e61932049c08f019a057404982350546400a049c09300761b34056808f0bf6069411a868b0c46016c8888a4b110222244458263017646d449792d505824ffc11e90671bf637dc09f842b077625cc4188123018216bc1ab864d07ea57cc3c5852109f5030613f81af0182121c1a7415d811e033411a8ed0819b033477281bb110246d40da82a31d8d055e2548368828f436c00286b28283129c135413b8c2208540e886b0804b28cc2538024821b15a44df82ee81d741c47f98e9f03da3c2c80c406186aa023c07a8a64804b03d40ab402181ea0d52008c115004a00440ca802100c204ec3c983750219018603083f7028d018601080250022018432c810c80430094008802106de06543c9811901010086010829f0232068a012c153004301749ca8115010200441bb819505fa1b8c1cf802511a64c4c65b84a702b90046010801101024e540a940118322008404080eb2406051c28e812d06be065408a85430f220c7408487751f8a0504008819284eb0a6402e41938b2e168c3fc883501861a2c2a189a50c7e0bb2075c021032604ec075811482ab05c41b9827481d74e540aa812d09c60424174938d00c2250403a885b048e0432010c021022a03ac140819302aa138c16a81470a5216b449b914907ba2674030428186ae064410883110eea25844d283f907320ee441e883481d704540c89425004900261408008819303240044003800603aa098c1310011083e107800886b7000c2f34359a7c2002202fc00300bd0d5e00183ab001101ce004800300e50d560048003097103f600180fd00110d4e25f80088697000c1f2434980060f8a0abc00302ad0d0e001860284d7000c13543418006556219cc009000612ba197c7c500110cb6004800309490c4e25080088577002400182ba821f043c004430b800611b2183c00308d10bde3bf800885df000c7b442eda84200220cfc19f00110ba6001830a805b00b400442e38006) (q (ReplayFast.packedGroup 6 0x9e4057401d802200240ca802b272a16140b1801d1fb23f9c7f78fcb0c9e3fc41b083bb0cea187c0d4821b01522264212895311ca251c02d8755157e2cdc60883770dc50076008802b272a1f6c0d280d5019e007400a809110da154c0dc88811112222c2fe8841005a086482090432076010c03640d5801212244c8849714de3a6c1b0813929a1033e0f58201001200ac2c585e90372297c4408053236a17f4a7d9017200a124c7fe40478012004401580a3032a162c04086070c22184c2ef957b06c205ec9c280d5110217f407f821b019e011c2dc8ecf20d23f3c21980a9020e10dc52f410780a6019c5259000808f011c83940ff805641dc2dc906c81ab00ac06a85b920ca06ec7e740d5a0ce06ec7e840cf9c4e00aa057c1390375028e015858b005a0ea2040c02d00971f6c0af817b046217ac33f84ba805b0044004819506c207740d5927a805700ac3ed8312802f005c87f402b8fb60394015402180420d5c055402b802200241b0802b02f6012c1948081002200240b187db071a0e8486d832b00590206004804b06c2046a025c01100120d840bd81950056058c0d1804f1f7a06246d88f831b6a00841ab8235053a084406782e50719002e33c800a802f0024008819520e2058c87e8eed0152029c11c8ff3046a411485e83610cea25fc10f4009802200249ca8016801314f4008804b07c2035449381f513ba058c4da8009019a02ba025c011002f028c040827301fe058c0ad8967127625cc052863f002e0c9c00487c90af6012c49b40ff924e028e051815a81d3004476b845b216103564d88987002d02060408009002e0f8406a815b100612440e6853c81ab0204051c0110af60f840048017023226d44ae853c810300440048017124e1f24193808102b6039427189cd033e448c3a7893711de1ee48a480ef151612ca040c017064e06fc19c81bf002e14ec0408243065a26942ec8250810f0d5c25980608083259c008402781ca41c2004c00902b64e544da80170a76162c4d884e302f64e1429e845f01de009c3c8831108f605fc1f0836d0c2e03b405b8257039e0d440ac83f90506041a013c00902b6117c077853d0b1605ec9c2801709c600445029395136a0f841d180b705a22fa412b807510f60504489822113b9002605185a3002e0354043800929da2734891894110b6010407480ff0966039400b8211004e01d420e8355045e02b40a880d881ff168c072801700e6094407f40e981aa0b6a020c009002e021c10880a302f60104074823f0b1e177413640e98b46035400b800929da273404380a301ca3d6c87384cd220201cc33c867d21fe1ac415540098022021c06a80a30d16168c0bd83c7011e00244e6912305b624dc09d88ed024e2772004c08f0c22000c00b859123ea002471a8276810f03542d1817b01d2023ca50808681d300442d180d5002e53b44e682db079203941ab90e681ab05ec051868b01de0f8400885a312ce24ec4b9894110b624dc8a4853d002e08a412382af13ba01d431f80610a9a195c54589cc816b18fc05a40a38022035407485a312ce24ec4b9894110b6028c00b892707c2058c07682af20ea079431f806100ea07ac06c8267203903a600880a303a6249a06ac5a30146039205cc0112ae641aa05aca291321028e20d801780220aa42d1802b124e1194154853d01aa005c14f40318b4600c200bc2a90b46030c00884650552149ca4289370a7a03542bd801702e216744da8731009e3e6c6d78335011e028c48040178022119429e93950172005c29389690f121c6c00884650a7a568405a40b981720044232853d272a005c2bd948912724a8c49b91492b4200ac088809b138227dc18c82c48173004429e9395002e1194ad08111139a4e8405c80ef149102e60088597045a1d3c20340af816e03b44f2837f10f6056403a8973072a18fc052402186ae0082055c541011a017204dc01106fa27844b3409786ae28d41aa4087837e0d2407385d70c16184430a8c95048220d40db80e5019101de1aa81af20d901760e2808f086901563a788ee804f10d45e780272649012e8b2899500ed00c61ab804e802302bc0188010807f0c0c97d403180ba00fc084804b006208cc08a4031810e01540c3818d0062026a02ac05502a5021e02a81530afa327c074403f807e01540d1408184860cb411886072bf500c60578be31282216c49a80c7016e0de416e95a7182e065c018816f02da02ac0928bda80ab017408a858b015e012c0bd93850a76065402a8791062205fc23d861706da020407480b9016e0d440ac85e10bc601d41e081da81034e54040405581d24e5404080af2c5a0bf40c8404b821a00fc0d18055015e0d849ca81450afa0a441b8804a80ab02bc1b08055272a0554acc808680ab02bc02a9599012d01560578195063d00fe01f87db009e023c1ab80e500aa3eaa01fc0af007e128a086c0af007f09d41b0803e80ab06fc02a410780ea2992066c17106fe066203bc0e50f7100b6a02815e805700b469f87db005601dc083802902c6429484983611f26380470181bf019a094430382690cfa05ec0608d6f17a503363ed802b020e00a4851810700561f6c0148163214a06fc7eb819d0372222c4978889108204f40cd80cd2142023c84e895f0086082c02d90a8819b00ac3ed8029020e058c85281bf2142) (ReplayFast.packedGroup 6 0xa00bc009032a0de4447804f0b42005c2af8573001632543088277009a0d6c02f87ef14a6068a00bc00906f2013c005800f8b42005c00780be802f00540bc809f1ade0912007c013048a00cc51f813a8017004400081bf04860904002809d1fbe42ac76e90d3017e02a444f83ff110e052c4a14003801200040ca8f231e1e3ccc0018369040a233478f8f42800700047998f0f1caa0da401a92e88003002400887db02c600ac2cf800b01e600042c5802d02f6000c047906b1bde084a001c011001200b40bd802b0b16002c00080f30b3e058c3ed800320d637bc8328d5904a201cc2c2800f01760f245c980b706f2202401d400f80120004001800b01e603144078f228007004400581f5000603145c580090002002c01586490fc9000e0088009005a05ec015858b272a000400580f30b3e058c3ed84a7014616d42dc8f7d0526419c6fc83c91ab2094483981c3027a2e4c05b8379101201bc584400180120044001800b01e600ac0b180a3000200b422f80ef001e18fc00b813d003a02dc1bc8809017a00ec00290cc803b00445d184e317260f2402440178022002c0fa80030056007405d8b8a801f004400581f5000600ac007801d006e2e2c25980ba801f00240088163001603cc052897711fa003c4b7802d0056005c450803ba72a54c45864037801200440b1800b01e602944b8802b272a07d40018a33003a00dc05d84a701ea0814218403780122a6458f8b86803b0044004800b0056058c05b8379017a001406284a721a5000611c8235000600ac016845f003a00dc023803d03760004307803a807b08e411a800b0056167c3ed8dbb1f9603041428fef04be09847ef80051e1d00ee11a82390006007401b802d008e22042fe80010be6181c02280531f963fc47608feb043e00f401d40018022221c3fa88810bfa05ec015858b0b3e1f6c13b80011af2029c07e40458012000c11a8239003a1814445892f1102473c01b802d0056117c02393950b3e181c029804b092e4114821903f008a08040f585b720563ff41c9879f03fa188c81a864d204a016c000807880b71f6c106823114220b9a025c8810bfa012c10f40538022002c04880a7016229bc2a88eaa8097002400880430c0a002c079858302c6172c2e787c70cea07944b791650fc6012c14290f4808f0044015802d08be167c3ed8fd91dae381c81781bb0c0a010c05380c11102181c30785fd216e42ec10f803b8b96173c0254037800608d411c801d005600b422f803b008618142dc859f0fb606ec44080370bfa40cc76d8e0f012a030410f86070c1e172c2e790c10096432201dc02b0b7208e43ed859f1b7a030401d82851ff100ee11c82351f9a002c366826107e200147884037802200ac2dc8003046a08e400e802d110217f401b8441087e115410f8eca806f0024008802b0b72000c005823504720074016845f01e6160c01b8ecb00760d6201bc011110e1fd444085fd005616e40168239046a160c0b1803d014e00dc4b6896f12ee459442c8047043e03f42e385cb0b9e1f1c33a86070fc6012c142910680970044445892f1112210444391bb00b60f2409e8760808f004401585b9005a1f6c2cf858300023f346f28de10182069430286070c1e411c82587dd0aae011c1429048808f0024445892f1112210444083bb001606840d6892b00b61cf42068405081624944ff80e302e900de0048011014e00f4445892f1112210444085fd046a002c0159395000603cc0b181e5014a06840d6863f0bf2087c025860f2096016c0e5826500ce018c7ff82671e3900760048011005a002c079802b0b06058c01b85b91fd23b9400e903c806f0024008800b01e6160c0b18ee320763f9c00ec0a70ba622042fe821f087e19d4023845c800700ac2cf87db037e023c00e802d0b1605ec01b80530c22000c13b405380ba139a01dc90b11da216c4b780d704c2079201bc02b0b1600b401c82de803b00ac04786cb02e6039c0c2400b80120044005820f0056128c008800902c6002c07b820f0056167c03681bf0486090400e805d036210dc01d8e3d21fa023c2da85af21da117c3d2805300d2559c1c990db028e0d3c002803700ce092405e80dd203901a600881630406080453884c680bb0024008802b0b7216dc02e81631c5a16c403680f7041e167c3ed8243048206c421b80a1213e02041c990d3051e00140d980bd056e032c46d81130f4a040c0348317236e04c43a08a111919028600881630406080405a90f280bb0024008820f005606fc12081b1086e117c05081130f4a039c1a08085056a0172040c0110012083c0b180f700560ae484f83930366434a036c0110056058c77485b91de1012600881630056438c87685b91f51011e476896f03c90076008802b02c63fdc2dc8fec802f0044015914900922a2a005c7db0462002c040860f005618442c286070c2617cc2ef80a3008e08d400b85b9003a01b47fc8fe91f9a3fec33a861f077606a40578899109e251c3a8875518a501b6008802b0b0a17cc03688811112222c2fe8841125e02bc824904b207a187c021805b109e04f410e40af8012004405783611db6431c0538d60815f004410d8219014e3bca036c21703763b9200ec009002206547778ff504f2411c053832129a1005e00480110056065400b85b7003a43d48708feb207e))) (q (ReplayFast.packedGroup 6 0xcfc19e8557037625b444088a9027d016e002835500b500fe13989910c7e07b408293b92031009e002815706aa009a004c03f0011007e00f800880db1004004406b86a60022034c99d0011019e25e80088023559c0084063860a0042000c001051901864c6800880bf0e84004405d80020a1a02dd17b0021016623f801080ab56840084053a3fa0022028c4e90011013e1798010809b088c008404bac2e0022024c1e90021011e22d8010808b029c008403d8792004201dc455002100de22c8010806715ec008402d87260022014c3030011009617e8008804700041b4402182ce004200ec001163500661b88008802f0e7c004401385fe0022007c00118cd002e0008ba4800f004486d8ee108b6433a002c0110002001400184a701ea0394047800f0462004c11c823504f6001c05580a70152068c7cd8fab1f7236bc7b18f6f1f82116422a81e3110217f40058ba4801f000c25380e5000a005c0078fbc802f004400b808f08b6003c7d54017801e3af2009c009032a3e0c007c0210345001e05581a3000e01d403080291d79001e008800100120654007882901b62c4462d887310a1001600184a7068a108400280010012004431f8195096600a4171857b0b5624ec4b980a50d16116c36e87131f5607b40fc81a3202a3fa409a8d92800b000c25383450966001401480230a9a060475e400580120004008863f032a12cc01482e3075a3b44724857b26a20b0c17681ed03f2059c763882d1d85000e00280030512162c00380f10316159c0bc80bf0006001c0788567000a0a2404980e11466168400b806b072a18bc0df827a800f000c0028289146603d400380130032005e0018084800f00240018005051228cc07a81950b42005c2cb8025000e10c4102841f07f607fc6f781fb04760ee48c18050800f005c00282890006009499f80068033045c1a14005800603d42a08005011a10c2007c009000200440ca882917310016002800301ea02ac003c0030c160d040e78013002a03c408040058006164408581bf01e2325416f86b10ace0d7400782408007000c2cb80190b425464084920305be03c464a848b037e00141a485db0c2a001c15f4005837e000c00c85a102123254078848b01c2165c16f951908d60c9441b834d10f223ac1d9899703b23b54002850305f1000e00c8003002200049ca8b990af616ac49c801d1722493ca5684e30e9e0f1c0ea8ba0803b004400093951732042434f8aac8033000c14480172626006400e8ba280570a540bd823f02fe0bac07d83bd01a5007600485a304a60db41858297074100662d182c6802f00040018ba4801719d40de800b043d000e0df8002801700242ce817109d20cfcb1540038006002c00b811704b1005e001800b0c22325407880170936159c24c867903a2017c1a4850107fa00643b591a8802f002c007800280170904000801700160074201823f18cd00762b782c88017013c0058183000600e43fe8001002e319a005c009009e000c1e380170b42038464a80f1003a15840bd82cb06e6002c24d401d802200040788c95009e062c6b7858b0b2e316c62a95a10dce01546314003801206540019065003a08ec0048001032a3f3c82d8a450012004400081951d9e115422c867f1f9e010c0d28605077637b482d859d02e203440dd8f231102221c27891bb0242456443b80c7120224d419d87cb0f9a16ac826892b00b218743af906f0c1e1ce200ec2430007005c015802d046a00cc00181eb006d000e00b802b005a08d401d8033000612440b54003800208d40018369003a232481d8765202100ee004800106da0dcc20c8c66806f07b42a2849714de032c7498e7f066e0072019c02b005a08d48588fd91e66295c81781eb04b64012016c02d01d203da016c01128e6005c0168fe71e7e02cc77180a90196444446d8881040a07ac8da90e129f64042016c017005a00760008369119a23248cb85fd03760072016c00906e6124400890d308b63b72015c0090022013c00280ad032a1674015837302e213a48658e15215623ec43b845908aa116c48090d3067e08d481a402b8012013c0028017005642c47ec90ab06ee00b42448e8503da401402b8d7d037500b60048011009e001485583771fb242c4056819500ea080406c908f10a22154063886b2b42081400880430376221c43088c1061204d408e93cb034605b405d83c901f2489a015c0010012013c002801706d2233446491970bfa00740dd90cb00560e4c100909a805706ec7258e92803b3f9c7608011014e116c10c8fed046a3f2a00bc0090002013c0ca85a106f2223c00b801d005600b401980051fbe432c52290aa80670024000819520b641945228fce805b00241bc804f005a00140fc81f70ef500b600481951d9e0044004819520ca0eec01580b706f2029c05480b9046e40840d4802d10f6569c0cb816d024a20c444d821f0cda19d415d906d039210e2016c0110012065405c82372042419422d885712e6026403a84330c7e079c0a1825d200100ae0048011016e0de4027819502e22794ae6887b10ae25cc04c8075005610cc0689065017218fc0f3823708b6050c800825d204100ae0088009032a00143bd90cb0c7e116c052401d8012005c1bc80b71e72007400481951e4607e40fb8544802f002405b8379037e005c79c801d8922) (q (ReplayFast.packedGroup 5 0x42013c00f03563e2a011c45f001d008600580190052006a00ec00f02ae255200dc1ab18ca2e8c005800f023a05c4066804d000a349a00cc0010036003a00ac00f0b120002009c5a3001f002c0078013003201ac00a40198016003c00c8025192d00660058013001e0e0c0ab801711a6031c0298b39001603b400b88d3018e33fc5cd401580d22d42009c00d0346004a007c00d0346003c009c29f0001003e0068001034614441448357092206ac7d18da7018609bc04b831b010e019409782f1011600ba006c135001700340058a9e801b002c000800d272a480c5c6801900062e140078075011a01ec02c400f800200349ca9203171a00545a5801900062e1400989cf0212003c28881612ada0f12009c00d272a150c2a08b97007a0fbc009878b021d003e9ca800d002a273c0849125000204242cb814f0252003c16f4019a72a00344e78109011e0d5c046801d0256095400c401da72a0d5c2a0808d0212449200cc0010212165c1d9401580024e5400689cf0212165c00a83570a82089c0418089076500560008133272a003459c801900060082007c34d038e145a006c027021200049ca800f10f200cc2d5894110b6055c2cb800d00ea03640c5817902ee09341ab8003101d00369ca9519001e00340b285430a8206ac24883570186435a007c0330b56250446e815705f6005c1878382801b00042cb8505025a04ac0a7814d02920d1c1c188790a2e005405f83e7011e0952005c00b001e00740118027013630640008027021200343ba84911b9900360138041126a031c02880310a820034917403186ae00c4001805513f5009e099800080472b2400ec001001e002c0208935018e165c00e81a300d900760008041126a031c2cb89e505e9003e005801d0096003c0d7829b18ba03b405b835500ee031445d8f3880430a6c0d7849106aa4352007c2cf001e000a00ec00b1625003e1ab808d010d002e000800b10061024000400b8b464e541634005894e000a000c00f000a002c1ab8003018a00040728f4a8017001400e807d0042091c005402190a2031c033800a800b0084002805d035e031400087ec803b4e5400e402181ca00fc0118027000a0d540df8043203243f40108ff304e6552c4448845035e43fc0648389040603ac74f90a1004a00d402b807e808700fc0138005037e09041aa94eb03da032201fc023000a0d5430881d100ba43fa011c00506aa009c0df8ff3217a38cc717827321ce1814021805b0d1608d47769045008a00dc01d80731132233403c8881236a008c19f833d00de155c80c896d03d600fa03cd1111fe501ce0028355037e3fcc06f90e680df) (ReplayFast.packedGroup 4 0x10016001c0c7800900060bec0148025003200ac5a64003802a003c0058157000e000c1b6801702f6198c03e800511a624340048b8b1682203c024400980020054007800b000e09c4027817b00060db40ab8009002e234c33180c700fa31c400289fa80130bec1c68001031e00aa003c4910007003c0ab80110006001cabe801d005a0cc482982a5209e10542dc8f70800f003c0068a070002000c008815700120c54009925f21ae3e8c7108e231c4a023c2da90cf000e3b8402380370076163c11a8239008a089481c8fe500de0ab480791fb00e21f041dc40138356000a004c001001e004c001880306160004005800f1006000c004801f00350026000800f0016000c401801101de055c5d180290012009c08f830d16a1000e0078001140e0054008823f02f6104c20c8021053e11c411a85b90702000c01c8063060d0086000801d052e017a008c00f08be0044010801d061a0e0a010c015001e000450380110042008c3f98235047206140c580e10b7216dc0bc8177000607c40f982010665008e007800100160044010880305f6055c0d58017061a234c063805300461d3c00d852f00c22d42011c001192a20d2010c0110042000411a8225054e0c8a010c137000100460078157004600848299571004e428416b808f046a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41242 : (runProg 6 (evenMask 217) (s41242,get4 s41242 0) p41242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6627 := (m.poolC false [30, 63] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h70 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3301,(R Z7506 u40 40),(R u1 Z3 1)⟩,⟨(R u84 Z1032 84),(R (R (R Z4368 u22 22) u63 63) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1833,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6566 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3488,Z7708,(R u84 Z175 84)⟩,⟨(R u84 Z1240 84),(R (R Z4717 u63 63) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2020 u40 40),(R (R Z5679 u63 63) u127 127),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u113 Z2718 113),(R Z6838 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z489,Z3670,(R (R Z7842 u40 40) u64 64),Z489⟩,⟨Z1423,Z5040,Z1423,Z1423⟩,⟨(R u107 Z2228 107),(R (R Z5806 u63 63) u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2863 u40 40),(R Z7061 u16 16),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u78 Z698 78),Z3848,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1589,(R Z5290 u79 79),Z1589,Z1589⟩,⟨(R u45 Z2335 45),(R Z6096 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u90 Z2992 90),(R Z7341 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,(R Z7572 u40 40),(R u65 Z26 65)⟩,⟨Z1076,Z4521,Z1076,Z1076⟩,⟨Z1875,(R Z5537 u87 87),Z1875,Z1875⟩,⟨(R u49 Z2578 49),(R Z6625 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3540,(R (R Z7758 u40 40) u64 64),(R u65 Z237 65)⟩,⟨Z1306,(R (R Z4952 u22 22) u87 87),Z1306,Z1306⟩,⟨Z2076,Z5714,Z2076,Z2076⟩,⟨Z2762,(R Z6877 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u43 Z525 43),Z3713,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1451 90),(R (R Z5215 u22 22) u79 79),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2245 43),(R (R Z5842 u63 63) u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2879,Z7110,Z2879,Z2879⟩⟩,⟨⟨Z822,Z3878,Z822,Z822⟩,⟨Z1657,(R Z5310 u79 79),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6182,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3068,(R Z7374 u16 16),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,(R Z7620 u40 40),(R u1 Z44 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z4586 u63 63) u127 127),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u45 Z1899 45),(R Z5563 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2633,(R Z6713 u70 70),Z2633,Z2633⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3585,(R (R Z7790 u64 64) u94 94),(R (R Z348 u72 72) u79 79)⟩,⟨Z1360,(R Z4974 u87 87),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5746 u63 63) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2781,(R (R Z6940 u40 40) u70 70),Z2781,Z2781⟩⟩,⟨⟨(R Z588 u16 16),Z3764,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1477,(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127),Z1477,Z1477⟩,⟨(R u107 Z2277 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u113 Z2921 113),(R Z7157 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4119 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5447 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2485,Z6350,Z2485,Z2485⟩,⟨Z3104,(R (R Z7396 u16 16) u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,(R Z7661 u40 40),(R u1 Z104 1)⟩,⟨Z1164,(R (R Z4672 u63 63) u127 127),Z1164,Z1164⟩,⟨(R Z1967 u40 40),(R (R (R Z5583 u63 63) u87 87) u127 127),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u84 Z2670 84),(R (R Z6770 u16 16) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3632,(R Z7818 u40 40),(R u1 Z414 1)⟩,⟨Z1393,Z5009,Z1393,Z1393⟩,⟨Z2203,(R (R Z5773 u63 63) u127 127),Z2203,Z2203⟩,⟨(R Z2813 u63 63),(R (R Z7015 u64 64) u70 70),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,⟨Z1523,(R Z5270 u79 79),Z1523,Z1523⟩,⟨(R u109 Z2317 109),(R Z6036 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2970 u26 26),(R Z7303 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4321 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1774,(R Z5477 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R Z6445 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3178,Z7464,Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3305,(R Z7536 u94 94),(R u1 Z9 1)⟩,⟨(R u84 Z1036 84),(R (R (R Z4417 u63 63) u87 87) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1847,(R Z5521 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R Z6586 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3495,(R Z7732 u64 64),Z182⟩,⟨Z1254,(R (R Z4728 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2026,(R (R Z5692 u63 63) u127 127),Z2026,Z2026⟩,⟨(R u113 Z2726 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3675,(R Z7848 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5044,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2233 107),(R (R Z5816 u63 63) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2867,(R Z7065 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z3860,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5296 u79 79),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 Z2358 109),Z6112,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u43 Z3007 43),(R (R Z7353 u16 16) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,(R Z7587 u64 64),(R u65 Z30 65)⟩,⟨(R Z1089 u87 87),Z4532,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1879,(R Z5543 u87 87),Z1879,Z1879⟩,⟨(R u49 Z2591 49),(R Z6630 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3546,(R Z7768 u64 64),(R u8 Z260 8)⟩,⟨(R u90 Z1341 90),(R Z4958 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2081,Z5723,Z2081,Z2081⟩,⟨Z2769,(R (R Z6892 u70 70) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z542 107),Z3719,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1455 90),(R (R Z5219 u22 22) u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2249 43),(R (R Z5852 u63 63) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2883,(R Z7122 u40 40),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4062 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1661,(R (R Z5420 u22 22) u87 87),Z1661,Z1661⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6270 u16 16) u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3077 u64 64),(R Z7379 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R Z7631 u64 64),(R u65 Z65 65)⟩,⟨Z1151,Z4604,Z1151,Z1151⟩,⟨(R u109 Z1925 109),(R Z5569 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2650 u20 20),(R (R Z6730 u64 64) u70 70),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3598,(R (R Z7796 u64 64) u94 94),(R (R Z352 u79 79) u87 87)⟩,⟨Z1369,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5751 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2785,(R (R Z6965 u40 40) u70 70),Z2785,Z2785⟩⟩,⟨⟨Z592,Z3771,Z592,Z592⟩,⟨Z1492,(R Z5252 u79 79),Z1492,Z1492⟩,⟨(R u45 Z2300 45),(R (R Z5872 u63 63) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2934 113),(R Z7161 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4220 u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1742,(R Z5452 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2492 49),Z6402,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 Z3115 45),Z7412,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R Z7673 u40 40),(R u65 Z118 65)⟩,⟨Z1168,Z4688,Z1168,Z1168⟩,⟨Z1980,Z5653,Z1980,Z1980⟩,⟨(R u84 Z2674 84),(R Z6777 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3639,Z7825,(R u65 Z440 65)⟩,⟨Z1400,Z5014,Z1400,Z1400⟩,⟨(R u43 Z2212 43),Z5779,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7023 u40 40) u70 70),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z617,Z3824,Z617,Z617⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5274 u79 79),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2322 109),(R Z6050 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2976 90),(R Z7317 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4328 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1781,(R Z5485 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z6456,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),(R Z7473 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3309,(R Z7546 u40 40),(R u1 Z18 1)⟩,⟨(R u84 Z1040 84),Z4484,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1859 u40 40),(R Z5526 u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2554 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3501,(R Z7737 u94 94),Z194⟩,⟨(R Z1279 u26 26),(R (R Z4922 u22 22) u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2035,(R (R Z5697 u63 63) u127 127),Z2035,Z2035⟩,⟨Z2742,(R Z6862 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u90 Z501 90),Z3683,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1443 90),Z5049,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2237 107),Z5828,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2871,(R Z7081 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z746 u16 16),Z3864,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,(R Z5301 u79 79),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6132,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u107 Z3035 107),(R Z7360 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,(R Z7601 u94 94),(R u1 Z36 1)⟩,⟨(R Z1094 u87 87),(R (R Z4552 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1885,(R Z5547 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R (R Z6670 u40 40) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3557,(R (R Z7776 u40 40) u94 94),(R u8 Z303 8)⟩,⟨(R u90 Z1348 90),(R Z4962 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2089,Z5730,Z2089,Z2089⟩,⟨Z2773,(R (R Z6918 u16 16) u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z558 107),Z3735,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1467,(R (R Z5226 u79 79) u87 87),Z1467,Z1467⟩,⟨(R u107 Z2269 107),(R (R Z5859 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2888,(R Z7136 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4088,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1671,(R (R Z5424 u22 22) u87 87),Z1671,Z1671⟩,⟨Z2477,(R (R Z6290 u16 16) u64 64),Z2477,Z2477⟩,⟨Z3089,(R (R Z7385 u16 16) u40 40),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3392,Z7644,(R Z87 u70 70)⟩,⟨Z1155,(R (R Z4618 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1943,(R Z5573 u87 87),Z1943,Z1943⟩,⟨(R u84 Z2661 84),(R Z6739 u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z365 8),Z3613,(R Z7803 u40 40),(R u8 Z365 8)⟩,⟨Z1384,Z4997,Z1384,Z1384⟩,⟨Z2177,(R (R Z5760 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2791,(R (R Z6981 u64 64) u70 70),Z2791,Z2791⟩⟩,⟨⟨Z602,Z3794,Z602,Z602⟩,⟨Z1507,(R (R (R Z5257 u63 63) u79 79) u127 127),Z1507,Z1507⟩,⟨(R u45 Z2309 45),Z5978,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2947,(R Z7169 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R Z958 u20 20),(R Z4236 u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1749,(R Z5458 u22 22),Z1749,Z1749⟩,⟨(R u49 Z2501 49),Z6418,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R u109 Z3139 109),(R Z7433 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3439,(R (R Z7677 u40 40) u64 64),(R u65 Z128 65)⟩,⟨Z1173,Z4700,Z1173,Z1173⟩,⟨Z1990,Z5661,Z1990,Z1990⟩,⟨(R u49 Z2687 49),Z6799,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z463,Z3649,(R Z7832 u64 64),Z463⟩,⟨Z1407,Z5023,Z1407,Z1407⟩,⟨(R u43 Z2217 43),(R (R Z5785 u63 63) u127 127),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7033 u64 64) u70 70),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z634 45),Z3828,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1574,(R Z5280 u79 79),Z1574,Z1574⟩,⟨(R u109 Z2326 109),(R (R Z6068 u70 70) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2983,(R Z7332 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4355 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u43 Z1793 43),(R Z5494 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2521 113),(R Z6472 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3189,(R Z7477 u40 40),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3313 u127 127),(R (R Z7556 u40 40) u64 64),(R u65 Z22 65)⟩,⟨(R Z1063 u22 22),Z4508,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1866,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6610,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3521,(R Z7747 u64 64),(R u1 Z207 1)⟩,⟨(R u90 Z1286 90),(R Z4930 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2044,(R (R Z5704 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2755,(R Z6870 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R u90 Z505 90),Z3707,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u84 Z1447 84),(R (R Z5055 u63 63) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2241 107),Z5833,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2875,Z7099,Z2875,Z2875⟩⟩,⟨⟨Z750,Z3874,Z750,Z750⟩,⟨Z1636,(R Z5305 u79 79),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6152,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3052,(R (R Z7366 u16 16) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3333,(R Z7611 u64 64),(R u1 Z40 1)⟩,⟨Z1134,Z4572,Z1134,Z1134⟩,⟨Z1889,(R Z5556 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2616 113),Z6690,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3575,(R (R Z7783 u40 40) u94 94),(R u8 Z309 8)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4969 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2099 u72 72),(R (R Z5737 u63 63) u127 127),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2777,(R (R (R Z6926 u16 16) u40 40) u70 70),Z2777,Z2777⟩⟩,⟨⟨Z573,Z3760,Z573,Z573⟩,⟨Z1472,(R (R Z5230 u79 79) u87 87),Z1472,Z1472⟩,⟨(R u107 Z2273 107),Z5863,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2892,(R Z7146 u40 40),Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4112,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R Z1677 u94 94),(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2481,Z6304,Z2481,Z2481⟩,⟨Z3100,(R (R Z7391 u16 16) u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3397,(R Z7652 u94 94),(R u1 Z92 1)⟩,⟨Z1159,Z4640,Z1159,Z1159⟩,⟨Z1961,(R Z5578 u87 87),Z1961,Z1961⟩,⟨Z2665,(R Z6758 u40 40),Z2665,Z2665⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3617,(R Z7811 u64 64),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1389,Z5003,Z1389,Z1389⟩,⟨Z2193,Z5765,Z2193,Z2193⟩,⟨(R Z2809 u63 63),(R (R Z7005 u70 70) u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z606,Z3800,Z606,Z606⟩,⟨(R Z1515 u94 94),(R Z5263 u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2313 109),(R Z6007 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2958,(R (R Z7264 u64 64) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4249 u63 63) u79 79) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1768,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z6430,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3153 u127 127),(R (R Z7455 u40 40) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3463,(R Z7687 u64 64),(R u8 Z152 8)⟩,⟨(R u8 Z1211 8),(R (R Z4707 u63 63) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1994 u70 70),Z5666,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2708 113),(R Z6820 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3654,(R (R Z7836 u40 40) u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1411,Z5034,Z1411,Z1411⟩,⟨(R u43 Z2224 43),Z5794,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2847,(R Z7054 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3832,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1580,(R Z5285 u79 79),Z1580,Z1580⟩,⟨(R u45 Z2330 45),(R (R Z6078 u40 40) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u90 Z2988 90),(R Z7336 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4360 u22 22),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u107 Z1818 107),(R (R (R Z5498 u22 22) u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z6490 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3207 u94 94),(R Z7487 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3302,(R Z7511 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z1033 84),(R Z4378 u87 87),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1837,(R (R (R Z5505 u22 22) u63 63) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z6568 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z3489,(R Z7711 u64 64),Z176⟩,⟨Z1242,(R (R Z4718 u63 63) u127 127),Z1242,Z1242⟩,⟨(R Z2021 u40 40),Z5682,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6842 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3671,Z7843,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1432,(R (R Z5041 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u107 Z2229 107),(R (R Z5810 u63 63) u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7062 u16 16) u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z710 78),Z3854,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1599,(R (R (R Z5291 u63 63) u79 79) u127 127),Z1599,Z1599⟩,⟨(R u45 Z2337 45),(R (R Z6098 u64 64) u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2993,(R (R Z7342 u16 16) u64 64),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3318,(R Z7577 u64 64),(R u65 Z27 65)⟩,⟨Z1077,Z4522,Z1077,Z1077⟩,⟨Z1876,(R Z5539 u87 87),Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R Z6626 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3542,(R Z7762 u64 64),(R u65 Z239 65)⟩,⟨(R u90 Z1335 90),(R Z4954 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2077,Z5715,Z2077,Z2077⟩,⟨Z2763,(R Z6880 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u43 Z528 43),Z3715,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u90 Z1452 90),(R (R Z5216 u22 22) u79 79),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2246 43),(R (R Z5846 u63 63) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2880,(R Z7112 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z3879,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1658,(R (R (R Z5311 u63 63) u79 79) u127 127),Z1658,Z1658⟩,⟨Z2435,(R Z6242 u16 16),Z2435,Z2435⟩,⟨(R Z3073 u64 64),(R (R Z7376 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R Z7621 u40 40),(R u1 Z45 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z4588 u63 63) u127 127),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1913,(R Z5564 u87 87),Z1913,Z1913⟩,⟨Z2639,(R (R Z6715 u16 16) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3587,(R Z7791 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,(R Z4975 u87 87),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5747,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2782,(R (R Z6945 u64 64) u70 70),Z2782,Z2782⟩⟩,⟨⟨Z589,Z3765,Z589,Z589⟩,⟨Z1489,(R Z5247 u79 79),Z1489,Z1489⟩,⟨(R u107 Z2278 107),Z5869,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u113 Z2924 113),(R Z7158 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R Z4120 u63 63) u127 127),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5448 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2486,Z6356,Z2486,Z2486⟩,⟨Z3105,(R (R Z7397 u16 16) u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3418,(R Z7666 u64 64),(R u65 Z115 65)⟩,⟨Z1165,Z4676,Z1165,Z1165⟩,⟨Z1970,(R Z5584 u87 87),Z1970,Z1970⟩,⟨Z2671,(R Z6771 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z417 1),Z3633,(R Z7819 u40 40),(R u1 Z417 1)⟩,⟨Z1397,Z5010,Z1397,Z1397⟩,⟨Z2204,Z5776,Z2204,Z2204⟩,⟨Z2816,(R (R Z7016 u40 40) u70 70),Z2816,Z2816⟩⟩,⟨⟨Z614,Z3817,Z614,Z614⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5271 u79 79),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2319 109),(R (R Z6040 u16 16) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2971 u26 26),(R (R Z7306 u16 16) u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4322 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1778,(R Z5479 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z6446 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3179 u64 64),Z7465,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3306,(R (R Z7538 u64 64) u94 94),(R u1 Z11 1)⟩,⟨(R u84 Z1037 84),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1851,(R Z5522 u87 87),Z1851,Z1851⟩,⟨(R u113 Z2551 113),(R Z6588 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3496,(R Z7733 u94 94),(R u84 Z183 84)⟩,⟨(R Z1275 u26 26),(R (R Z4729 u63 63) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2029,Z5693,Z2029,Z2029⟩,⟨Z2734,Z6856,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z498 78),Z3679,(R Z7850 u64 64),(R u78 Z498 78)⟩,⟨(R u90 Z1440 90),Z5045,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2234 107),(R (R Z5822 u63 63) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2868,(R Z7066 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z3861,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z5297 u63 63) u79 79) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6116,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u43 Z3009 43),(R Z7354 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,(R Z7591 u40 40),(R u65 Z31 65)⟩,⟨(R Z1090 u87 87),Z4540,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1881,(R Z5544 u87 87),Z1881,Z1881⟩,⟨(R u113 Z2602 113),(R Z6632 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3547,(R (R Z7770 u40 40) u94 94),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1342 90),(R Z4959 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2083,(R (R Z5724 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2770,(R (R Z6895 u40 40) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z547 107),Z3721,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u84 Z1457 84),(R (R (R (R Z5221 u22 22) u63 63) u79 79) u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2250 43),Z5854,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2884,(R Z7127 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4064 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1668,(R (R Z5421 u22 22) u87 87),Z1668,Z1668⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6272 u16 16) u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3078 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R Z7632 u64 64),(R u65 Z69 65)⟩,⟨Z1152,Z4608,Z1152,Z1152⟩,⟨(R u109 Z1930 109),(R Z5570 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2651 u20 20),(R Z6732 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z354 8),Z3599,(R Z7797 u40 40),(R u8 Z354 8)⟩,⟨Z1381,Z4991,Z1381,Z1381⟩,⟨Z2155,(R (R Z5752 u63 63) u127 127),Z2155,Z2155⟩,⟨Z2786,(R (R Z6970 u64 64) u70 70),Z2786,Z2786⟩⟩,⟨⟨Z593,Z3773,Z593,Z593⟩,⟨Z1503,(R Z5253 u79 79),Z1503,Z1503⟩,⟨(R u45 Z2301 45),Z5903,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2937 113),(R (R Z7162 u40 40) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z936,(R Z4224 u79 79),Z936,Z936⟩,⟨Z1745,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1745,Z1745⟩,⟨(R u49 Z2495 49),Z6406,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3124 45),(R Z7417 u40 40),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R Z7674 u40 40),(R u65 Z125 65)⟩,⟨Z1169,(R (R Z4690 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1981,Z5655,Z1981,Z1981⟩,⟨Z2675,(R (R Z6778 u16 16) u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z446 65),Z3641,(R Z7826 u64 64),(R u65 Z446 65)⟩,⟨Z1401,Z5015,Z1401,Z1401⟩,⟨(R u43 Z2213 43),Z5780,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2836 u87 87),(R (R Z7024 u40 40) u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z618,Z3825,Z618,Z618⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5275 u79 79),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2323 109),(R Z6052 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2978,(R Z7318 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4332 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1782,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z6464,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3184 u64 64),(R Z7474 u40 40),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3310,Z7548,(R u65 Z19 65)⟩,⟨(R u84 Z1041 84),Z4492,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1862 u40 40),(R Z5527 u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2555 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R (R Z7740 u64 64) u94 94),(R u1 Z195 1)⟩,⟨(R u90 Z1281 90),(R (R Z4923 u79 79) u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2038,Z5699,Z2038,Z2038⟩,⟨Z2745,(R Z6863 u40 40),Z2745,Z2745⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3684,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u84 Z1444 84),(R (R Z5050 u63 63) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2238 107),Z5830,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2872,Z7087,Z2872,Z2872⟩⟩,⟨⟨(R Z747 u16 16),Z3866,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1626,(R (R (R Z5302 u63 63) u79 79) u127 127),Z1626,Z1626⟩,⟨(R u109 Z2363 109),Z6140,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u107 Z3041 107),(R (R Z7361 u16 16) u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R (R Z7604 u64 64) u94 94),(R u1 Z37 1)⟩,⟨Z1122,Z4556,Z1122,Z1122⟩,⟨Z1886,(R Z5548 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R (R Z6671 u40 40) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3559,(R Z7778 u94 94),(R u8 Z305 8)⟩,⟨(R u90 Z1349 90),(R Z4963 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2092,(R (R Z5731 u63 63) u127 127),Z2092,Z2092⟩,⟨Z2774,(R (R Z6920 u16 16) u70 70),Z2774,Z2774⟩⟩,⟨⟨(R Z559 u79 79),Z3756,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1468,(R (R Z5227 u79 79) u87 87),Z1468,Z1468⟩,⟨(R u107 Z2270 107),Z5860,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2889,(R (R Z7139 u40 40) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4092,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1672 u94 94),(R (R Z5425 u22 22) u87 87),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2478,(R (R Z6291 u16 16) u64 64),Z2478,Z2478⟩,⟨Z3091,(R (R Z7386 u16 16) u40 40),Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z88,Z3393,(R Z7646 u40 40),Z88⟩,⟨Z1156,(R (R Z4620 u63 63) u127 127),Z1156,Z1156⟩,⟨Z1949,(R Z5574 u87 87),Z1949,Z1949⟩,⟨Z2662,Z6741,Z2662,Z2662⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3614,(R Z7804 u40 40),(R (R u8 Z374 8) u16 16)⟩,⟨Z1385,Z4998,Z1385,Z1385⟩,⟨Z2178,Z5761,Z2178,Z2178⟩,⟨Z2794,(R (R Z6991 u64 64) u70 70),Z2794,Z2794⟩⟩,⟨⟨Z603,Z3795,Z603,Z603⟩,⟨Z1510,(R Z5258 u79 79),Z1510,Z1510⟩,⟨(R u45 Z2310 45),Z6000,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2949,(R Z7171 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z959 u20 20),(R Z4244 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1754,(R Z5459 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2502 49),Z6420,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u109 Z3141 109),(R Z7443 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z139,Z3441,(R Z7681 u64 64),Z139⟩,⟨Z1201,Z4704,Z1201,Z1201⟩,⟨(R Z1991 u70 70),(R (R Z5662 u63 63) u127 127),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u49 Z2688 49),(R Z6800 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,Z3651,(R Z7833 u40 40),Z474⟩,⟨Z1408,(R (R Z5028 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u43 Z2218 43),(R (R Z5787 u63 63) u127 127),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2840,(R (R Z7035 u64 64) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u45 Z638 45),Z3829,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1575,(R Z5282 u79 79),Z1575,Z1575⟩,⟨(R u109 Z2327 109),(R Z6070 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2984,(R Z7333 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4357 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z1801 43),(R Z5495 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,Z6478,Z2522,Z2522⟩,⟨Z3195,(R (R Z7478 u40 40) u64 64),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3314 u127 127),(R Z7560 u64 64),(R u65 Z23 65)⟩,⟨(R Z1064 u22 22),(R (R Z4509 u63 63) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1867,(R Z5532 u87 87),Z1867,Z1867⟩,⟨Z2574,Z6614,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z231 65),Z3524,(R Z7748 u40 40),(R u65 Z231 65)⟩,⟨(R u90 Z1287 90),(R Z4932 u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2046,(R (R Z5706 u63 63) u127 127),Z2046,Z2046⟩,⟨(R Z2756 u22 22),(R Z6871 u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z512,Z3708,Z512,Z512⟩,⟨(R u84 Z1448 84),(R (R Z5056 u63 63) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2242,(R (R Z5834 u63 63) u127 127),Z2242,Z2242⟩,⟨Z2876,(R Z7101 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z815 78),Z3875,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5306 u63 63) u79 79) u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6160,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3056,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,(R Z7612 u40 40),(R u1 Z41 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4576,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1890,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z6697 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3578,(R (R Z7785 u40 40) u94 94),(R u8 Z310 8)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4971 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2100 u72 72),Z5740,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2778,(R (R Z6929 u16 16) u70 70),Z2778,Z2778⟩⟩,⟨⟨Z579,Z3761,Z579,Z579⟩,⟨Z1473,(R (R Z5231 u79 79) u87 87),Z1473,Z1473⟩,⟨(R u107 Z2274 107),(R (R Z5865 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2893,Z7149,Z2893,Z2893⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4116,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5443 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2482,(R Z6326 u40 40),Z2482,Z2482⟩,⟨Z3101,(R Z7393 u16 16),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R (R Z7654 u40 40) u94 94),(R u1 Z100 1)⟩,⟨Z1160,Z4644,Z1160,Z1160⟩,⟨Z1962,(R Z5579 u87 87),Z1962,Z1962⟩,⟨(R u84 Z2667 84),(R Z6764 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3618,(R Z7814 u64 64),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1390,Z5005,Z1390,Z1390⟩,⟨Z2195,Z5766,Z2195,Z2195⟩,⟨Z2810,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2810,Z2810⟩⟩,⟨⟨Z608,Z3810,Z608,Z608⟩,⟨(R Z1516 u94 94),(R Z5265 u79 79),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2314 109),(R Z6008 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2960,(R (R Z7282 u40 40) u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u84 Z971 84),(R (R (R Z4250 u63 63) u79 79) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1769,(R Z5469 u22 22),Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R Z7457 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z156,Z3464,(R Z7701 u94 94),Z156⟩,⟨(R u8 Z1221 8),(R (R Z4708 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z1995 u70 70),Z5670,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2712 113),(R Z6823 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3656,(R Z7837 u40 40),(R (R Z485 u14 14) u26 26)⟩,⟨Z1413,(R (R Z5035 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R (R Z5795 u63 63) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2853,(R Z7056 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3842,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1583,(R Z5287 u79 79),Z1583,Z1583⟩,⟨(R u45 Z2331 45),(R (R Z6080 u40 40) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2989,(R (R Z7337 u16 16) u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z4365 u22 22) u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u107 Z1819 107),(R Z5499 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z6491 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3208 u94 94),(R Z7488 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3303,(R (R Z7533 u40 40) u94 94),(R u1 Z5 1)⟩,⟨(R u84 Z1034 84),(R Z4382 u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1840,(R (R (R Z5507 u22 22) u63 63) u127 127),Z1840,Z1840⟩,⟨(R u49 Z2532 49),(R Z6570 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3491,(R Z7717 u64 64),(R u84 Z177 84)⟩,⟨(R u84 Z1245 84),(R (R Z4720 u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2023,Z5685,Z2023,Z2023⟩,⟨(R u113 Z2720 113),(R (R Z6850 u40 40) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3672,(R Z7845 u64 64),(R u78 Z492 78)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5042,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2230 107),(R (R Z5813 u63 63) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7063 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z3858,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5293 u79 79),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2356 109),(R (R Z6100 u64 64) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2999,(R (R Z7347 u16 16) u40 40),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3319,(R Z7582 u40 40),(R u65 Z28 65)⟩,⟨Z1078,Z4523,Z1078,Z1078⟩,⟨Z1877,(R Z5540 u87 87),Z1877,Z1877⟩,⟨(R u49 Z2587 49),(R Z6627 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3543,(R Z7765 u64 64),(R Z244 u70 70)⟩,⟨(R u90 Z1336 90),(R Z4955 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2078,(R (R Z5716 u63 63) u127 127),Z2078,Z2078⟩,⟨Z2764,(R Z6883 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u43 Z530 43),Z3716,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z5217 u22 22) u79 79),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2247 43),(R (R Z5849 u63 63) u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2881,Z7115,Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3881,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,(R (R (R Z5312 u63 63) u79 79) u127 127),Z1659,Z1659⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6248 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3074 u64 64),(R (R Z7377 u16 16) u40 40),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R (R Z7622 u40 40) u64 64),(R u65 Z63 65)⟩,⟨Z1149,Z4592,Z1149,Z1149⟩,⟨(R u109 Z1918 109),(R (R (R Z5565 u63 63) u87 87) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2640,(R (R Z6722 u70 70) u94 94),Z2640,Z2640⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3589,(R (R Z7793 u64 64) u94 94),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1365,(R Z4976 u87 87),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5749 u63 63) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2783,(R (R Z6953 u40 40) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R Z590 u16 16),Z3767,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1490,(R Z5248 u79 79),Z1490,Z1490⟩,⟨Z2294,(R (R Z5870 u63 63) u127 127),Z2294,Z2294⟩,⟨(R u113 Z2928 113),(R Z7159 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z4210 u79 79),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5450 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),Z6372,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3111 45),Z7398,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3420,(R Z7667 u40 40),(R u65 Z116 65)⟩,⟨Z1166,Z4680,Z1166,Z1166⟩,⟨Z1972,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1972,Z1972⟩,⟨(R u84 Z2672 84),(R (R Z6773 u16 16) u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3635,(R Z7820 u40 40),(R u65 Z434 65)⟩,⟨Z1398,(R (R Z5011 u63 63) u127 127),Z1398,Z1398⟩,⟨Z2205,Z5777,Z2205,Z2205⟩,⟨Z2819,(R (R Z7021 u64 64) u70 70),Z2819,Z2819⟩⟩,⟨⟨Z615,Z3818,Z615,Z615⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5272 u79 79),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2320 109),(R Z6044 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2972 u26 26),(R Z7308 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4323 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1779,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z6447 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3180 u64 64),(R Z7467 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3307,(R Z7540 u40 40),(R u1 Z12 1)⟩,⟨(R u84 Z1038 84),Z4481,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1853,(R Z5524 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3498,(R Z7734 u94 94),(R u84 Z187 84)⟩,⟨(R Z1276 u26 26),(R (R Z4731 u63 63) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2032,Z5694,Z2032,Z2032⟩,⟨Z2736,(R Z6857 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u90 Z499 90),Z3680,(R Z7851 u64 64),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R Z5046 u63 63) u127 127),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2235 107),Z5823,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2869,(R (R Z7067 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z3862,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5298 u79 79),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2360 109),Z6118,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3028 107),(R (R Z7356 u16 16) u40 40),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨(R Z1091 u87 87),(R (R Z4549 u63 63) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1882,(R Z5545 u87 87),Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R Z6658 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3553,(R Z7772 u94 94),Z300⟩,⟨(R u90 Z1343 90),(R Z4960 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2086,Z5725,Z2086,Z2086⟩,⟨Z2771,(R (R Z6900 u64 64) u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z548 107),Z3724,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u84 Z1459 84),(R (R Z5223 u79 79) u87 87),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2251 43),(R (R Z5856 u63 63) u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2885,Z7129,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4076,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1669,(R (R Z5422 u22 22) u87 87),Z1669,Z1669⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6284 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3079,(R (R Z7383 u16 16) u40 40),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R Z7637 u40 40),(R u65 Z70 65)⟩,⟨Z1153,Z4612,Z1153,Z1153⟩,⟨(R u109 Z1931 109),(R (R (R Z5571 u63 63) u87 87) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2652 u20 20),Z6733,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u8 Z356 8),Z3601,Z7799,(R u8 Z356 8)⟩,⟨Z1382,Z4995,Z1382,Z1382⟩,⟨Z2175,Z5757,Z2175,Z2175⟩,⟨Z2787,(R (R Z6973 u70 70) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z596,Z3774,Z596,Z596⟩,⟨Z1505,(R Z5255 u79 79),Z1505,Z1505⟩,⟨(R u45 Z2306 45),(R Z5956 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2942,Z7165,Z2942,Z2942⟩⟩,⟨⟨Z954,(R Z4232 u79 79),Z954,Z954⟩,⟨Z1746,(R Z5454 u22 22),Z1746,Z1746⟩,⟨(R u49 Z2496 49),Z6410,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3125 45),(R Z7422 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,(R Z7675 u40 40),(R u65 Z126 65)⟩,⟨Z1171,(R (R Z4692 u63 63) u127 127),Z1171,Z1171⟩,⟨Z1983,Z5657,Z1983,Z1983⟩,⟨Z2681,(R Z6787 u40 40),Z2681,Z2681⟩⟩,⟨⟨Z455,Z3642,(R Z7829 u64 64),Z455⟩,⟨Z1403,Z5018,Z1403,Z1403⟩,⟨(R u43 Z2214 43),(R (R Z5782 u63 63) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R (R Z7026 u40 40) u64 64) u70 70),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z631 45),Z3826,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1572,(R (R (R Z5276 u63 63) u79 79) u127 127),Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R Z6056 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u90 Z2979 90),(R (R Z7326 u16 16) u40 40),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4340 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1784,(R Z5491 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z6469 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3185,(R Z7475 u40 40),Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3311 u127 127),(R Z7551 u64 64),(R u65 Z20 65)⟩,⟨Z1042,Z4505,Z1042,Z1042⟩,⟨(R Z1863 u40 40),(R Z5529 u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2556 113),(R Z6605 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,Z7741,(R u1 Z200 1)⟩,⟨(R u90 Z1283 90),(R Z4926 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2041,Z5700,Z2041,Z2041⟩,⟨Z2746,(R Z6868 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u78 Z503 78),Z3686,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1445,(R (R Z5053 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u107 Z2239 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2873,(R Z7089 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R Z748 u16 16),Z3868,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1627,(R Z5303 u79 79),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6146 u40 40),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u107 Z3045 107),(R (R Z7362 u16 16) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R Z7606 u40 40),(R u1 Z38 1)⟩,⟨Z1125,Z4560,Z1125,Z1125⟩,⟨Z1887,(R Z5549 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R (R Z6672 u40 40) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3561,(R (R Z7781 u64 64) u94 94),(R u8 Z306 8)⟩,⟨(R u90 Z1353 90),(R (R (R Z4965 u22 22) u63 63) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2097 u72 72),Z5732,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2775,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2775,Z2775⟩⟩,⟨⟨Z565,Z3758,Z565,Z565⟩,⟨Z1470,(R (R Z5228 u79 79) u87 87),Z1470,Z1470⟩,⟨(R u107 Z2271 107),(R (R Z5861 u63 63) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2890,(R Z7141 u94 94),Z2890,Z2890⟩⟩,⟨⟨Z883,Z4100,Z883,Z883⟩,⟨(R Z1673 u94 94),(R (R Z5427 u22 22) u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2479,(R (R Z6292 u16 16) u64 64),Z2479,Z2479⟩,⟨Z3096,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3394,Z7648,(R u1 Z89 1)⟩,⟨Z1157,Z4628,Z1157,Z1157⟩,⟨Z1950,(R Z5575 u87 87),Z1950,Z1950⟩,⟨(R u84 Z2663 84),(R Z6742 u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3615,(R Z7805 u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1387,Z5000,Z1387,Z1387⟩,⟨Z2179,Z5763,Z2179,Z2179⟩,⟨Z2797,(R (R Z7000 u64 64) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z604,Z3797,Z604,Z604⟩,⟨(R Z1513 u94 94),(R Z5260 u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2311 45),(R Z6005 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2952,(R Z7172 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R Z960 u20 20),(R Z4246 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1755,(R Z5460 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z6422,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3150 109),(R Z7447 u40 40),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R Z7684 u64 64),Z141⟩,⟨(R u8 Z1209 8),(R (R Z4705 u63 63) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1992 u70 70),Z5664,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2694 49),(R Z6812 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3652,(R Z7834 u40 40),(R (R Z480 u14 14) u26 26)⟩,⟨Z1409,Z5029,Z1409,Z1409⟩,⟨(R u43 Z2222 43),(R (R Z5788 u63 63) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2841,(R (R Z7036 u64 64) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z639 u14 14),Z3830,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1577,(R Z5283 u79 79),Z1577,Z1577⟩,⟨(R u109 Z2328 109),(R Z6072 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u90 Z2985 90),(R (R Z7334 u16 16) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4358 u22 22),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1807,(R Z5496 u22 22),Z1807,Z1807⟩,⟨(R u49 Z2523 49),Z6484,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3198,(R Z7482 u64 64),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3315 u127 127),(R Z7563 u64 64),(R u65 Z24 65)⟩,⟨(R Z1065 u22 22),(R (R Z4512 u63 63) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1870,(R Z5534 u87 87),Z1870,Z1870⟩,⟨Z2575,Z6618,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3525,(R Z7753 u64 64),(R u65 Z232 65)⟩,⟨Z1293,(R Z4935 u79 79),Z1293,Z1293⟩,⟨Z2047,(R (R Z5707 u63 63) u127 127),Z2047,Z2047⟩,⟨(R Z2757 u22 22),(R Z6872 u40 40),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u43 Z519 43),Z3710,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1449,(R (R Z5210 u22 22) u79 79),Z1449,Z1449⟩,⟨(R u43 Z2243 43),(R (R Z5836 u63 63) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2877,(R Z7106 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z816 78),Z3876,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5308 u79 79),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6166 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3061,(R (R Z7371 u16 16) u40 40),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R Z7617 u64 64),(R u1 Z42 1)⟩,⟨(R Z1143 u94 94),Z4580,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 Z1892 45),(R Z5559 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z6698 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z320,Z3581,(R (R (R Z7786 u40 40) u64 64) u94 94),Z320⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4972 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2101 u72 72),Z5741,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2779,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z586 u16 16),Z3762,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1474,(R (R Z5232 u79 79) u87 87),Z1474,Z1474⟩,⟨(R u107 Z2275 107),Z5866,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u49 Z2895 49),(R Z7151 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4117 u63 63) u127 127),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5445 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2483,(R Z6346 u64 64),Z2483,Z2483⟩,⟨Z3102,(R (R Z7394 u16 16) u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R Z7656 u94 94),(R u1 Z101 1)⟩,⟨Z1161,(R (R Z4646 u63 63) u127 127),Z1161,Z1161⟩,⟨(R Z1964 u40 40),(R (R (R Z5580 u63 63) u87 87) u127 127),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2668,(R Z6765 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z406,Z3619,Z7815,Z406⟩,⟨Z1391,Z5006,Z1391,Z1391⟩,⟨Z2201,(R (R Z5767 u63 63) u127 127),Z2201,Z2201⟩,⟨(R Z2811 u63 63),(R (R Z7010 u40 40) u70 70),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,⟨(R Z1517 u94 94),(R Z5266 u79 79),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2315 109),(R Z6026 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2963,(R Z7295 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z982,(R (R (R Z4251 u63 63) u79 79) u127 127),Z982,Z982⟩,⟨Z1770,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z6438,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3165,(R (R Z7460 u64 64) u94 94),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3465,(R (R Z7704 u64 64) u94 94),(R u8 Z159 8)⟩,⟨(R (R Z1223 u20 20) u22 22),Z4712,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z1996,(R (R Z5671 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R Z6828 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3658,(R (R Z7839 u40 40) u64 64),(R u78 Z486 78)⟩,⟨Z1419,Z5038,Z1419,Z1419⟩,⟨(R u107 Z2226 107),(R (R Z5801 u63 63) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7059 u16 16) u94 94),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z3843,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1584,(R Z5288 u79 79),Z1584,Z1584⟩,⟨(R u45 Z2332 45),(R Z6084 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u90 Z2990 90),(R Z7339 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4366 u22 22) u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u107 Z1827 107),(R Z5500 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z6492 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3209 u94 94),(R Z7495 u40 40),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3304,(R Z7535 u94 94),(R u1 Z8 1)⟩,⟨(R u84 Z1035 84),(R Z4384 u87 87),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1841,(R (R (R Z5508 u22 22) u63 63) u127 127),Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R (R Z6578 u40 40) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3493,(R (R Z7722 u40 40) u64 64),(R u84 Z181 84)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4724,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2025,(R (R Z5686 u63 63) u127 127),Z2025,Z2025⟩,⟨(R u113 Z2725 113),(R Z6852 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3674,(R Z7847 u64 64),(R u78 Z496 78)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5043,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2232 107),(R (R Z5815 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7064 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z3859,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5295 u79 79),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),(R Z6108 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u43 Z3002 43),(R (R Z7352 u16 16) u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,Z7584,(R u65 Z29 65)⟩,⟨Z1088,Z4524,Z1088,Z1088⟩,⟨Z1878,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1878,Z1878⟩,⟨(R u49 Z2588 49),(R Z6628 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3545,(R Z7767 u64 64),(R u8 Z251 8)⟩,⟨(R u90 Z1337 90),(R Z4957 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2080,Z5719,Z2080,Z2080⟩,⟨Z2768,(R (R Z6885 u16 16) u70 70),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z531 43),Z3718,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z5218 u22 22) u79 79),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2248 43),(R (R Z5851 u63 63) u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2882,(R Z7117 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4056 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1660,(R (R Z5419 u22 22) u87 87),Z1660,Z1660⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6262 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3075 u64 64),(R Z7378 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R Z7626 u64 64),(R u65 Z64 65)⟩,⟨Z1150,Z4600,Z1150,Z1150⟩,⟨(R u109 Z1924 109),(R Z5567 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2645,(R (R Z6725 u40 40) u70 70),Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3593,(R (R Z7795 u64 64) u94 94),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1368,(R Z4977 u87 87),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5750,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2784,(R (R Z6958 u64 64) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R Z591 u16 16),Z3769,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1491,(R Z5250 u79 79),Z1491,Z1491⟩,⟨(R u45 Z2299 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2930 113),(R Z7160 u40 40),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4212 u79 79),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1731,(R Z5451 u22 22),Z1731,Z1731⟩,⟨(R u49 Z2491 49),(R Z6398 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3113 45),Z7400,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R Z7672 u64 64),(R u65 Z117 65)⟩,⟨Z1167,Z4684,Z1167,Z1167⟩,⟨Z1975,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1975,Z1975⟩,⟨(R u84 Z2673 84),(R Z6776 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3637,(R (R Z7822 u40 40) u64 64),(R u65 Z437 65)⟩,⟨Z1399,Z5013,Z1399,Z1399⟩,⟨Z2206,(R (R Z5778 u63 63) u127 127),Z2206,Z2206⟩,⟨(R Z2834 u127 127),(R (R Z7022 u40 40) u70 70),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5273 u79 79),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2321 109),(R Z6048 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2973,(R (R Z7314 u16 16) u40 40),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4324 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1780,(R Z5483 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z6448 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R Z7468 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3308,(R Z7545 u64 64),(R u1 Z14 1)⟩,⟨(R u84 Z1039 84),Z4483,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1858 u40 40),(R Z5525 u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2553 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3500,(R (R Z7735 u40 40) u94 94),(R Z189 u72 72)⟩,⟨(R Z1278 u26 26),(R (R Z4732 u63 63) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2034,Z5696,Z2034,Z2034⟩,⟨Z2737,Z6860,Z2737,Z2737⟩⟩,⟨⟨Z500,Z3682,(R Z7852 u64 64),Z500⟩,⟨(R u90 Z1442 90),Z5048,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2236 107),(R (R Z5827 u63 63) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2870,(R Z7076 u40 40),Z2870,Z2870⟩⟩,⟨⟨Z736,Z3863,Z736,Z736⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5300 u79 79),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2361 109),Z6124,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3033 107),(R Z7358 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R (R Z7599 u40 40) u94 94),(R u65 Z34 65)⟩,⟨Z1093,(R (R Z4551 u63 63) u127 127),Z1093,Z1093⟩,⟨Z1884,(R Z5546 u87 87),Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R (R Z6669 u40 40) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3555,(R (R Z7775 u64 64) u94 94),(R u8 Z302 8)⟩,⟨(R u90 Z1347 90),(R Z4961 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2087,Z5729,Z2087,Z2087⟩,⟨Z2772,(R (R Z6917 u16 16) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z554 107),Z3733,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R (R Z5225 u79 79) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2252 43),Z5857,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2886,(R Z7131 u40 40),Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4084,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1670,(R (R Z5423 u22 22) u87 87),Z1670,Z1670⟩,⟨Z2476,(R (R Z6289 u16 16) u64 64),Z2476,Z2476⟩,⟨Z3085,(R (R Z7384 u16 16) u40 40),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,(R Z7642 u64 64),(R u65 Z71 65)⟩,⟨Z1154,Z4616,Z1154,Z1154⟩,⟨Z1939,(R Z5572 u87 87),Z1939,Z1939⟩,⟨Z2659,Z6735,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z359 8),Z3602,(R Z7802 u64 64),(R u8 Z359 8)⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨Z2176,Z5758,Z2176,Z2176⟩,⟨Z2790,(R (R Z6976 u40 40) u70 70),Z2790,Z2790⟩⟩,⟨⟨Z597,Z3793,Z597,Z597⟩,⟨Z1506,(R Z5256 u79 79),Z1506,Z1506⟩,⟨(R u45 Z2308 45),Z5960,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2946,(R Z7166 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z957 u20 20),(R Z4234 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1748,(R Z5455 u22 22),Z1748,Z1748⟩,⟨(R u49 Z2499 49),(R Z6414 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3137 109),(R Z7428 u40 40),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R Z7676 u40 40),(R u65 Z127 65)⟩,⟨Z1172,Z4696,Z1172,Z1172⟩,⟨Z1986,Z5660,Z1986,Z1986⟩,⟨(R u49 Z2682 49),(R Z6792 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3644,(R Z7831 u64 64),Z459⟩,⟨Z1404,(R (R Z5020 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u43 Z2216 43),Z5783,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7030 u64 64) u70 70),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z633 45),Z3827,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1573,(R Z5278 u79 79),Z1573,Z1573⟩,⟨(R u109 Z2325 109),(R Z6064 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2982 90),(R (R Z7331 u16 16) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4352 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u43 Z1789 43),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R Z6470 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3186,(R Z7476 u40 40),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3312 u127 127),(R Z7554 u40 40),(R u65 Z21 65)⟩,⟨Z1057,Z4507,Z1057,Z1057⟩,⟨Z1864,(R Z5530 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R Z6606 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,(R Z7742 u40 40),(R u1 Z206 1)⟩,⟨(R u90 Z1284 90),(R Z4927 u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2043,(R (R Z5701 u63 63) u127 127),Z2043,Z2043⟩,⟨Z2748,(R Z6869 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3688,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1446,Z5054,Z1446,Z1446⟩,⟨(R u107 Z2240 107),Z5832,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2874,(R Z7094 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z749 u16 16),Z3873,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,(R Z5304 u79 79),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6148 u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3047 u127 127),(R (R (R Z7364 u16 16) u40 40) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z7608,(R u1 Z39 1)⟩,⟨Z1128,Z4568,Z1128,Z1128⟩,⟨Z1888,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1888,Z1888⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3572,(R (R Z7782 u40 40) u94 94),(R u8 Z308 8)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4968 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2098 u72 72),Z5736,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2776,(R (R Z6924 u16 16) u70 70),Z2776,Z2776⟩⟩,⟨⟨Z568,Z3759,Z568,Z568⟩,⟨Z1471,(R (R Z5229 u79 79) u87 87),Z1471,Z1471⟩,⟨(R u107 Z2272 107),(R (R Z5862 u63 63) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2891,(R (R Z7144 u64 64) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4108,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R Z1674 u94 94),(R (R Z5428 u22 22) u87 87),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2480,Z6298,Z2480,Z2480⟩,⟨Z3099,(R Z7390 u16 16),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,(R Z7651 u64 64),(R u1 Z91 1)⟩,⟨Z1158,Z4632,Z1158,Z1158⟩,⟨Z1960,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1960,Z1960⟩,⟨(R u84 Z2664 84),(R Z6747 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3616,(R (R Z7807 u40 40) u64 64),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1388,(R (R Z5001 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2180,Z5764,Z2180,Z2180⟩,⟨(R Z2808 u63 63),(R (R (R Z7003 u40 40) u70 70) u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z605,Z3799,Z605,Z605⟩,⟨(R Z1514 u94 94),(R Z5262 u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),(R Z6006 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2957,(R (R Z7182 u16 16) u40 40),Z2957,Z2957⟩⟩,⟨⟨Z962,(R Z4248 u79 79),Z962,Z962⟩,⟨Z1756,(R Z5461 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z6426 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3151 109),(R Z7452 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3462,(R Z7686 u64 64),(R u8 Z146 8)⟩,⟨Z1210,(R (R Z4706 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z1993 u70 70),Z5665,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2700 49),(R Z6817 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z481 u14 14),Z3653,(R Z7835 u40 40),(R Z481 u14 14)⟩,⟨Z1410,Z5031,Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z5791,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2844,(R Z7053 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3831,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1578,(R (R (R Z5284 u63 63) u79 79) u127 127),Z1578,Z1578⟩,⟨Z2329,(R Z6076 u70 70),Z2329,Z2329⟩,⟨(R u90 Z2987 90),(R Z7335 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4359 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u107 Z1815 107),(R Z5497 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z6489 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3206 u94 94),(R Z7485 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3316,(R Z7565 u64 64),(R u65 Z25 65)⟩,⟨(R Z1067 u22 22),Z4520,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1874,(R Z5536 u87 87),Z1874,Z1874⟩,⟨(R u49 Z2576 49),Z6620,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,(R Z7755 u40 40),(R u65 Z233 65)⟩,⟨Z1299,(R (R (R Z4936 u63 63) u79 79) u127 127),Z1299,Z1299⟩,⟨Z2048,Z5712,Z2048,Z2048⟩,⟨(R Z2759 u22 22),(R (R Z6873 u40 40) u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u43 Z522 43),Z3712,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5213 u22 22) u79 79),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2244 43),(R (R Z5837 u63 63) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2878,(R Z7109 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z819 78),Z3877,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5309 u63 63) u79 79) u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3067,(R Z7372 u16 16),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,(R Z7618 u40 40),(R u1 Z43 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4584,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u45 Z1898 45),(R Z5561 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R Z6706 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3582,(R Z7787 u94 94),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4973 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2102,(R (R Z5742 u63 63) u127 127),Z2102,Z2102⟩,⟨Z2780,(R (R Z6937 u70 70) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R Z587 u16 16),Z3763,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1475,(R (R Z5233 u79 79) u87 87),Z1475,Z1475⟩,⟨(R u107 Z2276 107),(R (R Z5867 u63 63) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u49 Z2902 49),(R Z7152 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z4118 u63 63) u127 127),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5446 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2484,(R Z6348 u64 64),Z2484,Z2484⟩,⟨Z3103,(R Z7395 u16 16),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3413,(R (R Z7659 u64 64) u94 94),(R u1 Z102 1)⟩,⟨Z1163,(R (R Z4648 u63 63) u127 127),Z1163,Z1163⟩,⟨(R Z1965 u40 40),(R Z5581 u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u84 Z2669 84),(R Z6767 u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3620,(R Z7816 u64 64),(R u1 Z408 1)⟩,⟨Z1392,Z5007,Z1392,Z1392⟩,⟨Z2202,Z5771,Z2202,Z2202⟩,⟨(R Z2812 u63 63),(R Z7013 u70 70),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z612,Z3813,Z612,Z612⟩,⟨Z1518,(R (R (R Z5267 u63 63) u79 79) u127 127),Z1518,Z1518⟩,⟨(R u109 Z2316 109),(R Z6032 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2968 u26 26),(R (R Z7301 u16 16) u40 40),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z4252 u63 63) u79 79) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R Z5475 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z6442,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3176,(R Z7462 u40 40),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3467,(R Z7706 u40 40),(R Z165 u20 20)⟩,⟨(R u84 Z1238 84),Z4716,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2018 u40 40),Z5676,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u113 Z2714 113),(R Z6833 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3668,(R (R Z7841 u40 40) u64 64),(R u90 Z488 90)⟩,⟨Z1420,Z5039,Z1420,Z1420⟩,⟨(R u107 Z2227 107),Z5805,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2862 u64 64),(R Z7060 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z3847,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1586,(R Z5289 u79 79),Z1586,Z1586⟩,⟨(R u45 Z2334 45),(R Z6092 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u90 Z2991 90),(R Z7340 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z4367 u22 22) u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1828 107),(R Z5501 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z6502,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3210 u94 94),(R Z7500 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41242 ok41242)
