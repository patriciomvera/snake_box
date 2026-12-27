import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 846770195413827626) (lf 57349)) (node (lf 10846928731713944436742) (lf 8264961083723387158552) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 565315) (lf 122607895838776) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 140750105313292) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 92919001391241) (lf 3195245) (lf 17180721200) (lf 92919001391241)) (node (lf 16040419471) (lf 139648580960286) (lf 16040419471) (lf 16040419471)) (node (lf 42336231399437) (lf 666607512983797768) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 87970863185940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 8707800054874742849596) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8265096208204882935862) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 6789203534629336137736) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731837136) (lf 801734202898137130) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12550660251) (lf 927833891879370792) (lf 12550660251) (lf 12550660251)) (node (lf 1423172670715281452) (lf 8855446071655795523656) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272277) (lf 101165807632396) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 1071986464424575084) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3440961) (lf 9003074050948594499626) (lf 1089541)) (node (lf 57727649128487) (lf 113259898847256) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 950367284923760682) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 1099008059235991564) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3383707) (lf 855781792715096114) (lf 13624270987)) (node (lf 1369155862660481064) (lf 8855301938875533361192) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1062963875027697860) (lf 7674485120582419595272) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080994218402152620) (lf 9002776801278559600660) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3691241495) (lf 13087801408) (lf 8707800055974254477374) (lf 3691241495)) (node (lf 35737953558569) (lf 8855337977568157040698) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745107) (lf 7231970428395444469768) (lf 1745107) (lf 1745107)) (node (lf 8523800691) (lf 10738270256) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302559) (lf 864793392700719162) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 131955220676686) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 91266444738572) (lf 614427) (lf 614427)) (node (lf 3285391) (lf 1062940778772693030) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 101162049536048) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 6863008537417445982238) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1646665) (lf 134154579509296) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 846754799298150414) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 878288798956634136) (lf 7674692312553558081592) (lf 87420906365067)) (node (lf 133053390676114) (lf 139649252048936) (lf 133053390676114) (lf 133053390676114)) (node (lf 114912858267791) (lf 846764700003172360) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 6936804515414115024916) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252196339615170568) (lf 15033172003) (lf 1153051260133146692) (lf 84628054252196339615170568)) (node (lf 12416524441) (lf 7527172407557188288576) (lf 12416524441) (lf 12416524441)) (node (lf 9002984002601856041108) (lf 9002947931467330224136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443449529) (lf 101165808025656) (lf 16443449529) (lf 16443449529))) (node (node (lf 8191210140077751713934) (lf 13422952520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 1004406080123928584) (lf 12819292319) (lf 12819292319)) (node (lf 2056347) (lf 103358119936012) (lf 2056347) (lf 2056347)) (node (lf 3162383) (lf 936839988938145830) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 1062953972912341040) (lf 9740205152082650513412)) (node (lf 59927477723179) (lf 9371810767442782191646) (lf 59927477723179) (lf 59927477723179)) (node (lf 972891882211819716) (lf 1062952873400983612) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282160193960348811304) (lf 1153025967741452302) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 140749837238328) (lf 7600770206283894702214)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 62128917192783) (lf 6936741458422261956616) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 140747421319188) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6789122479188201341064) (lf 1080947483117223960) (lf 1153055660864077932) (lf 6789122479188201341064)) (node (lf 138001394393267) (lf 8855446067257749012544) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023635) (lf 765693303332175884) (lf 2023635) (lf 2023635)) (node (lf 14093884496544902529118) (lf 1062953976402378814) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 106113677861009) (lf 6198817661073102192664) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421881) (lf 14966128652) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843423) (lf 1098976173398310924) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 6936777505910978658346) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 855777394668585002) (lf 77978150488493595035746308)) (node (lf 12282306727) (lf 102264782405656) (lf 12282306727) (lf 12282306727)) (node (lf 1613893) (lf 122608701145156) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 936856480001851404) (lf 942181) (lf 942181))) (node (node (lf 6198790635083801870468) (lf 3162479) (lf 140753461166128) (lf 6198790635083801870468)) (node (lf 16040583311) (lf 8264961092519480180776) (lf 16040583311) (lf 16040583311)) (node (lf 59929625468997) (lf 74770012012552) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016382146554406048989228) (lf 140748226986004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46730922074117) (lf 878307492936286266) (lf 1071960072790016060) (lf 46730922074117)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178579089) (lf 7674647250169005228040) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852679219) (lf 882798996190953514) (lf 7852679219) (lf 7852679219))) (node (node (lf 12684894363) (lf 1144006673993547816) (lf 12684894363) (lf 12684894363)) (node (lf 12953559213) (lf 8265069198701746569292) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 114359947362316) (lf 15101272265) (lf 15101272265)) (node (lf 141304358904033) (lf 140753461575790) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 846774590507466800) (lf 1409392645)) (node (lf 31339370061833) (lf 9371954879332323426328) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 140752455024682) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 666610813397794830) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217674763) (lf 3506559) (lf 882803390479368242) (lf 42334217674763)) (node (lf 1466419) (lf 8855337967672552390696) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 6272559592575707807752) (lf 1695823) (lf 1695823)) (node (lf 1080994217999302828) (lf 846758097833033748) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12282175639) (lf 954873085252239432) (lf 140750239891518) (lf 12282175639)) (node (lf 3825541145) (lf 9371864826031473524794) (lf 3825541145) (lf 3825541145)) (node (lf 1744981) (lf 8781496930589865377800) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 17181179952) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777367054) (lf 1144016569598197818) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 139652204838996) (lf 12953575607) (lf 12953575607)) (node (lf 1810643) (lf 93461709930508) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 8707664934791293583398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 140749836845104) (lf 13355786375)) (node (lf 11611234443) (lf 9371765731446508404766) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 950367285460631602) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1062927584633159694) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956871) (lf 918841536568459288) (lf 7674701319752812838968) (lf 9731956871)) (node (lf 7852204083) (lf 7527172396562072010796) (lf 7852204083) (lf 7852204083)) (node (lf 131405532684431) (lf 1062937482117349384) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718443) (lf 1153022669609173012) (lf 17114718443) (lf 17114718443))) (node (node (lf 84122774184073) (lf 16107044931) (lf 140751447851088) (lf 84122774184073)) (node (lf 34638710399019) (lf 8855337980866691924032) (lf 34638710399019) (lf 34638710399019)) (node (lf 729111) (lf 8781713103371979554824) (lf 729111) (lf 729111)) (node (lf 1153056760913395896) (lf 140749837697080) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 15100813471) (lf 1080976070419546188) (lf 15100813471) (lf 15100813471)) (node (lf 9371810785588751548574) (lf 140751649439752) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 6979715084) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 9003074048749571244070) (lf 3424537) (lf 3424537)))) (node (node (node (lf 84122371432583) (lf 3514795) (lf 1062957271447273520) (lf 84122371432583)) (node (lf 59926672416781) (lf 109961766567966) (lf 59926672416781) (lf 59926672416781)) (node (lf 972891882211819656) (lf 140752455172156) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315742763) (lf 140747018665998) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817673) (lf 878304193193394216) (lf 1153052358839484472) (lf 114909770817673)) (node (lf 34638441930775) (lf 7527136373262611120182) (lf 34638441930775) (lf 34638441930775)) (node (lf 62128917192777) (lf 8707628889501600137224) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 765703206855852070) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576584) (lf 819742003264143390) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911211163) (lf 9372026958916594040896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 846758097832804364) (lf 1826967) (lf 1826967)) (node (lf 115457101795695841518534718) (lf 107762877792324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 86871619387416) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 17181696012) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 936849882931986444) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 9002812842170206535722) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 8707746001783609655338) (lf 1597573)) (node (lf 127005875314855) (lf 8265006119719660945432) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 17181696160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 140750642249740) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 8707691962986127622194) (lf 7379454317793767399558)) (node (lf 130854635782286) (lf 7600896320263237877800) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912724082885) (lf 855758700151930888) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 765693303735009300) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268876933) (lf 1080971125435793466) (lf 1153051259596275772) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 7822284280641524072506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353681) (lf 1153019370268934152) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 1098971778305130538) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832607393) (lf 1080958478233501740) (lf 14832607393) (lf 14832607393)) (node (lf 35738356244511) (lf 8855446073854818779212) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 17181179916) (lf 14564270233) (lf 14564270233)) (node (lf 1157564758318907584) (lf 8707628905994274553894) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1122437) (lf 3293509) (lf 1062947375842476080) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 7084306415907579953182) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302198343) (lf 116011630624816) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 828750301896310798) (lf 7315693637) (lf 7315693637))) (node (node (lf 1207006484530044938) (lf 107212988088350) (lf 1062947375842918450) (lf 1207006484530044938)) (node (lf 92487031319406406267060242) (lf 7822347321140702724136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 61028197523471) (lf 7674512142180183867400) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291535) (lf 1062930883168043028) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282224791) (lf 1008918479804039244) (lf 936856481612562500) (lf 12282224791)) (node (lf 106115288719513) (lf 9371873833230728282170) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400632852) (lf 855758702970912776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 882803394237464626) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282391) (lf 1008911879311720512) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114341567) (lf 1004384089891045384) (lf 17114341567) (lf 17114341567)) (node (lf 1827019) (lf 882798990016725004) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 7231970444888118886438) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 103361072824368) (lf 11208417415)) (node (lf 12550758539) (lf 7600896314765679738910) (lf 12550758539) (lf 12550758539)) (node (lf 99135164195684672269221896) (lf 122607895380024) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 8707664921597154050062) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892722831) (lf 13087473688) (lf 882806689014251576) (lf 13892722831)) (node (lf 4094107669) (lf 113261241024556) (lf 4094107669) (lf 4094107669)) (node (lf 8781650092566125265038) (lf 6789149491433807593480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 855765300040679444) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954912905) (lf 711652313672171544) (lf 1153052360450097232) (lf 88520954912905)) (node (lf 94902964506261946789871642) (lf 112163071557696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974871) (lf 1153055654153191432) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 103364831281212) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910161) (lf 13825605710) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356228145) (lf 122606686879756) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843421) (lf 17180262412) (lf 1843421) (lf 1843421)) (node (lf 3359007) (lf 846770192460939306) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 114356189265968) (lf 110511187370119)) (node (lf 130304812884139) (lf 8855364983772758523934) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214411) (lf 1062965524495695952) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 765699907515662356) (lf 16846266603) (lf 16846266603))) (node (node (lf 114359947894926) (lf 13087604776) (lf 8707718990081450033212) (lf 114359947894926)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858316945) (lf 846751500763267080) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312604388730732592) (lf 855775199403425830) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080595979) (lf 1008893187614048286) (lf 2080595979) (lf 2080595979)) (node (lf 9224227824150620029082) (lf 8855355999663247949896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002143725928598) (lf 81370839941132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304358953199) (lf 114359947558992) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15369347241) (lf 7084306412609045069848) (lf 15369347241) (lf 15369347241)) (node (lf 141300197728417) (lf 116008409235476) (lf 141300197728417) (lf 141300197728417)) (node (lf 1585320401457348688) (lf 140749836845068) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326251) (lf 7231952432688632627242) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3195197) (lf 9002947950159027896362) (lf 1204363)) (node (lf 1035927981128999046) (lf 109961363914776) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125907840344261) (lf 122606955397162) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 140751447654412) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3187075) (lf 8707709977384637136946) (lf 2885787659)) (node (lf 62126769446957) (lf 9371783751342576058408) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306960662733) (lf 1098953083653816328) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823917) (lf 7231889370199221420052) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954846693886673028) (lf 918841539252813888) (lf 882809987549134910) (lf 954846693886673028)) (node (lf 1515577) (lf 9371810782835944980538) (lf 1515577) (lf 1515577)) (node (lf 8855446076609906966672) (lf 8707691939896383438856) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443662549) (lf 103364830920752) (lf 16443662549) (lf 16443662549))) (node (node (lf 990895282853200020) (lf 900819990696493110) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823350956063) (lf 8855392031758801862734) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 846767993437601804) (lf 761883) (lf 761883)) (node (lf 3219847) (lf 846767993437683750) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1613957) (lf 3457353) (lf 846777889042399280) (lf 1613957)) (node (lf 101166412513416) (lf 92369580261406) (lf 101166412513416) (lf 101166412513416)) (node (lf 15503843527) (lf 14160822320) (lf 15503843527) (lf 15503843527)) (node (lf 1941733) (lf 747675610448707598) (lf 1941733) (lf 1941733))) (node (node (lf 43432789794827) (lf 123158389719136) (lf 9003074055346641010738) (lf 43432789794827)) (node (lf 133603213598867) (lf 116559507521576) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929432590) (lf 765699906710355976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 7231925398996240449556) (lf 16175194347) (lf 16175194347))) (node (node (lf 31337759285257) (lf 1008922877850550356) (lf 1062957271447568452) (lf 31337759285257)) (node (lf 12416639129) (lf 9371954898024021098554) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 1153029265873731592) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 846777895753318456) (lf 16577896633) (lf 16577896633))) (node (node (lf 8191075032088930599054) (lf 918844284810657864) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866551) (lf 122604673695752) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056403) (lf 1098971775351734284) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 1153024869840420902) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209157) (lf 3359067) (lf 140750105313328) (lf 40133852209157)) (node (lf 33538393350187) (lf 9371783745845017919518) (lf 33538393350187) (lf 33538393350187)) (node (lf 110514274869385) (lf 1004410481660166204) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1153022669206519822) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480967) (lf 878304192522305566) (lf 8707800052675719594040) (lf 10671480967)) (node (lf 1387172460931514418) (lf 131952938975276) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 53331750412365) (lf 747672311913824264) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 8707745989688981749780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007061) (lf 900803498022076440) (lf 140753461166184) (lf 119309428007061)) (node (lf 105016045559979) (lf 113262583201856) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777863) (lf 1098956382188716044) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 140750106132540) (lf 16846315707) (lf 16846315707))) (node (node (lf 15100813465) (lf 1144037460319125600) (lf 15100813465) (lf 15100813465)) (node (lf 1441187619047702584) (lf 122607492284428) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 882803388063301644) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 1062942977795948586) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110510650499205) (lf 3228009) (lf 140751447654448) (lf 110510650499205)) (node (lf 11476983951) (lf 123155906297886) (lf 11476983951) (lf 11476983951)) (node (lf 13893197963) (lf 140753327874156) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 846764700808478740) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 1080971124496269356) (lf 8707746011679214305340) (lf 10403094675)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353743) (lf 74773770403848) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347153) (lf 1062940782262845478) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269899) (lf 837761899331797032) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 8855365006862502707272) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 91270202834956) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099734106334) (lf 129753110380648) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125355869667460) (lf 9371702677753190219800) (lf 125355869667460) (lf 125355869667460)) (node (lf 1153027620231151776) (lf 122605479460884) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345375905) (lf 103361072824332) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309873) (lf 9002839863767970807850) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 8707709972986590625834) (lf 90117)) (node (lf 10847144912192706764834) (lf 100065759117336) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1614019) (lf 116011228725310) (lf 1614019) (lf 1614019)) (node (lf 9445746397715736690848) (lf 936853181466918924) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 110511187435657) (lf 3244397) (lf 1071986461069115440) (lf 110511187435657)) (node (lf 12819161231) (lf 7527046293573482151976) (lf 12819161231) (lf 12819161231)) (node (lf 59928820162629) (lf 87970057125896) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1062937482922655764) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 8781587031169715273788) (lf 1220629)) (node (lf 135802102669479) (lf 116560447045686) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912724066449) (lf 6936777487219280986120) (lf 114912724066449) (lf 114912724066449)) (node (lf 140753663541456) (lf 828755800662409258) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12550627475) (lf 1008898685172187176) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187757) (lf 123158724870216) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564368585) (lf 103364830920716) (lf 14564368585) (lf 14564368585)) (node (lf 17249067249) (lf 1099008062188847212) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 872488965) (lf 3473729) (lf 1153051258388316202) (lf 872488965)) (node (lf 31338833174537) (lf 116558433779736) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 116009886089258) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 140753326931980) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3408255) (lf 8707718984583891894322) (lf 11476885643)) (node (lf 1369155863667154988) (lf 105564391079976) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1062970472298815690) (lf 639585920856735752) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8855504637150434525356) (lf 1153014973027663892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893331) (lf 1144021520621748288) (lf 8781587032269226901566) (lf 10268893331)) (node (lf 35737953558553) (lf 109963645616186) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728707) (lf 7674692286165279014920) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 129753110380592) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960965571011592206) (lf 900822189719748666) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405495) (lf 139651802185806) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007643) (lf 1062940778772611084) (lf 1007643) (lf 1007643)) (node (lf 3293443) (lf 1098969576328527910) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 1062950674377408560) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 7084369466302363254814) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259986953) (lf 134155384815664) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 882783596853985294) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956875) (lf 878304192119652376) (lf 846777891995222072) (lf 9731956875)) (node (lf 1089973376620322962) (lf 100067101294636) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 131405666967695) (lf 855771899257929736) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 7231952420594004721684) (lf 17114734831) (lf 17114734831))) (node (node (lf 10330573028832560988168) (lf 15033983072) (lf 1153052359644790852) (lf 10330573028832560988168)) (node (lf 864792845495894168) (lf 7600959383852160712768) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002017000365523092) (lf 1153035862943596552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248755897) (lf 1062950677867495480) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805829785) (lf 1144024266179592264) (lf 10805829785) (lf 10805829785)) (node (lf 17114325175) (lf 950373879711924232) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956932425629850) (lf 104457765781516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293455) (lf 8707800042780114944038) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 140750239547440) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 7600959365160463040542) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 140750105501756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960214593576) (lf 1153029266276384782) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 88520417992841) (lf 1080971123556745246) (lf 8781713129760258621496) (lf 88520417992841)) (node (lf 34638441930803) (lf 8264979114614571089974) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750395977) (lf 7231889363602151653384) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 8781713109969049321492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969714099905612644488) (lf 10201727000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399583387) (lf 123158187999296) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728663) (lf 81367081844748) (lf 1728663) (lf 1728663)) (node (lf 14093884496544902398014) (lf 1071961175657136190) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123705863905425) (lf 6862900447727854010392) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421857) (lf 129757338238988) (lf 106115691421857) (lf 106115691421857)) (node (lf 1827023) (lf 140749434142732) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 7231925411090868355114) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1153025969620500522) (lf 1106053)) (node (lf 11342766215) (lf 9371783742546483036184) (lf 11342766215) (lf 11342766215)) (node (lf 46734412161093) (lf 129756533358700) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 107759119400972) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 140753863868464) (lf 7379382255801213173892)) (node (lf 104465014505614) (lf 100066832859176) (lf 104465014505614) (lf 104465014505614)) (node (lf 59928551661581) (lf 801715503818178568) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749316948012) (lf 747678905225494548) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 5704458261) (lf 900827140340645946) (lf 140750105673788) (lf 5704458261)) (node (lf 135802505322663) (lf 139650191573046) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353737) (lf 801715507442368520) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577896691) (lf 936842191719497770) (lf 16577896691) (lf 16577896691))) (node (node (lf 12684845205) (lf 918828891647868972) (lf 12684845205) (lf 12684845205)) (node (lf 105565801365676) (lf 8855365009061525962828) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843417) (lf 10738270220) (lf 1843417) (lf 1843417)) (node (lf 17248952545) (lf 140753864228980) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 882803388063301680) (lf 4630618117)) (node (lf 57728186064937) (lf 131951596797976) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 122607492284464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 6789068429939049660430) (lf 7852597349) (lf 7852597349))) (node (node (lf 1206988890263601156) (lf 3539327) (lf 8707746006181656166450) (lf 1206988890263601156)) (node (lf 3959873587) (lf 7822338313941447966760) (lf 3959873587) (lf 3959873587)) (node (lf 61028331806791) (lf 666607514862911496) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 882786895388868628) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 13423370312) (lf 1153051259730493502) (lf 10671546515)) (node (lf 35737953443865) (lf 8265069188806141919290) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327135043605) (lf 1153024867827154952) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023607) (lf 828760198708920370) (lf 2023607) (lf 2023607))) (node (node (lf 86441664369572064459407374) (lf 900825488254632000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691372703) (lf 131956428636256) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810635) (lf 801734195516096524) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 828753597881057318) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 855787287454646320) (lf 10134610055)) (node (lf 15772000427) (lf 7084387480700872769566) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1062965522482430002) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1098956382188994574) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431687) (lf 927848735823216664) (lf 855785091249979448) (lf 113809185431687)) (node (lf 4094058517) (lf 109962706092076) (lf 4094058517) (lf 4094058517)) (node (lf 8781650092566125297862) (lf 1098966279136378888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 8707709960891962720276) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715094462613) (lf 16107724912) (lf 8781713142954398154832) (lf 101715094462613)) (node (lf 33539064487979) (lf 109964048269376) (lf 33539064487979) (lf 33539064487979)) (node (lf 778263) (lf 9003074032256896827400) (lf 778263) (lf 778263)) (node (lf 135256306548920) (lf 855787294031331388) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 88521357598865) (lf 13691387980) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581121) (lf 116008409006092) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 129749620228108) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 1153051258119880742) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92918464454791) (lf 3539297) (lf 1071964470836232240) (lf 92918464454791)) (node (lf 59927477723149) (lf 8265060166213724373022) (lf 59927477723149) (lf 59927477723149)) (node (lf 972891882211803272) (lf 1062972120760156228) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449960491) (lf 9003074035555431710734) (lf 7449960491) (lf 7449960491))) (node (node (lf 87970662170760) (lf 900827139132686376) (lf 7231979464182001549372) (lf 87970662170760)) (node (lf 65425170178103) (lf 7600923349557583544374) (lf 65425170178103) (lf 65425170178103)) (node (lf 114912858317001) (lf 1153014972222357512) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992464) (lf 91270202916902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7969822190145161560200) (lf 837756401773658142) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001528610987) (lf 139650862661696) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 855765297221763084) (lf 2023623) (lf 2023623)) (node (lf 141304358985975) (lf 1062957274937262148) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 352291) (lf 9371657641756916432920) (lf 352291) (lf 352291)) (node (lf 141300197744801) (lf 122605076348942) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517712) (lf 101162049536012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 1153019372550635562) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1153029268155433002) (lf 1138823)) (node (lf 12282290311) (lf 105563317338136) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 950352991003951142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 114356189265932) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 3506545) (lf 1153022671622438962) (lf 7379454317793767399556)) (node (lf 130854635749518) (lf 7822257249148155150376) (lf 130854635749518) (lf 130854635749518)) (node (lf 130306155323595) (lf 936823494652559368) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873069) (lf 6567806583544469602324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295441557) (lf 13087752250) (lf 1153052359107919932) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 8265006138411358617658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906966728) (lf 6936804508817045258248) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16846315699) (lf 140748898172970) (lf 16846315699) (lf 16846315699))) (node (node (lf 14832607381) (lf 11543904300) (lf 14832607381) (lf 14832607381)) (node (lf 69823350956091) (lf 123158993305676) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777817) (lf 765703198936973324) (lf 1777817) (lf 1777817)) (node (lf 3162371) (lf 1153014974235623462) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 1071954575231434800) (lf 13221568645)) (node (lf 12416524455) (lf 7822176178857304195102) (lf 12416524455) (lf 12416524455)) (node (lf 13893181639) (lf 122608700391472) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 846764700405825550) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270128132100) (lf 107214598701110) (lf 1071954575231877170) (lf 9887797121270128132100)) (node (lf 102816619585683) (lf 8855364989270316662824) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 8707529810309797806088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573222) (lf 1071938082557001748) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12282159239) (lf 13691805772) (lf 8707800059272789360708) (lf 12282159239)) (node (lf 12953526455) (lf 116560715481146) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771141) (lf 8707718961494147710984) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783927) (lf 97867273142322) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014166282383) (lf 1080969473349779520) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117023) (lf 122606285029384) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056415) (lf 936842186350477324) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 7674692302657953431590) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 1062952873400696880) (lf 13356032135)) (node (lf 15772115115) (lf 7822257243650597011486) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877768) (lf 1062965522885083192) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108016365720617126) (lf 6936804512115580141582) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10671480971) (lf 1144021517937393688) (lf 8707746009480191049784) (lf 10671480971)) (node (lf 7852236857) (lf 116559775957036) (lf 7852236857) (lf 7852236857)) (node (lf 8781650092016033906830) (lf 6936723444023752441864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 8707718968091217477652) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715631349909) (lf 756688309945958424) (lf 1071986461069115496) (lf 101715631349909)) (node (lf 94905178124558541550665770) (lf 7822347334334842257472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038938879508502) (lf 78068546912268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 1062952876890751036) (lf 17114816755) (lf 17114816755))) (node (node (lf 123705863954577) (lf 14228258900) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738222010417) (lf 116009885581324) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832804045) (lf 828760191729549324) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 882798990016774186) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 1062963868517138480) (lf 110512261111943)) (node (lf 15906349229) (lf 113260301500446) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 140752455336016) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 87970862727188) (lf 15906726091) (lf 15906726091))) (node (node (lf 114359947894920) (lf 1144021519011135528) (lf 1153025970828460092) (lf 114359947894920)) (node (lf 93696104730989123407855638) (lf 9371810780636921724982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573321) (lf 855758700152225800) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363565) (lf 882796797167697958) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3959676955) (lf 1080950781652107294) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150619963546) (lf 112163608428616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 1062930883167813644) (lf 1777753) (lf 1777753)) (node (lf 141304358887615) (lf 1062963872007028816) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15369314437) (lf 7527028270378879615000) (lf 15369314437) (lf 15369314437)) (node (lf 141300197695649) (lf 122605479002132) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457315920) (lf 855787287454646284) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 7674674290458467172394) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1153035865225297962) (lf 1597579)) (node (lf 1384489) (lf 8855355973274968883224) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 950357389318963242) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 129749620686860) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3219847) (lf 8781496953679609561138) (lf 2885804043)) (node (lf 62126769446953) (lf 7600923341861002149928) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306960629957) (lf 140746615259144) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 7674611227969055965204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 954870336271843392) (lf 8707746012778725933118) (lf 1237015)) (node (lf 4362543159) (lf 7600959380553625829434) (lf 4362543159) (lf 4362543159)) (node (lf 8855446076609906933904) (lf 9002839845076273135624) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443547861) (lf 104464342564912) (lf 16443547861) (lf 16443547861))) (node (node (lf 120958896832666) (lf 1008906381753581622) (lf 120958896832666) (lf 120958896832666)) (node (lf 34638576148511) (lf 116562057658446) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007699) (lf 855775192826560524) (lf 1007699) (lf 1007699)) (node (lf 3227907) (lf 882796790993518630) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3539273) (lf 855785088431358000) (lf 1105927)) (node (lf 1400875) (lf 9371702681051725103134) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 14966128688) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 765690005200125966) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789794823) (lf 1179683) (lf 1153051258925187122) (lf 43432789794823)) (node (lf 102266796662930) (lf 123156577386536) (lf 102266796662930) (lf 102266796662930)) (node (lf 114912858300615) (lf 87970057420808) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735783) (lf 801722104512135188) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330428896601853558792) (lf 1080980471888609364) (lf 1071964470836527172) (lf 10330428896601853558792)) (node (lf 106115288604825) (lf 131953878499386) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002018649834406084) (lf 936823496263729160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001657) (lf 855785095008075832) (lf 17249001657) (lf 17249001657))) (node (node (lf 8191210140627843104918) (lf 927851484065415240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 1004400582565707784) (lf 12819325087) (lf 12819325087)) (node (lf 1728667) (lf 140748897206284) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 1153025969352065062) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 882809985133166640) (lf 40134926082057)) (node (lf 26941055131661) (lf 8265006123018195828766) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 116011094048828) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040680) (lf 7231970431693979353102) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 113810124955783) (lf 878307491057238046) (lf 8781587028970692018232) (lf 113810124955783)) (node (lf 11363716799950966112276) (lf 139649520484396) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 62127843434573) (lf 1153012773199069192) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 8707800032884510294036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715631349897) (lf 918817896531591192) (lf 140753863868520) (lf 101715631349897)) (node (lf 138001528627387) (lf 9371873836529263165504) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023641) (lf 140747017928716) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 882809991307231294) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329809) (lf 16107307120) (lf 12953329809) (lf 12953329809)) (node (lf 1441187619047702576) (lf 116010825220108) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778319) (lf 936846584397053964) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 1098971775351783466) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92919001325701) (lf 3309929) (lf 129749620686896) (lf 92919001325701)) (node (lf 16040419495) (lf 9371954882630858309662) (lf 16040419495) (lf 16040419495)) (node (lf 15772246155) (lf 1099009165928333422) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 855771900063236116) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 13087637548) (lf 8781532987974186729532) (lf 12013707411)) (node (lf 135802102669491) (lf 112162400469046) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573265) (lf 1062924286098276360) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153054011731837136) (lf 1098969579281874982) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1532059) (lf 864783497096069160) (lf 1532059) (lf 1532059)) (node (lf 4362575931) (lf 113263120072776) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 93469226123276) (lf 6510288969) (lf 6510288969)) (node (lf 9445881521099733975230) (lf 130852622024808) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15302197380) (lf 94568200896536) (lf 15302197380) (lf 15302197380)) (node (lf 1153027620231119008) (lf 1062965520469164052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005191888) (lf 1062952873400696844) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326257) (lf 1153022671085568042) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 9002857878166480322602) (lf 90119)) (node (lf 10847144904496058220550) (lf 7084387477402337886232) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630403) (lf 122608298491966) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 104460584468492) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3309933) (lf 1099008059235991600) (lf 110512261177481)) (node (lf 16040583335) (lf 94569274638376) (lf 16040583335) (lf 16040583335)) (node (lf 44535388872717) (lf 747672307484426248) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1071944682177413140) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46730922074131) (lf 13087719478) (lf 1153035866433257532) (lf 46730922074131)) (node (lf 105015642841255) (lf 123157516910646) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 7010564463514253410312) (lf 132506252353741) (lf 132506252353741)) (node (lf 140753663525072) (lf 846770199171924010) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 12550627467) (lf 1080956279210246184) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 131954818023496) (lf 12953559227) (lf 12953559227)) (node (lf 1777877) (lf 104464342564876) (lf 1777877) (lf 1777877)) (node (lf 17249067233) (lf 140753327358060) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1153055656434892842) (lf 1409359877)) (node (lf 57728185999399) (lf 9371900836136794882072) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 1062965521945559082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1089999768121016514) (lf 1099009158747635724) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 13624500363) (lf 3441023) (lf 1153025970157371442) (lf 13624500363)) (node (lf 1369155863667154984) (lf 9371810772940340330536) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1062970472097464516) (lf 1152999579059339272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994218401956012) (lf 801722100888240148) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10671562903) (lf 918844288233209928) (lf 1153035866567475262) (lf 10671562903)) (node (lf 4362543145) (lf 9371846811632964010042) (lf 4362543145) (lf 4362543145)) (node (lf 1990867) (lf 846751503716155400) (lf 1990867) (lf 1990867)) (node (lf 2023667) (lf 130852622024752) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613777399830) (lf 1008908580776837178) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 123159530176596) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825608356753915930) (lf 1098969576328445964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3318163) (lf 140748628820006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 1071957873766367280) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 8264961087021922041886) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874309) (lf 17181597744) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 936826793187737614) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 878307490654584856) (lf 8707709980683172020280) (lf 113809185431691)) (node (lf 4094107699) (lf 102266124582956) (lf 4094107699) (lf 4094107699)) (node (lf 131405532717255) (lf 882793497022201864) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 828743702276407316) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573028832560971784) (lf 1144037463741677664) (lf 1062963868517335120) (lf 10330573028832560971784)) (node (lf 1531963) (lf 7822320312737077985344) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 1062924286098735112) (lf 729159) (lf 729159)) (node (lf 140753999134936) (lf 1071957877122252856) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10805829777) (lf 927853683088670796) (lf 10805829777) (lf 10805829777)) (node (lf 140200551833759) (lf 1004417075240370184) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810525) (lf 107756703318028) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 1153035864956862502) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152083657170950) (lf 3473761) (lf 936856480001851440) (lf 9740205152083657170950)) (node (lf 33538393350157) (lf 8265042151815214858270) (lf 33538393350157) (lf 33538393350157)) (node (lf 936859236700815496) (lf 140751649865788) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925227) (lf 8707800029585975410702) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 13087522846) (lf 9003074058645175894072) (lf 114908697059465)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 7674611221371986198536) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 9003074038853966594068) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7969822190145161576596) (lf 1143997877900525592) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001394393259) (lf 9371954901322555981888) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827015) (lf 801722100888010764) (lf 1827015) (lf 1827015)) (node (lf 14093884496544365527102) (lf 1098982773421408318) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123708011454617) (lf 7084261376612771282968) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 134154579509260) (lf 141300197744829) (lf 141300197744829)) (node (lf 2089183) (lf 846777889042399244) (lf 2089183) (lf 2089183)) (node (lf 3326247) (lf 801734199140040746) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 7674728333653995716650) (lf 1138821)) (node (lf 15503532199) (lf 7527136356769936703512) (lf 15503532199) (lf 15503532199)) (node (lf 55530505183301) (lf 129757338665068) (lf 55530505183301) (lf 55530505183301)) (node (lf 843843) (lf 1062957271447273484) (lf 843843) (lf 843843))) (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7010591508201761865778) (lf 7379454313395251101828)) (node (lf 130854635782310) (lf 7084387486198430908456) (lf 130854635782310) (lf 130854635782310)) (node (lf 100344827939109294114947140) (lf 828737101985054728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 8707610881700160389140) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268876947) (lf 918841538850160698) (lf 8781713131959281877052) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 7527136375461634375738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085524113) (lf 8707664918298619166728) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 93469226631210) (lf 16846332147) (lf 16846332147))) (node (node (lf 12684894357) (lf 927836090902626348) (lf 12684894357) (lf 12684894357)) (node (lf 1564735) (lf 113263388508236) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 129753110380556) (lf 15101272217) (lf 15101272217)) (node (lf 17248952513) (lf 765703199339659302) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 936846584397054000) (lf 4630683653)) (node (lf 57727649128457) (lf 139648178307096) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 116010825220144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 7010429358823966933006) (lf 7047258181) (lf 7047258181))) (node (node (lf 1207006482449645572) (lf 107213658325027) (lf 936846586007912498) (lf 1207006482449645572)) (node (lf 7717969971) (lf 8855355982071061905448) (lf 7717969971) (lf 7717969971)) (node (lf 61028331806735) (lf 6789068426640514777096) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 936830091722620948) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159251) (lf 1144024269602144328) (lf 1153052359242137662) (lf 12282159251)) (node (lf 11511056563710617518104) (lf 8855364999165921312826) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 102762974726248130400632900) (lf 7231979435594699227144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 846774597218435122) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014166282395) (lf 918839886764146752) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200686117047) (lf 139653010145376) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056413) (lf 828755793682972684) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 1153022670817132582) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 882808885621522480) (lf 11208351879)) (node (lf 102815948431499) (lf 7379535385880762466334) (lf 102815948431499) (lf 102815948431499)) (node (lf 57730333745161) (lf 1062972119552196658) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 140747018207246) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671497359) (lf 1008913529116033048) (lf 1153025970560024632) (lf 10671497359)) (node (lf 7852236851) (lf 8855355984270085161004) (lf 7852236851) (lf 7852236851)) (node (lf 8191291231262545068174) (lf 140748226887688) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 1153024868632461332) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715631349911) (lf 1144046259834699888) (lf 9003074071839315427408) (lf 101715631349911)) (node (lf 34638576115755) (lf 7600977398250670227520) (lf 34638576115755) (lf 34638576115755)) (node (lf 974919) (lf 1153051256106614792) (lf 974919) (lf 974919)) (node (lf 140753998905528) (lf 882808891795603516) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 106113677910169) (lf 1008919575893114958) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260921) (lf 14161281036) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305045) (lf 130849266073612) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 801734195516145706) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499207) (lf 3195235) (lf 1098986069003108400) (lf 110510650499207)) (node (lf 12684992683) (lf 112160789856286) (lf 12684992683) (lf 12684992683)) (node (lf 1663051) (lf 1098994320709419076) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 1153051256509267982) (lf 8255266859) (lf 8255266859))) (node (node (lf 936836693155233928) (lf 918841537642201128) (lf 7674701321951836094524) (lf 936836693155233928)) (node (lf 34638307680295) (lf 7822284278442500816950) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 801715503818473480) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 801732003874881574) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 864777999537930270) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 7600977402648716738632) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1630359) (lf 882786895388639244) (lf 1630359) (lf 1630359)) (node (lf 141304358985967) (lf 1098986071956291652) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 417827) (lf 6715371531134182948888) (lf 417827) (lf 417827)) (node (lf 106115557171361) (lf 116009215361044) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944728738600517712) (lf 1062950674377408524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 6936804527508742930474) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 936842187961401386) (lf 1204359)) (node (lf 15503646887) (lf 9371810764144247308312) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 122606686961702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1062963868517138444) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3252619) (lf 7674692309255023198258) (lf 1138699)) (node (lf 35737416605737) (lf 8264979106917989695528) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871749) (lf 74773770108936) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 6789167512429386874900) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235077) (lf 1144021520219095098) (lf 1153055657642852412) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 8855301948771138011194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265082710607389065360) (lf 7674674271766769500168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9224480056519836713138) (lf 97867272699952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103364831690900) (lf 837769595913191478) (lf 103364831690900) (lf 103364831690900)) (node (lf 35738356211743) (lf 131955086458956) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 91262686642188) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 801731996492890150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1220741) (lf 3408201) (lf 1098976173398310960) (lf 1220741)) (node (lf 11342766217) (lf 8264898036627138740254) (lf 11342766217) (lf 11342766217)) (node (lf 15503794375) (lf 116012436029488) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 747675606690611214) (lf 16443613413) (lf 16443613413))) (node (node (lf 1207006484530044932) (lf 107214867136570) (lf 140749434585138) (lf 1207006484530044932)) (node (lf 133603213631667) (lf 113260972589096) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 1153002877594271752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 1098959680723877908) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 6715326495144419672198) (lf 1144026468625399884) (lf 8781587035567761784900) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 8855446063959214129210) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311307415701) (lf 1153025967338799112) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 1062947379332612146) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421577519247) (lf 12886081600) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 950352988990685192) (lf 12819325111) (lf 12819325111)) (node (lf 1826971) (lf 93465468026892) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 846767996390572070) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 1071960072789655600) (lf 7305658333200028598407)) (node (lf 1053944578930204810) (lf 8264979101420431556638) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 99135754527527676485861384) (lf 1062972119954849848) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243913) (lf 7674674275065304383502) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113810124955787) (lf 878296495940796446) (lf 1153029269094957112) (lf 113810124955787)) (node (lf 7852204053) (lf 123156845821996) (lf 7852204053) (lf 7852204053)) (node (lf 1712209) (lf 7010510420318724866056) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1153025968144105492) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 837753103238774808) (lf 1099008059235991656) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 8265069192104676802624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777875) (lf 846754799297871884) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 1071960076145508412) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805780625) (lf 1080987065535823968) (lf 10805780625) (lf 10805780625)) (node (lf 11806208975238779568176) (lf 14965669900) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810645) (lf 846774590507466764) (lf 1810645) (lf 1810645)) (node (lf 3440927) (lf 936842186350526506) (lf 3440927) (lf 3440927)))) (node (node (node (lf 84122371432581) (lf 3178857) (lf 1071971067906097200) (lf 84122371432581)) (node (lf 129754989961386) (lf 8265096195010743402526) (lf 129754989961386) (lf 129754989961386)) (node (lf 13758980235) (lf 17181696104) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 801728704534691860) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 900827139401121836) (lf 7674728343549600366652) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 8265042165009354391606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595529) (lf 882780298319101960) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 936839992696242214) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302683) (lf 10604380190) (lf 1302683) (lf 1302683)) (node (lf 9224218816401005428890) (lf 7822347338732888768584) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288981) (lf 1098959680723648524) (lf 6510288981) (lf 6510288981)) (node (lf 140204578824383) (lf 1071971071261786192) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11544100996) (lf 8264898033328603856920) (lf 11544100996) (lf 11544100996)) (node (lf 869299194305118368) (lf 950367283447365652) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709622460577) (lf 882808885621522444) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211569) (lf 828755796904312874) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1062942977796407338) (lf 1597587)) (node (lf 31339370061863) (lf 112160387203096) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377215173) (lf 950360687853895722) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 134148204068876) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3416479) (lf 1153024870645727282) (lf 10403045515)) (node (lf 1369129474381414440) (lf 7822284270745919422504) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8707854109071898132676) (lf 6124958618387998687240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 765693307493105684) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080579607) (lf 1008913531800387648) (lf 1153029269497610302) (lf 2080579607)) (node (lf 3825655849) (lf 7822320309438543102010) (lf 3825655849) (lf 3825655849)) (node (lf 8855446076609772716176) (lf 1153022668803866632) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 134706416615636) (lf 107762877497392) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 120958896783508) (lf 12214992950) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705591) (lf 8855446074954330406990) (lf 69823216705591) (lf 69823216705591)) (node (lf 679963) (lf 882796790993436684) (lf 679963) (lf 679963)) (node (lf 3252619) (lf 936839987327270950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 882806686598234160) (lf 1006706695)) (node (lf 10994520700901422022666) (lf 8264916051025648255006) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15503777927) (lf 129756532932656) (lf 15503777927) (lf 15503777927)) (node (lf 2007269) (lf 1153014972625010702) (lf 2007269) (lf 2007269))) (node (node (lf 1215988393071165446) (lf 1179715) (lf 7010609525898806263864) (lf 1215988393071165446)) (node (lf 133053390700723) (lf 9371954888128416448552) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405666967755) (lf 801728703729385480) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 8707664924895688933396) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 140750642544708) (lf 10330573011789929414664)) (node (lf 12953526441) (lf 9372026955618059157562) (lf 12953526441) (lf 12953526441)) (node (lf 8117540287063797563540) (lf 8707800026287440527368) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985305) (lf 882806692772347960) (lf 17248985305) (lf 17248985305))) (node (node (lf 8191210140627843104910) (lf 1008916277358231624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 1004403881100640264) (lf 17114325179) (lf 17114325179)) (node (lf 2056395) (lf 97859890708492) (lf 2056395) (lf 2056395)) (node (lf 3293453) (lf 7674728331454972461094) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 936853181466918960) (lf 9740061028098481635332)) (node (lf 59926672416811) (lf 8855301933377975222302) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 122608163815484) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 8707709957593427836942) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706439) (lf 900827138461597726) (lf 1062950674377801784) (lf 13892706439)) (node (lf 1387172460663029780) (lf 7084387493895012302902) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 53331750412361) (lf 765686706665242632) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 1062930883168501780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428072601) (lf 927825095786348568) (lf 9003083094431732973676) (lf 119309428072601)) (node (lf 103916399648939) (lf 8265096213702441074752) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777815) (lf 87970862497804) (lf 1777815) (lf 1777815)) (node (lf 1144052310303654074) (lf 936853186835775550) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 15100813457) (lf 1144046256412147824) (lf 15100813457) (lf 15100813457)) (node (lf 1441187619047669808) (lf 122607894986764) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 97863514603532) (lf 1040479) (lf 1040479)) (node (lf 3162407) (lf 140748897255466) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370117) (lf 3342697) (lf 130849266532400) (lf 110511187370117)) (node (lf 12819193999) (lf 131951999451166) (lf 12819193999) (lf 12819193999)) (node (lf 8634004080183119200394) (lf 140753462091886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 882793497827508244) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 878304194132918326) (lf 1153029269363392572) (lf 12013723795)) (node (lf 105015777091751) (lf 9371864823832450269238) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595473) (lf 1098953083654111240) (lf 132505178595473) (lf 132505178595473)) (node (lf 140753663541484) (lf 140748629737510) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671579283) (lf 900812294115098664) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 8855392028460266979400) (lf 4094124077) (lf 4094124077)) (node (lf 6510288921) (lf 10737811468) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099197104318) (lf 134151156957288) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15302230148) (lf 6863008534118911098904) (lf 15302230148) (lf 15302230148)) (node (lf 1153027620096901280) (lf 122606956314666) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 8302034753247350751392) (lf 1071960072789655564) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195187) (lf 7231970447087142141994) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 548871) (lf 3506485) (lf 1153024870108856362) (lf 548871)) (node (lf 88859811120682653817520134) (lf 8264979098121896673304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 116011631378500) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 140750239547404) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3342701) (lf 140753326932016) (lf 110512261243017)) (node (lf 16040386703) (lf 7084369471799921393704) (lf 16040386703) (lf 16040386703)) (node (lf 59928820162573) (lf 765686706262343688) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930162339885) (lf 1098966279941685268) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1677893637) (lf 1144021519950659638) (lf 1062952873401057340) (lf 1677893637)) (node (lf 105015642841239) (lf 9371954895824997842998) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 7231925392399170682888) (lf 123709085556881) (lf 123709085556881)) (node (lf 1990771) (lf 855777398426681386) (lf 1990771) (lf 1990771))) (node (node (lf 10805797013) (lf 11275468840) (lf 10805797013) (lf 10805797013)) (node (lf 12685107373) (lf 139651399532616) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 107762877497356) (lf 14564368537) (lf 14564368537)) (node (lf 17249067201) (lf 1099009161700474990) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 828760191729549360) (lf 4630585349)) (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 1098994318964588586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 140753863868428) (lf 1876069) (lf 1876069))) (node (node (lf 909820593553129611) (lf 3473791) (lf 7674728338052042227762) (lf 909820593553129611)) (node (lf 11216124835161333661736) (lf 7822320299542938452008) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1062970472298815684) (lf 720657313366704136) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1067481769849749676) (lf 828743699055116308) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893319) (lf 927851487487967304) (lf 1062953972912685118) (lf 10268893319)) (node (lf 4362543129) (lf 112162668904506) (lf 4362543129) (lf 4362543129)) (node (lf 1728659) (lf 8707709954294892953608) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 134151156957232) (lf 2089207) (lf 2089207))) (node (node (lf 10551960982613777399822) (lf 12483428410) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117051) (lf 131955623329876) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827037) (lf 140748628738060) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 7010564480006927826982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 1098979471933243440) (lf 11208302727)) (node (lf 12550774955) (lf 100066161770526) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 17181696048) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 78072305287182) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 900827138058944536) (lf 1153024871048380472) (lf 87420906365063)) (node (lf 3825623061) (lf 105564659515436) (lf 3825623061) (lf 3825623061)) (node (lf 131405532717199) (lf 87970057879560) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 8707691946493453205524) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520954929301) (lf 16107044899) (lf 1071971067906293840) (lf 88520954929301)) (node (lf 34638710399027) (lf 8265042170506912530496) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 140746616012808) (lf 974937) (lf 974937)) (node (lf 140753999134904) (lf 1098979474886524984) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12953329823) (lf 1008918476381487180) (lf 12953329823) (lf 12953329823)) (node (lf 17114325151) (lf 122604674154504) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 114354578391052) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 140748629278758) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205152083657170948) (lf 3490145) (lf 107759119401008) (lf 9740205152083657170948)) (node (lf 59927477755949) (lf 8855337962174994251806) (lf 59927477755949) (lf 59927477755949)) (node (lf 972888033719779464) (lf 140750105600060) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976939) (lf 1153035863346249742) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817679) (lf 1144021518340046878) (lf 1153051259327840312) (lf 114909770817679)) (node (lf 34638441930791) (lf 9371783759039157452854) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192781) (lf 765686710423339016) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 1153051256911921172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969822186296669536392) (lf 756691608480841758) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911276715) (lf 131954281152576) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 828743699054886924) (lf 2023647) (lf 2023647)) (node (lf 14093884494345342271550) (lf 140750240350270) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8265006124671624741008) (lf 8264852997332330070040) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691389089) (lf 17181597708) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826975) (lf 882806686598234124) (lf 1826975) (lf 1826975)) (node (lf 3424553) (lf 8707664936990316838954) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 882798992432857130) (lf 1204357)) (node (lf 100616656707719) (lf 7600923333064909127704) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336097181701) (lf 134154579869812) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 1098986069003108364) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7674674294856513683506) (lf 7379454317793297612932)) (node (lf 130853293572238) (lf 7379535391378320605224) (lf 130853293572238) (lf 130853293572238)) (node (lf 100344827939109294114947084) (lf 846751500762972168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148748914294828) (lf 1153012774004375572) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 14295408787) (lf 1008913531397734458) (lf 9003074060844199149628) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 7600923351756606799930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178546321) (lf 8781451894593591590920) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443662515) (lf 1062942981286101034) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832378005) (lf 1008900884195442732) (lf 14832378005) (lf 14832378005)) (node (lf 35738356244535) (lf 116561923440716) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777865) (lf 134151156957196) (lf 1777865) (lf 1777865)) (node (lf 17248821441) (lf 6567806593440074252326) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 97863514603568) (lf 10000343173)) (node (lf 57728185999369) (lf 6862945487022662680606) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 122607894986800) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8707529813608332689422) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270128132100) (lf 107214866432035) (lf 8707800049377184710706) (lf 9887797121270128132100)) (node (lf 7718002739) (lf 112161460944936) (lf 7718002739) (lf 7718002739)) (node (lf 61028197556239) (lf 7010429355525432049672) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324303) (lf 81370840170516) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546503) (lf 927853686511222860) (lf 1153055657777070142) (lf 10671546503)) (node (lf 106115288719529) (lf 113262180548666) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762089264516544363790356) (lf 7674701293364533772296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 855781796473192498) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521357582479) (lf 927847086018904128) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 139654083887216) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 846770192460890124) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 7010609516003201613862) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 936852081955274800) (lf 13355835527)) (node (lf 129205167038635) (lf 7527109338470707314718) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 1004407182856798264) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 801718805977251854) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 1080971123154092056) (lf 7674728341350577111096) (lf 113810124972175)) (node (lf 7852154901) (lf 112161729380396) (lf 7852154901) (lf 7852154901)) (node (lf 8781650092566125297806) (lf 747672308155727880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 7231979442191768993812) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462601) (lf 17047249022) (lf 1153051260938453072) (lf 101715094462601)) (node (lf 34638576050203) (lf 8265060184905422045248) (lf 34638576050203) (lf 34638576050203)) (node (lf 581655) (lf 1153052355618258952) (lf 581655) (lf 581655)) (node (lf 140753864687800) (lf 936852087324147772) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 123705863954585) (lf 1080977169931173966) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356260913) (lf 14966587404) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305037) (lf 134148203610124) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 828755793683021866) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001325703) (lf 3228003) (lf 140750642249776) (lf 92919001325703)) (node (lf 15906218155) (lf 8265069173412979130398) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 1099000917779185732) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 747685509006147604) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941237384) (lf 1080971124227833896) (lf 855787290273235004) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 8265006136212335362102) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178595533) (lf 828737101985349640) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 828753601639153702) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080595987) (lf 900806796556959774) (lf 2080595987) (lf 2080595987)) (node (lf 9224227824150620029098) (lf 8265060189303468556360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023575) (lf 936830091722391564) (lf 2023575) (lf 2023575)) (node (lf 141304358985919) (lf 140750643003460) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 11611218053) (lf 6862945483724127797272) (lf 11611218053) (lf 11611218053)) (node (lf 141300197728441) (lf 950352989795991572) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348696) (lf 1098979471933243404) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 7010591503803715354666) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 8707800044979138199594) (lf 1597575)) (node (lf 127005875298439) (lf 8265042148516679974936) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747322053) (lf 116009885630506) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 1098992666072973324) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3449251) (lf 846774593460338738) (lf 1006739467)) (node (lf 62125695672361) (lf 102265856147496) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306155323589) (lf 1062924286097981448) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 6936741465019331723284) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295408773) (lf 900827140743299136) (lf 7674728344649111994430) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855378520966094717072) (lf 828737105206640648) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 101165807632432) (lf 2007157) (lf 2007157))) (node (node (lf 120957017735316) (lf 864791193677463606) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823350956087) (lf 139651667968076) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 801731996492808204) (lf 1007709) (lf 1007709)) (node (lf 3195139) (lf 828753594659766310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 140749434142768) (lf 13221666949)) (node (lf 12416524425) (lf 8855193846986918133790) (lf 12416524425) (lf 12416524425)) (node (lf 13490512007) (lf 122609505796144) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 7010510423617259749390) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 107215269789760) (lf 8781713126461723738162) (lf 1171471)) (node (lf 133602945163411) (lf 8855392010868080934952) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644900102929465358) (lf 747685508200841224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 140747420860436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 13826023502) (lf 1153035866970128452) (lf 1253401)) (node (lf 12416639145) (lf 123157785346106) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206549) (lf 7674728314962298044424) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249001717) (lf 1098976176351641650) (lf 17249001717) (lf 17249001717))) (node (node (lf 105014031999119) (lf 1144019868133081152) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911309471) (lf 116007603929096) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728715) (lf 1062942977795899404) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 8707709970787567370278) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1098981670956531760) (lf 1122313)) (node (lf 1417261) (lf 102265185058846) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 950367286131720252) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 8707691943194918322190) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706443) (lf 878301993499017246) (lf 936849884542795832) (lf 13892706443)) (node (lf 7852236821) (lf 9371954890327439704108) (lf 7852236821) (lf 7852236821)) (node (lf 44535523156041) (lf 7674593206973476683784) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 7674728321559367811092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280490633) (lf 864774701003046936) (lf 140753326932072) (lf 119307280490633)) (node (lf 105016045559987) (lf 8855365002464456196160) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827033) (lf 936826793187459084) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 1098981673909780540) (lf 17114816699) (lf 17114816699))) (node (node (lf 12953329817) (lf 15033565280) (lf 12953329817) (lf 12953329817)) (node (lf 11806208975238779568176) (lf 116010422517772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810637) (lf 855781789896425484) (lf 1810637) (lf 1810637)) (node (lf 3473695) (lf 93465468076074) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92918464454789) (lf 3211625) (lf 1098992666072973360) (lf 92918464454789)) (node (lf 12819194023) (lf 116558836432926) (lf 12819194023) (lf 12819194023)) (node (lf 15772278987) (lf 1099008065611399276) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 828750302298963988) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 918828887084204067) (lf 882808888037507132) (lf 10134659219)) (node (lf 105015777091763) (lf 109963377180726) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858284177) (lf 936823494652854280) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363537) (lf 91270203375654) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269907) (lf 1144001176435408926) (lf 1269907) (lf 1269907)) (node (lf 9224227823600260169882) (lf 8265069196502723313736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 140747420631052) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388927) (lf 140751448309840) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15302230184) (lf 92369177608216) (lf 15302230184) (lf 15302230184)) (node (lf 1153027620231151800) (lf 1004410478975811604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441441) (lf 936852081955274764) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244337) (lf 8707691958588081111082) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 873778601320824964) (lf 3408193) (lf 140748897714218) (lf 873778601320824964)) (node (lf 26940786663433) (lf 9371864807339775852568) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 950362886877184042) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 17180721164) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3359103) (lf 7231979458684443410482) (lf 11476787339)) (node (lf 11216124835161333661736) (lf 8265006128515753967656) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 990906280989769924) (lf 639585917098639368) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994218402152652) (lf 8707628896098669903892) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691192343) (lf 1080971125838446656) (lf 936853183077679166) (lf 3691192343)) (node (lf 3825655833) (lf 8265042167208377647162) (lf 3825655833) (lf 3825655833)) (node (lf 696403) (lf 7010609499510527197192) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 114359947362352) (lf 2023543) (lf 2023543))) (node (node (lf 120958896832660) (lf 1144014370574942262) (lf 120958896832660) (lf 120958896832660)) (node (lf 69823216705567) (lf 123159127523406) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 936839987327189004) (lf 1007691) (lf 1007691)) (node (lf 3260675) (lf 91266444820518) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 936849882931986480) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 94568603549726) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8486430125394151096454) (lf 130856044576816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 828740400520232974) (lf 1876165) (lf 1876165))) (node (node (lf 1216014781350232070) (lf 1597584) (lf 7231970454783723536440) (lf 1216014781350232070)) (node (lf 133053122240658) (lf 131952670539816) (lf 133053122240658) (lf 133053122240658)) (node (lf 131405666967751) (lf 828750301493657608) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 1153019371074240532) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573028832560988180) (lf 1144030866671910996) (lf 9003074065242245660740) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 139650460008506) (lf 12953526425) (lf 12953526425)) (node (lf 9003002018649834406036) (lf 8781587002582412951560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248985273) (lf 936849888300892216) (lf 17248985273) (lf 17248985273))) (node (node (lf 8191210140627843072142) (lf 1080973871396290632) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866527) (lf 950362884595482632) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 101158828245004) (lf 1663131) (lf 1663131)) (node (lf 3326221) (lf 1153029267886997542) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 104460584468528) (lf 9740205143286557491204)) (node (lf 33538124898317) (lf 105563719991326) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502109321) (lf 1062952873400885308) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 1153024868229808142) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13892837519) (lf 918841536971112478) (lf 1071957873766760504) (lf 13892837519)) (node (lf 1387172460931514388) (lf 7379535399074901999670) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 62127843434569) (lf 6567806576947399835656) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 1071938082557460500) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428007049) (lf 1008889889079164952) (lf 1153052362329145452) (lf 119309428007049)) (node (lf 103916399648923) (lf 116561118134336) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728711) (lf 747678904554258444) (lf 1728711) (lf 1728711)) (node (lf 2089087) (lf 104464342908990) (lf 2089087) (lf 2089087))) (node (node (lf 15101075617) (lf 17046831230) (lf 15101075617) (lf 15101075617)) (node (lf 1441187618913452080) (lf 122608700391436) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778271) (lf 1062947375842476044) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 6789203553321033809962) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111941) (lf 3178861) (lf 134148204068912) (lf 110512261111941)) (node (lf 16040583339) (lf 9372026940224896368670) (lf 16040583339) (lf 16040583339)) (node (lf 1679437) (lf 639585914816921608) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 936836693356052500) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 878307492667850806) (lf 936852083566051388) (lf 12013756563)) (node (lf 105015777091735) (lf 113261912113206) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556937) (lf 140746615554056) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507124990160) (lf 93469226172458) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671579275) (lf 918826692624613416) (lf 10671579275) (lf 10671579275)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (node (lf 5973286937) (lf 97867272699916) (lf 5973286937) (lf 5973286937)) (node (lf 9445881518900173848766) (lf 17181180008) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 116010826072120) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 1098981670956531724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227955) (lf 7674692304856976687146) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p39136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c1648d231962350429bc26d099300d41c0c63d03f90d9e202804f0992192c21f432d99ee0d9c658803501f60cb40fe86150c720b0469d8d3d0dca14dc1c0825d04ce475c672438184360a7c3f987f50f2a1e643f48819102233941ae83811a452046334823e8a6f0d9c6588035065a07f430a916305c218f46a080fb058233dc29b8d2306ba0d5c6728d2f242a0f4468a453785a60f3c68a82f71a5d0cb61b38cb101f600d410d922b19ca48d41968d15046648b466b8d3b05c2484432291630fd61fb431187070e1e1d643cc879d1a821f7c437862b040a4714003803b1942183c00f866b0cd2061469f8d3d04e60a241b9432da46a0d9c658832d22c61c3c6a082d324750cb691a922b19ca07c412b8367196203ec01a821b19ee2f0c5e282e124221fa43ca87b70fe6204491c82731a46324c16983d30132350414f86d5065a04dc08c85390a6e05ec69b802b016611fc91fc69f247b19c433985c2a47348ac67292110fd21e543f99235247248ee1c38d22a47334f412b821b19ee0f4c14f92378dca34ea908d21119ed48d69158ce504ae0d9c65880fb23c20aec6a082e1245a34541698d2304e6324c69e80990cd2090c918c7e90fd61e543cc87f30fbe345407d82c10e26188c15d8035043633dc9189233860a34ec69786e507a20a7a918c2e117862f1466b82010076010400f8ca101420274917c1930b8548b690a8ce4a4570d9c65880fb19ee09b4691824723c20aec6a082d31a2a0cbc17b8d2f079e2c5a914c7dd11321fca10bc625003e085c312801f0e6a4736099831486cf086c67b91cd19ca475412b826d04de348c69e82d105ae34546a0823319ae34ec32286290dca48a41b38d2f079e0a7c3fb879d10f2196a914c70f244f0cdc15e51d5a3aa184c30a863d1a820b5c691835d244b0b0400c8254a3ab07f4006800f23aa4886160861f04a947568ea8d1506ba348c16b8d41066e4862909cc93001a33dc13282691a4634f41ae91fea39b33dc8e6920d84b6324a8e6d20d05c2484c90c8d4105aa345469d823319ae086c67b92210c7218fc8e68d3d1a6e122c64952238fe60a82910c64503fa003c0108039057e324c69b861f23a211fc24586a71a79486631e870f03fa003c15f5213843633dc12b92191a2a08cc66b8d3b0c8a484c69e86690c521b9411f921f8fd248763ca921b90ea196a909c2731a460b5c6a0873f1a85483610d8cf7241a48649098d14a433095c10d8cf705a2348c1398c931a7a026433482430fd21e5443a887f1a7618a4372868908fe122c69b92030882198290bc3190471483690a8d1505aa48346a05215843633dc909c23319ae34ec32282030fbe1e643f592119926483e04c825b0479483610d8cf70c7a1c3c0fe800f0022008401c82bf192634dc04c825b047a1fa43f587950f321f7c320820919ad190610186410c8e473c3128d3f091619bc69e520b8fbe200644d87ea8f431e84400520982f60dc2903c7df040548168fd87b6a407100c01c863f0851480620180390c7e10aa8ffc67504a947f60f48202a3f722643f447fd91361ff28fcc72b062615743a544a78aba0c52250c4a70b5612828fbc403085a007c2eb91f588ea128a8f9d197033947c634680b323df22148f6c85d0f7947ae2c191e98baa14fa8f3c7e90f2a473a8f2c7bb23c7225441751e18e1e0b028efc09904c602ca8eec0390c7e07e28edc2c71a2a07f40fb8cf7046623dc69d51d98cfe029412a51d786ba348a8eac2d1058e0b546918d091a820d748e9c63d0e1e0b0400781fc950707f431c8d3d05021b9437f8acc91ef335c1108a830c8a23dc007802103e6324c4c591d119ca0a0469f86df159a1bfc33a86a6a3a302648e787950fba1fa4101823d05c20aac1a282bb1a11473e3db80b2a39b189c31c8d3d0cd21b9411f91cb8d1247263f4889910fd471e15d82bd001e18540fe498b81de262a354c5cd0b0217f2352c6a50c261aa28e2c1eb008208128e1c8a10fa146fe8e191bf09ca135c4e751c3a37e26fc26d89baa38305dc0bd82c0a37f27144e484df137146f601f8645040946ee2ab855502f246e605285c2a36f02842e145f78bc217dc2fa87790b7a132a41cc891107146d62f085890a1a17f28d9c0c7235946c62f0858b0f1617fa8d7c015001604640cb51ad82ea06e28d5c5e3232146a68d486e90dce43728d4d0410dc6410a8d3c6770da546961ba91a38eb61d6431251a1a2fa0704235c17f003d1196235855908c9467e20185390c7610b28cec63f03f919de33c86770b85466e23b85c30cee134a8ccc59102cd465e0bb8179003d46562c88168a3272184331c89d1099198633186050cc1211e0bf80a68ed717942b8876b0b851ea63d488468a9715442a5876289d7178c219847109d613328c8c43309a1463e3ab877ca31b178427f85cf0bf5462e2f287330eae1e041408372a3131d5c38982c0999f333c677822519f1461e3e888a10f89461619c91838b2605a28c0c76302d71f6443488a882c305ac2ae816086df0d8c051825486db0dbc2e0836ca2ff190c33586b4a2fb04ac0be81c0a2f706040dd517986360e3c15582f2a2ef15ac2ad808708cd45d6155837b05b545ce0e1916ca2e30e548b5516f8bb215d42e385eea2db05d40dd516b824206928b4c57d0bd5459e3099165806a07f28b1c0fb057d) (ReplayFast.packedGroup 6 0x190416b8d2304da09cc6728d3d0f3a026424591e704810cb664982af04ae080c31c832d19ca33dc69d8d3d0dca1e74313882f1a6e19043cac099091623da157c20319ee07dc31c8d3d0f321e92101c641000e0d143ca82031a2a2f1468491d31a820b544c542038f2a19040038345040618f40fe800f006a47846588d090596348c1578ce5069a34bc1f0838a855f190400383450c7a07f400791e11a1200d46588c930072003467b82550cea34f413491da840734ec3ca8641000e35041018d091032348c43782d719ca286c65842039a7618ac1198cd70c8a1e5410d8641000e0abc15582cf196200d40fe86390c7e34f469b84011436339433482030c1e1f7c44d886c9437459c01a8641000e0d1412a922b150520663ca8641000e0d1440c91c6931732c4443c03501f607f430a82c090331e543208007068a0cbc1c54795843619040038cf704ae206467288871a121e5468a823319ae34ec322886f1a4609cc6498d3d013219a431486e5243e0902437c345069234bc17b82bd05761c3c07d8d4105ae32c23cac8871a12190400383450f2a34f41398d2305a20b4c6588d410fd303ec8f047958632221c684881919ca095c3208007068a19a44378d23192602643ca8d4105aa32c491882408f2b20646728257110e342464980990cd2086c3208007068a33dc38782bd04821fa43ca87f32466485a443c81919ca095c320800705560d2c6918273192634f404c8669110e34541648d41058e32c432082571032001c672834b1a46324c04c82731a7a19a40f78cf7178634ec31486e511ef1a2443f87950fd20902443cce5043608cc66b8d3b0c8a080c9058240903307bc12b821b0c82001c67b826f04da34f46918c9310de34241658819059a0aac6588d151a8208cc5e18cd71a76191410186290dca1f94439c68f0f4f1e9c443486f8c82001c1bd821b068a33dc43980fb19620b5c1688d411a2a1c3c11982bd19ae34ec170886e90e71904003837b04360d1467b91e10576350417082d31a2a08cc66b8d3b10df1914372920d053d1c2644c87dc8c8307a40f581ed19ae3394684864104663454437826d1a460b441698cb11a8203ec384486f83d2335c32082331a2a07b468481eb19ca4754658803501f607f430a863d058235041ae82d31a4519060f58ce50c820cb43f5c63904de07da320c1ed1a1207ac6728257242607d2196c2ad0f4a0cb46a0400799ee001c320825723ae07da3ccc26919251906003882f1a6e33dc437863903ee07ec139826f001e004401080351a46324c6728cb101320b5c16882cb1a823454684870f057e0b8417c921119ae1fa43f587950f321f7c32082211a7521be00382ad1a821e941968ce50f3a34f4317882f1a6e33dc69d86e51926090e04c848b2396090a417c0390c7e07ea346c62f09161a323d2cd3d19ee47740fa8d371a76324c25086e509162b344c588f7050e1bfa3cec2ad1a8234f433386691a7e339419691dd1a6e324c25082810916262a196c26d1a460b3416b8d09196200d407d81fb0c2a091c16042ad9a7a18f40fb81fb001e008401c8035192634dc2508cb1055a0cb43348ce504da348c1658d090e13091c8f042ad855a34f2196cd3d0c62122c2008689110622143ce87a5105e1ef420a810b01660264672826d1a460b441658d151a121c3c15f873f06721c1450d4007865a34240038d15058a0b1c1648819178a348c6588d4119ca095c0f782732422324c69e87e90cd21e5443f8bc3055a1a243148d3a855b48dc67b4007865a3424384800704de33dc69d8d3d0dca18a41198cd70c8a086c91a8cf71a7634f437286290466335c322821b05da34bc90d87950fba09f410280411941001e9038d3b0466335c322832d1a12086c672922d24220ab43f587990fbe0814003886f1a7a18a4439486f8466335c69d864504361c2467292110fd61e643ef8205000e001400087ed0f3a21bc3f487950f6e0cb4684922d055a07bc0f8920704e6348c64982cb059a32c46a091d11a6e467c23f80b2a3a31edc316860f0cca19ac69f91d1016611fc34f51d18de6350a384d2071a7608cc66b8645065a342410d8cf70e1200340078021007207cc01a8c931a6e32c4200862d0596348c91c8ce5242a483c8e882ad0fda11fc245879d1a7a21bc30786650d4d48e669b862d0c8a476c33a82550d420d6436a8d2f05da48d6101921da43a1f728edcd37192634f4250848b23b51c269038d3b0466335c322832d1a1207f431386390c7e18f469e8d371a821004384887315063392906c7f704061f863ce87e0950707f431f8d370c7234f467b8c930942122c541898a90e7204433487f10c1e1e9c439520799ee481c9068ce4a40f095c69d823319ae19141968d09043633dc91592351a7e48e40fe86130c4e18e431f863d04aa34f469b8d4104ce199c20087091a46183c1ac886d1a5e1e641769206a47348d412b832d1a1233dc0f98035192632c413482cf1a7a350433a86a10e7e1c0a91ac2570466335c1968d0904360a0413f8ca11a5e010417682010fba1f7c3ca879910ea1e5c91a81fd004200e401a8c931a6e32c404b840101ea002291acd3b0466335c322821b19ee189c31c8d3d0dca196a915c25719ee00340fe91d7992618e41348d3c978b0b1c1648cb1099235025e1c47f0916467c69b4819858a)) (q (ReplayFast.packedGroup 6 0x1794063c7572489030606080c7003d17be2ec85eea657143c04181630ada11a2994c5df023a0692993c4dd26214c969668142a64720741ed4837912e20da990d2cf02754c7e1a190c6909b15fc0a147c98f92225c41083d88fb31f6442683d4a63b151c932531b824a072c0418162a3231b148c8489f9142177444f8762a527179494953198ea217741ce87230ec54a1e94393178a92151c8c053158e560ce43a651918bce037c8c8452f8a3e14ba989d30b07bd4bd62ef92f4a62310c4229530f86420a6c1ee52678e4e1d223d1c00910ba1e8a90dc5df24cd45ae08e813e9323177c1d0916a90d3179490d485190d22142420c8a11081051614d8990827705142a4813aa45b17840e7922ca61b49d4446530b827e4c2696688208a77148429d47dd8a421f72983c86b104e0f7a447c891111d4c163948744a607202442f4f9f903a0f72667cf9f045e333a91bc5df246d4c0636b86dd22414bfe1c8811d246b0f6491a9254a30317748c052658bba499297ec5e7026206040e052fb8ada15ac18852f988e2170a187c45b0ae10c36186856f061d46068c081a4a5ef044c094858702c949a62f39268a4370ee490d52f5834a48d41ee52f381064652978d197032d4bbe03a8069003d202e0b9880aa3d714848f5480b85e60d544058815913a2052976c51f081614b2404c8a110111b2636492ea90ab228442a8552a5d71cb43988624a5d349f41ee51e98a4247a2973c5a324d920a62f0850b0b1217ea413c829104d4b96453884591222112971c5110c0145ee2f383bf22f54b662f081c925b14b6e8d192daa5c3175c0cd43ab82ea0eaa2f5c57b09d217aa275c0cf09d54b7e19383d8a5bb14942e152db876a0dc41b982b524d54b6609883c122d94b5e069801ea53713f426848678e561d22282c5cf0a0a17ea3e8c81d104a228443487d110ce4a6c0d25267a4ce047443581a50fb720a43ed52d58b9e141c2fe52d385e6203644b880ca5a304fc967c863259b225c3e452cb8e521c9431252c98b164b1e2e892b4a48f228492352b18ea24ac40b5926ca46f48dc0d252c5903a209445088690fa2219c0d285990bdd498e1cb926324e548ce919889ea2e7179c09283bb22e54b0e2f3922d877648b2960c11f07364afa944d2890fa14afe2be85d902e6461c0d252bd8eaa1d4c31252bb8a4a1d4c38a52b98fb221341ed52b78bca1d5c1df87808a7f14842e9853ea56b148429f453b882e14ea959c5d709e211c424f52b182424952957cf3b07a63c6a956c13125414aae290853aa55321a443352a783ba17fa952c0fb0575461e8c3813ea547047492a52a1838a45b294fc5e5078e024e361877e812302440058092a53b1d5c1c5529b8a9217ba918c339078648c294cc7190e364a5e36486cd0c494a560bd819ca5271b0c3bc52918f0e0fe2947cf3907a23c6235bc6b70d761892946c59302c94a2e18f82f2a50f177494352899142217a923c5dd248d0eae2f383ab026206ea943c5ef10be2284923c7d1113e491a942c075232d49062c99240a36704bc8d9528382fe03040dc47c7864e1f1a925c5790a3e492a940d16f24ff0f6493ec867109b21a441247c78a3e15e408e810b027e1f143e388a1113a1f4442681a50b3214c293dc215234549e62c7874ca4a717842c59252a4ef217c93ac8a1113d49ce2ee8723072e1d8a938c85f22dd49be0a182d1027949b62ee872307421d8a935c2530c4949a61db813122f5494e0ef9252a4cf15f42f752658ec6498e44f88a124c320741ec525f87760e2a92ec111021a007a92dc5e10ba217fa92cc103032d495e2198468a49f15e428f85c7249d49562ef839102e60692927c10b249d494e2e8878f0bfd115622a884d113a20d2928c51f0aea493e298924da32645ba925c531027e4926426889d0f8d491e0d285510ec549161de877a874f1d5c39385e50f0e0e9c3bd5243824a0592920c12902c948ee290871b0cee189291cc8690fb148de1ec92358fa248ce450881ca46304a43998310a45b04948bd46a98bc21aa2915c5850e91487e2c185d50a791f762e984170a791eb603086518fba22643d6464f8ca2193c2b8521b8eae1ccc3bd40538ca2014a3e6c8690f991ee615187f511361ee4658521788fe1a22051c0a30b85485630f86a0a42715bc0b352118b261c9c3a5520d8cd6479a903c04b0ae117de2ac855b0bed479e04d8240a3b71cac8ebc58f0e95475608c91d18baa066a8cfc401091610523dec7ef10ba1ef40554d418e1e0afa69dc713057d20c642e88309a6f185415f4d15886e007a684c4010a56104a66bc015057d32c604b80aa99431b5434f4bc58b0615c2029c05304311d3e01b919e8e8f1d1c2ad874e97871fdc43cc89510f12b3633786a0830706140c1801e9507110423f92029437226c3dc498b8fda1f848e247938f26002247bc7f305391e5e3cb8008910318e4350486f8dbe196a40cd22905491f3e20086330a56105224dc49b092a170a3d5c1430f561f3a3ffc5bd09451e963ff88950fd91e7631c81fa8f33013c2b8442d880610b23cac0530ae10ab615688808c8319a4196c1eb0f290abe3dc82ad91361fd2101c63d03ed001e3208007068a080c1578257065a07ec00787991a820ab48f0826f04e63424672834b1a451e66101832d03f600d46588c9300420abc12b882f1a6e) (q (ReplayFast.packedGroup 6 0x510e31b8428a8831cfc0b0543f887e15c29e0c121278105fe0bf80d3037150f631d8424a8774aa42f7543986820582a1bc7570f0150d60948168a86710cc265543180de50be0938162a85b0d04542542b83aa020c0b054298a12128aa13c7250e2950962ad856f02c5508e2b78164a84316fc251541f8c7610aaa0ec43126d5506e2c983410e994e3e2e3857509c6102c9c75419806e10aaa0bc3410e8d213e4278530a82b10ac31b84a2a8270704a08c0d301b2007aa07c3b90f0150363c187270e99502e1058054a8130d04a03c08102c15016092928323664972a01c08101d550063938778a7ff0ad438a53fd8b260d040b353fb8c7e10b29fcc56f02d14fde4228864a7eb04940b453f389b24daa9f8c39b02e64d7a9acc12726b14fbe2198518a7db21d442c86b2a7d71b3432953e9878a06ea9f3c845114e1d9a22ac40b0b96115429753e5873e4ca20a0c11f063e05029f1c71322c54f862e891b0a7bf1b1426553dd8ba2066a9edc56f03754f6628585d10b1217f29ebc17527ab04c41e081baa7a71b449b953d1826246b29e7c037032d4f362de84a4a797084439a8652a7931cac3a653c78066022a9e2c5830e36107495553c3816e07029e0c17326f14efe021808aa77b0f1c9ddc7570ef54ee6085924aa76f15ac3a653b588e618929d9c3c126e14ec62cf8760a75f168c3b153ada38649d4973d2e7132146862c091a0a75700bc04553a98da2133a9d3c677098e11f29d2c43309994e8e2c7856d0ade11843a5863b08594e8623a849ea73f10c425a48578cb6215c43b539d8066109a9cdc6350d414e6623985c2a72f162c3c58602a33f04cc8cf53958b164b529c9c58b0f1617ea8c9d1930a594bc62eb92f0a72302149c85277a4ee17ba9c8c58f268d213e33188610bdd20fe205852f091a20fc427538f8a5e198c43085eca71b1ea4449538b8ba24bc29c4c12b003d4e1e06680eaa70b15f42f95369a6d2119a9c1c85b0cb54e0631d8428a6ff11c4265537d8b164dee2e885fca6f31d441cd9180a6ef11bc25a47a382560402307c7a30c1d4dd6355937384120a4a9b8c2090629473610791cca6df082411c519d807246729b6d1c310be17ca9b5c46f09654da62b5874aa6cf00dc2145365819a4bf2924d2490a5d4d8e104830ca657124c2e152c58d5a12ca953c79b0f754a6e395874aa4a302dc077523b805e00cc29e520f826647de0248570a3cf108495551bd8ad611828d0c5cd0bf5467e096801ea337105c29d84a1093e18d423986a0a317164c9995175806e47da450c7192475068e2ed81a2848718c4121489d8bb24b123e8c5d90fa1226e2f391a09133164499547c78b8e49422efc5df0f8d19061318640912f178c8cd4895876a462a448c31b22e9051614a81449117178c94d48898bc24a9a43ec1e923cd21c6318919e90db089c8de485d83d6483a408c1eb1021069e2ef81a6840307a410045f38bb217ca158c1ed056108160f48204848307ac120423d83d608f211fc1eb047d09160f582448823100420844138802104a20ac401082912d62ed84b48a63147c298452d8a3e14b22f8c5d90be11d8e2ee87628357177c0d541a98bbe06a23b2c5dd0ec91d862ee87608ed317743b444b98bb612e2259c5db096512de2ed84b68f3722543cd47b1912a1ec242bc89b10ad1e5e44d8796905b226c416483f912220fa2a9c8970aa51f9e44b87e68f3f22743cf483d913a20f2402c89d1009169645085a490272284409481b9036222a42dc81b10f920ce40d88328f8721743e147b390ba1eca3c9c8990f25216644c88888f8322643e0460f90e2183a42bc86d0c1d169642c85a48f3f216c2d2455390ae154a004c79f00111e6e3cd8008a6c31914103c1e9040d17ae2ec85eaa6bf04840d2c5df03494d762be85ed8bb217b229dc5830ba614ea9adc175038604940dd47678bba1d9a8b8c5df22e14b562f092d4a62b164c98a531b8b224c6a8c8c4f52321490619c9240a43f148490f47cf805a1f3a906c1eb2419476e19b91daa367179c8d951ad8bce46b28c7c5e5231d109620184248857100c21547158a4a1c52080c527020118062f086008bff17842ff45fd8bc217f22fdc5e10bf5150e29085428a7b148429e45418a42150223ec40708f9109e20184268853100c21444cd8bc61332301c5e10c0510fe202843e899f178c26744cb8bc6132a268c5e309a1134e2f184d28f0317943c047798bca1de23bec5e50ef946160949184837f179c0df516d8bce45b20dcc5e7037106ee2f381ba837b179c0de477b8bca1dea3bfc5e50efd4cbe2c4932ea5fb0edc97e43ab838e0eaa95dc72d257546362c4918ca2fb179c8be5359803e49740918162a5c717442f081dd25c54d5e019849ea6ab04c41e081c18bce0702049c5e5071a024a950c5e702620f049505353871a4d462f392a0a69f0474085813ea69b10d42b8534b8bae065a9a4c1c5032d068e0d185a109694d1e21984f708d14d16017808f2687005408c51698afa17640a192cf22d14d062be933d22dd4cfe23884a2a67b1eac43552bf823a4afa99dc0cd03020eec2f381c503794ab62f283c525594ce610a8652a66f03a404853358baa045c0cb533382ca15bc3a540c78bca1c9c06352838bce4a0a998c52b18814cbe2f085cf09fe17f2282c5e10a094cb63938783248b) (ReplayFast.packedGroup 6 0x2ef66288bbd178d3146116822918a157163338688a2ff12b48bf4bbd845608b45de55c3805e02329e0c7232781570636f829eab7f110428955bb8bce56ecadec399072e0e4c52055bb8bca179cadd8ae707222922addc5e50bce0e3c1ca8a58ab7317942f08790a94f16d42d985e50bce529c1e455b78492029aadac5c7250d56ce1cf8aa4ab630e4c51d55718cd255c2ad7c3a1073a292aad6c03f2b2956ae1cd8b18ab5319a4ab255a785ce47f2ad2c09b0481568e01f8206ab4319ac120559f8dbe190c32e559d80825652acdc047003d2a661cc8a98ab330104102556b800a55aaacbc7e1040956563238204ab271b54aae55918d2a1892ac7c0412b1b1914102558b8be217cc2ca8545096951ae2ba946aa5134a240d455898cba561e42d87e4ab0b010c0705583930213644bf556faade0a72ac0c58d0bfd0bc62c9874c85df0bc42a882eeaaff163c2c9808eaafb0524a68557b805610448f280acaaf318e413786a6aaef0264ab9557588ba480aab9c66b2ae30a84ab7d49d04810abe020956e815f0a8415780aeaadf1914ab6c2a12ad748a410255698c0a182c344556790661ed2ab2c09904812e2e1d78b8aaac7075c0ca55618b1a078c96a555f8862137425a4b8b83a2537a5bcc0df25f92dc65bc8b7109ba2e2a5b6c4e716d92dbe26d84df16dd2db627084e916d92de626c84e316f15576337869eaab701140a495428d7b1af421c84ca893b174c23884ef0d2e108424e53698b1e4da2aacc6350e89555e2bd84dd0bd9027607c809d003d55562bd85f2aaa713f437f555189c21ab4aa887610a8e15342f693f70965554645388a9108a4aa425985450bd9553e35692c50e464f9a08ac58700ea04540b1554d8226552e2ea8196a4ff49fc2f755498af613a444f4f7ba1b240fc37290d68d4719d431c826f0d453c967c08f250dca3deaaa3c1130a7955164478864aa8700bc047500b8696402a804d009069a0d1c8005009a1de0d2c80441cd839a06eaa49c5752925550627685fa9fe314ac7f8553f84b6374aa9ed03720920b24163908b09923adaa9dd00b20c6096c70355398c7207daa9bc5cd0b0217fa4adc96109ce256aa9ac1c72a2954ce2ca85ecaa631df43bf87312579036e2e485ec81ab036c06a801eaa5f00d401c853caa5b1754955552b8d8213f438154ada95a51f6a3e85eea97b52f4430552982f6066a2cfc59f09654b5ea78950f22da05d40de8117025e4b5aa93c5ad0b5e0dcaa92c20d0ca5548e21984c308d1548628d87dd0a31547e8be951f0382226c2df843b0999547e2b6812f099a547623c801e8fbb160c3ee551b9976112478e419f8baa045c0cf551980d6545e06480eaaa2b05d40cd40c1a9e203029f1c37327c60db28e8d19723a10306060846ba9e206fc0de812f08d5544e975877eaa23030c064801eaa1f1754a86c175032d542e0bc81772a1301dc035801e832b06542d7819eaa0f140c079550583b603caa81d2bd0d931dec364877caa0315f42f754ff8c2a0af2a7ec175269553ee270889ea7b707449ed54f98ea2227aa7bc181037953d62ae856d08cd519ea33935ea12b0df484a484f8b8e213aa79c50f01e51e8e0be87a2a9e304ac8b6419982ea0662a77c1db07f153b61238274a9d7280c1558a08a9d3197403094e78f6621eaa72c4c30a31538e23784b6901f203c9f854e1848e0db29c4c12f27114b16272846f08624b12a6fc0cd037918062e78600a9bb0e941fc53db875e03340df43b38b5e16b41d993db07661deaa6dc6c30df952ae1c194aa8c03141c30054d981be06f2a6bc05708c553560bb847d0b85203e91c880ea6f31c8c9bc54d382ee06628c3c121230e4d7a428c7550f010b6e298885105b5534607b8134a99f415c6e7825f1fb54d0e0059342a99b003400c8118a923524409f52bf873e4afaa65c11d230e4ca2a64c0370859531e2cb85eea98b12c43b454c38b8e14c2a60c4e508a9285e2ba85790aee285aa5fc27f09a552f641e848ea9771c8c44fc89f0bd952e608f813ea96f2c0c53b83a1175152d607d8118a967102c29754b1813608f2a57c4f90c0152b62cc8597230122262e88888a9570e94a54c24706e5529e1238374849f093c31254a5a59a04fa428c851100d528e3e6813ea94311247b7549f853e527640087f4a93710cc27a8468a9330e540909497913a0f62a28c087066a04a48ca521f82f6514220fc41f022e487aa4ac7a70d11472634491c90481227e44f885ea9274a24a355491a59a218c8b7548f8b1e11829bac0b726e9523628480eea917003404548678666219a41fc577107d522604f801ea90f037c26948818cea2202a42c13d24de050c1638354a907042ca40c31f027d51fe8b7947da75a217aa3dc4ef099d51e68b1819ca8ef101c2e154758d861dfaa39c6c3231d51261999448a8e30e14a36546f8f1a49e2a36c3a507ed51ae2e385eca8d31b042655467a51245baa32c209239a0c34159801ea8c70944109801ea8c34af43bc545fa2de0e6ca2ec17310be516e8e1935ea4970474085831f027e492c3e2859923862642a2cc80f101a48e4a2bc8a525cd4a1e0b9839f0ea24a1aa2ac6350cde1892933c78724cd514e2eb819ca8a31d5c1b8544fa3ca1042a26c25306e5512e2eb85c2a7cb05cc9f2544987520fdaa23c1db13255116837852b1d6d)))) (q (q (ReplayFast.packedGroup 6 0xc5409682c0ad8b410c86e86df21c55b0e399877ead83412487486df21c15afe2ab85c2ad7b082414556bb8c2a187c34f56b9886e11a2b5bc043018659c206dc4d901b55ad631c81fca30f0e848c3546381a203c2478c8f128c55ace0ed817b15ce16b4a5556b1842208e2b57c63d03f55a562ea91eba3d65a52b56c385074a53baa2bc7d528ad5aae1f38f58ad5317542e156a7848e0a42b52c24705195a8e0ed838903291ade35b9474ad431a4c31244a78ab6129ab4fc3b128e95a7638b85ecad370ea41fa531ba80a4c6a9f7c46727de1192a64c6372991464e023808c8bdb138c20591930bd95a6626784d308661472428d55d10a21a7ab4bc5c30cee5a5a8dcc5e50eae46e41b956978da211f2b4ad2030a855a4e27189beac77161cb1d568f87525a3ab48c32f26dd5a3e0ed83f4ad1b486c3b1568b8b925402b44c39f29f15a1e9679500ad0b156c2ae95eead070a64b348992ab7b0a6c4c34ae782f60e1c0cd4a59872a0e445734a49ab7a292452c56818b1213cc92b567f9e7617e48645677acee421ab3ec29b05322a12b3dc37b25fd49b61cc92370b4649928c3c11f027e461c3e285a324ea49b2b3cc17307224bd2b3bcf230bf241cab3ad66f1ea559ce1608316ace3043c08b801eacdf44442fc9100acdb1a1459d566b89164192b34c3bd0eae5992b33c209233e0924145566582f60e1ca54566382f2066ab30c2550c2607f2b2fc4050a4615c2a6ac0190a4e5352b2ec6850dd9596eaa38587270258ea9acc55d26b1596686a90e7091637c2b2bcdcf0a56358ab2ad65504d2096c8085655a0d2098c7e954238ab6508ab29c5ad0b82065ab28c17908f2029ab27c5610a4a0b04189564d81e21bdc148564ba09a415c2958ea8ac9310dc02a4a4987222922b23c4e709b627323cfc8a3102a0d52033c51f0b961e7a032c0650002019a08ad5472c7604549c056458252020419a8168ac870f0c3998129066a4dc246bc8d7003d5906472801eac7f049c0388162ac7b01d4034938aac77044c8f45639877653da9d2c0d109ee4e92b1bc58909e617f2b1ac6ad09b61bb2b19c4fb0bfa15642ae84cd0b7e06e2a59c5cb296529261c78393149146a60ea954c855f08841574f7ba3523deaa60c577298150160e29404a74f16ac9d344558aee1152b18c33d047156be1cb95aeac53096cab24b7196da2dc25b7c4e116dd55e633a9578a853175ca14560d8bca58a21a9c63b06a555062e79540839b04940e6557d808a55f29d0c5d727414fa609893e890e300ac43851b58ba246d2af8c5812be157b60ec95eca36707148d9459f8d5a167c3b2551d86aa205c40a9239114658323bec4d1099e10eca8e46b78e621cb495e86b70ef92f162908bc4ac5f137421884b2ac5b170c9d3c0a1274d46d60ee91b4a487070c921562b88de557ab14c523080a164c3938570a55f4abc1e683cf1e2d430687683d12181537e0e2817529bd2e2e0ba8b8aac3b0344289533389a6144a49cc57d0af224e238fc4032a8e076c31186170e3a164cb0e871f2665588e86282c9221d58761c281db074a0fd2b03c8fb12661a144a5471f8806551c38f825724a658444658103127a250c4a7961d2c0e24cab08c6210c2e585caee86a0ac0f171c9c7892b2c0e584427b894b2c4624daaeec403080e175c284849e8e3f1c7c1c488fa8e3f075c008861703fa07ecaee833b01020ff41fa80f3075e0ec437c81d7026e188430b869f2ac21c7c47255dd8022185c1c4827503f60cec04095dd07e9589e2c2952cac2f175cb0b56258bae1292b11c46f2aa1551e2ea9546ac4316042e692aaac3f101c20284fb01a21332b0dc33f0e4e1e1c17856198a0e127a933c75d0b85232e19f859324cd1c7e20186210c2e1a7c2eb84070d42127c1c492b30a06253c0cd817b2c3a16d40b681950a461014b0c885f238649d4936961b0e3e1544b0f839f0eca06ac05b80eb1196164c0a485709197233c35688caac3f230cafe88fcac3b1d44489561b8ec649b41c6839f07ea0ccc47e561988062344aa38943126e24ac49e85c72aad585e2018407094958568a290710db6451ab09c503093d58462879606ac1f53d48ca560d82e6582e1cf96098ec657ee2a881a486d30da42e1492f8e6657ea493c92f09b2138c493492f925e137449255478b0e551aa5ec5c909b211bca5e946aac0f100c20280830b22118aa34c4fd28d158166df8ded04ba36b2a34c407080a51a2a47c403080a523ab01c5852c03175429e55ff8b0a14f2afec5930a46101439595fb825215c2afcc33f2519524ea4981a4abef1e0ca0055f5aaba1a7c3388778abe71aac37e55f18b9a14f2af7c209076a0c521a9c53908550d461a985a306a157b62e89580a437165c2d1921aabd722ac3b255e98d7e1ae431255e7892e480aaf2c209062555b6020956c90db07a4436540b8aca15a4a0555e3808e0222a56c7232959578644e83dcabbf17249435307a60e45baaeec27d01d53156617826918a9576e3d887ec97d3311c5f4825b185157660b99328abaf06340b355d5806207e2ae9c3990726293aabbc25b2aed2b262458ac8aba30a2c32686d2ab9f193410c55cd805632c2ae4c04700860a3aaddc5e50bce56ecae495af2b9756ac53055c9ab7617942f38a4315e6571e1cf8adc8c8318c43204c51808e08625e3c6690481) (q (ReplayFast.packedGroup 6 0x5e242d8975ab03b15f41919498af9f094405355ab8f8a4b348e1886330392d26be795ab16915f3e27497ceb03f4aa491c981daa02166499451818afa04741d0872328fa486c2cc9180b0371c8c8c058198e56605eb42874ab02b161429f5813a2de2d7ac08d51101dd603e9cd84a4aec730c42e1546d8f1a0ccca3646bd823a06a2277c6c52ec616f4277937f0d7a10148d186970dfd5d8e2f1847109de5d8c9bf580d89c2602ac03c087300d602e93e85f2b01302e4358860eb00f1644a7a8166ad7b0ed4a88824704ea5af43ce577b87b65dec4fd58058aba0c5ac01c5092ea5600623a80a6a8ef148ca3b57ff84be3f72bfec7dd14315fee8b78ba8aff345bc4e957f78d561ab4bf48a20afcb17cc26a892116ce5d6cbf257f5894a1284238851aafe7443c802825d20ad5fc626e89aeadeb1be4b7a57ef82520cd4af257ed86fa2c5abf5c3352bdd5fa606884f12fcf11c4267525188a2068c02b9250afcb5f045a5573f82f65cfa296c5c70a595f8e238976309a550a634d9428afc32274bdc83d92fbf040c1bc819cafbb2d2c24e84dd16b151ee238947a893b14842f1847109de1af424e52f98bc64be2bedc7dd170d5f662eb85bf09495f5e2b58054afab085414957d3905a21dab93c5d70d3a18fc25255338fae470c422885f2a6612d224ec49d2e4d4b7631291a325b95e1e2eb9786afa3210442f935cae0b5c1424f42b385660402ad5c4e92b555f3e2708b42af9b16fc0cb57cb887215c29f3c6ad27ce4daabdfc11302c14fe62ad93f8ab5713745ab5431ab8e56ac579453d8b0e50c429e8423003d3d26bdf8f48af930824be3c0570471503e399940e86a700dc1a957c5841e0152be1d1c324aa046cbb557c189d217cabdfcf2907a63d62bdec37f24c55eee42f9554af73532c8b585992d0d48a6150922904015ede40d87e4af6b04a41e44a9987222a629c0c53d27024ad2bd9c4312aaa217c42093f2af630ed4b5357afa8762092bd6c03503e95eae090839503515ea6b8e97a7a4fa45ba52cc39914b11bbeaa286ee964b0e441cc8b24af4b087cad65649841e5922bd1d2af1e955e8601a96aeaf3f0bf43bd579d84f60ddabcdc43109ae1142bccc04d04312e6631b863525552df625186370d412c8630c86a096372c6c27484dd16592c6e58d84e116412dd65ba84e909ba2e625bacb7d09c22dd2bc9c17b2f255e5e04080f2af2b19d41b75793870a4b829abc5d70b7e4d5c8cb54298b7e50a2bc8c0f301e25774b5b578f8b7e066abc6d51101d55e2e341960504c609a47e757898a065e1e20b849ea40f013c903578581e203cc0618043003d5e0e15481ff06255e0628480f2aeff04740908a02ae2f2c8cb8b8b26aefb274c4e0840b13955056a0a849eaef70a64515567d8d0a3c8a55fd67d157e0a5456c57798a121282bbbd1ef0d115dd630b801eaedf1424bb757738a1203c2ba8c7572ea15dc6236962e828b0514b3e8984aedf4d2ca8580f2a5734ae40d245f78bee1b0427c85ab0b5a132c2b58778a83b135ca0e576da52e5c4abb5c2090e660f0c18a5769882e551abb3d34327555d961bd8b36a85f46a42c381132a8e05e40bb8423003e4bbca1757638abe170abb0c4170b065d7e68a806d08c55d763f09594aeb7105c3ee93a12dfd541e0419506aeb313b42fe575782f6170abaac16902ca0c5410995c2adff107cb7f9670aea70e2c34d84a2aea31b0cb89495d92b2137c4ae574f897e15c2ba6c6d12e255d2e287870486cf0d9c2b85749acd227ea3d4c7a910495d1e14d83dea6ef13649bb5745aa8e596c089803302c1571e1d095c6a37346e42e14b0188162c02ba1c5d5022606729b9c3b526e55d06043949aae7f0e1c0ce573d8e660ee4a1b573b8c6e1092b99c129066a059ab1fc59103aa044c20f963f2a8e100cb995739852a0f5ab9bc3b52cc95cd614a8982ae67465c8d457318fc21eeab97c2992cb95cb62c484f30bf55cae1bc812124d95ca639983c3295d46e63ab91b906e619fe33f847cae4f468c2e15171a38645c2b86c1dd2e1950ce2799432ae4b17440ee8ae6ae471a144c95473877a51cab90cd1508c15c7e070828a9a2b101468a571d85320dfc1ef571b871a0c32b8cca1b0f5d5c5e2058b32ae2b07740ca57138e660f0c3c057118e660f0ca3a54af8f1251d22fbc7890d8213e4a5785f70bf55c3e3c48828ae1b13ec354406788de019ab85c399072a2c1ab84c86d007e1eb2b80c5ad2e015c1e14a83deae0b16fc0ce570389ee46aaa51d4a3100d2ce6b818b1307322ce2b81c391073e2d92b80c5c103395bfe8cf8bc4adfb16dc26956d58c225b52933c6230c42101c93356fb880e11e492e520f82f216ec094965f241e4972b7cd0dd1bd6122c86856f782520c529b8d371021a082418a830d0e5e0b029b8c12928464dc2a79c08329e54fee01c93faadeb1bd43bc56f3806a07eab78d45907420bcab77c0352d695bb630986150eb95bae07d82c0add31b7c86d52c78b024b1c9c095f0978b10dc5e256e7a3b2170ab72c2b3042d5b8e1c486a4adc35b841cf839b160d5b8659c83a115c5424e1659092adbf40e41659026adbb156c2ae8312adb705ec3ab8372adb308cc14656d787121a947c156d58c321a7ab69c03502315b462ad96cf8aba0c42b66c70d0eb95b2e0218088ad93082c11c56c7861a) (ReplayFast.packedGroup 6 0x42c42788630e2e4b348b583190652605c551527d8afa04740bd94a5020649f41939825027e4b34431916f160549f608e927ca94b04740bd973f24fa0c9cc128b0315865ea4584527d8afa2d7cc098af10216218c18f94a4884352b42eb817b042e1d5c2f294770a42170c236847508e611c421096bd0e660ee4434940f0d5649f4b7f8a2b14422864b17857b27ee5f02b5ec217295a10841d381a10bd2079c50985852dca28ac501977f2d7a0e5418d857b2e932274b8e9748adcb05ec2eb819d2ffa0de450192d18af61cb618d94988843085c3ab85d702f6179429085c308e611d4a569477023a13bc9688327304a5f841c6872d0e6621a4a07927d031a045c90f8373233e0ad413d83150b0a1cfc95585710842192c312527d82f6175cc0a95ff0e361c6439f84232dc91cb6193857d0eae175c0bd85e50a42170c23a947724fa040c0c68117021e04fc90f801f259a458c6a088630e5a14ec2f9951109aa03bc035955b00925dee2c28570a4fb175cb9f87dd15862bdc584971d24fa5f02968c4ef03b615f408e82170eae175c0bd85e50a42170c2388475295a51dcbbd8103031a045c087801f2fca467c39983b9281e2f141b9827b16920c542f9831925a15f96081857d16ce2d6457884e1063e5e7696885f2aef71d5c2eb817b0bca14842e1847108da1f745b38b5916961c9cbe0885f108258bcbafc6ab16fb0ef4a1b46c78bae13c495984710d8e2df2b72d6e52f3a0c32a56d32d042d4f8e36195f689df085c2f481a1074e079a10bc5e90342085c1e581e709de28b49f18217034217a41e581e709de0e64a568a2b14465fdc8b7885f2bf7470c93a87650ece168cafd54ad842e06842f483cb03ce13bc2c294ad0af65ff4b5ec10f022e234450c8503082e4e84baf9670a95b085c0d085e90796079c27793e30732175cc17977b031a5af41ed8a2b053252b2b5ec37f295b175c1cc982f2ef6043c08b88d1295a5af44fd577b82f60674b9f83792ef54f8e10b81a10bd20f2c0f384ef145a085c0d085e90796079c27793e3144615d410b81a10bd20f2c0f384ef27c6175cbfd8103144645bc43086630f8e1c5c2e397e50e560e64284982f0a5e1024250869b13f60dfc1ec8319064a1d2cb4289f6aff70e640bd819d06f2288cbf28575305e0f6418c832513ee08241da9787061a5e2638797218c7a1c729f1c217034217a41e581e70a1213bc2eb97fb022e043c2c297210af628649f19788ae4316141cc8509295a1cacb90869b094220bc29c9250b05f0e6440e8825113a49d49549819a98e152aa56ca032efe52b2bfdc5d72e7e60dabedc31b24c5494619b874a89df05ec2eb811d0afa0c9cc1297e1073213bc9288103027e4b3441088632ff6063408b810f1616253c5d796bd2e3a2b6a928c5d72e7e2b6c5d7971d104a4aa4be097db2ff513be2eb817b064e5f841cc98250afa04742778103031a04fc96688632ff6577408b810f16165af4b9044ef8a1215f408e817b0bae13bc5d192512ff660e45d452518fba57fc5c3840909ba4942bf0c57d023a5f82bc3c3373031085e10b97871425603e3ce8274afcb288ca3f8a02af0f076c10b8962aeb7217c2f85721822e1324c1d4867945a51f45014217aeb660bc10b81db031a040c2be85e916d61e448c08af110ce2d7cc09886110c6198c96694c322d60b4c164909d2d9f03ecb6948678e56076c490818d020615f408b810f2d9e218c966916b2d7a219ab67cb670be65f94be084d50b625e1c5a548678b0a0c642648748842f277cc17975b042e46040d085e903ce040c2be811d2ff2218c966886722d55a46b67874a90cf15f408197f910c64b3409e805706522674b488986842f06842f481e7020615f408e8117021e085c2c28867027e4b3443185f309aa60ccbc393e3882e11d4b904867831a0c6443393e307460fda9f1d1811339466e106823890cf161408b818d02f6175c1f588672c4e100c21098312955219e081857d023a14e4a5585bd094a127c26a85f310c64b3409e805710ce5a443ce486784de4f8a10bd181034217a40f381030afa04742eb8217027e4b3443185f309aa466cc1942178632085c264858510ce267210bc117031a175c1f582170b7a1d6cc07983a842f043c08b817b0bae0dc41b982173077589c21081fca59f4b3c09e42178a4214e438d87191a82085c2d884a50cea1a8210bd4770b8611d42398216b01f14e4c07583982164b42c17d75b0afa175c2f4982f03b65cfc3c8983716be604c085886110c6198c96694c322d61c5c18c8746b06f57fcc0a8423070160d631a871cb067270427489dab063468c394874ab05f06842f481e7070a05eca29575bb05e57740ed817b0bae5d6c0c68b6b23022bc4c19849d30622d62c19c57d16be604c085886110c6198c96694c322d61c5c18c832930322a8ac18c5090afa04743ee95ff2fba2d2c20492518be610c442f88632386210441b9250aeb714242be817b0bae0674081975b16be604c2e388610cc614bc204981189421a6cb77575b8bae05ec0ce81032bba14242be811d022e043c5b598112302015c578813d0e564b3443185f32eb65f72c17c1a10bd2079c1c2946d133a60b68c089deb057149c29282beb05300c41c058278da25fa2c12d81d2fbe15f419183952f71608e3c187270e89608638b87c6aeb7))) (q (ReplayFast.packedGroup 6 0x1e14af6589f86f648d2c4ec3c726b54dee2c6937ab1370a24381589983ce3d9ac17c81d305e1f4493a93af8a8e4ebac4bc3b726b5625609897fcb0df0f04c375893875e4d6ac48c12700e24652c47c32324c548ce919931896b72d6ca07885eb0170c9c2be980b07b1051e0a380f702314d7e1cc95fb26451f6618d87d926bd5e8e34b8624a55f48ec9c0528f8b9a48ec963498baf464abc947477f931621f2340c7270efd11ee23d86810b82029ac46d88d1cf23d5c16a8f38b11b623473b82d31d0d623616882d71e8d569633495a4b117120c2238410b11347ec40846038b1a180a602cc05180615c2c43cf071e960d1c1a68f04aff35fe40fd4f07868e0d2c78358858d361282c41c053043201442b8588180260034046587f8db25712c3ec0bf0f861fba896c7e50fe2448e102800504813d8e8918f630bf244b2a5cc323297161ee2c485fa813b03cc078819b032a01e4036809caec3140c20f87dd082e4e8408797612ce161e61c49534a9b30ebca6c58778742553ac29c66330a561d63a883930ec961ce0be81b8b0e307148d6586f8262037cc36c175038107960f29580ac6713ecb1941158b0e58fc0ea942f022961ae1e0935aade31c8cb7853efa7de1472c34cd2b089243f2c33c43508cd11de23b84d2b0cb1b7c372915eb0bf0034c2f53e789b64f9ac31c2bb254a03f40b1488d874a2232c30c6ad3081617e04f980eaacf18b422480652ace104211ec23d241647f2c2ec79d04ea07d2c2dcf3b1e060d347955775aeea07eac2cd0631f7608848945857b0ae420436e9078b0af1b8436f9148b0ab1c3c15e5853a4b252ca9edc12527b561460b98121073606aaa17c1d5285d613e01e984d80460182c25c62d10da104441687deb093056c0445847806a1e7413e8274a3731d5c2f291b888a715242a78452ab4f0874ad358458cfa095284ac2ab212951de2f3817528ed610e0889562abdf1cac19b95eeb083210493a84b6b07f075c19892f6b07b162c2e885fab077164c3a45839abfe1c72c1bc26d06ba488416080192cc160ce01480aab063011c11a808e837b05d40de58258c9e50fa17ac72305e9224eaf486fc911b0e0c1fa4595911a224c42092a90be217cc2ca85450965606e29098178a4a1c729d8c7330f0112de25c84b70a9a4ec2b19c0cf2c66074c2d585af099a604e2b681b8afd31b14bf457fd839245b2bfdc7570ef15fe6007800b057e186c10c5221801e00341ae826d2441473e24591ceafef05ec8ea57e5804618a424597e388921042bf0c26f2d695f76025804f0ae205642c29342af7b0cf41fe53978a224e5abc9c58b0f0a17fabb6c7270f06506a0d3c1730722069abb4c3990a955d2618d83d4a62f4af4bb64b5b82e61d4498b85f28a9749d48e1854a96632cc41cf839116b52cc65878399166159ee02594d0a3cf1c6c2c291e6a6db4db4aec4a59864e59ea524ca59149158ce0e99632a74f16fc9d354c38aea530a296c5750a595b960ed9792a7ff1cbc9ff54b38aee52caa32c3b528c9473e01591cea3a3067c8e8524b8af2492a121c1eb04855a7e39387872d3d5a0e21c84d2a9af105c20f87dd0b064e84081810f1a2a535c09e47698a9a1da2b05c70f0e394ede2ac93b6a81f05cc93a91c30ea2582a944c3990d5a57ea211c1213035085e10b81d703aa05ec2eb84232dca1c9c4da96830da21d5c97c852113a6171ca07928902422672b41c9db2d061c9c0bd875713a213845be976910d65d24413899d02520ee419c831504f60dcc1bc83df2c860c944c35769a2de55544e9976913815d261ca9748a5131d5c2f29437071a4a22bd4c32515094a2697c855f2fc64dfc05b84d525115d6e3688b7cae9321ac413975aa5134a242f856e5a65a108e10b81d703aa108c4ef85e90f2226d498a97492dc95d6e18d83dcae93044cbb494a5133a264cba489c0909f15d416882d3109d12769d6975a8847085c0eb81d5093a108c4ef562f806610ac31d874a8847085c0ea84232ff2085c0ea842306721cac2c9886b104e5ea41cc89d30aea58bc19c872b025252944c9837f07b20c94af78986af53085c0eb81d51369491e1cc9246893b1274b7289de8a97069c0d485a30a955b96b7f885f2ff112760bd85d72a8e044cbb48403294a5ea4b72849d13a15ea65b58b8715b62c2cba4c31b06fe15eca4c56e5adca5bfc42f97490b2e26744c9831b2f795d26aab89c0adff4eb44ce56e595e22d2cbee93ad2f755af614a832507bd58be081884f0e2e1d2a211c3390e5604a42c9954702265da421181672a670ed4af7831504260232a56c69b0a02128aa52c17b070e514a90fc69b048e0e1c13a4b75863649b2363c43508c113be193831f15e1108642f95331082068a10bc4ef042e10845ba83b9144645bc43588270d8e52b4a52818d2d9e487aa52ca2b07721ccc2eb973f13f65c7418c832513ee082493ed685061a1d2c15a972096eb085c21084ef295a1b1c515977f1446280c2ba839506365d22363c3a7142513be21094ad0bae085c08e857d09de076c93e83b90d8e040c0c6921f01f60464017803725665294193813f259a218c8b785f309aa11945ba54a583b65292363c757281e15f42eb973f0d8e5294b17916f0be62e9c2708b9aac5f0c9c2be886310d64b34413916b02162e9cb8e8ad2a94b1ccc2be8b5f3026) (q (ReplayFast.packedGroup 6 0x138c567599d89b2264c5679997838a0334bb95919823e15f42f9980b10be218c40492cd05e60b2ca5c58ab95b662ac51f93d7038a264ac55d39715aa0e64cca5397834a07744c953238b161e2c3a64849a81e4c8a0d2c9933316162c9cb92d515b22b3c92985d131922b1cbc984fb15b62b44c5586ad258a10c4aa793e71092211456185510fb6229c3b285a30ea22b1493481a5147d62aec558393158962ae1c6991915b662ac3c78ac707320e5c51f98af158562ae1c6991915b6496cc558a3f0732665a92dc58b24b5666e19983fab3330e14199968eb32704742be88fb0e4e2df436186d115b22b4427085f310c64b3409f810b33264a6456958b38e4e62cc56a89933332666c0e28a3eb337665456a5999b216665451f599783be2b1accac57d2f72042c56985d533261614c1259938206042c56999918b0a47a2cc7d98f02520c9c4fd598fabde5ea2c90c08732416636092921cb3172b2c8da8992b313074c9cb53b382621cac9d9534f864e4d3a0f2c5cf03c96096a9783808f2b1e54c12598787520feacc2c7290e4a51528ccc56f22ee021c3a79198a8ab1c14a2a8702b307076c1fe53c98b0a4f22cc0c103032949ae9358290a2f320248bc597f85820c42bf1c0272fc565f600b801d026a597acbdc5850e9965e628184a2b2ef1c9c178484d80b62132cbac5bb033565ce1e183b1068565c60178118b2df00dc213596d82aa1d3c233550d83865432cb5c1c7075e4b5a407c121101e0bca91cd23927e164b618083033259180e0f18602b22715e4c89480b8556202acb4c1032971659e085991aafa35f44a0e5965807a112403094e70cc1471602091c530fb02f43e187e28cb318b422286dd0cb21042122c09b095a61f412259638c861974ca28874b2c3161c955595f85ca47f232cc8310cb1657600a82c0ab13089c3228449004e18c4c25886d0d0a5622cadc25703e9196643d86589a1300b4684595984ae4672103c03f0c8a089c10359578d0664cacaac25732a700c40fa51438c8a01048a159518c8a00fc8a1594f90661ed40315935b26a1962ca6c52b1edd652e3229142a3835bac8e08196a88700cca2159498ad61d12ca3c023090a5f8aac3c2572dde065232fd5870cbd6516384886cb28718f412b858503fa1754a97593f9ef211247b5593d890a26e2c9dc257326664f431c993f22ca008401c80313286096c7388f09197264ec788852b2d2a274ac9dc63904061a94353821b0daa187c38e852932763c32ca1d93f006200e401099330c72095c6c38c833286363c10186a50d4e086c36a861f0e3a14a4c9d8d8ab28764fc01c8d8704ae64cc31c91651aba14ac4e98717328318e48b296949af709646bd593f84ae5ad4c99593db26635f412b863922ca39cc01486a50d4e64f4793861f03fa54e400782cf05aa3c5478b8337057d64f630f86d504060e0438e821b007200c42948f1d19763c84c9dc62d0892104cbe9d7d30cc164e630f86a68a6745941c0871d307214cca97593590f21fb2c99d935326564de79382d51e2d64d6c9a826904c63bfac9acf0f04b63c8ac99cd7d1b1a09746bd593181026482c97c1d5280a0652c96c21330495fae09497eab2270e440b99912b2570e64afd4d3f9a7e112489a5929acb6109abd5c0b72f554dee0ec937a9f3f0e64afd8f9eb24f151c0a15925a756065ac8dd91b29654f4606693d0b1df4e242b852f180d201d40ea85d70a124bc4c779414b243164cc9059238ea21d92c90c34102d1647e39194f8b23b05d42f3852328ee0d6c933591b90962104a0e59198f0a645e39393ba83a307441fa591580620582c5dc0cd30e15e9ebd3837b3175644e193810b299564460ee990a8cf319e423e590f81025024c86c111021a5e32c85c0cd2c7164262e881dd2f25641e1c694deb20b0f6493288210aa2151c9669259027d640e308871d0e8961e62eb9878a6b34d640b45901a85e58fcb2d58ff8b1e11a2573c5d715cd63f62eb978f094963eea939528afc718b4bf151238c8e19ac891487d8e1247ec8e2860b10f948760e191aca28748741024d4f9a9e4564224914299cb40342248ce4b1f30f1c06f87810b7a1704269856d038146560439194a3174e3c081918aa6434c842f740a3a3b219d40518254b1ef0dec52b58f58cd202640599205048163ce29282c0a7d305d49f458f1891a1b5c227575582525d52c77c47524b963b609281b8b1d70a3c3b9828ab1d304440cb4145828a2b1c4bd82971365639e78b82c91e296396070828eb1c7479405958e1889255ea497c5e5125d637e0ba88db232d637609391f6b1b70f1c8b6464f8432053c32758d9891655ea590c6111641635e22d8049087d5a5e2f2876d2d2d12f633b84bd08f963561cc85deb1a7040cc68c57f2971633e2c2842ab19b01a4041814f287d632ebe9865ea6d705740a685708ec3210493a936b0a9a1d82c64c5d103ba17f2c63c3330e560c42c62c12906215d662e79758b187139c2f858c18e3a1d2ac5fc3af07f162f61d781c707e954763a88173073e54723cfc751073a0aac3cf9318b0530824c148238a877151ca1d58bb87260f62c5cc3372ed562de19383dea72713e49c958b58e4e62ce3c29244b1634e6431258af839249a2c56c78b315162ae2c598a98ba207242ff58a7864a5d1ac52c34123ad628e2ca86ecb143) (ReplayFast.packedGroup 6 0x248225cc7db11561f5c42286ad073e1da425c42c38586234446b893d0bc257f448248d7927a487446b82c3291e62849e0894ea91f0b842c585e132fa1c9c9e088d2a8ef48145e3493d927a250a90ec93d05864874a3b53c38bae499a90ed3c3024a487406688b8a7870d149e15477868a23349e1c58b0bce148c2e8817531521e149334f6386420a6c1eb48d7926e24f447082c311824f0c47180170036004400e85e12bfa235c1c783cb068a188430e937b3142135447386d307921ab47b153c38f1657b249ed3c3127a2392a33c393127d24f6a339477129e583408d92552386217c8b784032a8e24f2a3bc39112562d6aa33c2c311a14f0e161946727862342a33c5e705860d143108623129e23443ae95fd120a4c6445492a928ce1714a3b5467925617c29e1c1252c1924ae49b84dd09aa523c49545058b161e2c282493983ba4b522a6c50f291d12d63fd82a0858724dc16183450c42188c52c94670ea20e4c472875d02ea51dc2e285d10baa175c49c8943127a24cc8b784d908de217ca5d889f108224142a683c1096a04c49e15549866e4dbaa82c4dd0be54c9e21884dd264e050c228862d0656215aa50d4a11efd519e161894ea7670cdc9d9493f8ea21ab43b24907928a24fca338906a9ff05cca3342c38586296447242c38586241495688bea9471c9c3c1929e85870e3c19194910586250c1bd9280a923162c3c298a885870b0c49e544786565d1a161d491068a007431187270b0a511c16185e508060f2c203852302ea589c2ea85c30e7e1dbc2778905211b0aac1c7908ca923179439385852cbe046ca2394910206161420183cb3152589c38b84ef12862414448857d294552462019600a9030c9cbd3546f82f60f22a2cc5750216047c18f9490a88f179c098965e8e3f0cfc38f53278af64c9aa16c07901e54f6e1c2836ca72f185c310869ea5e31a64b50528b90361fc256dc62b0892342256cc58b0f0a1d1256ac26d06ba5982568c2372d5d2b3e33496289597047ca404ac5ad5e1d12561c575323d2afea7f81fa950b00c40474a3f8b2659124fdc3233231264e2be83d9103a20844129275259a4aa4c0c813e902b4c64452880d073a1c8c8c8423d8c8a08f2275c6ad1f3d0eb639583372645045639583370e99024e56583ad158e04544fd8815150a0cac2758ac3012662ac55f8993147e0474b3c99931589264e40a83ad158e04544fd84eb15862a1419598ab255a264a40ac815158a0eb456384eb158604544fd83372766296451f4815875a2b1c08a89fb09d62b0c19398ab066e4ecccc98a3e875b0eb44c947d382f6085c97043ad875a2b14275999915850eb6a2387d315b613ac56183ad06661e1c1fd47d389d62b0c1d58a3f02e604544fd811d0afa503c9f28751073e1f1442f87d30be6205426a948500ae54144c944eb959e4e5c56a84eb147e04544fd831f33292b3e2758a3f022a27ec9cb8ad523022b6c1cd8395158a0e9c56344eb89d62b2e9cb8ad489d713ac5638b8b132513ae08a89fb063e4a2c56d8723072e6464275809315b113ae27384e109d2264c5678ad109d62b2a945d28b071a537c4c9528b822a27ec0498ad9079605d49458ac507160decc0584e713262b3c0e292e0a51704544fd831f31651e261e394de8bef1e242fb5191823e0aac945518b8e5e0ad41884ad38e4e50da08ac115132524be0e1950e866317540ce41a58baa044ca864115822a2b1c0d28ac315a624bc38b81a5158604a408a8ac706624e5c56a81d523222184331918b298546469cb916f15a9462e081928c95a760fc569492f822a2b1c0d28ac30662232e2c9929a834b4e5c56a892f159615ec0d28a3f022a2b1c0ea88fb067e464456985c723162b3cb728ac507364f6c4658adb0e461d44aa4968915b2135497880f2a7b70454563939715aa07544978acb067e23ec8c88ad323162b3c2e3871727b6212c42f852d2aae10249598ad0a7b70454563939715aa07544978acb067e23ec8c88ad323162b3cb728ac524ea4c64b0d8adaa317171c2bd969d23154646a179744925f0454563833f272e2b540ea8115158e16440419191158624bc081963f15a6171c2ba81a5147e4fe49a38ad128de2b64270946b10c2198ca618717119651f456d5191866250d2497c083022a2b1c0ea833f02c1069608a93db158d04560ea8115034a464456d892f272e2b5447d811502f646a456985c70aea0754a3e8ac302520ce4920918525e6040c9788acb271e2b3a8c8d191125d2ffec959270925f2b649cb8ad5022a05ec8d48ad30b8e15d41e581d5321628fc8b7886b104e24bc56d8791073251f47b383b5158524be2c9939715aa1d5c1de87270f021b343688ad109c250b45618339331e46145ff8f3f31ae24baa16c39506364c3ca168f3a834b642c51f41158796069456a838b022906960ea81a4822b23ec08a992f147d045656288fb07225db45618129022a0dec569928128b25ea2bb6cac502e60e441e588fb28ce2b4c0ea99010716067aa2cc59303aa5912922c12128b20bd28c8c09313f61c9c3c1976d232249145625191950a0c941e5834506f60e2c863833915860aac8e3909c81274e5c56a832723221c9c3c18093332a4a7c51f547b8f065c428c8cadb272e2b5419398ab1586460451f83970e466464cce8ad123221b1406f8acb28f6))))) (q (q (q (ReplayFast.packedGroup 6 0xe9e45f86210ebe187436a86d3126e1ab402c858b058624ec0ee893912265c941d344afb16a016602c8942889f10c42cf43a7ac0e3e020e9c58b315906a62c581d280b30b0c48988bf2676235449982c31226235445f8059129606a449b872716fa1aac1d384d912421654b97840dacd2024a0d4c93711ca0b0c310861d0da61034488894d089e247c0d4871f119d06a6227891f09b217242ed857d023a4d7442f91c324ea666458483a113221c8c0d4859d0b46531442a444f89b217241cc85f1305e217cbb493ad016e2c2422788cf095e4dcc47744af86560f7414a97b111f1113e1da872b2bfa0ce4bf58c4f064a23ba206c6210c3a1b4c49b88e505861034257939709b217242f8885f089e4a244a7444f89b217242f8885f1082538c05b97b3080610144848923122e4eb42c788ff089e1a14bd88ac6895f24dc356894e881b2394310861d0da610344a7444fa2963e040748466881b24dc26c85c905861ab42f8859510be61049d680b7120a244c008801d074a0a4414997b126e623c4b0388fb052e1bb202cc05911c9068e41a979a80b324dc16188d5117e1534493876911ba2344457961700b2253c46a88bf0a9a249c0d1892512020ffe2e4849c83471534493955510be4eb44824059ac2e153436a854b0afa04744618059034617cc42f80b92ed1068e49a892d01b610c442f91c31082068c05cc0b726e5016608e8059126a24b447985c900b60cac8b44059823a15f41ff86b10d5e0e6490d85f3113a607cad5885f10c2218c4549769248e20f441b968d016e02ec05c84b1095e16640b78721118a23b447588ad10ae4c9c02c860f081a113a462c32b02860f7402d82952f6223d2461c11d0afa004430b8917123210c406d885f2386210447481a28a97004430b854b118a04a4af781fa8a97585c2a680110c2e230c46388d32aaa0e6442f88e90a95230eb0b854d0022185c4618935125a555442f88412c5623a605b937303f5230e1cc81290b261cac20283b503aa3012457c54d0c460074486890b121217242bd80db10be218c4209275106e4b34b1580b71236245435886af28fa23f439588af118657f419c82c12fde23a419281d5180122be1cc857b115e1b541ff811d2d1a1c84993805700b65524474491b8a9a242c2bd95f728f616b42e088fd1236230c0ea960d2ca60524075491ba9725f7cc0e48d1ad3e1e342a688d12d5a242a468c78d0bb610c42bd88d1121a245406d885f23862104b1580b70e3e230c08e891b071a0ea499488fd0b3a1c8c42a491b8c42006c148948f29dd23762a696192c2e237448d94712f6624caa38c78d0a9a24942e483a52aae231c9ae885f1082538c05b94709237584c492892d122e172448d85f0ac275eccb0993f7123123762a688dc8ed3153449382c3126e1aacb0c876911bb237cbd988dc8ed315343b489250d56249c161961327ee234448c53f7aaaa246ec95885e8ed3153449389370ed223463c696ac8ed31aac2a6876908061724aa385d52bfe040c46889172fa22312468c5c911a2217c4318841259a50749f988c70a8a0c9c8b548d1a6ba23423b4c6ab0a9a1b5448d93f71082217c06d946b0af61da29fbc6ab0a9a1b54a0e87690d862ffc496491b922e246ca0e93f728d55866486890b117315eca0e88411171585e39387832ff5584e486932d1269215e42b862d0c521232a7dc58f08cd51c6149878d0c3a005c1c2947128da0cf410c48d591aa22faa5dc78d317d512e193813a91ab0b0c46a89128b3f0e5c2cf48d5a9f6512c46a48e38cae4c4246ac9370806101c310861d2dca5774b0b88b10bae52ec3698683093e085c07384d511ce236c47188dd0d5a10c4aaa859510be1bb442092750532167c46a838d2d4d58462e995feaaaf078419f83faa77b1c9c3c193bca9f70714a5dcae72c21512e3ab85e5080e148c0bd944aa91f0e2412a53c3838e62fa9bcc5832a5948761c794fe93270e4c4c94f0789c251ac431883710c220f42e3857b086211bc20598f12f6524ee2e88403080e188430b96190d3d24ae098986c9253096c6c84903a00e416412e911091af1424c4248b7abe21324b1045ed8aea17b2459cf4b1e0e3cba3b4c93b0a9a24a2161c8bf05861da44a7878703b6004430b83b1243a0fe2161c2c3124122c620184070bae584a3b4c8d70ed20b0c1a287511162247446288b70afa22cc46d92a111fe1c8c1ce88db123a1d7c49b8011002e637c49589190b9253ec48f854d124e240a495c5e70a464f0a45cc85f01b522ce46b82c3116223143b4892b123922c6008801d0036005c45c937911622e2cb2048b191660eac4585379902a523a481c5c9113d22e6a478173023a22e49bc87691256240a45cc333291e1da40088617125622e490e968e92570e7c0b9857d2652470c42f892b0be5523e46b88d0a45f0ec41fb521d871207f246bc4032a8e487419f86230b26185c46b856f3181235e90e81d72bf21884b0d84032a8e0cfc2c983450c46185c46b875d0e3a1d2c2b383f5127b101c2918907831648ba46bc8d7243a624c458921d071a586c49e84032a8e1da40b982e12782241a90ec8d7058622da49ec8d7058624f445b49bf89c226fa49ec8d7068a24f4459833f0c460074094872b32fd24f61d488b291af0b0c38f8920839b0ebc0e641d383a64b523b4c2c324a6) (ReplayFast.packedGroup 6 0x559e01a96eb0c2a07ea459c8b3310e559c1a48f00ac531c9c3bd51918faa20348c856238b1617f22a0c4290a814d1e2c89346a66b05d499a530d824a070c0b146eba61a1baa846c31b2119587e3728640ac37430c82083cf21950dbe1b796e6ac3306348b656139b7a0b246e7560da05a40fc16490768fa305cc1c887d107b1581609883c1282519de2b08677259557f63c68747330a1d32ae2c6d72b8957be318802b082156b626185168ca3017432895ac9e4b3c943d755c7844e57060119708ab4b606c3a2550380b2540c36955818c7209cc8b2549d84ba2434a4e82a09a07347c670834d1a05544e3a98755252e544a84cd6232131559ec438f2caaaf43cc84e834d200d4c9ebd093268423084418a54ef8b0a1c6c3a254e38aba1d32a62d76b13ed523e007808ca8e3073cac053ed8c52199c9f6865aa8d30b1c7665445a5de058aa1dc625042a5b1aa01d2990e7e5b0a9ffc64b087d425e38d92c8a013402484b53a7824a073c0dd539d850e3ee29cbc391072a2b92993c82f0c7a60e2976d5bd13b5499e1139050a41f04c406681c09f5f3ebc825822121dd479e29398f2984f1e5418a4c258ea20e4c1ec926528762092611c45d2739308636d866709161a223c9c2212b1d183602081e90e121e4c3069598983f0884b98958e983b21f43db4c1b8c8618ac115886e982f182cb144c138c8e47f25f7c21d32bd206e33595a10dbe190c3f8881b0d652f4e11595c0976b1ef4ad04ac9a40a60ca555c02b01321f3ec7187ce85cb47ec5e3415185ca00c460b85b70a4a148429385a9184605446108bd312c2309c5649267046e2fbc3ce852b184a12942458aab04420b3c6098c1b05f20afa564c961154f15542b0874a92c314942909720906300c411b984882a3148490082e508ba4fec0a885b70b52128c139919c85cb054460b8bb505ca3074418813718462a9c116827317a630944b08c21068220ba4b0c48b125920ce41987bf016920c60a88bb5182e308c1168bd3154e095c1398c250c521b944b08c2108925f942458831110a21ecab4865c92c316dc29085270b524fec900803909460464280850317de258408589d2954f308c5da855f0aaa4674610846708922b2456a96ef184e2a9c5f74ac998422f4c60b85b70b523094252826915912a9e5da82e5183a46746108449182e08b4290852b15b62a9c415823323cd0b965e98c23176a054418c82e517de04e42aa856302ce305c290855f183e4fec900919d08d209cc2808503184a1b944b04c1f982e2ed4611815106320b945f7813904523084496848b184a0b5456a8c2685cb148429385630aaa00d408c818d02d105462dd85b90a4a149c172837306ea0afc18282f7241e054401a823930b905462dd85210a4e16a4018811902a2066a172cbd30a4a149c1608c1b183e0b945da803130ba08dc1628c1c85cb149429382c11836307c1728c13058a4bb41198c1c85cb008c60f85250a4e0b0460d8521264e0b9460e82cb25da2fbc01a834102314c9e6118c17043e00fc29093610fc61ecc03084410892480461052ed85960b345f797a1184d4ade31e874aa51f1be434f52678a42149c923c15532e124ce2248932a41f16ec2d4819ca3cf65146094fd9807a01827e8d5690cb53eae2aa96be9f2f175c2514f25943602b26b2c5d309451ad6323959d2f6e1ad268bd59d0fc61f0c05f4d0984b237ea66cc25704ba45946b04cd199a233646d482611b81336613582631fa133466e58fd904be414a667d78b2c0a096c7fb4c4faf16410a5add2032f424aaa56cc87510ee1c2450d9361000202ca56ac63530352b4629096a8939f15dc9764991aed2217a4aec591010e495a3bbc56b0eee132a4a7c94f1c2244dc243914092b7111cc9e494f929e453c2428e22929f120c2458e18929b5fd428e401b8026006c8f945cf8b9e55721b5c66b013256b4905824086d30dac1b4494bacae371249dc449082524de1cc982e9267009cc25492d804e559a493c39116b524961368594923f0784a01491b8b024a3a48bc6313115244e0ea98e8922322c4bb045ed8b9217b246ac52711a9090e1318242921b0974ad2488184de2202485d22115a924162e4894292031c9c56c48ff8c66342247ec0313061231609988c491f7587c02c48f98b6e4e9a47ac03115a119fe1389794814b029433f48f38ba6479a478d46900b11abe35798088a7b174c29e48ef83aa541a476c5b5241d23ae0e280f083c7078cb1e48e98afa5ee2472c95d12c1237609096f091ab158cb27483f8b9620fa121c669048523462bd97c0919f15f48b548c580e65922461c3992b8d22d60e28194915f184430d8729115b65ec38e4857842a0c52216c75927fd0d7e2eb85d5085903fe1af80ff23c120d62e9952e8ed35114845471f85da3caa111c2230e3e333c115822919b11c7e1118cd11f2e08b47d5422384461c7c10f82211a2d1c7e1118cef044e4102111c21d044a088c67c46b18bce170c2b181ba8c3b13644e7460f8c3e184c38e459f92b6257a2cac1f703ea184c00682548a9b359c6ba82c91ac9152e792854b0db61b7c7bc454b9e461b5c7904523888210fa258d17b0ade4ada257c6d131f10e9e12a99568587148c933405980b20b0c1d384af122a1e142c58889116912be1d384af129d0e9e02c83a71296162c3c58889117d)) (q (ReplayFast.packedGroup 6 0x22dace9c3c70d9106069c48180a8cb54bca32416b82d65f7ace8c7510eca05ac95159cf8e6612bace6c7a3288947d628491f4af97178c39a97cab39713042b8529788de4a5aa22c12503964a0ca225783a57a1e02a89c405080e60fa364d5130d911f9e20b84a084630a6c3a8839307ae207441088130fce0d54bc182308a8360542a059c994b22cfa107c133041e0c4ace3c4752b6d173e3c287270b1655642e759c5864e233ace1c325158167062bd85eeb37f161438d874aa4d7176c93559bd8636291abf2c11d2fc94a5e26b939e95132a2494b59bba5de5e32cdcc3c9149243cacdbc2a92fdd66d68bc9712b3671e0c98a59b1b18e024a363c727095d13fe2c584ff082e14ec38c86c73355504ec47899a830306041dd9412b35f4aec8bc59ad8d8257dacd5c52111e6174cc58d1a331614e6639492cb23464e62cd4c677234e192c2b859a789d22862613c72b0b0a148419b91db184d6696193930ba4ca0f642a8854726155c1e1959706973314845cc923eb34700e423259a1899a0162c51c68531452a26191832b1511667e1c787c8b33b140c363599ba47a1a82301c5110c056666356991ab32b0164a885739864a5ce2cc9c27d21e15d062c8974090930e644244893a5e2224acc7c35906ba0c42c24c7290e4a4bc28ccc56b30924662cbfc66129ce0192cbdc55d32e315bc3a24ad795ae0a5455e58c58e566312bd7c397072626520b4c12700d205a29dac3232f5d1066ac884a1094610649da59658e565faaa54c181077652a2919d2331ec5657e53e8a6d14725304534567d8d4a0a64b3e54c18cae5302ac8c69d2b210f5614a83d4b29343cc1e890c6837f0f1c0df94f100b25ab20dfc3c7095e037c2b781beb28b342482c593d877e06041bb592f9dd63c841138cba82470054091943e8cb3190c32c59198636280ac7fc31b14014a5e500832113e945e63688059252d0f5619083d4966b4af4a004b2bac862c22448c29b13050b6e155889105b6200c2a4854722f12c7e52b838f148d1f661ca87d896372c6c59a8b1b163e2c6c26f8b2ab1f32cbc591991b164d63ce2c78744b1e3083495e48e389be238ac74c4e70dd91f2619187c92971637e08e926ca64b1a6c37f483b9042154499247ab91c6016c3d5883ab1af049c0b458cd8d0a024ac63c685174d62fe5cd941d16fd62ce39395592be962b6b4c8518b15737941f98e00a45f1e1c91758938e8e1c9438e588d8dba4142c45d0c71d9a0b1416a91e1222960ee19c872b3075621e01984a4b10b16b42de849eb0970a0407757cf87e63d2abd1c475030a030cbe746918d225e8ac24c501010e63fa8e7d1fb239d60fe2698058b0671384c2058318d2a092c13a582f8d361bf2c0cc7270f01604e82c83f31e315ebe1cb857d07b25ebcc475809883653d2bffc1db13a55ebe2cb97aeaff7070c7ac534781064d1abf2c327246d0c2e052836886130c241858794afbf0e7c49f48e38afe016c47157d186ca0d8cbe0c0a50b852d6ea978b5b2d5e47aa0e7c58d039e04940b1546980621e72543c4e32aa9222e0e2888a93db2a1c193831b13d92a1e543831f13e1501e7539047059e409a990c57d2641222e36280cf09fa133c44585bf30254abe2d783749d7f161c0aa92ae82bf057cc66433b83c20ceca0342c59d7e0b14a344ebfa13a0b4475f57b99c420b3c6ef56a784b6098c81882cf2109563eb4696a6a9d300fc32294e890332064ac757b39a124164bff8dd0af53009ccb2579b8b5616bc05357959fae372412f9050af1741346e2825f1fa52f0e5e182a4aedb096c1329000aed71124ae34d099a12401c1328dbaaec3176c14657478f861fe2af4c405080e132c02c54cfa99e57a46df82671bd957a613582652085533e81c8de504d243129efc405080e016427e93dea00b1564ca44e398bb61c0a4e7c5cb139d36862ed86fc848b19ac1224ca39032304a2edc6c500b257a2033c5db00cd3256a678c951bfe096c8024c9584ca09646dc4c85990a088410f8c94990b32141168da0993b328c71c822d1939328e110821f19455c966448d95044e3722b84ce3f012e36fab6fd6df2e123a9ab6fd6df2e135c2416882c720515c2675482c51d495bc614087009a13096c12c8e0099a33344b78970904b63422b84d6f1200609946db56f184ce09a412e8daeadcf0adc18b56738c361cd4b3956e583ea00c407556c38752666ab5fc0312d695ab6a08846aa6e304a49b84f0fb2ae3c3ab54c03107021d1a7f4c25b1d4a3ad41648ea69fbf00c411a81f49d4309a47e64e939d263a547fc82cf1fbd3a4e7498ea1058e3fa2749c2d505923a4ab53ce9f2d433a441348d60ad3b3f6c6dc826920415a3e16a8df0ad1b5a3412d82631d615a366b1825d1ae5333e912922103f9313e6678c4ead13609495556798e561d1c3a691d30aba631a616c269185948963098615244959a6085938eaa7b54f47fd825b1be1598612d8d76907f11bc41f4f6b9ef23dac2228f72acbf0be41b6565782f60dca398c6cd0e622df2b27c72724f158f694385c713a53d5e3a9870b0f013cb6b1e8e79acae39e4796964f05a65e8479b4e7985920b141638f572f4239e2b2bcf391e560b2c1668e772f423d1ab27cf2b1e5a0b4473a5649af421d1a69dc36d1a760dcab20c98509ce25fab1ed567311a4784b15c00f2d5d) (q (ReplayFast.packedGroup 6 0x43f24e6c515139a441251ed4a92d4a1d640f885da93372a541fe83e9278626c41dd90f328e627641cb899a87fb0fa454a8aef28e641645b183fd076a43ccca48337147a0e644a28abd15ae6864123966504ea1a6493d8fb8947b0ed4ca48a35052a686451e8fb9048e597a1fecb63151229e45308af907fa431c19398fe87fb51cc1fe831907b220745d693ad16092ce62bc934e960347ec42e4a61b416298253ad3b914e92be60ea808106824fe4a0d4af587b264ac40e4aef87d22a54cfb8a8995de57ac98a8aef2bd605ec59c8341282e506c86391992e86480c87e8a8906362be45808af496732bbc4b89473133627644d8898302421c8c190926c96271c8c9364b0782421c8c5ba4aefa8e60e94879897128da266c1d089d8952b0fa40bd834518d2684c12b8e0120b2091ca7690070c72026442e87ef23da02ac0108029004600ac7668d2b21fa4d9ca64845f06be2e62544cb4f16ba102c5a3489193aa22444d84a7ba7b605eca5587592a4e51e21fed70b16ca0e8457743e987d2281c1fe49e78e12488a4d2c62d32c50ff61f489eb07f925461578fb887fb0fa41fe93c312a20f0487989b1134a0e4c4ec495187fa0fa453d89e71eb2071c4a84a7baff60fa2530ca89263d257e4af8091342e34aa1fec3e929460ff252dc2810df927364e389cd09ae26f252ad8692215291687e99d71c010ff61f483fd140f07247ac4a0196de2ddc2728b8891e30924bcd43fd87fa23c44f583e887fb0fa41fe89eb838a3d624bcc4e5138d0ff636383fd01be6634c37897913cf257c4d289d90ea2504a4bcc0df331a61bc4a8cb1315de284440a8b6491e3275428c91052c8e271a1fec1c71eb10fa65da83e911e21744af692e31052279c503895114020eb40488d2b13d643cc1fe8a5912a7268c02d897887fb25544b2895307fa2122500c5d110524b8caf683ad340d25462e8882925c657b41d680911a5628044a84a0793ce5ca44784a0192de016c4b349e793ce27d6cdc943114c1279e47885d110524b8caf686c30b161a041c6897513ce503418c83d9103a470cbbf9255134d279e9f187530e4e255c4f39323244e42744d082ab15e1279e04899e51a5523c67ac89d703aa29e447889e7167243cc82c8b6307fa28044fa8a9494031cac19b81150e8e08242ae82390c7a5794074870f1c7127d652c89f487fb1cac1fe90c724f208a410e99fe91e33d644eb81d516c65c443938a79252651d41c688f114022cda478c6c311e20c64544874729b61c0c31a80e923364af2500c173246e4bfc0908a0093cf66e4a188a5a87fb0bf4d0c8fb887d35a7c1f48f5903ae076ca2492532dc25aac5038b072782266a1f4d25314aa29ec1fe81d713ce0fa41fb83a934290fa619983e9073a29121fed6c307fa291419f881513cd5a7eb4f8bb4b43308848855a17937a016c4c15431879250c48794a6194c20f2452195af21e5281e503831f15c52c1e514831f160d685640a8a44976b2ed4af689d7341707547ac4bb5976a682c7ac5a138d4a63348885a0b83be076c4eb4bb5976a3d62cfeca69081629da5dacbb53416077453c4bb59eb267f4d058bb503ba289c59b839125fe43cc19183c3160967f6d059a0f16c546fe8df851722092ed65da99fd342307747ac5a0f8b162222cfed9fd341525ae1c9896ab41b2cec52c8a2ab41725d44da8963341329644d35a07812234acd02d9e512ad2c9613a809293d727ac592896b072625da592d9e513c927aed028a99164a0e6402d89eab40b679450a839f1409680ece48a2cb4030e7c1cc8b16b3ff34ac47e8fb8b3fb2ed4cfdc1df1eb12ed65da89d733ef076c7ac58cd975663345c955eb83ce3d625dad5eb176a67dc7ac59f984fa43cacfbcc6518d2061c0c799f4976b380476680290d4a095c3518639200e557404c8bb52225481690295a0b3eb18e491f55ebabd64442cf9c6e50c52652aaf5ca2714f22eac5b18bad166e2ce495188490ea21f6c36d95eaa42b185490a59f19e223c9c12d8d8eb3df1d4403388a32fbd67b61348d80b2c335dc1348eb6b273654c0fa803502c1609630a993890af161c8ce982532c11cd639a8856b3d728ac3428a1caf9f2d9c3428b50907f1a1441f56abb3d60fa6be783e92d5567ae79c90c707d642f2cf4c2cf05aa0bca211c3a108454b9696292e52fbd679e5938b2330ee2cbacf2c97b00b626aabe7d7cf21e5093e8d1824e83a30ebc0e844c5898a15c2cf1c78d07ed084639a8210b3c30a6498957b78c8e0814bdb86b2b3bf096c6c159dda4064352cedc42b094965b6006996cb0671ab4c1959d789164442cbbc20d2ec165d615494e0b2db11d4a0a539fb3ae1f5a9bad129223e17e47af424f849e0dca955c0b72c7112ce26f8431273e4dd425945cd8b02173490192aaa48b0e8492246fb8f061bea25ec5b709791df6af4877cab8b18a4ae2401b801a006a49dc62d127545fe36e917eb27b16a4cba55ef8eae64f299ac1c52669538e24595eea41f0f0490749178ade538a47cc027122d1abe2d888f8817702ec357480b8736202a25cc7510971658e1139962afab0564cb6576f8f0665da25ec5ab09795776aee976e91db055c47645338c7a14ca8e2c09b238949ae2f0932f2eb21e52505c5db2faa49aa4f5ca0b072227aacecd9c91501675e4229296b3ab0f0c9b148b7a33a) (ReplayFast.packedGroup 6 0x43f4700802714c102f66959059222238041348023007611fc05a87bf0f4e1edc3dd87e10f6247b43fc91fb159e401c23f826911ee444c3e080230502397c01e809704f63ee410f82010c1a017414e80bd023e05bc1918395246d23deae2910a90334164ca483f7158d1ed636f8a3c8d4718c4c6c466d8dd2206231bc6c11385187633787028b4b009c3168fd929ce567a1fec3030ae10c2e30e89c88487191432e885b225900ee70083fd0882090c87e830b00761174019910522165f84803809920b21ba42d2994505421fdc3f9887923f60904303860b0cb900ee12190fd061600e482c97e11a1238041fe830b048643f431b80392fc2401c04c8d2b20b216941af80230806110488580ab0f761ec447b80610c5600ec88a874f23e5169610d879c8903008c1a7ccb12e323f62185c24321fa0ff47009111069e1174185910522161b8c38289c9010a20ba1a7d111048643f420183fd088238046958023007218fc9fd835f20b209a41a78e5f221608b4372862929d23ee402691f32ce2027c13a919c869f090c87e863f0072380401183fd088232c43dd87b1309e086c0fd424387fa38043da803120b22c048888a8907fa1ed42208e0120b22c0488886a3221618b426a82430bd22d948038099069e397c0728ad722261b7c32199352b410d3e316809913d612042e4802b18c6319c65887bb0f6e1f848f191fb0f26104c12095a129623ee4a35866d2226217c14285a5069e43ca5b2c0312fc11a8e700910516ca6514351910b0e06257c14080971cbd2d9655e862d22152c06220883295f3025c4af4ad78dea539255ec02b090a513c05a49eb8056638c20847b588120ff42208e011a56416441991110f6a651435186d515ae11923dace0107fa110482c8d2b0056442c116862d11ee1eec65880ab1cbe001404c8061200e1ed4140885b2b3e444a47bc22d10f21ec4acf80611fb2444c439c03f273a397a419c02b04d2122c41994e287fb23dc4f590591c0221cc55e803107fa2a2612b96b487fb00c436a83fd220a1bd4885911315121edc8f691fb0ff22be472f804316022d76072808c9603086c1504af98c72483480382a104de086c0fc4a898c8600c40158cb11cbe010c072808d043608d47dc80ab2ad60a821fec02b07fa2a243dd91e3221618b4222841095df401c04c95a0957b21cc70089eb048617a4351900715de441455e851c95df02644af910a95130ff405a48739c0200ac82c911104d218c42458a890daa02d443987be957b03a47ac4a89951244147009111091618c482c8269005627ac12185e90a3a039405a8e5f0f6e1efc8fd87a7121a3084803911322161b94157827b1f712a26700911109164164134802b016a1eec8f194e3088a442a4f5c8f713d6441469590591c022a248888abd0daa2b5e37a910b147a444a55ece0120b234ac4f58a892222441401182430bd2144c25486a3200e342404c80ab0f6e47ec3e095a12226130c72f8a95807a02fa544c02304d2122c530c0b5140f1eec8f197e3221527ae4f58e011a56090c26a80ef140e23dc36a9059088e442c11697d3328d281e0688b7093d741647008d2b048617a44f58a07220a147437a86d52216444c47b8a3d845a55dc8038023089218b4acf94e910f63ee43d9984f04f2397a503ce0112b623da35ac6b509ce5a4a4f5ce01222223dc204848b14aa26e24e6c15b02aa06524afc44512bd266e05a91ef30fd257e242862d2af521be314848b31c1204612b86a48d6b272427489b887fb121c2429111288643f21f4cb010f6d0c2e243848b220a0bee22e90fc84870becd0882fb0ba20fa40bd824306160ff4bd6819c87fb17440bd824704ea1a64b79819c86170c2ccfd814520b10c2ea7685d102f6319463499f484870bec2e883e902f63194634881107fa21bc1218ac706161ad4481430b87fa2b1c82c825312be0c2c888495f84d23802121c3e905f6204443785d102f6319463482430d6b48f4185c6390d4d090e17d83e9102241642e888290daa086c1a2911104860c2cca49203046e08cc87e8d2b1f72442c318995084874444803920321fa090c700430b98ca31a418584a90d6921be123900704ae41642e8882904360d14c1e910b12be444437a91130c8619ac11f87ed10f221bc31688f7a40643f2408c2fb07d220440ef94dc9023266c4e682470ba20d144f59059200e095c10d881123f623da4e6cac70d4a5f3c888499ba0b2266c1da83373291266e5039059133643cc51e99490ba227340494a3d85322c241ca8972939b0d1412389cc9337416410d85d1068a3194634899b08825cb41859007221629843529111120628f2530d00720b2086c2e8834504ae27ac51ec8110dca1fb443c86609337416410d85d1237e12a44cd86a522221ad448180928d6b09f413f8e5f22261b6c35a499b868a091c4cd89cd939a27ae888817b18ca31a40f8923e939b401c12b88110fda08cc11b87e11f72442c4368d2a9337091c0bd8c6518d2257c888923f131f18d43a3495f8d0609d235ac27f04ee444c7dc86670d690ff60ef97bc85f70ff44f58a9507fa0fa44cd9897075626c44e6895f05f64164b9a898e85f70edca5482470eb241641b6994905f6163c17c87450c7a5d824e6cb79076e0b8436a821b04123ee451e89cd0882442c32291fd0fca216c32e862d233a)))) (q (q (ReplayFast.packedGroup 6 0xb6616c817b0ba20de44ba8399064e5f942d1990485b30e1c0bd85d10f160de42fc818d01260a642f08975023a0e649af8327263e49b44e987230a424b2484b899d33361cfc1da93012195050e9c699d90b164e3400485d10286588c26a8107127213ec0b8c379064e05c497f83930ea229b453983d90d5a1d8440e417194ae2cbc1cc928924c1050e9c681dd020f68244ba40098f160de44a3894914fa04743c28baf0732296419397e5263e0f6493685a302de05c45d3881d103e20842a387210e464c2c8e18805259a050c08181070d7a4b2401e871700121e8415882d8a71b1e2c3c28a2d27860e1c51580930532162c9e68a1d33d6258c8da98c909f6286451092c5271a58d29e1ca2d0b1628ac50493c303924f6c50e940d114e21144b191b52c6628649628a20a81b4c649eb8a02a7b7162c9e6c93912c54f0e4f48963236a24e4c648a19143a13ec9728a20896305d43ab83bf09621ac435781bca73b25d44e989db023a042ccf05367816e1af298fc399064e042cbf285a326154a2e836848b1b9d49ee96c899ca4f317440e497fd0aba17f2122c03d04892e26399979e96db2e245b64b9d8c222e721fec30107f948ae4c792cb24f10c2e18589d498432e445a74b9d8c321a9a327c0470b26193a5c8cc2109c613645a1493b804e24ea5c0c5590ad655625b7c6d100b22dba5b8cb7117022e4426b8b9ca44f1c9cc794d2381fa0aea051d75701452db687f8d23089243d2500cb6d1401488e04896cb0b1e00cc23051f7806207ea8e5c25b1bed46fe2eb9704a2ff161438c8744a28704acc39512382ea51ba889c405080e6682863c01329153f6600782ba890300bc240955b268600540248b750b6a4752562c03115891ace35981949e4b35a46fa852b1bfd397e6b482c71ba91dde265877708725182610cb4709ae2d52456d2eb11590c3e2c7830e920700bc48146b3833a05d40f342ad8c621b6c1348c21055a0a8a117c6b320a240e41178cf0958b55fc562468fa51645fa345c68b0c0e1a3a71cc56f2fad1ed622487b49a1301148fb4c6980625aba633c03f309931962c2858f24011ffe2d687fe98c716b49e64c1f8b5e5082609c58f01211936311840722f219325c4cb8921ee112c6904bb5813227aa5c4c445088e34925bcc15302312dde2c9834296eb1484bbd4b6f84fe1b225b2d9b1171d2d7604b886e9603191432d4aef8e3248aa419c4491065192630d864932052b5e0a981e6915f22bc3a34a3d8b1e28f401c858f30ce00c451e4a618bce63ba51ed6af2609281e9c491ac93eb4e240e049c98c4660e205ac0312bc502c68cf8312800702c400180b490b31cac1a1479981c221643cc460183ba18024cdc5610b721de2405c121101525469a1957e92074d0c04448ad8ca65182442c177023121fe3a394010e4e1d4c456408d811a02442c998dc90bb088466948598096038240cc1b303cd1dfe8fd91228d671acc692822921851ace116822b1a251936202983e8b4b110421442fb889216920f2d1a3308902f633482630efd00ee82c80bd05f60794882864d006218e488586e90076095c0fc821b046a08dc7dc8d090502397c3c987090fe60a9413f9948807741640f2910522161ba432682fb017a00ec23f8e010d66401c04c80b10f6e47b48fd87f910ba0a8410d822104563ee486380472b9e0a1417c95568d6718e4018826f050207e472f823512a1193617d80bd0c9a199e12b96be8c9b444c01d847f0c9a0bec5b280bc8c9b401c3358e012aca026433387ee83cb02f417d803115120bec31c80bd006200ec700849721fa00ac24c905908fe1acc88986f50cde442c3168819200e026405989eb0f761edc22087e123f6090442e860b068a19347dc82210f2647f472f82e101ca130c9df80590a3651c40f289f505121b22326c031008e08d4326808d050a13c4a814819817a1acc889910b05f618e4018803b1c02125c87e802b20b209bc14081f91cbe08d46588c1f1f711ace17d8639017a00c401d8e01092e43f401584990926416423f8c6518d21834803867504de442c0fc86df043608dc40c836904aa0254057460d8132481405942fba0b200ec23f911122161b9431482fb220a380413486b32226183442c46b38c5257144cd88850006199e8f680b08c1b444482c82871cbe09ec80389030c190bee888910b0c52416437280bd007611fc700826905f6199c88986b310b33ee4110864511ee401c14082af1cbd1ace02382352b9e4c5447e4667a22200ec05e8e0105f64164134910b0dca11fc33386432b8a21fc44287a70e1247ec42c91ed0ff627247dc82210f26448c60986b3053e397c803839733f12726018803b08fe08d44868e5f012e02c217dc0bd20b22c0417d49c38442450a4c6c63d0bb524360218b5c91ef19a4439d4952259183633491cb121912060aa9542817b416401d847f1a5602f4240860d220a3804684910b045a112c3e08e5f04f257047dc47c18046025c792984e8f6b5f4cbf1460d807611fc24b90fd1c023424013860d22260a0472f8097140e02b2306c03b1c02125c87e87b52215120605e8d2b20b200ec23f860d220a380401180b50f761edc3f087b123f61f04885822d0896613424088728f833804695905922265e947dc8aef2226441413782791cbe03bcbf384ad1319183601d847f092e) (q (ReplayFast.packedGroup 6 0x20ecb1784a50d3a300c02c85e124d646ba41dc5610e521c942e195912dda676a29ec14902aa00bc02c872b132e14f441199c7003d208e02388d531b914f60179585121a0a0c05095e511aa09c62e187132dd502360ec932f00b216342e8878f001217849208197079216ec0bc81772b0a09c4b1d923b0a7a1cdc04642718ba2065c2df932f00b2002413884a5006610ac9c586110c26011c369829284e309c434a87a1aba20a423b0c75f1492050c3d08822889f0e1c0bd801703b24cbc3c582d900120de404983d707b71cac0949241067200bca9943d7a4c2050c22783db33790b6616c801703b20de44d387512fb64f5c4ce42d9a45a005e3af878b002e0f5c1bc93c312d6269c4ba81732fc9005e0e485d10012005c3af93d907ae0de416c93c287af0f5c004805706f2258c19387608d9f1b3ca92476192ea0e6408e92370b4620ea1ebc1c90012174400b93d9315e0e1c1bc876107ae251e193991887af1104cc582991486251c1eb4a43872e267200bc1751486005cc924a4382ea6494863800b0086281a41dd31d07b220ec9324a0f837a039493c4997a6e25d520d5c17333dd002692980090f162d9c579925303560c6400489970f0a283c50987db06524dbc55148ab96be042c4554a0f8ba20774b1184fb236a5efc0b081031155265e579893983ba4e52455cb6b16be2d2c5ac999916a11f6e2778a1283571e140d547d7ab5a152a0d5c00924a61e2c5b381ab24662bca2e6cb6b25be284a25cc27704f206f225bd1d904aa129430994188357494c00492e524a6265c2e68ac7070e1744b118009136a23ec13984d506720cdc27d80eb016e12e42c58939236a17442f08b6b1486283c52f8a13023a1f5c0cb816d035612dc36d86d70d5a2d0c67c47d7806a5bcca8886132dda535225bc7db11561f5c4228765096e1d445974a0f89aa13ec05b84b9236a34cc1448f23151a1b7c3568a0f1a892a366a4822d22a512e65188a8d154a26844f88a9b023a12e22e6d2530f16162c0048ac7070e26d449c85d12c4613ec47d91b50792265c39f873b0b9a0d0c0e788c301d602dc06180c924ba065c0b1816d0236297c0d587db11562dac574931933cd2ba65758ae915ba67bc5764d339a66449c11690608b9b162c49c88fb236a17442f0834101d609b411981ef03e2173492f8197271616ec903525f831659ec08c8527235f66a41464ac7a4a6265c1c58ac7066e17440bd97ad032d283e5078b4380b62d0a563c00924a61744b118997071605ec39d858b158e17440cb85e1116e00d48b291af02321844a6885270ae226d48da84fb087d2b1e92985d1132e0e2c0bd819706825eb24d0ca312b662a324cbcac72512494c004925f070e07242c593f503924b649c389b712ae268440a8996958f494c00492e524a61e2c95c8009070e4a2497f838706b22b1a97fc5d12c461a9428389b4958f313c56352b9a57200249298b6aa573494c00492b925cb07744da52b9a512494c1e4883f071a17440049623162e297c509811d09aa26d427d80eb16b202dc25c5289a4a6002494492b90392642c4da52b9a512494c0048b6b02ea62549d381c91e764ae496fcb17102a2bc295cca05073a27fa944d28903ba2bce92980091369230e46195cb15e54aae5218b6aa5134a2492980090f16162c1c38ac7136a24e435297cf1e8512e60b984b903554a26929800916d63cec521da0114bd230e4618a42a4f753c4b56416b82d64f92521d5af148525ae1cc896aa46b0d94be0523383924e1a84bc80505bd20fe0ec9184839f58ec0899440801300242e898a1107e4d6cc8e81cf021a0444a08998c907f00240ec878b230a1744c508379028620fc5408b0b072a0c6c84b817b070e024c14c83d7103e277cab091b523522e5c5c398531751425ec5081d9230a2c2c18d8a8102420e5491a8b3e907f07648c2937b09aa0de484b817b070e024c930844f063205840818113337a0f6cab091b509f60c6c5818afb15ee20fc57f43db853226741ed93ad1039113e930829926f613540ec85d124660f5cab091b509f655342275261872e0e64523444f903e113c3568b8d16f6614c5cd523392ea0a641cc83d72dfe207284bc1d9230a62842c683cb14920f24c31882312921e863d0831b133925269bd9561236a13ec4a492b133cd25265728aff15f64b9457b482394ae291c919908d068228e23d0c3d9103a503c9d68ae48287628453e8baf160e2c22004d38d0f1600240a187610f0a1e82227c81d1046210493a888f2e5e2e345b9844f15f51e861939911070e024c14c837907be277c40e85d10392588c26a9639016e037c3d04947ac461354b1b92ab103a1e86c3089d08ec364444ed414380124e340a187850ba205d40e483790ec246d4b1981a9320e1e845c3857f032e040c3e489468f430de43d08949103a4b7a4a4c84124ea519c59192c5164d1d861bc8760928f4b6458547a984ae0e2a3d0cb2f0ea2623c96c8afe8ec3277c16cc9a70ea2623c93d414380124e343c5837916761e145d78751311e4b6458440098f0a4e34004878b0b16050c1c3809305320b644ef893931922e5c35284d50d0a59da16cc38701261e2c2c5837905b207748da8939319213ec352876114d229b453983272e3a1ea49624761853204741cc935f25721ab42d18b8d311e1a1457f83b51ec1) (ReplayFast.packedGroup 6 0x59e2352c3c328051a1e19e95fc8247149c0914677844e53a2327c5552b4918062b386768b971b5c9f6458186fe5ce22bbc341233114f6642972489db037c02c9410897b1d6ca26448d89ba2d32138c39904e1115693b931888a30474a4943db82ea4d2216cc50f05b25e121ebc4fd28c50f16284870287170a2437f42d98a1e50b2161c78d2d8509c640e8937238649d42cc85972c1108c606f89d083c7139c50e41ab9d6241a42959084835316143a24171878a4d6a0b7caf715fe4a5c57d40bb878a24aa038c25b2045019e6f8904904d2439a004d2530012683c033816f1369019e03380710b1602ec2e89793031a05c20b7c009341e57b44b181a900e20024d078067138205bc4e541a98012162cc549a0f12e901c60049a0f136a1744004972d00b202ecbc9818d0b1662a4d07983d0e4e57b44b180c700e2274ca7796012592115c3a6872725321b24a008b3532e663c43294171a40658020b7c14113a505966e88171210d02ee929858b0012222405d8009028757b44b141418afe050a05dc1650b160024c5480bb020e26d205dc0bb136a277c03383870d4a00242c598a906f2276c4ba83272e460e6408e926d22561c8c1da899c8177277c4da8009307a13e42e888290b1617fc0c684d53152019c1bc80bb070e041a05dc1a913a657c496384090042024c45e88bb12ea274419381410732047423783d924da5f9440e881f0e4216640b791c3107a1af42468687017506a698f8974834734e464d848b1a9905c6245906e82cb019c4e541438b96042c2059249269d0506193839915e90236744994d1f1501ee39599b680cf0024af680090c02494c4da896300f600242c598a9020e00242c598a90a0a0de41c3875700ce274c2bc8093064e4e7203dc0090b1662a408380090a0a60f4276858b31520e1c4ba89df012627444ed86ad05320c9c7cf407192ea644c4d34067801217848d095370b0206240c68ad10922580200bca4911850026004878f002e02340388067236a284cc50937b010201d403d851109f6596c2278b6b16a22c5c5b38b5f16b206ac52f408d8f0a1e2c038878f002e019c04685810ba2002491d91b527022d2cb868b590862040c5a88b6709ca15fc490813700ae2dac9628843108a20dc96688a708a2238c0a0840915462bc4b10833702862c5c3f4893f11fa5c6a046cb67236a07742e887852c4613ec45540719272019e00b878f1369005e2e88009002e1e2c03381dd011a1e142c5962325aa135447d91b500ae01c45c38a2d172e078c040810302262b045d4865708a90526acd80b0811b019c0ee878b002e01c404687850b162a0496a8b9702920e1cce44149acfa024a046c067236a077400b85d100120de40ba8a0f071a1e14b118b8701ca15fc0cb9871020604c43e48b0a80e31e145d740678f0a277c00bc017011a00243c5807106f205248da956100ea596c9bd84fb010223ec0ee805700ce05944a4872b0252490419c8103034606a40b9823116fe05c455c423183562deca608ab483532cbc59986ad31f1068e5b98b27155e05cc0b8c3250cae08c20b2d1b52ac201d4b2d808100ae29dccaf810303c5019e59d8a7d172a2e845c28ba70ea205cc2bb840b00ce068a0a4c009002e0234040844e811b005c3c5875f0ba20774b1184fb09aa05240468071278605c453e8a591675050e004858b070e178445b8142829300240bd801703ba17443c59623032e00bc27d808d070e1a942f08093116e046429392353265050e395802f268652d4a668119011e149c07b83370f2a02c2046c939002d01c600b91b503ba1d7c2e8800906f205d450791b32c660e3402c807b331206a4b1180e5032e61c4081802f026204ac0388387023259c4124920311fa588414787170d56050c4518805011a0b7a0a1c7650ece1d443918ae4811b0c9c9e1407ba6f60394cc64071802e1e3cc88838a802f005c004814900de0de416c878b011a17843c785d10ebe16340ec80712c6e09c403d814303160b0cbac838b26f609b4139925d0fae59420a7c2492ca10526004801703b21744038963700f6570c024802f26f62434c40837905b21e2c04685e10f1e1d7c2c6827102865d640c5814907160f24524814f0ac21c9444b875d04e6170c25e854a829f0124602407b86f2005c16c878b011a1784004878f0ba21d7c2c681d900e258dc13897591236050c0a78165008a508c1e4838b26f6308c1eb807b0ba207c49c589c90e950f5e3af8a492b7a3c6a0a7c0090bc2174400b858d03b20b643c7875f00e258dc04682710792065c2dd873b06824dec0a78571097e1304327829284e31cac09492410672208cb7d818b2b8657948f38270811b005c3c582d906f205ec1c3808d07ae024a046c01700e200240ec85d12c6e0f6a038c78f0ebe1e2c16c801726f6163400485e106f20164046851700e2116c29e883b02aa05240c5838b11aa0f24952876091ab1cac3a5857124ba1fa42db88d5318a0a0cadb483b802e4dec004878b011a145c038807d00b207649c5453d802e4dec004878b011a145c043844f870e654a046c75f0f160b6400b844f03b24cbc3c7937b0b1a174400485e10716023401781550292062c089810d0a7a29241e4883b338e044c0aa805924ba011c145829304961b4c308861b0e52630241dd32f00b21784ac282490142))) (q (ReplayFast.packedGroup 6 0x8961128b0096e3615c84491590dd245425a6d86522ae1b6c8ac4123824641c483d86d920f9048e09186e30dba420a091c12320e52b0eb0a86e10dce454a4eac6df0dd2452a4b5c96b1841273e12c89799ac214ac6d8494384ca097c748852b1fa524a64948f12927f09ac843480f8df203ca20cc2631fb90e268ce9688861f142499241dfa8524b8204ec1df07120274187878d330502761c4809c83a3174c20c409d83be0c3c0e881df061e660c92981db0f0e02744a1880f2d360e0a478c5ab2f1d03e64789662813b077c18781db33065a8c407809d127e17540cf8585021e066c2da969b111a03e249fc09d1286203c0ef830f03b60fd41c696a30206660c3c383b32d3625e42be893f150229b452b8a7d148e139cc8f4979876628745048a2d1456280c51184e715850276407809c81f303c407595752c4e1cdc38c932732fa542a04ec1df03b65a8c04e92e10d6a16d42df80f92e4e60c49658979033e4744446951901d6556c0248b7492f3077cb5181db25c203e4b69480f83be5a8c0ed9843021a22344074943ad66077a49fc57d2b56540408e813d10be015c8e1936701d522c638c842c9147003c00e80fb0161203e0ef830f07ea247c40780ea911b0344cca480fb01e092413e827f2a264bba04ec8b101391ad620192b300b10e7e35a89bd12f22752162d88b058a2dc2199c5970845077e187839f06660e240ef969a873f0ccc1d58975073e275a1d1c3a32cad0e7e45f880f023a15f449f89df111a269c9438173281e0e7c3a885c90b8e1f1442f981f1396274c2f988170b0a1354a6b94851382016c27489870d0e276a446c33307120c3c1d18a9b1119203e1998389061e203c4b1488db3c605ec12384bd2a4e09d453d81f10d3d203e0eb969a8b3f028456843f7b30252ca199d25306662672084c109020a1e6a199cc0507ee24fc5d68a7907421c8c1c48333144e0c7c2cf83a5166e4644aec459fa782203ccba88dc87ff5f1c09d433387ee24fc5d68a79074204843918943061e075c199888d17262cdc0b982ab26321e7c45188a50cc62034179831d05a62aec5d08c23174a273c5c143f7980a0fdc4ba43338712175c97098312cc6558c2dd85b50b7e5c9c965830f0666164c92e98dd26b10fde1fb893f30590fde1fb893f03420e241878b4d03ae0fd45d0838d07fe4f049d6927116650ffe59f94ff17510fde49f830f153622341fb81d70f1a167c51683ff1439308ec90808727f653d249fc389127d30161c4830f31792e861c481132ac52d365a68a0297170af4c2a87110e912dc68498ec89127624c3a6424f80e65ae20c2c1852346060c00f83710572093a037c06f31ad208e411871b11251f9e28087e687ef0c3c1fb4b4d945a28249e089e89273163c49c493f861e48ba1fcc23707cf03acbc680d100b10ece2e485c7171d0ec6085932086670e24c21430f87120ccc18781c729750e0e59b8b05175a2054513430f87620c3a199c38907060ccc19f833d07ce0fe40e389f715162a5c40a83b315810fe61f3830fa4a60cf419f833307060c641fc81db2d460c3c08189f7127e2a2a1fcc33d130d0f9e1d88b8b24a6275c1d88b8b0666267418c838307120ccc19f92530762071cc3c8b8b134e0f9c40a83b313bd0f9e5018a1d0b3e53ac2e483b3145a1c8c98c839d29f222942a492d2876705d43c383b303350ec619983830762076c1f983e7133a269c4ba831927e20e6c3ea9859101a07fc15582ee8763494c19f833307060c641d896a302060c3c1fc893f160a2b9458592bf148d24fe407893f25822d3249fc8151501203e52b8b3723022cfa1fcca03141227a4516839b101d0c3eb51833f071264f419e83330bca1c9c3c383f9127e611cabe8481061e03c21d8c33f0712494c19e833307062e841d8896318464b840ca85bf16e12e86929833f06660e0c60289631742308e6118afb160a2b9458595df148d308e6118a79166e4f045d64c2393be46044ba4c0587124a425d0c38925c216fc0ca833d16e35c9cb794b4d902a2eb25a1cafb164e20545cb409d8bae140c04e4af5a54a534c15d4abf9fb22afa405c7510e46202a407c7230556203a579d00b21492bbe10d8f291dfa087c6348ccc95db0b2c81b4aeb800e3f141139148925710d421c8516830b061400c892a87070ccc1c14a7b94f65cfa574d45314f700d4c074383874a0e0c1238a7a958f5a1c4674a9b842e2b9a546cf711dea088478f4a438afa047499e9500941f15f408e92cf2a01193602c80d10c99280606182492c99225e39a93168a7709a48274419882e14ec44b85030e3210624e4c015291d0fde1d283f68c9b185c3264577a83615dca0b4997abe6646a4b5d7f11355033e0e580cf28891bbe2f584e90cae1bba4a4c3af24f506e64e884dd138105f6018977482471b5c83a40cf824a179c0be87a303720af4067861b0e22048a49fd84701d524e6394934c926f45f416043f787060fda495c24d1a75246e106827b2f05183612d860c8c9f1584327490d84d233622e5c6430b95238e004967491ab0024b3748c3a226547a45eca0116e122ee0118cb085f708b417d48ab82665f1244bc58f3339210e392917e816b08d405a483b86726312411c72515dd201600497148faf15849cc47ab84ae54f227fc5e109fd0b6e1bd82da8ec315fc3d547218666) (q (ReplayFast.packedGroup 6 0xafcaf7436f9252027490a832f0cea4e6c3c38675013a175c1c291ff0eba46ec3a585610ace0dba4e3cc3126622fc2494c09d065e220431c86a10ce219cc4944945a04a3a8c295901292530274049891517d2175c2e18189123f24a4794491582a2311412d8be6920b00449c4916c91b70b5416788da910f3fa42a6481787de0d0a1f1c0110c3e60d4b388918874f004459086a10cde2cd2197c3e3120a205c1d3832f330d0e9e1c283a7110e02748ce96e301265eb42ca9695127a2d9240bc887013a024c1f19957102e02741c2833d0b29205e04e8093110e0e1447d89150556471c48283a707c65b8c1bc83fb071a247c11d8351075e205c91c88e6923f02740498c4f128a09741319612920b221c04e809307c6655c1d3891f2d2a02741c2859507de333c1f29363110e024c4e3890533d5271e04e8385123e024c443859507de333c1f29363122a0e9c8ce80090676601c4e3491f813a024c44383850b2a0fbc66783e526c624541d383e3233a00248b3891f04aa271c9bc94cd010e583a4e3c39f0a3a58341348e031bd20b8c6ed49c5b3da3c5a4c8c2cf1e8d24f649e969d119a14acb50493d84ba098c4a5490d927a2514163890d1d2125167508daa927b5a3412e8263058e36f21d3c3e3110e0e1404e84c90702467431e800d074d24d6cb0813912690e9e04e809312320e9a49acc9b04d233fa443c3e32dc63e141c2809d233a5b8c04983ef110e18f4264838123a6003448c8255123b313c49882c71241246630f96030e39236648e88d921220b3c872488787de0f8cb718f43110e0f8cb71891905aa3a0a48cc3e32dad236648e82d5058e42e2443c3852dc6027404988871232236449882c9210a388412d9020926340c46ef825b1fcd236604e9167070a221c8b283e507de4674b71800923b2095404f891f12620a4cb4c98ad1fbe0c2c69e88d92266452cb0682fb228924c630a86110326062c498875d0da63eac2f192b70ac2241a498c0090bca1b443b68519061631c4483491f870a02748b38255013e006401a97ad233a247c491d627023124661f783e32dc63d0a390c9191dcd0f8eb7183e307e20fb4873809d070a063477382d5058e45848e990ba87c70fc41f683e3013a024c1c281d733d6248c18f87211229248e6f8826920912486b468e9e923b3b9475e82c91d8d241604e8093122a241418f854d04d23a9a48cc2c721752456584868515f5243e62a8bdc9213169c2da8196920b027404999eb02162d9247dd66d164d239e53e88e18d0a29b246fd581322a5ad246dd53f204d236604e80932dc639946ab82691c890c2e185964711b213844e348d9ac8e2712469cf8d04d2364a466d6551b6123263d184ec918f4f3c25048c1802246cc9419670917f15f4193927e90932a6c04946b588ae10fa326c37b1091188eb3280928333174400481c90331188641092cd103a49d48e19329275e45aa30bc1d50be70044c87440780225222202d53919a105a6008859302d205849428196880755648bc43878022002491981950222465a13ac121072a15d461041cd870e024a046c01103ae0cec040990c80b30274049805902da073202cc37d0f3d004692480111241007639f90428023004445f864d04ea492435a88fb132201642f184030c42188c30b801d0d3e1e443ae893d2c061c747c28d911ede02342458b8e87f305943b48b8e803b004445f864d04ea492435a88fb1322188430b83870d3e581c3c88f848023004445f801d111a444c26a8059080a101c26986ab0c9a4e9413a8617038a07540c8818d0be65cfc0fe4275917e1ad44c886210c2e1a7c92488fb117e01640088407003a101413a81c503aa0fe49d2864d111a134c88986ab09aa232448285f3123a236c4849287124517ce47d88c9120a17cc46688c1118e4fdc46945f391f617cc470890f128a0e64ce845f3a6ba217c8e192750be62364c3a88e68be717cc95189149193492445f86b511f6246449888c9126a17cc46f43f9a9da49ea13ac8bf24f609d41fc9289131601640088407003a101444694be87f322fc0ca8011003a185c1fc96f2a5134924490527ba49222fc35a88fb1322024c32696070f22421c88882651c4549e667d9277889241a247dc8fb117d26469ef88be8be715f41cc981f243622a43b286ab2bd2544c26a80b7132217ca938c5d1272534c62228d30a4d7042ca2552618502334292fd86f03cd492604e80110c2e07f2919c00927b91a8e8438dd120de393404b86a2a427164c90982f099a33344592522f87921e4400b8f669e0b3c14cef8f18a45b0754c984355871e0aac1ec881d104a204c95483550bdd03060e280c08663044c198419f83aa067cc8051b5822606528d7c103264146862ea88a123d146662878464a323047ca41433182f60cc28bfc39922a545f6138839907b1454e19388e8a18f043c4465093838e05d4a6c805932d5030699a80c0a1070ed439a92da85eb0cac2ba85c70bde21ac413885f10120e5c08f82f507ba087c9a0500b8aea171c2f78863259a2ce27ecc1dd1d13174400495289a9353c427681bc9a770e440908d338636627a66cc75106f65f6a611c3b3250d308644e930e86ab16642cb8354980b07242e880092a292e8640e882510824aa4ac54421886213742bd811d084255524eac9d515852c0622c845f0ae1) (ReplayFast.packedGroup 6 0x503c5a5885f2a091f9e0c881db03aa0de498e89e9150229cc9da8a470fce07349278a77122229a426e955510d6209cbd1970714721cac2c28337238d1f9e1bc87a914ae1a6c1c99481301629dc26e87e714d14c760ed81d506f2085c3d4869b34060e6413883d9064e28845049287124e171c26e8a230fce28625a1c00906f22e4c5cb8b4314d9493600483792fd2222c5c98b9714da28fc0ea81db168728745a8832722f928fe5368b9700122e4c1bc8a3f16a202341c28a1d05862d0a51fc27107320f641938325063628745578a3f15f514b6926852ca6370dfc20653178bae54d2202d98d01a60364622950c84af095c2024ccf84ae333a566c2571599237e12b9824874f095c1d3414f84ae237a049c14f012503e607c809283bf077c049430f861e024a500ca01012507460e880928713095c1c45301a95a024a0c2c1850125208e4118092a5ff53840494a7b94f6024a574cae90125027604e8092973b095c5ce52f1a852024a25bc257096d028e12b80a2a5df095caea52eb84ae633290ac2572429215e12b885683cb095c0f248b784ae22da972d82f012546ee8dd8092a36f46dc04952dd84ae666a96dd4a901254b5ec188092a5ab095cb72522584ae48927efc2571fbd4b4e12b96a8828b095c0a251ff84ae47fa2cac2570b2945ae8b58092a59f095cbd648d791ae024a299c2570a654b2e12b99408407095c10152c984ae60a294ec25725392b9e5738092a58f095cc2252bfb0be024a95ed84701250e0612b8380a43f095c9cd5219a9da024a8eed4a50125476690f8092a3a75cfc049519daf62024a8bbd7270125459612b96ee9bbf377c0495095a94e024a7ecc2572a71132612b84c89627095c8b24a5d84ae477247dc25723b123b612b91d2907f095c90c46958d2a024a139c273012507be0f7809283fb095c0fe426f84de024a136c26d0125092e12580928493092404941f784ae07da0fcc25703f11a4e34980928d371a6c04946a784ae1a9a12ac25704a91a7634e809283e307c404946998d32024a350c2570d41093612680928f1f1e3c5d5883f16ce28ac4ed88ed180a29f2476ca591fb22cea41fcbab03eb07d4af6478fa4a62eaa1fac343046e03aa1f2c5d507861614aff91e90c761a9438c889687535cdc04943a586fe5d22093c12716cd07d609383af16ce07642e8800903ea2c24395883f248223b40cd41f5b14207642e8800903ea0deca948b3a83eb0c6c0908b13175d049e0fa81d72bf2049c19f81d702c20654197836f0bae065c2df988717b907d60eb833f0f1e023404e80930b2604441fa83e5074a0ea495e8b09254a0e04b77916503ea467495b909900de45dc5ee92e111f614741cf909487eb075c19f878f011a02741fa832f06de175c2c98a5c87eb0cfc1fa52bd86fa2cea52ed7ad22ca467495b91772fe90ebe52e935b075e29fe52e8a7f257362743c84a7fa57a297653f8a5d011a25ca53fca7f313a29f253fd2bf079629fccc692b90f214afe1e5875f0f2229f495ed98d2573066406980d918894ace00491b4a533468c3a5529784ce386a948cf2505963a4412f8d62a5130b2c6b052859afa099c6c64f259e4a36f412c8daa9e4b099412f8fcc9abf357c1328259190d3a8664d8e111b4e24cc70f4d5f9912097c66e4c959ada357c64089331ae1273e75089cf04ca099c7068e210a5635ca4a1cc951286592c792825b1d2e14ac7fe49cf835609ac4a549439286273c4a5477f8e121dfa750d64b1e4a09a476590f90a56443a343c72b1b260c52060c1db2f021424bb980431d424d2c046858512221a1caa14011802203020cfc011033d468600891a0a10700448414181802206020e8c01103a149fe008943a830b00440c248238022208a93dc0113399035600880d4929300444a448978022225a92ec011262d033e00880ce85b3004416c491b8022246a0a4c011029122b600888aca4570044915477780221dda924c01131e148e6008953083cb00440f240b1802202c2530c01114c1281e0088a0693eb00444fa4b3580222cd28f9c0113161474600899d29417004450551c7802251928e0c011337546ee0089848a36f0044ac844ff802213fa3ebc0110fad469600899aa8d0f0044343469180221a428d1c0112595467e00896048c03004430046b780221ada364c0110d911a9600886a4a32f0044cc2516b80224bc28b3c0112a11452e0089454a26700449ac511380224a62872c011271142e60089900a123004498d4fe980224b727c6c011285d3b96008950a9d4300449ab4e6580225ada722c0112ce1377e00896669b2700448cf41838022060a6abc01123a111ae008846a9a7b004496b4c718022501262ac01125dd3116008925c914300444504c3180224baa610c01125792f9e00891f297bb00448cb4b658022468a44dc0111135189600891a487ef0044312401f8022007a19dc09d03b65604a9c95dd067a0dba0f0c66307ed023619f81e106760444086809d111a0234b72433b83c20cec04e993896c341ec828826b1b9110162ca8404848f091c04949ed93da0c74192832913fd15a600885690ac6012c0c191b7003d2d261bf8aa2968f2d245a38b5509be2d82590c6352c1524a62c9874a86df027490a892907e20cbc2eb838523820dbc04995810a6667c446dce9311b6221a54dd4f124d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309e01892b703f91cb60af8c0302be26742f9817b039a02e40af91a91606057c8b7886b104e185c3968a8a90d32a2c30b899c8be7057c57280b90be6269c39981d50a8e48c22f9cb3f134e0de42f9917d064a02e4434815f15c921a62c981d52c8a2a5a2a3c33924821fa449440b982be151c66180b916060de46138d3b064e45f42be80b9039a2ea443487330f065d6c5d38b9b301a5c7269dca230173309c0af900b1406309c0e6916f10d6209c39680b9201634ea3ecc7d92f0d34ee1da8a2d13ee1ccc104833724f902e68b7885f2016057c1cc95fb2ed21aac50180b913ed309e0048ba5039a00245138c2700120de408e83271672042c2bc92cd2626208414c83d917560e6469d4ef1858e5e248514d3b80125d445d64cc392ca151a613c15f180700245824ae38baa2ac62c2838892cb16140e689118baa0e223ecc33725911cb61bc96bc8a8f151c2f987d9122228240af8379064e1cb48be838d167e2cec5728b270b925a2c563886b0206209ca23858507ca2a5c8f4812d066e47849b149118be628248058b328fb328242f9854716761cb41c68379064e45f4805811d07961ea40af8009167e2b9459989a70bca2444c138b2316362cbc35285850ec21084b898835152e02dc8898ddf184d1a963aa87530e6623cc8bc925d24fe08543528653302a15b408796728a8f17cc2a387d910af0e6459f481f84960fda3ecc72d1411151e1e587a928f6151a396c3790afa047419394968a8f1e0c0af800915c627f42a3900b15c11aee3c185478e4e4a4c3a994ef04e636820afcd3b0d76057c0e6831b02420e541708379303a1cb4940923707b2151c0b6881d10120bcca758b332352269a35dc31b02420e54c4f815f039a17ce0048b3683c71c9cb1d85d5022605a4b29873f22261de20afc7d903c6215c0bd91a903aa1aec39385e50b2617cc18d8121072a0b841bc932d077a1cc430b975b1e76300c0af9883246e0f649408cc31de216644128f5f2552089c2f88ab709c22ac235dc7d903c6215c0bd91a906f20c6c2f9917d072a4a045d441e386f217ccc0e85f306360e541bc86bb2502078a35dc379063617cc8be8a2c83c725945118857079605ec2ea81e30f061aea0f1c3cb0fb217cc18d8121072a0b841bc8a2b246e0f642cc8825103e4aa448881e30be125962f9837930391aee2c285e5253a5004c1186bb1141215e1e587a88fb30f2c830929d12ca17cc1ca8857074a209495483790fb216640b6831b0f520e5494085f113a6044caa5821713964f8c27389daa0c317cc42b8395074a09c44ef49658be60de4c0e896290af17cc14c885712ca0de418d8121072a6074c4f8955265a28aa4b2c31b06f260748be896490af0de42f9831b072a4a044e985d510ad17ce8498395079600245d687a9077a425c5d582990be6204497590608be7002484b8bab05320e541d293090796175c0049093175a1ea41de8ad313ae05ec8b88a2703aa17cc489995aa2e3002459c8ba52226161448891e931a62e0a84bc3cb212600245d6929d27c5424e391831b2e55422e2c995d723092c0631d962f30362c02677c57d26d92d0e48c8254960f23ec25241018202007a566c18d021e13b48d6488b9116000a561c6290c8a089c32e46a18c721a8251fd1b70949282e2708ba093ab18f439f8239006207f249ec6391599222ec4487b690a75a7484282631b9d212e7e6893104c636f20d5c93d0355048e09189d50dca2b0a3f3d1a316e9176606688ea8a3f40f482087b519dd12ae31684490ced0fd66648f431b1a08cc7bc993f2b8e3be21adc00916c50cee6f18d77059e389a161ceb7206e0b3c84540c1802205d48d485d5332e071444585e7032e23042ae856f026206dc06082c315a20d6c19d90930f510cee00881c50baa05d40cb88c1036e46cc722888b332e46a42ae856f0262030416182db8492029a161c50f0baa02941c4809d01d60fd447e874d0dee0a3a060c011038a17540ba8197118206dc475408d8fce28fc2eb80c105b6065c04682c30a122d0c081833b09561f1c53b44ab89561f1c51144aba49e2d7c8bf8ba886771424bc8408d8fce28fc2eb924d05b6065c08180c106f2023419d851f0956244440f84ef158e233c2ec85990f8a2dac8b88b0a903f284c50192d1143117668c08a0b15e1147e4f48a5f15024ed4523433b947e14243c6833b0e090b6e2eb85090b7e05dc24f97812ee600cc446408d8bae14240468f8d2f2e0b6c08181970b7e05ecba942db86f212ac52f8a81148e29dc51c83970636171ca6182db10a60f5652b882707aa0732255c5d9103e2dac5ac8af116be1c8c1d081210a3e15d4a61884b0cc649d442a88610ece12aca35481f8f8e2c0c5838ba881831f9c51f85d70a1200241bc8bad14f20304046979716c62aec1cc832516862c144058b3702f607340cb83d50206425c40f4b439f1a175c094918506724904979806932da3112060c009144e002453c8bad0fce28fc0608ba524962c1416198d516c503060048bad06f2282c0608b62941704741cc8327246e0f640b686210206552a3f3d24d00120de40ea81db031a2d0c3f38bad144e2d8c53c8399064e047452c85df24da0f6459b8ba50e462074c0a88f3160a470c38c83b50d7a02dc50547e783b607543f38b6b14be284c5ac924f042e15f45af8b171222) (ReplayFast.packedGroup 6 0x53c13d847f0dfe17cc0c885c3246a12ec27e90db0ae11c2e31e84c932b224643d48359040630c448d89d480cf04d4033451f97b630b462943e3826a0f8c033834104050f8e1c0803104061324a1c813501fe080c10d838100626564264863d0322551c4898b5527fa0d044ea94f5189e09ec13c8eb3029e5be41f190431a32434c87182fb1cad0f8ecac83e3207a09a46f343e388fe5df20a7c51f029e09a46468de70f6a37aa0a7cd1921a61ed486e413584060e04018995909920fec09a83e10a66321c46f878d0e7e4ff43d48169029e04940e8821712e90f86cac8381001a002c31e83e2826b2b5407f83e1032214cc38688df25f2186c1c0800b32b200c4101800909920fec31e8b550e161eac9688465087e127c2d887a9001e552471583770776079c09a948d0ae21cf4c4d4e2b84060e0401884c932b20fec07f83e1032214cc386800915aa237c005863d16aa186c38587ab25a257fc97c87171c5608e44ea874125914b4624c85090bce079a964c49f08ca1c0c2d8843f050215c4a4690db823600244e989632772171c4eb4e2b88fe1b5410d9959046609ec13c851f291a079c2f3849913a6436c71592b58216258a86dce55000e433c86d82fb21ad1eae3c683ed2c621d342ab84990e0609ec3d543e1b2b20e04006800b0c7a0f8c1f043fb90224854b08983487c7175c1f186a687c303fc264819681ff656410185af0b7e03fc95a867f0a66237c90a849f0df21bd40c492c907c25b641fd4c878a661c2ca0d820287c30f843d548cd84ba234c4668db52b12321a95ac203256a0cf4964c17b0f514ad60c485f29e2b0b1c78a51518992358c1018dcb256a1c3c6de82c71b7e08cc6e491511b294ad629985d52e4149f611b9954a2a323d4cac8c892b1237121aac37b06a9135e26b9136a1670a04078503386ca4b1a7e8c48700061eec3df88790f4e3f4268bc0411a2d059ebd08c6902cd368638d8da09dbf3b7c37086e722bd3b7e8a786db22a13ace76f8eb3208640c41638eb09d6740cc85982c71d661b5c75750b3a0821b5c8225033a0661b5c8174edfa4fa1b6c3728edf21660b1c86f527dad8a49f41638edd0dbe3b8a93ed0b10dbe42da80bd0171b66122c806524da14a3b5416390cca46f1124cbf5231868224a25bbc1311a451c4e389875c935b1d1c5bb8744811f110404749ab93a626ac20589aca45f30843c051c78b2604628d9c4450c5a2af28b8d17112cd46a62d38570a2ff10e415b5171817225ea024d925009201145ba4ec58b26490a715cec31ace3b1457c8e2a82d307540b4509782223114c6e91328e231c44b754c7d831a3c4a3e7c02b0f9d31d663e86df18e9424e2f1974ea1174aec8db449989324caa81dc5710a4e13b25aac70f307129be17c82f7051929ae1ab83c894cf1cb41a14a6582b603a40f3472d8e5a0a42531cc3124921de2530cb6506ed28d639f8741316528062e38ac693670bf41a149b1947202e455149af839a0f224b9c0e703cd25c63998316924f587428e49078b1e145244bc9b109ce26ca352c6a5136522466188b7c90d34dac0f348358a42161441a8a609077002451a80b9153d1a964d884e1135d151e5b380b914f90ade0048b4701720adc5d58a6709ba29c215bc0090a8e0adc26f8a648a8f13a42708a62856f002453780b916a9078e0048a6b01722d3a0e8c00912e202e44d8415faf9e02e44734149853225ca05cc1d1029202e41a2815f03420f2c0048a5914060adc4ce81d503c648ba15bc1d101720d141e5815f02922964501963b0e321c6c3d485470bb60adc585892709aa09cc37f42b783a202e41a283cb02be052452c8a032c761c6438d85db0f52151c1bc87832ede4b9418c8afb0b921f420e8c1490a8e02e41c8815f06f22c0c940814902be02e4581991314060c9443441498172052452c81d0829302e419c8129112e4a3448380b9067204a444b928d022204340c592f7056e2244395854706f220ecbf78313029209dc14198010d49241e19c8593068a1fa494d4897856e224419c85930e56075444b97ef18d24a6a44bc0b906f20aa4a8e89de8d4b0ecc94399c30fa10ade05c83450672164c3958129078620ec50082b7256e225a2f9c9c51e8507464b180b9068a40ec2f9854702e60e441bc8a2d28f628ac3528a1d304e07445108a2309c24a04a498319064a046ca6246a58a8e02e41bc85c909ce1f442f88319064a217cbe189f683a316142ea852128f628ac1e185e503a2609c47986a514322884cda971311a21c64355885f256a2104bb88906a07717cc2a380b903420de43af9287124e45f42e385c92a3a0b245118a1d011a0744cd38a2a8a8f02e452c80090a8e289a69dc7832a55151e004815f160a02e41a2800906f2151c1e18d3b055241843f4903b2481418619c88ca9a770ce4395892906722244094872b2bca31a2500d1e11251224619c81292115151e500812906721cac18a8209107602e41c88345079600242a381d5112234ec55d4a0182520ce439583150412084c1e580b9068a1ea441d82a933664c548309241230a31143f48a0123ae6202830c0b900120de481dc1d52a3a276269dc3252075330e52c8a26984f00244eb472d85fa0a3a2f9c0b907960d143d440b98be61cb405c872b02520ce42c981cd19860634613816699870ce43958593230a)) (q (ReplayFast.packedGroup 6 0x12f415a83f680eb075403a80690f8b2f740cd41cb8e1e0fda067d09118e2490c09281cb22da49ec17b819506ae033a240c155090112de8ff84b68eef097447b42438442090a3b0c1d529e517d63bb92388bbb159c3eb459d89be1d822cdc737232d135e1e79078875b102c26b41d3a73e1af20a1c5f50f16174441492e303a6050c4ba89c1023a15fc93883ad13a2267421885538aa616742cd84228aa71774391855328ad050e97181428beb1e2c97195ed12c61e2c2fa92e303a625d22fad271123a1e2caf685d110524b8c0488987023a0e643c585d110524b8c19585f507ba24b441045f58f164b8c2e88829073224c435e832b023a17844e0857f00b621346668bc91a3a1f143e5992b275a20e42568d43262217d41108cdb325a2672498c32b023a1f54496d2cd109a270248ec78b25c62742486c5ad255d242e123828e9123076495947fd82ea63b4a668a068333040c0cc47c18c361844cbb47b5a2ca33423cbd20111ad19fe34d84a08cb73a547f88ff88cb309fc37f4609a35627243be4415813e101c6c996e687f743f48828e0112b634aa1f0d1ff04dd0dde70a82671b8d0b8e31c86fe81ff00fc3d697a480e3060c1ba405d899218f41c0820332b200c4038981b06ee650cb90870d07c203fc02e8cb3176210543cb40ff84363ac41fd88df0daa11fc304405d8992080ccac807132865e24b9083e10cb2187c02e8319070200c432d921f123a03fc1ac8ed326c60b8c584823904f63aca32dc3e132865c84bc4807100ba0c64101821b070200c4cac84c90daa08e432d847f11be247476c8edd04f25ea4717465b84061b541f0807104366564264865b1db21ed476e465b84061b541f099432e421c341bb863d3036086ccac84c90cb61ed45fb8d6d04b6105474c465b87c2650cb90870d06ee18f4c0d84c90cb62fe420a465984363af475c83fb11be1b5423f87b51d750f86ca197210e1a187cbc483770c7a606c038805d0632080c10d83810062656426482c70cb204e433f83e1243e24c48558c4d01fe0d8c1ac85c31de24d8c1e887c108fe24b485847c186320cbc0c8816112ae27fc07582e704f23ea21f0c20332b201c4ca197892e42017416386590272086c36a83e111be42c491b90aa87c3080c1c0803100ba0c6411c86d50992656403899432f125c8416386590cfe1c341bb821b0c7a11fc448825b0ffa03fc1b1827b04f20f8c3e083e10df23eac449467f843640c481583fb11be1b5423f87b5205d1966ca19789070200c467683770c7a606c038838100625e24b908d0d1776322c386825b19be105633f83e10b850dde02e83190406086c1c0803100426564264863d0b562d54299841507f6237c23f849304720ddc16387c1000e33b46858d071916196412d8d0f04f6337a3e0c2c708fe1b5409c87c1205e1ed481547c18daa11fc448825b0ffa09e448590a9215a393c22387c092171ed4cbf844b214d22466ee87b51bb11ff67f287b51fc50dde10183810062017418c84c932b210541fd82390b5614cc46f849308fe1b5410d83770e0609ec304865b0f2e1ed474c825b1ad91e5e654825b1901196e74e825b1ae118267578cab0f6a3aaa1bbd959070200c410184150b5614cc46f805d063213241fd82392bfe18f45aa85bf0b7a002438b878d0f52196c1bb82830c11196e00482790c1352344e987c713ad10562d5863d099265645aa807100ba0c641c080310406247439089d504f609e41f182c71db23b747588cb31dc60bec71743e3a16234348559031216e0bec728413596120c7c515407180e2017418c83810062080c11c84c907020034485868300ba0c6413d82031d6603fc018863d2336082412983f711221c64341831900120e1409a87910dfe13541768ec507c62bc405c8a4687c70e1418d8b6b16be00245b18a5f0b8e1272176c4ef14060c6c3ed41358d060c6490986fd126a28aa07fc3e30f5101c6341805d099218f448684c90e1e656405440679bc60b1c6bb405d8406086c1c0803100426564264806701fe1ea4054870f00e20d6402e873f026a10541348e1f0dca18a432299f30cb600fc43a8c9119161c2417691fc882b420467f8bd120dd04d60338203046601c439f805d1f4a09a46d3407180ce1cfc038405d8406019c11981350e7e3f2c033873f070204d4018805d1a9902a6b01972080bb07a41c0800d0992656407f87a906b2242c1a28203026a086c010803f17b63b7470d90b12272449c17680f5080208043ef87e30ffa20b43cb87b3056202a402e8609021610525edc381001a18f4264995901fe1ea41ac890b068a04d4101821b0062008443687df0ffa2f4476c90ab22360bb407a82b10e0e0fd40c8983897a321b43f187b3007e11240304bb999f641a45dbcfa12ed641ea5a1ceab1d1656247574ad5ab12369a489c26917a22f7cac48be0921f2ee45db85c28f5730ccbb1470b987230ec2e14071826a01c48a88419026a65648a896550406019c119821b070200c467d8fa120f61124ae040718be609a403845f39b760974711414f8ab6601207fc06707da0fbc09a8d911f0a09a4794406781fe019c1f8814e87c70e040069959099218f41c28b42829f04d42f940ff8702003409a8c4f2066243c28f83e301fe080c10d803132b20024264871700ce1ea438587910daa580c39b873d0472) (q (ReplayFast.packedGroup 6 0x6424480816f0e4e002431e874d0a9224c459a85bd0b821d4c3aa871d264e08cc456892b094a14e4a29454992021e1431e80a700122dbc668441fa0a641447208b5d209906b64a98954814f029c3c2858b02de5504c5940a78f0a162c0d68727014e1d3216ec963064e26d20d6c16f0b5a173c49840a792020c6416e826f0f0a162c393955902de17ec0d687192a5e62cc993918d236e125c2498337068208cc053961085bf4134678905112663e62053d4910206240438c979324a6642438b87850e4e029c05b98b50d920e3416f43ab96960e9e1bd8b2285bf258c2a483a705be0eac35e87d5259a04fc2bf89c0875763dc4b643a79006201c8e187cd0d7a04fc2bf896e814f043c0c380a7003e10f48bc8652835b5e4c3c2858b0bf624041d382dd0e4e556492999090e2e05bc2f298b3306a463434a84930c361d4c2e18b352a0606b41c6841f087e002c3ce8341075515264b1811d023e25a220fd2533212240438b87270bca4dac1d5c9b513a60eac4b1440386f628221d5c5df12e90e9e3c2899b0b161494393840285bb1e142c587272ab20e9c0b7d8b50f0a240438b895b0632162c2e8970f1112494cc5495ed0a0a17dc36a872700124f8c361947b295e65cc3a9875530aa086c37e95590d4e60d48b58a63115a10f4b80826f020639141478095016e05bc4d382ab05ba200c8e1985107560dec52f43aba052426cab98fe082df51ec4ca83ab05be200c420816e87570dec57841b98b7634245ee40598756258c02c8385136a01642a481b9184e07341bc8327083e274c983829508db4ecc4c3441f8a92016461381b924d206340bd813105664bf405b83b70bce07341bc8231233e107c4e084dd17425554b83885f130e2104c2082092abe1aac146846d06ca2b420dcc1b912e9152602c8385133a26d461383ab06f24ed44b143ab80b206e48b98974837301641c280b9136901661bc81b9134e01640b9879f13390e760d289d280b301640dc899c80b325d44d3839d102a258c02c87a8873b269c98c88a5101a0de43cf85a10b320e7415587230ea2309c13983ab024a070c9ad998d01b2034c622928d06320bcc2a4889f09aa08c4aa8838b13b50eae04e89a7102a33644ab41b9934e2b8c05c897515c60e4c3a88c270372274ca40986b12c506e61d58c2706f217543d48273176a24bc4b1980b117e13542e489cb0fba4cfc0dc4bb58206044c5da896295c726d41d5cc27134e0eac4ba963d15c602725dac37933491676194859c970319ec37e4b7980be0cacc264aa78a42149cb69483f807e24722b0c83f0a424fec55399590b6e16a41399979260209b404e882f001200e431f85bb0a4a149c2b085550e3a1d2c3a291db068208cc3c8982b0232065c0f38aabb35e0f1c1464aa7954e148441f863f302d2a9e553883f007214849fd85bb0a4e4b845bc9452928b09dc66849298cd21b94121483f907e2aac0188b8107022a2493e851f8a3e25144948bcb05aa2f925c0c83f0882149429385a917022584139826d02a2474c160888711da236c318848b17692e062d485bb107e0672555c5550abe119a4a2c51f17f60b5463b49298d0609a428f8bf105aa3102476cbcb17ca0b3c5eb48db97f631dc1678c4a910f31b45fa82cf189120fe2af855508ce149c290803502321584043815518d224a21d1c151179a302c603848b179a301c6078aab17d907b60f68675170202720f6c88711b602742649701074620fc79281ed2512027441f88db110e1324b8083a304ca4a4241fc1ed110e236c04e84c92e020e8c0ca8daf200e3f844a283f3058e3fb20f6c88711b602742649701074606540f6883f19be09646b482c7315520fe0f6888711b60274264970107464a446e043a3813a23b41d1883e83db221c04e88db09920654b80825f04b6604c82c83eb2cae23b4b6f41e983d207ac0f68f8e91b7027444387b5110e027496593fb12865ffc0ca4887813a0e1446f86392b0201747ec81fd001e0cf416088db1d26221c667825b206a0b1c8234ccf91b6333c6f749459d2e096c75447698ed2096c4a24d07af16096c1328ffc99bf3c946ea4ccf91b615341638de099535e2c12c8db096cb36d45b28df899233ffc8e5904e990f08d41474b1f963e3c12358d16d0ada05d42eb847126fe1db4358446b988a164c03740d5a9e203542354c81a18a314e1318de498771124bf18027329d30e6b20898281bb10ec06e84cc986704440ca4c2d9a1202225fbc03503292f8696385c297bf15642ae805497b70654970802f17b92f262eb87c4977719d45c0c6390d4d2d9612c8dc896ab09846f64b1f963e09946bd4b1f9dfe097c6be4a9bb2b607dc0078d36927f416449f8dd0879b0f3482e4a07872e0f7440e882524ea4aa4a63927293ab1f045b249c9a59e0652426c32b1099256e3c187270b161d3249ac32325d11bee2ea91d28beb66b42de87830d821bec2658b810be924c63c29400925b1724c614763a506450c8b345a3823a0e641ee92f5103a20842d19275259a649c3b145538242154a48ec22133e524669cb8b1e82bf0cbc0af48c78bae231a460c1c5118115062c2854091ef184c48c48a3877e2a6a41cc019114519b6110866c8957009c255438783b20e1a414c57923211f5e93e92d28f97027484a40d7999e09b2049c0d701250dc61da8b6506e2) (ReplayFast.packedGroup 6 0x4444cac914100ba458412d902303fa656c30a983722ae42ec16490e724fa08cc6a6976b1f95147e01a851e900f656c967851fa4420cea197cd5b055e387a0e7c0b9301627820c0c5d51f1a58fcba28ebf039d057e260845b0a2905460a8815f065e060428f43ed87da0b54163903487db3ad41648ea483030fb4cac805d031a060462786730eb7214c16a8679ad1a3a4228fc15102be147c1f885f31ba1147e0af832f32b205440c043e387c637841638dee87c70b541678dd283030e140c88b0682bf656402e81510f5205ec0c681910a8606ac1ac835d06ca057c47683e30bca2b4c2e1835d32b2017412882d304f61b4433c847f094265640c08c950a3e0b3c6ee4181b2b20024074927d32aa00c428d8181300e079a28fcc952f720b3c6ec8d972b12322a1f1c0090f220cea169d9591b9e38846f08d751c1e0b1c6f7927d19323874ac48da504f609e471282fb1ab1057e3d48151031a01740c899590a8606ac1ae82d304d2057c83690351d6a122c163904724fa33f41f18fa3126641fa1f1d95904d241b413c907f16ba392a0afc18d0322054402e99590a8606ac169826902be3f7c3ad415f8f5205440c6805d032265642a181ab02f60d94169826904a20d7400483e324fa6554018851f0302057c25092f901d2079cc03851a83031e8c0c0475b8f520d741ac995900ba00241f1827b15a61e4416143e387c60b3c5a18caa87c740ac7ca8ced2b1240ba169c7a902a2063402e819132b2150c0d5835d06b2002446c927d05a624841f1882b0eb60b3c14b90ab21623ea42558d0c87c709ec13c8ad307c61e4440349219a96455489f91612ed61e447e4827b15a520ae76e8ed919665dac746475b80520b3c85590b11f522f4468642d3a10a3ac416790308357656402e825d10a61d6cb2a81ab12420b4cb5382d5208649f441f8bb719f506aecac965500ba097442981ab04c621c4748882b059e0b543848fcd189e49f441f8cdd11a6254c54d8fd705c2081a4a9d27d19ba6564b2a802b04362f447eb475b80ba097442999590356372c6b18dc5318e0b3c16a8dbd189e49f441f8c891b2a24cc6e4425db2b20174339875b2d1a0974bdc8e0d1c4200b416a8c4f24fa325c41f8da3043e2f4470d483f85f208cc54d475b80ba19cccac8db72d3a358416782d51b56313c93e875b15360be4466475b84662332339c25b04d22f5a0a8c00912a61ea40bd818d032222043508639127a2a2402e8fd932b21d6c339803104362b6c5e6923d11da221c0a8825b0e1630fc48789c70c8620fa5e6c5e50f222fa256dc7a902f600241ab8ad30f2224545f492dc92a70fb41b742d3a0422b6c74f8bd7259e400c5e682d312a52f5e8108adb1d3e06347874bcdb2b2404493e8bcd19d12b6ecac901105aa0b3c7fb8fe724fa33a45e68a9b203a0b8417c8adb1f2220ac32282270e12568a5e6c02b043608cc80e8bd11f212f2e004817501be06ec6a4851b301214625b7c05d19a128d6bee943e907f112431698cb12751dd626497a106822f2c39f80a70b3a20fc11985cb0eea4f8c36187030b5a0a3c0cd80e710311dd6bd0883f06822f2c2ce8775146920fe1258249168a1c3439f863d04665c845b78c211c8a10f44564775af420d045e5873f014e1d042ce8cd10c7a23d41198035154e172cc5991d103ce20fc38687752e42431c147483f8bca20fc24c80ee97971cfc2e081772802444cb694a3583364b842d68a35168a33425a9cb6f0ef125c66c98970968b1cfcb14827f28011b6676f908721121b6483c44b9897209e457ac0eb0eab1d543e6489184665e8241fd401051258a22cec18d0e7e1324139863d11ea5bcc119858d9e523e147bf8efd107e333218bcd93062d145e5a9859d168912de38c871b0fce0e1e21e83f683eb2f2c16982c920510766af6937b03b216342e880090bc246c444881f506820ce439d873f179a2bd40cd819511e20e1c2dd85c102f205dc088814b284e47042b88d15087a145c5eb84b7236e20bc2524bd7801261725e6c1d91d1107d6c5085d103b246c40fa937b09aa163400485e12a52066c6028195070e16ec0bc806f3122425c395871122462f3457b8b23211a2d2a5e6c017179a4dd432b8ac114722a2c9588a96979b2a8c5788657063a3d025e5d027059a40e228bc0150876345428b4bc98e764fe25dac23518a12d568c7877b0cde30c25a6c3372d611d9e6198bc88dd71bac3b345698eae0efc8bd856903792b8e02c89de94c725f4271898293b3341c65449b7832a2f9c2e881e6933700c4cd149958ba24a52340c7830d0125de1de96da92db016c4b1455b8ab6156499c4969ae0248224add1230339255e888910b21fa3ee4ac48d2a92ab0dfcbf6495392a625547fb826b1b59255612f8b5492a732047f649318a161192497c52b171d24064b58900925715bcaeb93f892030244d0280068763171c1d848898b0a58ec42cc74510b21d1a406d0bb100f0b3c77348039fd63a8c16790248fab5ee46b947cd80b226da3cfc339062e079ca7a9a05199632f41678ca68f0b01644bb475580b202e44bb45fb801201644ec45f790b608922efc7e510b61f7c41684492fc61a1456145cf8a221c122e5c63d0d91168647a874c883f33c420f8dc0814f174405345498722627a0b7cb4d2112421c2e59080814f1e142c585fb014e)))) (q (q (ReplayFast.packedGroup 6 0x284095851b0a3a0354a7e80372c4904ae0db812b035e00240b494f50356035428c9653082e04620d5c0372ca505a613985bd00121174b12851901aa00bcb2940a180121e4403f876d02be4a741398757047604c40d7807d136a3dcc7b88f750dae28ac0b48baa80ff08ec0af81b7036a04ac09881af0ada158c2ae80090f221c9c03e878100fe07345bb81ab0bce130c28d94e50bae53f42e180a10922241401794fa8357352400487910e4e1e040e6828100fa266c0f78031000e27b440b81ad211e43241a68ff280ff1c9c3c085e70f520a04af78d410e960d0c03f80d5098e130c56881aa80ff00240df8d3d03562f2c03f851a83571ea44519215118e12c40c981aa8477057c0db81b5025606bc2b6855d00121e44393807d09aa1e2414b878104760c2c15585d70f520a042b488a3242a231a11dc4d500121ac406a839f0476548a155c27309aa06d40d780090616175c46384a30142439214bc4d500121e442de876d253a132c13987ff061508ee03f922282bf00243c883c702be4d4411d89b482bf00243c8815f0f5209cc0ba87270bce14842ea858516ea0a5c1e3961923d2580c155871b0f0216f461084391272548425192028557161432591a0852f175446083da847700243c8807d06f208ec5138327052e0f649a989d6852f00245138ba50af2042c41092cd2972300c9568c26847700243c898db00121e440af807d06f2071411d8963064e4c1c4e9423b92c606049d992ec83030c9c4ce8355134d05a61938b3b06aa2c220afc1cd02a245ea076c77106cd033e362955280fb060405c800902be01f4067879114fe1c9c0768a790b8e05a40ea9409248228e411d946b0bd61384534934714e508ee14d80b9148e002453c837910d62194413888f1ec60e3448c81cd02f650dc9a586ab14da239cc744169817225d20a5c7a904e503b608180b900120de453c80ed14d2052cc109060829702e40048a790b8e15d43938379148e25d40419347029629cc1a084e1147251ac14d886110d621943318827111e14bc7b18409071a24642329437039a140c35588e70dd903b653c85c70e4e17ac430886b0cc6209ca61871720c248c45238a3905361bbc7b186ab071a2b4c48c40cf8172057c294807d0b2600243c180cf02d2040c0c9818d021a04443c28a7914d24e3c536850932da505462a8c450b6e16c40768bc92fba44ca0b4c0b90f0a02e4004837903aa50249208163150229e45348a39148e29b42ba85c7072e1c8c2718a8729f20f5443541638bae4d2c2df817b3005033e3c180b900fa033c3c281d51131033e3c180b900fa1e140c694f280fb058c2c980cf22e601f20b1c0092571052e0ea814a82bf02e40af8a772c76044c2ea873f02d225d20afc593019e0e7203ed98d024a4d6c0e185e70b2600243d4827301a60e2c06c80df188a3b140b194fd0e7614540af807d2075052e041942b25e623bc0a594f50e9e48420c0c9b504762dac00487910d1619cc52f8b6306f2075444c8181281249045a58b5f15462bc418e83a102421c8c4058b1702f64d2c5a885ed271e2a1c98199e8847700245b18783024e26d411d84e109d22d649a38b4a84771a2c4da81d524822bc4a048aa3063a06045af867314be00245b1837928d6217c8e1880910260a5c58b839b055661441a882ef016e08ec0ff98ea852f26d40ea818116be00245b1946b10ca223c345940915461e0c0938727039a05ec14b934b16a25d7cb2e468b8d161e0c09389b500122d8c0898b5f022204340c68103107e2d449c78b4b01060f9a41fc18d2a0e00245b1811316be171c088810d031a040c5a585eb10c2198ca618717242205541f3468b8012044c5af81030ce62dac52f8b6328fe1f1c578871720c119ce2c980cf13690d562be83548bbf254c345421184220fda016c2e132b249f441f802d0ce6214c131965511a63f5c66e82270bbd214e6ca853d1b92371464485df807e177c9b0467384d22332016d95910a619cc6428e1b1c1a325c6d1802d17a1214e5dc8dca8f5742148aa913f1cd6352c17d915c8e171c2c48787ab2b123052425c8db11da221c134848b138e2e3a40acb15102a2da233cc08132a9097612e885310960b3c33c4ad59efa0b3c79949919e56264473b4ac3ab123db206bc35d01ad2a6e250962d0dfd1eb601f87ad040d285689f8ed9059e42aa506c9a101721276ad88a2e866712742cc8332940b0264a3b80aa93e700ac05587b723f62b3a4f0c63109161a244a9d1ef000524de78b8f451e0655dc6c0430793e60c9450640fd81fa348c1839189276112962eb97cd094924ce05c89e892430ca41928a1290f70de41948325140a2854a8e89e490ef0494bda441181321042415c099239e2f1a262c6d30bc613142e1480787a226d2183c3071a451f3e01280271ad91d6e0158631091647c22f9c02301550fb646c83e304d20fb4a03454d80ba313c12e875a87c70f8c2a64489a5fa24da209cdbf2e12411c753903d2086104624587ce82b300d40d4874502b20462031c6290dca191401f802708922b0c43a887710f61c2441687b32b4610442098063023e12249dc451f905617cc71182671c020174cac8e27100e147c70881fd0c2a60dc70f8de3059237c493e823315aa326a415c26904ca096c888902300ba4584415803524422032415c26904ca) (q (ReplayFast.packedGroup 6 0x2b4c016893d04e500b606083bd15a61b444178059005a06f415b844f08c900b60e680c100120ef456986d1105e017401681510502129496a8518837b073402e80c1077a2b4c0da802d02a209ec54641b580b226c20b1c783018103f60f380e7051d033e759985501fa0f92060c1630182033c3d4805d1fb200b41ae83ec82c74b3c06040cf80b226c4004874300fa1cfc06087a90f22016406781e7031a06448f4882f1fb26554016977906ba212c0af86ff01ce13f4be88163052a06d40de82cf176208b45fc41bd82c631bc16987ab055a31ea0dacc4d04d22f620b1cc4317e60b3c615415f8dee612a095c27901dd033e060995500fa00243c8805901821ea439f88170e76033c40792d5259e057c13c853d325e09a47bc822d1991033e1da8009105e3f64caa92cf02be12e4c97835d052a1e7a060cae304e600243c886d500b201f40e68163031206340c881b5105e09b4b019779019e1bdc09580c1037a06fc16c826d105e36b46f58dbf1bce08b40f18c69191906fe6b981cf1bd906f613981bd037e026412e848512be2e3c86e8edd02160c1a12eced921a6073e163887a818300243c886d5025609cc02c807d0e7e205c0e7825d037a02641518a1518d60302151c48512be2e3c76e852b22a9097613986d504ba078c3ea8be301830bdc17c80c1051509766e28d6d1c16383c16782211bb20be46ce41e38cd2120c31881e3171e1a248b7894b11061e9c43191e30ff64b3447c82a324d624ca0e7c273037e36dc6dc8db112f2120c5c741bf84e606f480e91b3202106f624385de825709cc03e892102561cfc40b81bd039e06fc80c8e9b202e24bc80641cf9ade384c70b8dc7059e08846ed82f91b3d06fe04c8641178e2b2476b41bda29a41cc8a28edb04420b3c7e182f9215d04ae6f490d9219e19047f940cf80fa01640b1818d001206d4417826d039a1e4413980cf0daa1bfc07380e90a1e24841478291079226cc18281bd02561cf431e981b061104ae2098e93025e08b409541bd977a30ba0dac07d00b2058c0c681cd00121e441398379107628340da99910e361c642ed86ff154613540e741b5947202e44f88a9d036a08420b1c0090f2201f41eb825d02c653340c58193039a09cc36a882f04da2a9c01a977903f6184cb76847d0b862f3c6068bfd0c8230220b1c25d00fa00243c881cd04e6058c417826d037a06fc14b82d9864a06d214bc2971e2d06fe02c807d06f220ec5068aa3076622fc4fb41bd84da20bc48480090f2201f41eb827306321cfc40b873b0e860b640df80c9037a143c37b80e5074664b429e828d325e0bfc2b8843f0c2207ec01082ef1dd2087c65c42ef813202ac3db91fb2b422f1c7c041bd8192073413980f30dfe00c4542828703f6110431381bc837f01641bc883b15822a8c8be8a38837b2a340de8d7d1b1608846bc41bd905e06f441781bf23663bca0dfc221037d0b6607886f70e59097612e882f2c05097600485850baa1e440878117111a0b64bb98b5a805b3f6403e854d2b1e097401688168557084450942979e823d0c6c08f032c3e3cf211dd8e71e4d084608580b914020d6a0dfc2731e4624944178d7d1dfe20ac78e41bd957a3da20dbc8e914f906becac80fb099200d449141ad8fb613bc49941698afa5e720afd58f005a097203fc7a90776537c571405980b201f403f81c527a24e1c11b834280ff01fc3c18ae28183479c37f86b90e2620bc54d405980fa05d402c80c1241e258a060c0c10f5209cc02c807f02be161494d87190e5666fc09881750bce4f541e093550e6a03642ed818d02d21bfa0afc05902ea057c0d6920f0bf506b602c92a100b24f5c06087a904e601643958131035a06340d78311062a61b413c9789253631944e9810b0cb6359c763882b1d8506be0af81ad06f20e343e6928113a5030602c813102ea179c0e69269076e06440c681ae80b3057c02c8b6b00fa016450980c112ca4b7a060c00916c62bc4a2c8b5e80b306b40af807f00fa016406081bd036e28920dec00914520de4940838d29be258a060c009175a2c2c06094591751030606089de80b306f400481bf07064cec02c41bf86f24ed402c80c1038a2c0ca40990b15c906f60048379144e280c1cb9281036e288a0d6c07d035a0bb20dbc0c112c506b61e081ac836b284c1948aa2835f462c395998f0a664a6c2aa854d247a3f6431c8210835b04c40af81aba6a22b8a0b4cb752c06130435a415f8f0601fa097cd011a360b3c656412ba1ba37ac32090d080ff00243c8878900fd028663480ea80ff01fc00487910e4e179c03e837902ea02843d482730256064405d812f09aa057c2ae85630ada06c414b85c302d24be425084750d4a27d441a841b11ca2c6c4e98a170216667c4ce416989aa0c2c1cf88c308c200cc92b412f825e00243c8807f01421ea40ba807d078e61b45bb81ab05ba05a20d5c73f03e208cc1368aaa82d315741e38727095e086c13980090e9607bc13690e505220a2cc009113046a14649d1943d000e395486b8f7b2f52433a097c0090f2201fc05d812b032202843d4872700fa205c1e3986d0aba04bc3a583c702d23d5c9934169ab9e09b4145412b80121e4403f83c7037903565158bab30162d9a050c1cd077e0544a7b407f80121e443c4815f036e06bc004879100fa01fc2de929d04e6) (ReplayFast.packedGroup 6 0x2c43d4805d02f606d406b99330cce0522058c1ad018200b410d827304da02c40db81bd326e074416a8f411e861b946c081e31e0507467be8f830dca07420dece811ce63a0c73d8d5d1ce239dc37281bc83a33c9c7c18f111e8e363c7b281bd81320f44a4f8bc6836f03040d680b1036a09b401681ef04e6086c0db81d105aa3c5c6c08f411e863c0c04c862b0dca083c0de8fd11e7d083e3af877310363d120e8c1b7018206b405881b504da00b40f7827304363a047398e831aba39c431586e501323f4473f81bd0ebe1dcc40d8e84837b00b402c807d00121e4453595490dee1cac8eb82092b920a3c072808a836f03040d680b1036a09b401681ef03e209cc02c8f271efa3e0c7888d8f0dca02640db8a6b0e56475ccc8842b0c823db20dbc75f0ee6206c7c341b5932206d474382c71e6d06d616482d51ce902c60d680c1005a016403e80090e7a1cdc0e681b70f2202c4c2a83c9002e39ec79d82c71e5d02c636a890903e2606c38b826d03de09cc10d80092a92082402b8d0917ba552c0cb97890b8a0d7c0de93632bca02c40da811b2f36030c1c593bf09aa1104330885b0ff60a7c05c8933064e45a453a41b7818201640169653039a07c413981ad00fa1e0c0db99d50e1e66d20dbd855037a06dc7408f41058e3cca0dece731e2a3c5a0dbd855036e04d43728f35058e3a0a0dbcf430dca151a0d6c73f035a09b401681ef03e209cc11b8233063203040de81d1088206dc107951b0dca094c11d8ef284a71b9411d8f091b0e3314567920b10d908ee2248c830c8232e2107cf211e1a362c7b4809913e507460d6826d005a08dc119821b03a23c847868d8b1dee331c56795db18cd07460d6826d005a08dc119862903a232ec65c8929196d074631481ad04da00b4119821b03a23bac7748d790dca078e04c957083a300b410d886d0c8a197a0dec1ef03e236347bc8ef919920fd4ae38441036f150421541ad805a08dc11980c10f52656402e817b0292035c12981b7035a18e49a586a6836f06dc7408e6f194e562473e41b795aa06dc1678efb1586332a0dbccbd1dda562479841ad9e6a3a0c1678f82829364cc0cb85d71022203cc9d40c1805a01f4ac080350182035ca5a9933039a4a943f48711025f161492840c180fa2a9cac08103005a016400480c10a6e04bc2ce823902921794cea957d035a1cf439b8d090ae206dc2a5877322261b449ff828b299a021407041b7975628ac09a8b09036e1c7c77741ad8f060526060859d025e14dc2649581005a086c02c807d00121e4436a873702923bbc7a08f431e0619143148669270644b20a4c4c9039a167429b9581035a0f240a441ad8daa08e431e84c9006a086c10795e5107202c42b68119012a14e438c898d051e4f2c73283f72756199422081b50cc206b443a8f2305ca3bfa0dacf0d1ef2362c3208f68835b198443a870923f609047808ee90c8a2fba0a4d363035904be01682350466030429b9581043601f409782850506152c07582dd126d04be016820d0416082406084c90a6e18f401a958100b2002409781490e1a3084b90875d0f22005c29c86650daa36147b089e11eb505260608537005a064c0c582350466132403e8aa72b02086c0a48d811e823d0c6008cbf1e06616c78b888b00461b942e1949d08fe0bbc3578e30829300b4104807d05d904be0c18a6081835604016812f046608d411d81b5018209b43d4827904d20d644e280eb100e3612060c02d025e5604c9981f1037a00b411980590412083406081d10292005ccd78c213031074601682090466086c02c807d07920a1449b8783026906f6ac09933039905267978f6505923cea097d581005a016403e812f0f5265640a497872c4e4d0ca6881bd039f08ec0da8269138a35fc1648d8e837b01f49a180090f225604c9987a904a20d941ac819302f66564553802d00b20c6439d8743046e06f414986ff02c6038428483f52fa202943858913176506f6004879102be2b8a0a4d581025e64cc3d4825106b2656401a802d00b201f41bc89710f06589c5698281037a0c6411b80eb03a2274c4da9307017205220dec1b5035a27120dacf351f060b247a1412f820600b40f8826d2b020304097821b00b21e0c0de81b50dee176ca138759002e0f247af8d851eba3d843148fd0837b0cdc8fc41b584da0a3402c89ae82c7178cce5412f80b201f40048791175628accd7828d071a0f0c09a81b68183002436a854b335e1e42016c0c1005a4b3c0e640c180b2030409787830a8d04be01687a904e60634060854b025e444c4179626825f01f402c812f124226c2097c059136201f402c81ce805b030402c807d001220bc0da802d0f5209cc13681630e4e580c2a381bd0ee61b440978319039f073c004837914be629c41292a914ee45bc53c41cf8172284c1088b5e825f20bcb0185470f5209cc09781cf2f121d2c2c784a7050e2484209829b14be284c155811d0a2d073e2a387a904da09cc41780092da20c4495b874b03f631a401094f512423dec289847f039e410c86e822d1a31073e0e798f51fea1b947e741cf9b7e1b946f5412f84da09cc417800913da2afc7bd829703ce039c074828b2b9e014c00594fb2d5e144c46c83e31d2604bc23f81bf804663d20dec54b0246079c0738291078665cc55f8eb2805b03043c180c1077a))) (q (ReplayFast.packedGroup 6 0x11411b809d0e4e0044392802d2e421d1a022c02f014202740448091120601145e287270021035601681150e4e53bc0508233026a0354139809d005a00248e8816f83ce163206ac1f103de42e435d802d0b0a1c9c3a2838d0ebe086c139809d00120de48e8911302de2cd406a9525086a45fa09ac11503e200b43644115813a004601680a1108607340088115057a0f248918135068609b42ea8585005a54bc0d5859d32e22b320d5c5d50b0a54bccc887a309da543c39c85e70baa06c45ba823307420a3a09ac011022a07341e485e7224600b442182bd0baa1614139874d0e8e4edc2b787290e361f9c450824b2a5e4c9c0608acd2a1e1e8c0d9847b003d04562c2802d022900462c2802d00220456395874503560452008c02d04e600448959129026a1b948314135839a02840048379077e2eac09a8a2b161220549da8355167900460e6801700220f541eb97af133d0f5e57883d5802e00444da8397071e26a208ac3bf039a16140508273005a00241bc83d507ae086c08a8017225644a483186290dca381c7e880d487af17540168843264d0f560e685d50b0a00b442183c90e561d3419b9326877f00b442182731b4209cc01686fd0baa16143a288893322062c0f88600874315941d043a39b3622ec71b43a18c9622821ced865210e1b5c3729088835704c41e081aa871708cc11b858c870719bccd786d286df413cc46905486cf16f4a19433f8bd21e3a18ed25303b107ce3c5858b24a6002445b995903e64b3c7ec82030e8e1d1439583430c060c264e789d283e71e2c2c588b706220d0418e83090c721c1427c86fd0b9e07cc3a2856f200a08cc3eb995912621414929800919a20a0413f805511360cfc08189d306b6147c20f435b86fe2d645a8899716950d461bf8b5e867f494c00489b686131e2c2c588b7063a1d14cac80091626468c184832f0cea250c4e9432f9702334218ec8b70a0a002430784c9070218f4353800d19a2265412a4311912618f43a343098f16141400485110fae03bc18496f119a10c2631c861d0d4d0c1e0ca888503350c1638796c730a90bfe2c5889285df1434283842885cb147c49f42a3a1c243a4cee8e5920920bec68e41f78b0a25420a9c02d1f090286016931502a60a8c050962b1a8102860a9863d054607dc0e680a081c316b438693268143054c15180a105ca1ce419c833f0b265abc006800b0c7a07dc139826d18d25e844178319005a4c34054981b0c361c3410c82ef029a06240c8917101c21bf4382929321260bde1e4971e81c300340058273105e00b400482f727de253497c844101c21a8c97689b485ef00b4004899b09420e7c57542ef8e2e00b47c28f7f1ede2bbc7948ccd00c63bf2050c0a102a60a8c31e81f703990bb66d382d9065d02862c982ef24f60b9419f83390546054c39c81d52ca6028400b82ed005a31a48948d3520c608b44d840a1805a1dec3bc828901410bbe0a9859d05c90bb61e4859d24f50b961728593005a24ac17842e582a60a8c634415382a600b419f874685b3388c3728e1e85a7408c372901e856f4504372913c855b00b42c6417d805a20320a9c02d30760a8c2c98153039a4b3c155927d261a26b4393942503aa1d520a9c02d30760a8c155817d02a605540c9810d2de605643088727080a005c1e4875501d65e64c2c89b082fb00b42c98745005a60ec1518abf0e4e05f400b83c9055905f62c9998d0f464c3406c80d302f90ab6016912f214a0b3c76a42a3805a0d043a382ad005a0d04909802d0fae0ab41a08593248600b404e81cd0b424c5439383c905450ab61a08593005a0ab4495941a855b0d04089802d0b260ab42d08748855b1c94b9082ac85470d042c9802d055a18f4151811311250a8e016859317164d6c15142ad86820aae0168746854700b402e809d0546172c00b42a3805a493214bcb5916a22d8c45c8b4a84c3054c178425f84be34bc88b8449223d097e12f8d2d0896446212fc4471a6109765098a5f15e22d8c8c08b6a84a708dc977423b91f62f82108d05704d237fa107c265192d078e133826b1911073e07598ac837b073c0de41d1a0a6441c36f910c837b5fcc0de9084839f5fcc1338259204106f61308fda836f3f5412f8dc6836b2d94bb697948183082c0604149813a00b458f802d013a033c0f680d78bae066ca94817907c1033e0678f531e4609946c640cf819e09ac94240cf9e3209a46c140c1ab9208e2058ce4b1c8614ac714408da2de275a02cc6e30dd2414a016c02d013a0fbc02c836f07e20174c9980d7039d01f685986fe80b31e34016c059011a297c046807d016200b406780c106b6085c0a483b314262d7c08584ef158d052605880cf039a064455840cf811a00245b187a904e6023403e80590162063400481e7005a033c3c885cd2a9203a40f886ff0bb605240d6c7193321033e046807d005a033c0a4ca1316be084408585c7063213bcbe48a0e819f1e0c3d48273011a02c40c699910e7e444c0678b6681831f640e6408d817201f402c80b1001200b41bc8a7913d202340e681510f062a049da87d9148d023605c805900fa27a4193800914f202c40f3802d06f21ea452b827306aa291c19b872b018229f43c18a81184a5e9c2e48a77011a1c5c09740c181720c9c0048a7914ae0d545238f7b01d24dba058c0c1035a) (q (ReplayFast.packedGroup 6 0x33ac65a8c9b1a9a00a4c7a847f03465a549fd4049831a064c1398089005a05f410d882f035a087c7ee8dd10092421a0bec0b3032206340c9817c835b09cc044802d1f263f2c7478da708223efa0bec2730e2e022401681ad23d611fc0be8f931f4a3f2c6d38fc70c5e19a40e086e52eed05f6170817d007e0b841398089005a07320d6c2e104e6022401681ad007e05f40e6cfdd05a648a20bec03f04e600b40be87df143620040df81c11c46247470f41c1813217ca0dfcdd12b52421a0bec03f040102ce0c980090142086c0f781f1046603540594151900605f419d82c301322b3c3f791ed0be600240168cb5059e3442059c18d04e60024044802d016633ac65a8c9b1a9a00a40df98f527f6068a059c18d035a09cc044802d0166408c7518fdd05a6407c31780250cee12ac220842b202502ce0c681ad007e09cc01680b31c46387c6e882d90c5e652a059c18d035a00fc139802d004602640a8847f037e02cc8ab87bb0c8a565a0a8c2730e2e00b49fd815107f106fe23f98f4835b09cc0048089005a3e4c7d28cdb1f963a3c6d38fc70c5e19a43728025013202ac0a887bf27f61e9c90b419380fe1ea20aac833203d05461398717001200b40a8863302aa326c6d38e1f05b212aa0aac273001200b404c802b01561eec3d882ad1a9a455c7e5844918cd054669c8e112282008c56780990f7901fe0e6807f2b02065a03fc07f039a02240168ea32cc23ada03fc1cd00ba01fa05ec009005a34741638d1080ff064c0e68103017a0d8401681510c720d5c5aa838500fd05460e68089005a247c0c9802d039a022431c8103017a0d841ab8b552a763f64cac8be9122a05ec004819102a248f4353847f0f8247cc15a874704663a843b48155296d064e0cb81cc82ab040c0e685d502aa65642a141558baa040c0e681ad0a6502f6044802d032501260b281be801301240048089005a36ec6f880311ba202f470f82731c460b640aa8da7046a5abc3a341558c5219a411586450bee44b2024c155001200b411b81c1006249f40d588f50c2a0cec02481cd32ba55fa0aac1550383027419e995482ab16740aa802d046e0d0c3958ac5002a0562008c01106a50286050834281731a3c9064009805a00c405e8273001207ecb57882f0c4e02e404c8263057a19a413681c1044a253a15ec09922ae45044af914f044b03a411242ad89160702136c02d0eb641ba131c00900625abc05e809d0142304c02441c18cd209cc01680030f7e1e9c34481c1056d08967948f851efe3dbc33486e50659070601686690dca1a348ad40b9806202f41398089005a407c8118fdd01721b942ef4009806202f41398089005a086c11b82350382002480f90231fba3e4c3728629055e38f40218f1301c6063475182d5058e40947f58263044a3f4480d42638e1e0634054422588ba02849e340b9811200b401880bd04e6408c23f84870916406caba9012801308dc0e08235043600c405e8273005a02e400490811f4a421c3228669055a18a41318872817b2a240cb40098daa08d401680b91f4a42043228099043600241399087026a18a405e86e31c9a41e407284c329ca146c23f844108ba27ac83740b9846e070410d802d04b6027413982bd044a04d405c826d0dca1ba48a7829d0fe621f473680e5136909b612d8273013200b48ab86692add02e612d8273013200b405c83d1063609b48ab8acf0fda1fbc3f091ed04020004055426d8dca191489591c5051239b2112c2bd04b609cc04c82370382086c016800906b2455c15786451cda0d8c12095a10c0e457c112847f06ba253c07284c30a2a110432e887510b61c243fd826c86c71fb48fd87e10fe609b68fe831b053d0896112829f04da1fda112c31b15b208921aec273013a00b4004847f240655d404280870e0a453c5158327112d0d6615e825b046e070411a821b005a0ab456787ed0fe247ec3f087a70fe60a7c18d91fd0c0a098cab442bd84b609cc04c8237038208d40168fc71f961b943148669055a4724131c66904c611fc24392032aea11048a48fc5048641e2156c02d046a1904837913d1f7e18a456787ed04db21e411241c1811200b48248ffb04b609cc87390e10dca0704417864121a9070687386290dca19a410d82351f5a19141218777088211fc9019658837700b4b478d76835708dc8fb4197811200b428f9087083237420c9c8030676096c161418b826245b209ac39d22b2455c36d9080822b00ac43891e501550226136805d022a02243d44115805a01743a38385067a1652044c02d01120d741b29427039a0454cbd81cd06c60d6401681bb0382296c0a8408981420d741b29427039a0454044815132b200240f3977903220634b138363005a1c1442584fd014a5f447d585670e89045601686750c723f643509005008902261ac81cd005a1f5c1ae9917014202243a38049068612e40a74089805a1f5c3a38233055901162ed91a32a4a0fda008c011022900de08c9247006e53ea008c02d031a00443a382730715004608a819303160044042804480230044307802d0b1e022208ac58f013a5e840244089811216743a640898ad6468c31d94fa8093028401688588023027401680112c9e16749134045832e028404e802d18220114bb380110e4e0122022c02d032e163c022874d0b3a1d12022c02d1822) (ReplayFast.packedGroup 6 0x613c2f88aa10f5e057c43183d1038a07544168a5d259a28dc51590f9119e080c47f910e83ef002407081d0837f002407081d10012414c0df9107045a08ac69390c5139a23f20dfc00919a209dc87880e120a60354b8181bf039a349c0f4c22d220d07360048190837f002466880e1221a414c06a8e5d00fa440407884ad03b62d5c14a824711d62cb41c88a7083772c24225812a832f002422080e103a2441c829807d010a08cc1048d27218a2c24095d97f0cc20c8c5e140e1801204ac0708fb682bf1ebc50d88ba825700240958cd082ab0624150412b80123d4c00491070256349c82980d51cba1e4c38487f3044203a48808dfb0cda1ba41508af921f218fc12990c507a209fc878412b8012414c06a8e5d0f261f8c3d987df143608846fd8023012e613cbb5844121f2480c056c47f01590356004812b01a903fe10f803f0ca10356004815f01c6349c6fd802319a2440482980d521f2111c07f40d58012057c0718d271bf6008c668905301aa110407f40d5801233440aa800902be3344901847f1bf6038c693910120a603543708023043e65640d640ff84f20a047db910d043e03fa0aac2812219054e0048353032901f60aa800900fa43e40cb8d272222441c37b9053221a0bec72e812b81ce3d4a03ec19700fa054c004812b19a1054e0a9850f2405065e0048155032303a47a941558dfe0024070807d80123edc0c88d2700fa43e48839053044219140aa86d514ba55b40cb407d80123edc00491070322349c82981bb1cba038c072807d19a106ee31686d5138506b605782a1000a5d743fb41918012055436a9107095620bc87c415f80123d4a0aac0090daa06440d68d27220e055411981891f6d055600481ad1a4e33448298153047209e472e80ef0a1e4444901815f02a906b60048dfb02a60214901910721f200247a980e301d2397457c91008323002482986d50322349c11a8fb7220e0abc0cbce5d01c63d4a0c8c00903e207bc829821b02a61b540c882a70fee21e4883817d0cc1064e004821b0466441c7db817d18cd06460048dfb03e207bc0a98191218a08cc8838fb702fa571a0c8c00903e2086c36a8327220e05f4cbf418d850e39720c4c009220e12accac90f882fb00242208449085243e20aad0f905f644320a9c00902a6235c97880390c7e07ec2eb945323ea0554042806b1c8a1e5a0aac00908fe054c6fd80030f761ec446b80390c7e07ec10d8cd10a124404693948d04f2441c7db844b18cd054ecac9778829708741738ca281eb00c45da82350c2207e2070c27b19a1035613c8fb6817b09ec7db40b38012084488740a18dea5a0c28a408997222d042468b4e80ff298c4bf406780123d42031c20b17bd01764ba89a727822672024c3f3029100b600482e480534a2c8424025a56a274a008c02f03ed0026004809d0022002404e805d055500460cb833d1fb10026004818d005a36440c98025001206340248089005a3e2c7898011013219a43ad8f6e804b009403f814a804b00240c6815280130024044802d032609cc03380a1004a353481190871f96070410f803f0f761edc3f091fb182e0812012c0a100ce01240128193011200b405e882f005203840c9827300ce02840248025017a20bc01480b32d5e0084054870f01aa0c6410f806281ab02240f4802d1fba3adc0b2906f1f4a40dc04c91df080200fc07a92a6817b09cc18c8089005a086c05e8029004605547ee816501aa477a0aac089005a018c070cf931f8e3efc04c886e80c70224016817d2026018c80f402984e60024044802d19d632d40d1802931e902f60f780b30c7a0024044802d017a33ac65a8cff19b6351c33480290c521b94c7a824308fe169205ec089005a008c05e8fdd013202ac06ac02d01123f7413987b723f606fa05ec089005a02f40be901e817b02cc044802d0c521b9405e817d1f2502f601181ef001219dc22080d5283d0286033819304e6009418c8049001202240168c9b1b76388c6e88da70cd2087c16c8e1f0c52191403182430eee2a0c7084067809200940c980b304e602240168233105e028405482e105f20bf438380671b76388c6bb8e071bc619a41a680f505621e9411f4067804a08cc0508049032602cc10a82fd06060c0401680e117125abc010882f11ee18f4c0d82730012022403380bd050e61b43aa8af501de06440c4874121261314ba5992d185205f463c406784e60024044802d19d6019c6a640bd804a064c119882f04e6022401680bd20463f740aa901282a3112480f40bd813205f48af92050381019e0d198f4804b01fc3d4804900ce0092059c2730012022401680b280cf09cc0048089005a019c059d0251aa2389c0be916080cf01fc01680672f124f24c2a4067805a019c0598009005a02f465a40b384e602cc01687208167022401680b3058e05f475140b3811200b40be8fea804b064c0168df104e6439c76480091a3a00940448a051ff5012603f87a90092022401680b31ff60b5463e8ea281670124004802d0166347416a8cb5031a3332059c049016606340dd802d04e6054416a817d21cd05460be8ee6816709cc01680b280930024044802d032609cc0248ccd1e2602ce7c2817d1b2101260c982730e2e0224016818d0166012417c815082fb0264a3b81c0809306340c982730e2e0024044802d0092))))) (q (q (q (ReplayFast.packedGroup 6 0x4ae0048b1e81ff002401d40d582f2600205ec0090ecd014621e857100a2194a05ac227187502be00497d928a502b692980a7136a050c4ef407d80fa0024056822d10b902b6004807f043e3ed203fc0091a4901f60048f9924ce33c2032c6c30e010166004806500b21e2c888405980ca17a43c788e300120164883406580124444032804902be0274cac807d099206bc84c407d801201940af807d1d96580c012406580123d4c03e89b50012414c03280ad221a01f414c807f0d86276a03fc07d13ae00240329053052a01fc03e8087026e079c4ef93b508da2672043c963038625d203fc009015a443403f90f104fe334203fc00900fa06840f3905300ca02b488680af00fe021c4da83d1073243143618ad702b605744c49733133d02be03e8395136901fe0a289b505320e6459589dc80cb0024829807f038600240329107001201f40954087801201f48299107045a088406a80fe80ff0024032807d03ce414c06a910680cb00240579111015a443403e80b500fe440437b851900ca25ec4c1896712fe2614496885f32561b444c44065801201f4056910d222202bc03f9101017a397437b80b503ce14742208137010e349c03287af143622ec6fd407f80fa02d40f380af09aa01fc1cf8c3912ba0c2a03fc00900fa02d40f380af015a4434883813900fe07bcc94965b21f2274c4d58445236625bc4dc89bd297a2ffc31b89ba8273002488386d500fa079c09b8441027205f40aa898282fb0024220813700fa560c0aac08732fe349a09cc1e72e82261a05ac1c3016902f637b94e4816b002403e80bd016a3edc66890531bf60684056910d220e04e41408e5c8273025c020987d0f2502f60048d2700fa258c0579111017a3b2c35981390baa43144e993fb21f214ac39f910e817b00246fd8d27004602b488680bd0f7622ec0558e5d01320a0480140bd815e002401a81031bf601f44b18cd1220e00243d887e11a4e02b4886807d02aa25ec4c1897f0b9215f42f78863259a52e410380bc82ab002469380ad221a07c40be8193309e063411c40d5801208b411580d51a4d04ae116822101ff349c05a8fb6815f00248298009220e00240578e5d001202b4930910c815f002423f80ad221a37ec66880030f761f843c980bc815b002405780ad20a502be07f86ab0dfd02b600480ff22021b8405780ad00fa261411a82330412349c86281bb220d02be00480af01fe44047db90530dc204ac0c48d2682970024668412b80123edc0e6905301fe440437080af006208dc88390c5025643c40a581911cb9052e004827d19a104ae1e8814a815f002409580af1f6d04ae0048dfb01fe440405690530dc20a843fb87f50fc2286caca8001000a02aa057c009037e00246fd80ff220202b4355807d1cba025c2568d171f6e02bc69390530dc20a84ba38a94815f00c411a80ae81ff00248298155218a02b40cb807d039e25ec1e890f119a203fc13b8fb681ff00248298155218a02b40cb807d039e25ec0e891070256349c6fd8023007e12ac07f90f90646297491441d1801204ac6938dfb004633448298155218a02b40cb807d039e25ec1e890f1053209dc13e8fb71cba5e94b988cb0839f065c03e89b50012414c0aa90c507a243c40958239001225120aac0090256349c82980ad0d56073411981d11f6e5e9438487f302a90736056807d130d06fe13c8cd0832f00248299111009243140af809d079604ac69380ad0d5601f44b181391d961324887819703a20a920cbc00920a61fdc43c8c1b220d057e00481d702924442095c00919a2002405681971bf607347db8647037e057c72e9599012e1f7c50d812a82bf002403e804302bd0736004803120a602b4355807d046a464c220845d220e074487c862d2b3e216c25a41bf8012065c6fd81bf0fbe286c0e68e5d012e04aa0e6c009032e06fc38487f320a6431405686ab04fa43c41e881d1053d06fe00490530c8e431405695a72b3a43c413e8e5c832f00240189053220e190ccaa8237046a43147db81911cba065c8878c1b10ea1c24ad39992832f00c41c0419180121e4c3f2885b18360e04887412b801202ac001802b08fe55d487c40e1a41a1fbc8f688ba815b002482980ad218a08ac88340ad801202b472e905301c2349c09586ab00fa441c0e882af1f6e011c0afc8311ea504ae10d995481c300240f49052815b00248298cd104f202b47db40d582b6431205fc34523c102be304898080fb002482980af1f6e01f4056c221220d01f600480d51cba010482980e1221a56743ef87e314361ecc3e1812b0dc244040c880091a4e440406a8e5d00fa37ec07580970046613c46a80bf088212a405685128257002406a8e5d01c24434ace87e30f8601046fd8097017e12b4880812b0322349a095c00920a6035472e80e1221a191c0c4956c815f002406a8e5d20a601f46fd8097037e07dc0af812b1552441c0578d2711fa07547a940af8012008c22490f92406297423f80ae825700240df81f719a209dc87880d51cba414c070910d00fa317c6308233046a082486291071a4e03bc58482fb09aa0bac174812b21f2113422180390c7e0bbc42a97bb1755057e00481bf03ee334413b8197001203540709703088243c46688dfb1cba414c886807d156612b488085030a1a073455680a5039e2eac69385c903b6) (q (ReplayFast.packedGroup 6 0x2bda032c783018e00ec2c785930b0a1e0c05380652fda02240508d3b0076284c5b18b5f16b2042c9c784dd16a214240e640a1807626d2044c03b169501963c180890142173c34d80648b9f00ec04480a10bea163c053896b0b9d022601d80a70b0a163c69d87970bbe1a6434985eb0dea02242e745eb80761e0c35b85930ab257dc43f88ad249226ca050c58f0ab21e0c39380a70bbe1a6434d96f50dea1a4c35b8c21115a16f414180a08bbf1e0ca6d45cf8076163c2c293fb0f06073489b83ab0b96102c5a845cb80762d7a2d0c03b2252447469a844907550cbe8dd832f234516760bd85d50339110e1238442816b341484f90a11bae3e9c851848b0169165601d9629098e005a2c6c249071515be01d89ec8ad30e6413883dc8ac700ec1a1454d84d209ac2879203019e064607480e7083d06360c8818d00b1073e1bd8325039d151e4ce88dd13bd121608180db06fe06541df8805090a07542a191d30b8a151c51189e9144e15d4513840d0752219a2a3c10323a617142428805077e042c5d28a770afa10341d48ba928fa2c0a2a1c37b1666042c20140db86fe17548e98543033e100c06d882f2bfd150e1bf85d523a615061bd89a681b70dfc2ea91d306f606740ba8a5702ee05e40b68195100a3b9459b857d2bfe1614cc887190c7607bc00f85410fba4e441278b27165e039c06d88c510be2b9448c945a8a830dec59b837f02da0e9c90192f11676234442f91c308264ca41fb8b4d272d14ee01d8aa2816b00fc05a4537a0be33cc224905a82e700ec0b98b1688a3004c00694cd06e903de2df819c806f03dc01b41738076284c5b18a5f02e61142299c5ad0b82066a28ec10303290dbe2f682d7271d06ee0dd830b055a1474497400980120dba295c00916d9147e00491be81af002406b451d80122912067c009019d0cbe004832e860f0024183451b8012256a28cc0091e91107e004841e8a2f00244ab41b5801206d2289c0091921144600490088a0b00244ec43fb80120fea27cc009236913be00487c4899700244ca44c780124822262c00912ed13060048bda897b00244e6437180120dc225cc0090f6912d60048bf680eb002403a44b180122432038c00900e112be0049586895b00244e441df8012077a252c00914a9127600492da81f3002407c448d8012598a243c0091a05121600488b483c300240f0448380122d82240c0090d650cc60048330833f00240cf447b8012420a236c0090fa50b1600482c488bb0024478444f80125b6a0c2c0090309113600492fe8887002453d443f80122ba221cc009097908be004822e88530024240441b801246e220cc009299d104e00492d688230024a9444058012586a1fac0091cf10fce0048f2c87e30024c2e43ef80123eba00dc00900350fb600488b287d70024c9e43e5801263ea1f1c00931f90f6e00497f687af002495f43d580124af21e5c00924310efe004970087430024a29439f8012262a1cec0092e850e2e0048b24870b00249704381801243021bec0090f950de60048d5686ef00248ea437580122f9a1b9c0090c490db6004889486cb00246cc4363801237e21b0c00918b90d760048c5a86b300247da4357801243ba1a9c0091be50d360048c58867b00246fa433b8012396a196c009217d0c7e00490ea8617002487e430980123482181c0091ff90c06004904c85df00247a642eb801243da174c0091f610b9600490f485bf002462b42d9801243ea16ac00922050b4e0049054859f002469442c780124422161c0091bf90b060048f54857b002482542b5801243b2158c0091d810ab60048ecc855700247a542a780122efa152c0091781066e004819a833b00240ce41958012065214fc00906e509ce0048d1e84db002487f42638012414212bc00921850956004904e84a700247d94243801237da11fc009191d08ae0048cd2844b002478c421d80123302108c0091e71081e0048dc0840700246784201801235520fec00906e907e6004836c83ef002480041f580123fb20f6c00919c107a60048e5283b7002471941d7801237920e8c0091a25073e00490bc839b002488241c78012442a0dfc0091f7106f60048d2a8377002488a41af801242720bec0091eb1057e004905882930024879409d95da3ada024c26504d2016201dc009013a00ec0bd817d05ca01240a481d702be076c0d7818f03764b3c9b18009013a0124a678963063e26720ddcb130c2a4b3c01a916301f60464b428388835f00240bd9959033a25a42ea9789061105f6004809d03da4594a2940b380125eca01dc0b3007605240ed89a70f0e05240af8049013a076c004837d0342277ca8e805d05524d8c12b403b801200ec004809d06fa095c19e9983134d02ce00481bb0166071c5fb89488167002404e8a5706fa016407f804902fa02cc0fe83810c2a48940de96eb035e0b54ac741bb801207b42eb81bb2a6a295a0ddc009013a0df40dd803b0292076c4ba41bb80124c5c0f641af8012314c7f6419783c633ea0c9c00900b21a140c486e505bd064600481910a7637da0c8c26b06ed063683982651c2906260048df904d22d82059c17d07020024a6780b303ea0b241348dd482fb0024006800f006a3344a6782550c3e0b04b6f82691cbd057e1f5814882bb0024b2b415593422a6424e414580123d3a09cc4390d9d) (ReplayFast.packedGroup 6 0x31e99b809103be55d40ca8c692c4e4d12038c03b260a156c4d640458d3200040d58c690e8d000600080450d7e01c419b83410dea60f407e916b108608dc07e869b0dea1b1435593fb08ca031a080c1c7061606f425581be818f170406381011446287451083ad143104061d9857d0bde217c4318841259a20a4c5f8b8e81fb1bd435c863932b2459428f86a680030004051da0f0159000603882370e0a011435c83370d8a0194000997b014607c42ed91a30e8a163c63280fd0a2a02bc8ec8c63254a509a07ec70507160f2cc5d828102b203aa051c03b000240140388233046e1c1402283410d8a6564b13851729f60dfc1a88a13021626d4284835a800300ec0388233046e011435f86b90c7a26340e5870d00022dbccac827f0a2e131c4aa4001829607bc022898d0e321c3435c86bf0c7a072c0388233046e1c141a083370436019436a82470502092413f80a30362143c2158000814705d44fa40018076537c2ca8149075614dc15087f70fea1f8450d80a301fa0004002803f008202ac63f40fd840a563430591271c0a278488c40a387463352045cbdd020101c602286bf0e8e01c404588230c7a0c4417f8593008a1afc3a380710116208c35c80650c7a0c44bc491a30aba163c632814b0e0a1b1413d823901461424bb380ae814703f428a408b8e8e2dbc3eb827b047101c602286bf0d721d1c03286f5131e48ac051983d0b36452c0e5874d0e1a1c6403884c90d4e319428f40718dea1b1434d803b0aba1aac0f7826f00e208e4b6e808b0bb23b940fe83c90516038c1cf8296811700ecbb3808b0902005406fc4b1058901c60f78285050e23f410582090c46226c07781b0808b1bf4022898f014601c40f9832f2645028e457898f0b2615dca0d88930e4a551c348920280e301143a388af00e217542c28389104501c637e8703008a1d1c4c788af0c9e0194c1a8b211126183c39285570aba028c06f80fd03de01c207ec4d501d23b94072819b0ec603f412384b081fb00ecaf28017079203f2038c03b0e06011437e898f0e8e193c457860f1126155c05180df0aba60d43868b2109aa019411c954904de082c03898bb002e0f2414880e701fb0e7c0b985ca81bf00ec97287470dfa60d43868b2101fa1c0c03281ef04de1454060808b00e255240d880df05ba0a8a0d8c03b002e0f241e240a381461a9a07ec98f0b1e224a022c6fd0e060cdc1a082ad008a1d042ac952500ca15542ab855d0b0a162c2c781b122d606cc2d694270b564b94b9d80fd254a06540ac98bb290e14520acc03b002e0f2453285a1029103f601d86fd0e060d0415680450e821564a9285550aae16142c581b122d606cc2d694270d32091c21e82b902b208cc07e8194836700ec37e870306820ab402285592a4a15542ab85850b1606c434c869325ca06cc0bd843d1fd2066c43484fd08f906ce37e8703066e0d0415680450b0a01942aa85570b161564a9281b104de00ec11981ef051a0a3c18381b3079106c60d880a38bae124c34b837308a212e40f280a2855b1c9439491bb0d2206c65dd80b2808b0d0419b87030dfa01943a29559055a179c0ba98a905924b94349864f087a6154b668045306a186c29881b10b8612ec2cf80df09a615b421d91ad031e1e8c0f7801e8b3f1c0c97286fd0d2606c425d86fd25ca09bc2f386d5046e08cc0f793fb051e232487281b3146a11046668efd1f123dbc4d28f7e8977034c1248846836316ac0d8847d88a211f20d8c5ab02ea179c25d85710362066a298c3410e8a1bf4aac82ad31520b2413796d8893b173cbb2443d8776091c4ea849c85931c0c26482c906e700ec28485d709010b2637e86a70cea02ca156c2ad0dfa1d140f98341066e1c0c032837302f60b2446f891130690b2601d850905910dce01d8017079225540a442ad83de1bf43a28341055a0114c1a861b2ab2582c1198372878b00ecc4c437380760cdc03297e1051a448c1b983c8808b1bf434992e52ab2175442183f7008a04e421e820d0aca53542ea952f2fc22f7400f859f051d0ab637e95590e8a1c0c03285ad0b7216cc3868671306a0fdc3ae804500a204e41068435055a0e2497280ad0a290ab601d83c5341e0de45ce89731215019601d87270f0601943a2874d27c61dd41df423b8dea052a0d7c17b06e5019601d81af00ca163c2c98585014e14c411d837f2eca1e5c9de85de847706bc0538585174a164c513810b00ca15cc3c1872704762cdcba893bb160a0e343e4423b8a62029c0d785d70aaa1e0c0be8585174a164c513810b055a061c2c787270bca0d1494f823a8a6314c40d7858f0b26161405385bd0d5617065c98b83144e2e94cb38b9e8b7b06bc032858f0b2616143c180a72c2e5d945c98b83144e2e94205810b061665bc1564531807606bc03285930ab21e0c0538d3b335a1b042de87570d02134c40c976502f906bea51803b00ca163c2c985850ae615543c180a70bca4f8c2d685c10eae1d4c0d7823b06fe1e5c164c1e7070908ee01d817d03ce08ec3cb41af8766173c2f7885f10c2470c33185ed035e29b459392a3143908ee0598451047506be1d983bf27f6040cb75830b0a6206bcb8b99fd05921f422f6c3b30bde217c8e185eb944629dc9518b328b9f0dec2e78b328bbf079c57345cf80760eac1bd836f164d031e57f8afb1172))) (q (ReplayFast.packedGroup 6 0x50c0cf8617029248745bf414981fa022454782751639050e50c89c101fa0224191839511d21214c0e40fd81f2029c5c140f980f62e1a00dc07b00362e1a069c39119dd006e053801b01a629a404480f914b22c8a07cc08917061ccc1dc900b16fe036629085d50291006e39985e514326284094801b016e27040ea80f90b520ce42c9922d230a4a3484b83f32f3619e4126401b803628644e08b8303aa076c03a85d516fe0ce44278e308037034c50c8b83003645bc42f91c301b203e603a89c081b304a439985e5011216a42d685af138229a40ea81a70672164c9468b23212e0ee404f829e8037006c2ea8b7e80371ccc2f280f90a42161c08995472c76036400d879903aa054a07cc07513a5036609485212f9658ecaa3863b18425d32069c0bb016e4fa40b892ad05c202245c186d5339e06c45bd8ba112b2034ca2380fc81a702ec0ba836d255a268c1bd808880f70364044807b028603e203dc08901b2034c03d8e8901b105660b6923281b300ec0448b2307261d4406c81d9143206cc1d38a592616066453440d980760eac01d80d90ebe1e4403d817c81b300ec04483a700f61d7c06c816f02e605645bf85d50556448c0cd417381120e5c1c98ade82df0364044814317060e9c03d816f063245f40b98b7f02b20e341c9818b149905ce19b807b0b0a05f439f882f2a5905be06c8089074e01ec108832714310566044814317060e9c2e38089117e286206cc089074e01ec06c924106721cac094810d07e6232c8f095e481b3022403d875f01b24d6c52482aa81b300ec43b83c9235a05fc06c8c45032901ee03d817314d103f601d81e712fa4ecc4cc407b80f607744e0407b8076022403d8327026e0e640d08b8303ce45f424288e880f70564044816f07a60c6c1928163143203f40ea89a3133225f403d951c82df02240b18b8322fa0dec50c80fd03aa268a0b1c03b03ba07644b1415982de06ec50c81590112058c1cc816f03660f7431081030995058e0b18158837700ec04481d901f905660b7808901f32e0c07c815883670c9c04441b1970626fcc378b7a82df05bc0b9c1c5138105be5348b230c9a02220b1c1c914d1053e0a5827b049207ec19b8686829305ec236975b08350406088819481fb2e0c080916f10be49d48e1917301fa03e457b410182f6053a069c03b0ebe2e0c3c8810115ee05240698a688293040457b81a102924c5450c410182c604045344163872e1c8c8b98a1913f613542ec89c082b32bdc0808a6926762702080c17b03424eb4080885f22de053e1ce8b7e81f3053c4e0833903aa03e20a7cb831432034c0a4c1490baa0c9c534839922fa23a41bf814d8206474a0a4ca6920162dfa069d3651381013e5ba804f0b3a034c722410194d2460450c40fda5ce29a207cc3b5073d037e1bf82bc818f11b45c140b589ae449203ac1d500ea461204ec17b033901f61918a0680e304842be83232bc101163c5800080430c24245823e801f0be466b8218801b3f1c2248fbe800300040068fd90059003600080210d26003c00691bb0b1e1d142208699008a1b544178a3d2f42580c8cc81cb00fa027403881c7014742d41658ee0813b344465a82cb037901c6116807080fb02740af40718cc2216c3fd802505423ada006c0212376003c2c78745008a526c349922b0d321a6c0008065262a1d84038930d105e1e743f58a3d08ce002c00680b500a66392038c58f0e8a5f540868261022234541eb80f8801f008434c8693008a00040328071001e1afc36286f50bb660f442180a30b264c5403e80b58076072c3ce87eb2f42002c00681af261a573c17b40a380761a6cb9d86990d261afc0e586f50d8a1aac36a87eb035e02d40778287014502d601d83fb093a2402007c03b0002008434d91bb00e21a64c0d8703016a031c38788430c361e743f597a10016003400780df341e0bfc0b98a6681bf00ec0ca80df0a2a039c1478291043226cc1da82c481bf00ec0ca84fd24be12041a180de818f00ec30d81d90b264c54178879d0fd65e840ca800b03aa053410c851502c60a3a05ac0210d3201c434d80010e3a17542c28b5a80e3008434c91bb000202d42ed807122d502d601d8001008a008434d91bb0e8a162c0d489ad2e761d1c34c86d5085a5bcc3f583bf284e0be453786ab0d8a028e080849d052d01f60ea80f2804300ec000814f0716091c02280650dfa0a0413f827b105e008409b998d262a005cc2a8149016a5e841658ed3195e38b47688ecf16ba35aa010c00107161bf413f82810042031c48b986c804300ec05180fd000201140a7838b048e1bf4140827b00ca1b540aa96af2f125e8429e802100fa02741e787b91939028e01d80450716091c37e828104fe09ec05186d5037e5d2ca7a986d02dd053e01d8001029e07642c58158829f00ec3a386fd0d8a1c14022800100ca1b540d881b30716143c28483cb050209fc13d80eb105e075407e81590686053cab381bf07f206ec1e792aa837f00ec0a483ab0a6e44a473082af1f7506ce0d890050e8e06cc28a858f105e119a0d9c03b105e02bc56b83e283631d1c0ba80c705120a04066935b087e241c0ac41738bc2162cc5492710f31031e01d998d02ea4d541a14045808a1c140638173097a1d1a0b9c00118d1031e00080c70b1e31a40acc03b10b103f64218da12c4d) (q (ReplayFast.packedGroup 6 0x15f402e8337130e04dc18c92fd016e013c4e9802522de171c1d8885f10c2218c02b81731082198c966852f027e10242a7823101764ddc4ed89cb0a021192027c08725fa04c42f3872b009d021e03e89d700ba0cdc4c3806f063201c44ef80a1134e15041c987512f4e30944c983d924ca274c2e48103104215444e592cd0fba213400d407d980a028402e8337015a4bb419f898700de04dc18c807113be25d408383991f3e168c1da86ab0d5a05cc06f89d106ce188a037c963063a275c02e8339013a267202ec07113be01f44d3806f12ea503c42f808712c6017418e808d13a5021e08380a080df01c44ef80a100fa269c1c9806f010e33644ce4087a7664b641e092ed0432418a03ec06f00fa261c043899d01424bb44ed807113be0ed41928125103a5c741ee83a9089a0e643ac89750912625cc5780b70462258c1a889d6824b028403e898700de021c4ce8325076a4bb41a289db00e2277c8e180bb12ea0e647cf856901be433479d89d7048e058cb3f8fef0b46091435e40bb80e2277c97e98af016e08c4c1989d6810f276c03889df01420e5c190930f103a4eb4043897480fb028403e899d063601c44ef8723072e01bc04389750a8e0484a2b924524da0b3416592cd03fe02ec4e983ff00b902ee03889df24961f1c4b1831d13ad021e1dd8c050432433203ec72b00de276c03889df01420ed49d997eb12ea258c1cc8327219a432c10c967f0dba1ba47cf406f80e2277c05080ad13ae01f44ce808712c601744e9916f10be21ac413806f12ea0e645ff95b52ed21aac4d380b7017665944c340bb814216048ce406f810e258c03e899d015a275cc4b81c300de0fca043c0ad13ae01c44ef80a1010e274c05d9481134d02ee05d80ad13ae021c4e9916f10c2198c2e3857d026e01f44ce872b01420edc1938025249e0ec4297871723ae006c2248404817702b44eb808713a645bc43192cd01422ce44ba4087826e02b44eb807113be02842ea8327010e25d40f38107073223a40bd9258810f05d4050832700fa267439599bf015a275c03889df010e269c2a08c251326172408183a11395021e098847a80fb02b44eb807113be02840438987013a15f49da82f500fa274c14a85d50886150204ec07113be258c02e80bb13a615d4a3e845512ea45cc4d3408780e2277c05080ad13ae33644d3817b013a258c05d805d13a615d4a3e8975010e3b140928385232a05fc00d405d92c601c40d2805d12e902ee03889df0b32165c2e3842313a606944ba409d814201c44ef8cd9134e05ec18d8723072e02b44eb857d276a27ec08f837f09aa45bc2f789d30b8a17242c289cb23ba23cc33f85dd0a721d2a038c09d014e275c05080bb12c6060403889750d8e274405383c702ea275c05d89630afa02744ce80a1081a06644ed8ad309c20a64355938501fa218c4e592cd32d20e820ccc071277a25d205ed2e9270901c605d8963013a267405389d701420e5405e89a7265a10344ed829900e102f605389d7013a267405081a103ce258c191851d258102ee04e899d014262744ba8395024202ec69989a6817702744ce80a1014e627403289db0e4e25d41ca89d7081a0ef45be82990d563c6c07e8217139502760508733017625d41e180bd2c8602741c88339134e5bdc0b8d73d04f6131205ec0bb0142029c4ba896303ce02f41c889a70332103205ec171013901be2c9833528a24bdc920806f0036274c08180bd271e272a0b8c0bb014e028409b81e7064e0cdc79d82110772150205dd3e90392275c05d80b702e2258c0ba80a100ca276c9d9836d0462261c97684e106562e842a083de822710cc00d409d814e275c4c380a1078651ec4ed92ed013a258c1958f1b07ba079c1d380bb13a202dc505409d814251ec97683c3130e0ce40e780df081a269a02ec9df12c60c7405081a1073202744eb89a704e201741bd83d906721cac094951d064a0aa4af28986813b17544b1811301390f262c4801a85e761ec00d411f823e217c4318809259a0bcc1658aca878b4b34cb491dc86a31384c19835086ab0c8c1aa435190be4e120e0c3e9038100ee01d8350875b00ec4aa425d807609721d5c03b0a350e9e01d925e874700ec4b9439d80762d221b9c03b168d005e01d801686b700ec9554155807605521a1c03b0fb50cbe01d97ce862300ec598430b807656e217fc03b2b750bde01d8a9e83cf00ec0f342f180762bc216ec03b161d0b2601d8b10858b00ec5ac42bd80762d9a15cc03b16c50abe01d8b50855b00ec51842a380762a72150c03b15490a7e01d8a12852f00ec508428d807627fa13ac03b15b9098601d8b0c843300ec3c841f380762daa0f2c03b1495076e01d8a5e83b300ec4f241bf80760f220dec03b163106ee01d8b168367357c22485048363163cc6741a78a4215849004199895e033a0c5c03b0b9905fe081817f271e274c5118c7114ed05fe4e58a1d18e229b20b9c96d003505be041801a82a700ec2d385e703ce066a0a4c4650035050e7bf8f77088a3dba07ec4e72cba551449640f9894a1be4295407b829618e434f401b80f6006c5c2407b80f601945c340c7926a4e1200dc9c1018e006c53440c78f1203e2044c37b316d006e00d8af7011203f42f480f90daa1c9c0a180c716fa1034bad86ab05322dec45e98a316e5050e07e80891382) (ReplayFast.packedGroup 6 0x4a401281d5010611b491683f282e32eac1d7817104d20094236826482e30ce410c817106f608420b8c12906721c9c59d83b902e20c52108c21104d707540124269875e2c240908549167509965d58219075e2e54080c19f0766020c12c872702020ce45848ba704c70e54940825fa6362cea080c1d50202067c2c98211090a2e9c3e3938f0e2e006c95b98a503f5020e0cf81d50b260c9418d8b09032a4614b22810301062ab455b938f003509661bd87d0826704cc1ba40ef81de0092127c5b5033909160a5840701bd06de28981b704ca09646d9423b99ca11142258ce284634054807844719cd0646232801b046208ec0c88cf6847711142258cf48463119400d907119f2111c8334197832e01a2115d149089244da10ed1571a9a11248a0420f843a08ac024830083c7120c024929706c5065e0cb81e3041d08ae10e804904d641a210ecdc51c1a099c19e406f9c12324c709846500dd085e279801a840b08ec14741ff84920f8432c41c5928e07140ff8a81175a607451641ffa4c60e5c2cb83d9103a20949d692a913d2540453c41c596162c148be8a4681e3071406680f103fe037a100cbbb005907fe0ba81c5033617540ca802f01ca1ff20fbc585238d079e2c8801a83bf528466640b99f9e38fc8209045017240fa0e7c55f0ac24cca0e4c17b03f9070e6a28447227106b612f8148834b0e3c1cd82ac811b023402c40ed81da08120ccc277123501561058c3100aa15b49f583f718421c64a1340558bca12dc02a92bb070d064e93c907a8083329473184491cd100fe020803f194906061ba858d1c8900360068cda82ff175c25a84ee81db5cc400140058a3e4e842eb849f0b6e16c4250863908e608646188189310a16fc137818103fa117401a821b08ca006c039817f000e051c0c880050e861cf48cd908a800b006c3af879501da00148a390151f820dac709400599ca34fc224866b10361b7c7de80052f6d0646832844920e106262c292071c89060601a80fb2d9e007c2c2920682ff0dcc1bd8b1a82af0d14b75413180361434012409188ce006a034d95900e66564098805900d200940ab80cf00b206240a580e7032209a4048833d04020d9417d827b0585055ecac813102960164046827b032504c60ab81992bce066400d8131036a02840bf8449030106660ab80250a06143c4084181847e096c0f6417f867a096c1814131826222020b9c361069a11241524163854e0b7c224835c826300940b181730a1e04c400d920301f105ce07782810e05058e37c8157b2b201ca098c4970df204c20a9c501003504c628084a5003504963b68218811b023416986e5058d02ee10e806708920bba050c2030142098a025c1f708920c0a01bc0370df2016437b804b004a1b54284850f2406006c03e80870176080c11f8309004200ac0d640bb807e02ec13184ab060102ee4f3959481230cf42558362809700dc37c80590312012c00d806908920094284854d24060cf2034c20304d208fa025c50f004900de0398025006e012c90193fb0b06093c01c863f01de0d7c8638374809720bc0394037b2b20c3c34d984b0295004601b8195009602ec09280690022024410c87272f421d2a048c195259e012c0ca80690022024401b81df02624d1428797a1105e46f43a54131809606540348011012217541bc806d16b501a60488131032a012c0178069021a007c9678248812300dc1f981530096065401b809102ae04c420885a70b52094484b41538096065401b8091021a1cac39282bf07e902460ca802f120602442ea93c503f5049601b96490329027e0788024806f012c25e8195005e02ec098856307d61cac0088429024a01b401b8407013e03ec13c827d062d049661685b502a500de25e83eb032a00bc078806d08b60de401b91a9060d034606880248097012c09283e5095a091a025c0df032a012c96783d48097058c09f804b01be04c42b1809f04f21cac25a831682c7559c0ca413f81be06540868111111a009209dc6f90431012e025812581be09f4098411fb0320862025c11f01be0654098809f00963914622856f2f425b3c39596908097002c026804b0d0e460c2b7411f873e037c0ca802501e6047c0928131896a0fc2092c881032a037c01280f30176117420c84b52f4207ec417936922ee249a08fc11f04f2088c29d411f82961be4b244107aa2e0092075c3e70049037e07580248177065425a97a103f612d418e85d10c7e588418340ad844201fa050c449060102760a282ef088a019a046c6db0dae098a043c2cf05b21124163407d84560ba4224835880e71194295801a80e3143c00d406f8892006a02ec0730035013e10c80fe804b01c44ef80a1009e26740128cd9134d0096027899d00de04dc02e831900e2277c03e89d30af2021c4eb8c0512ea00948c3408780de15e403889df009e267439180a1072e017418c93b5023e45ba03ec07113be013c4ce872301420e5c037805d063201f44ba8c0513ae15f49da837f023e17bc2cb85c924e6272c1e288a480fb0174027806f02f601c44ef899d0e4602841cb83192302151ca2b98df13ae4b3416580ad067e63448c3813b0036151402b84ff2d02272c9f389d0809f01bc09b805d063201c44ef80a100fa275c043804f02f625d40f3839911d2040caa58024809f021c037807d13ae)))) (q (q (ReplayFast.packedGroup 6 0x4646c980fb2bc904be54b812f00c9036e54b806502e604dc19081ef01b6004c041845106ea2d340d08475025e1c6429c8a3e83432a5c19081ef01b6004c04183750206055459b80f102e606ec52b8221164d020e54b8155166e05cc0f2857f0b8a17bc43588270baa175c0de81a1026e150cc5b8083117d068654b8155166e05cc0f2857f0b8a17bc43192cd10c2198c2ea85d7037a67140d041bd952e055459b81e502e60984b3482c881b706ec1908a9703de01946c98155166e03c40b98a5720162ccc0de808301b506f60b9832701e2295c0328a9702aa2cdc2b498b9167d01960aa8b3700ca06f20d0c0f114a652cc5274155808a01d41b380f102e606ec0d08a57165e0c9c0aa84ea83cb079459b81d78ba207740eb41e580ca07a40dec36b04e903de2d580f68343029c59f406581e20684032825303ca05cc0de825723022cda12bc0450341094e0d08045059906860b98323034203c40f241a183420b340dd41a1834201d417081730ba2029c00b836703ba075c9be82ef064606f416e954f04c108862e48327158d049e09382f2842720bcb0097a12a5907d602d88d109d2195c4318837259a114c42641e9866e08240428238806700cc15441d787920cf2098c1310d51074682086e121ad0666618819882e70c0c504416d8226098c26840d5818603520acc6d5009d055604181dd032a040c1818a5714120c9c0ac408381e2295c041807500ca215a041c173059a2b9414d8083066e2a5a041c1550e4e179414d8299060605cc59b80830b0a14841e7838d073e17540b68d09247603a41ba83811c8a13a42708093010a2a420aac29b05320c0c0b98b3701060e3400b81550e560cdc104816d073e0c5403b80e31bbd05ce1c680a7002e011403a829b03ba0db40aa40838bd20b340418a4115c2402c4fe4083879e0e34041833703a20a6c03a80010e8600440eb882f00e60d9407382df0dee058c0b982930426085429183fc83af020c19b81d1053601d414a801100021d0c1e780e903ae09b41108253035600c4171827b07e1075e032882f09aa19fc0eb84d909c609f41888a5083af574c59440838e560e3404181d704124d8c25383050e95075e1e783d1071a0e7c0eb80e303d2025c074838104ae257c417832c81070f3c041822f03a32a4c4f7900b145d020e395838d239a0f441e781d10642075c0f7820903825b1c18a81f50106377a0b6c3cf07a2075c1c6872b0b0a17540b691cd06e654bc1ba416d82da28ba1b9c3d1079e0744190838d0e56473472281c1049207d21b6c337073d05b61cc838d06422a5c59f8337317208240f786870186377a06dc5d50612454c081819d02da036cbf2436b8bd20b34572436783ba0b662e8858b05b217f21b2c07102910d86038807486bb0cb40e88257089202421a8d3e100e90d06274865720e10c0e1358341097a0c0a1a0c1bb04d60c74166918515c90c861d68068863716a42dd819c859b0b3459b832114110b36170835104d60654952810304062cdc18d8b330f8e0b34795834100210d46078835104062cdc1ae832113c50d7659b981d14110d66032807486a30c6c59b80f1166615d4a4c8a5684fb09f408982a6869b51ec03a4161868202040b080df0186096a19fc33704d6164c0409434866b00bc035801e86470c8c1848395066a077428e815983ba174419f815929950cfe2b9857f067b04c42fe4335966e0c86078835506460b8409b830912326074474810301b6150a187c0d101dd0c260788a56860f14840c442bd8202308203ac0f100ea0af2181c08107e50bee08984cc81e70f0c2ea85210e4e1794bad873102f622c48d2841a804b03cc012427184e20092131c263004901e603c802480e301c40124085810a0092036c06d004905be0b7802485eb142401242ef8a0e0092174c4f100490b7e27e802485b313ec01240e781ce0092072c0e5004903a6074802480ef01dc01240cd819a00920eec1dd004901ae03580248193032401240cb81960092062c0c50049030e061802481c7038c01240f181e200920e7c5b7039d0b4e2f585ca859f008c5bc425b868211aa0dcc5b50371070612d81c08597089c3d6412f8e5604ba161c0230f9d0ace2208424855b110421542a98882109a00dc46900350a9e230801a854b118c00d427d89ea006a13cc417003509c6281801a84c713dc00d407980f2006a12fc459003508fe22b801a810b021400d41ed883a006a0eac45f003501b6036801a833f160c00d417d886e006a080c435003503662c7801a81071cbc20a407581062c2453e802503da029c5d580d90bae11b403a9a0c81b329f40f680a71756020c5848733004a2e540808a2b2d16217c8e192a316760ee480580d9174d020e0f680a714fa07b45d580831456607412f8a5914f9020e53e8bab004a07b404181d5033e05f45d3837b109e098a0f6c33f04322eac53e8baf03da28ac11f85c70aea51f498a8b08847f07b45158ba70407067c01241ed857a0e645d5832714b2402cad588cf22fa2cec5d3810306fe1bea0a6c323072a0534474407f80d209bc11f807f01fe01a40f680990406206c3af821884d3113c0e483b922c507f612381fc845708ac6a1426587a637c468e81c11ff5084609682b282e3157cb7e41278a16006a040c0810049020e0938bab02e20c641d7831b1612) (q (ReplayFast.packedGroup 6 0x4f66618a78826733bc55d40a593ee0a6c14f408f80d6130202ec03501f64784b67801f17be54b2023c065019204d41bd8cef057100e61a98357056a46cc18f400583ce05bc152400382a6147c01a81530266000c0a480850f39000e0a980a5310a01740998003110209ac0ae80e3051608d4023808e80070294002805d03ba04cc09e869d051203bc0d580030d9a08644574003800a029402e81dd027a09fc14481530a3e0a1423f85d7093e11c42d885b7030e01d48d38773007245247e28e192036399c32b8c1d0005054e002805d003204f649e813380e2128201cc4df09d22e7a002c039000a04cccac851e826700148b299590941001605281dd04d6175c09e814b0d36006428f849f006a11c409980ef000a0fc2099c14b01c603fe01a8c870f3903261a281328173032407f80b8827b0064124824707c21282099d8f703b504c689d906b0dd244d2093c24d00c903fe37496e88193074486f40a58022009406a84c080bb0bd402e8071b2b2006202ed8110a3d0156381807480731c0c01c4051986248ba026c66f08ed010e8e19275324628ec15092a313f1002613680090dd21b84163403996e201d200dc1c70dca057a00cc04d00360064abc80390c7e0d7c9fd85a5048220bc0d3805500a201c402180eb00ba0de2021c4ed0746010c12b4071aaba5aec1478291041608245ee82bf06fa48fa02ac04d00360064abc80390c7e0d7c9fd80510b4a09044178055014a007c06180710183021407740a58416010c10284ed074501561bc805d020d0136026801b007218fc1af801927f616940cf882f034e015400c863f00720d7c2d2878b024d010e0be805d008501562f095792aba48fc5ee8187041603048f5828f0e72481a026c01927f618fc01c85a50bc2067c1af882f091a0de40ca85ff00ba037c0268188803718fc01c80190b4a4fec00d81dd0261006e0a580390c7e0d7c00c93fb00a207e4417814b01e2006c01c863f06be00649fd80510b4a03bc11f807100ea092c1248247003e22ac10582bb1c72015410c81a90e9e04ca031c5e5014a05ec1b4841a80a300540878374803700649fd863f007216941af882f00ba060200cc82f003201ac02883a10b7e006c00c863f00720d7c41780c902a63e5c13882ad01fe018c29f40ff81fe04f439f96c8827b052c1df8b5323ba0e840ba841300ea04ce09e84b702660eac00b906322521b948954153892e03ba07fc20b1c710326064801880a30064417805100d6041a06ac06b0049014600c801b0c7e00e41af882f030e07740358231105e01ac12093430a6a14e431f81a7092e1244073940b00d6052c06a85c301fe014409281a881ff308410c81a881ab159c71c85c3046619f494c401b80320324417801900d60bd40774019807218fc1af837500360ab472280ff003209bc06a412f85e20ae496081da81ff00e431f835f06ea006c1568e45092e163200dc271007218fc1af837502fe09e40a38153033a1a540d880ff0aae159400d40ff807218fc1af837502fe09e40a3824117ba054c0ce8695036203bc24a826f2d9e069c24d81dd01fe04bc15e40ff80ea03fc0aa828916e106c613c863f034e075412f81ab2346224c1858570833b00e431f835f06ea05fc13c8147034e3e5c2d884730552097c8d181d50ae1054e12082792d9e18fc01c835f105e1a6c0a9814b0e0a048c7cb819d0ffe19ec2d891a30e2a06c439f827b160208e2120c0390c7e080c13593fb055a093a0cec19d094611cc1fb423b89620192118c0c901dd07e606484068377199412041ad837605220aec149037601cc0d6815d03f106ee11d8230835f3f5412a902d035e06ea139c27308920c7a128c25100c9055614a815484db002413686df05a90af610c80d90ed50a565798349068e3faa0c4c5211c8a062402e873b0471067630d8611052a1c742e98c1f094214e40ce42958942656414a81ef0c3218440d89299046e0aa60a58123050203ba00cc4a10026006423a8d6522e90a5641784a0850f0404048427d877a019213ac40d00c9099e123806484c3149c2db85bb05b6007a127c16f049d095e061801e84a703449d440cf819e0892127c271004908f61bf82c482870d14190413588060a7a04fc1350dfa01d2021c01b0292067c9fd4033802230440ca853308ba009404f802f008602142608bdd15a200cc0a14221810a00920fcc34900c9051678f80cf0022020c0fc8f0b028a08846c4809f004a02641448287046e3d7477a8f711e7e0d24173823c84433dd478f80cf002207e478581451b12009404c82372b423dc479f91fb07a61fcc5e941f99e3e027c067828104de048a06bc56b054d033e06b80cf32b2199c0a4412b8256033a06bc0cf01ae04aeabc812a81af035ccac8f6b04ce027206bc0d7025507961bd853a837b17441e485fc83770d2c03241a1ae7a0192007c2f92ff21854308800e8247048c37f807482e70fb40aac1f900cb06ec078806514ad036e35693f280cb036c0ee8b3700ca402c0b9413d8b4e093a032cb3300ca086c2c28212825f0af410c40db80ca020e10d801080cb05cc54b81e50afe055459b80650e560cdc06d805700ee01ac04185d5025e0dd438c87e9020608d4b638313071a046c09e95ab0611020e54b80db00d601dc0418375152e036c03b8065066e1cac0b98137299a) (ReplayFast.packedGroup 6 0x14e00180010255010e0ca808100d608dc11a8bdd10720dda01fc221002100ee9c7810b053d00e60658e44800f09ac14b40018072001c00080ef03ba050c00c8052800307741ac80070072050c13580f109aa00641b0803b000e00040aa814b01ce054c0ee835904d603c413b804300cd00ee00b80d7015d005e1bd81b1008d001e00181dd04d603c400b8039011a001c034837f05720abc0ed829f0b9254041ac857d023a218c12e92cd2a9207e4937839d0652016c563820d021607b401d400781e2099c0a58019000205540398007041900de2c981290672059c830401784d602840008045002e00e407880370032099c106814b01f20554003c0ef032206b405b80d1000e000c01f83cf00aa2e4c53c8a2703a62e7a02ac00309c60152003c007038201ba02ac4dd171900fe15c829f03b61084162403780062e74091836132b200fa00bc3590072050c00c8001041a0154045801701f202bc0a58277006e086c2b1822280ab028401c8143003201140298001042a010a029c039019a039c039837b00a60322021c039028600641068293071a0f0407784d502aa011c01b807d083e087c056403981c603a402a80390e5602fc076814b0062048c93e81ab04fe09ec13382490c2a0c5c24480d701c603a402a803901da048c0a5827f017e06ac30a872b24fa0924018827b062e122413386ab066e056c18c80f506f60f641f78043103903d607480390002057407180bf01da048c0a5827f03561854395927d049200c413d83170912099c02981da81db000c07480e3007202fc00081332af21cb206bc1b107260e4454040bf800202fc09180c1051e00c410483f0817f1cac099814b006209fc13d83150d0e0c34253812d04a202fc94d4039800200e40ad82370ac5030600195788073038c01c813301da000cabc803981d2038c06080e900aa052c1338017003207fc01c826b0115030603280f50062078c08080c101b24bbc52e80d7256d04060018445041e18fc2d240f5800604ccabc80f5051d03b6147823528d1005e078801681170dec0c5405582be03b402a4065800606dcabc818c80a709ac15c8003053e0abcb4585c910be4a1c8e181f327e20d34178404b8032012c30881f10c7a4a6c032404b803208640a480910ada15ac08093b702fa1d2c02581ef11ee000c0e5928f02960924045404b8032014c112861f049649740a5804b0276037caf882832f124bea112c00300a6072c94792fb04ee0e2a10cc031046a07ea032c05318a20242023c345008d018e0318064826b0d1409a40f38daa56fa03ac0f300c901160228074829b0534032411f8daa047a0fec1fd00c908461348064841b0d9403a41c98392019203dc6d500f507fe1a281ff00e900de01b8074839f1b540e740f981f201d2105c34505a5062e1a2818a8003000403a4205842201920fcc37100c9079e569806483ab1b5440841d1875201920e3c33100c906febad8064836b0d1493f41b38872019200bc345002d06c61a2835a83531b5419741a78daa2e620d2c41100c9067e36a9502833b0d141f941998daa48fa0cbd2c300c906265be8064830b0f6c0324183a6e601920c0c6d52da905fe36a885082f71b54b5d416f8daa57d20b1c18300c9057e3c1807482bb1e2c03a41558df201d20a9c6f700e9054637a807482671bcc03a40ed8d8601d2050c6bf00e9023e36a86d2811b05ec03240878daa086203fc3b500c9019e1a281be80bb0d141d6404fa0260544675404b8bf204ea01fc197041e11240f1400380060044047800302a5003603382250dbe0b02001c00d00060bd4074806904e200fc0258497110206ca025c03f032e1124cac820e807f06d444081e2801b0174001801904d603c407482f504e20bbc26a800d029601d4123803f04fe011c046403f8296091c02380ae801b000c07382e905ea1a0c34a888100961e8400182f505de03a4027821900ba006413580f10bae039c03a82e904e2135423f804723ba110c1da8103043600342bd95551092218c9668a47159627a2006c047076a2eb45828723001a1ab45cf400d9a9e1bac1428655001a3a8401f80ec8097000c17a888100ba09ac07882ef09aa103402385e500ba000c00c80e905ea01d413882ef08fe12940508163015e04cc3b78087093201fc36f81870586012c3068362826712943b980ae814b02940998a38824b41bc67f8449210102be139835680bb0e34001801901ce0174092828b04de02bcb79800300320e340738125051609bc057803500ba091cab3806504920a4c209826b01e203a417482f50c221b4c4b8856304460572092c38d02aa052c31c812482ab000c00c82f505de09bc13d809f18c6047a092c05d0006104c1c6801901e2175c07380e905ea0ba413882ef02961e8414884930bca103436486cd22f2019409285250b86061cb08815482bb0694545415580ea1e74005852302aa003c0ae81e50692195c6738ff504523f5a0aec22f0a760e4451c4155871a01d41c187170e7e1cf40aa80a106ba1444243822f08920f4417b852d054505560f283470692195c7f2405d8006104c1c680f101ce07c40f7805d041208341058185002e0bfc610826117ba066424c814a80bb000c0f8838d003209ac07880e701d20a4c14582390492091c13780af18c6017419b8017168a66ba0a9c10702fd))) (q (ReplayFast.packedGroup 6 0x1c0f94049801614749c74041801617a402780430e4e014c020800b00a6057402c85e9009e010c0b78861107a021c2e48049091e11bc39381bf0479014e2f4804f04ea010a017c00b010e33ec93b802e809f01840054045801659ac839403184b6065200fc163003e031423c81272f36170a009c00b073651740b74007809e09ac00580f10ebe001c3a88013053e06c418e84f900860ae42e585c9010e15d444f80310e4646141784007800e013c0cb81db009e0c743af8043262a002c027831d0572021c022404f80260a7a003c1dd04d6001a022c33305e1001e0788013000e02343af829703b2011419980910519001e0058087000d004e005875f002601140788137009e17240299287011a024412e405381e2076a027c013057101160218066802707740094033ac06061c0aa40258e5204e200bc0d105f5004e078802503ae004c09b875f0086076c162825d002e057c0468090804b002c009808f004a03cc0a240258016004c2e881db058a03d442288a702a60692009c75f004a004c02182630065009616c800b011e1d7c0218031002e00640ef401782ce05747c24013842e06f2005c05301e2005c0058013015a0c74022401394b20664056800b8026005c027800b0732460490d981f004a22a43b286ab019a02bc068816d030a016c05980d30305013e52c900b0142175402780750049013e52c981d06fe0532009c09f013a14a40418013002e05f402780cb04d60ce419f819c8027020c04e80170bd201140058043004a09ac1cc80128107027400b8083008a0094094826b06720cfc94692cf0115020e04e80250722011413583c32c860aac04181e4813b027400b921d013f02841018044813b02742f48017008a002c021826b06661354019409d84ea033c00b8045072a04840e380a10aea22741d2409184ce01fc0d9807a81171c9c2f281950b2614cc0d285a9212e049c108861f00f502060ee9233032a00440bc8177066901f63a587470e4e010a03bc187031e04ea020c1890d5603f2016c13101ae44c200dc7410e72006c0b3873f0c6a03e400c802d0c6a02dc0889835303623dc2ea8117027605e40c381b9060e037a016c16b188d006e39f802d00321cfc47a804101521c343a0809f2c021924bc488f700fa006c03b81250176028a03bc73f013e1d0403b407d80e21cfc47a8041013e1d04b0088f701520874324870d00ef0244089807d168a052a020c96111ea18f439f87390e8203b444884c90082064403b8149011602740e140418286052c01a809f010212fc26190930122037c0208147024a087429482ed02f6025c08a40818cf603cc14380808287077492d406180ce00640b2817b00ce00640b280611c4602ec70f408184fe050a030c0670032253c0b2802b0916020400880e701d239b40d188bb007a1eec3d89157043a08b4030408180ce00644a780810346122c0a59157013e087413d95c71f95020626a803101d208dc28c407784560522018c03100ae03c40748011032a020403b806b02062f74919819b0b8a0a7c0ed8a0f057100c683c8031229e02ec8a440318062399c07181448063386483c80650032030401891372b9a47b43fc829d04360fc20ccc5d103ba06920c6c727037d003681f83cd04a900060068000814b029400040b981720002098c1310001006e00d800080c71b6400040038006018a079c001000603ca004c0090001036e06d800083170d04000418583ea00020c0c0030565047e08f800080f7000c03d800082b30564000417f8006073c000417d8006308a07ec0fd000105ee15b800082df24b4000416b98ea00020b3c00303aa00020b0c00311c200020afc16b0001057600080030351056e259800082ab000400181a682a75f7c0004151b0ee00020a1c19f000104ee0008003033104ce7838000825f000c9fd412d80065a5a095c0010006060208cc001000605fa088c00302f60002086d6c100010406000800302dd03ee2a5800081f30004001959281eb4b1400040ed80061d3a06bc6df0001035614d8000819f0a6400040cd8d5a0002065c00315f9030e3428000817f1b5c00040bb8dca000205bc00319420002059c003155d02be0018b8c815b000c5c940a180062e3a04ec6e70001025626d8000811f1394000408b8dd20002043c4e7000101f6047800080e7195c000405b89d20002029c003055d013e0018a1e808b000c50e4043810e0002017c6f1000100960018afa802f000c536401380fe3d9a005c003172d00060008351005e00040058013002206542998025007e035403b808106f22f7408c801901f602741bd81fc802b0dbc5134013805e0004022400b80a600040058379009e03c41ac8533032a00641b084d50026005c04696cf03f9004e078800100220d6401780bb038a01dc3958042801700040ca80110032002c009801504b606141b08001002200bc035837b017501161bf80ce805f014c039814b000201140ca810300b603c4017806f04cd01ce0018001096a01140ca810300b603c4017957900d201be1a1812f053d01a62998195039203ec0c2406780060804059405b80020584008404f80020044040802500320d8406f8195021a044410d8c45048a101c04a815502a2013c6a79573024901560ca810701863112017c05500021cac0089549005e010a02ac0010329) (q (ReplayFast.packedGroup 6 0x6c006400f800200b400784a901e6004413581448023017400099c110be210400780870d56020c07891c313d228b43938189017a01cc00b80ad023662e44fb400f80ba0004ce08861001e28840088a23013e00040088a2300ea040c00280f113d20174ce08865111e03a41df8013003a01040288167025e00ba00ec001005a09d40e88a2d0666280a009c05d0002670442f940f28be28b4ba68a028023178c06885d50022161403882130712589c019802503e21c6440f814a8023175424681951c8a004403580de801f09ac27c801b04d600040ca810300ea2e6c006c09300620042000c1d70001000e00f8b9f144202bc57f4001801a007c0018013001e03c40a5819500f6044401a866f003a01a40ab8173071a011c000401d8026000c01f80e500a9004e0018011010a037a007c00301820a0407d4003800603040018639001e021403c81fa801f000c00d807b0cde18e400c801300a609ac078800d003e0524073828f02fe0a441c6801d008605640b5805b00ee043411982fd001e029411d83aa803b000c31c801b0032004c029826b01e20444006801f0bca09d403b80a52c0608cc06c983500f9004e00d80030026006407380e9018201ec337817f0c7200740108bd51aa637146448da900ee026c20082c3007a07ac0dd8d630fda478c3d8879b1276041402f40218036004c07380e900060064060807b0cde00740bf8639004239345f58e43193e38ec03b802b2b8e026406c80ab1c6a1eec02591e30e7e02c449d40218036000c009801901ce03a4060807b0cde05fc3388639001a007c04b80210f761edc8f187b123f606ec7ee8c1919ba3f4c08f8077058600f402f840112760e3474880a1016625040844021812e22ec055802b19e900767eb8e471b9233e4070907c8027000c006801f018230dc61a82550256006c00c863900ee06bc7569603006d000e001800d003e006c078804f04d6010c00c801300a602ec01c806101ce03a4010836300de008c1a7833a8027052c00c803b01ce03a40098dc51912009c6e480bf1b9a1dcc13d8dc31b2a09d402482ca802701bc67a8e43007a22ec3dd87b1309a419c11380bf1f3609ec835400380b2003400f801b01e2013c135814b0086006401c8c3d20e6372c83480e701d2004c7248cfb000622ec0c787bb1d62478c47f82d1003a00a201cc057008e09d200dc04102ce006c02c401f803e00e45cf400d84c60012003c00d000d030e09e8006817b096400340b984ca001a005c0db001502de0c28006816b0d5400340b3817a001a057c0c7000d02b64a380068113022400340a981a6001a053c8bf000d0086010800a814702d400340298052002a050c2cf000d027e0f0800a813b05440054095984a001a047c8b90015022e099800a810f5074005408381ea002a03ad38f001501ce92a800680df122c005406d88de002a02ec5c90015016e1e9800680af0f3c003405381aa001a028c0cf000d01261c78006808b0e5400340418186002a01cc095001500b6047800a803f021c005401b86fe001a00bc325000d0056193800680130e6400340058016001c00481d7022603c400a8a790b92021c00f8019007e00144f4830f00ae02140718a3905f60cac8d780f68013002c00a80f1011e007c00480190035002600a80f10c72010400b8181061e002c024808f003e030400490751b8e41947ea840f0816026451980ab046a1edc3bf8f9c8013001c00580090092023c00f83d3005a051420580e3146608dc05c401f800e059c067816120e5005e00b810f022e1df40628038802f03dc06884ce802b01c40228195008a03dc00b81dd008a00540058007011e03dc00f840b00a20354b018ab880a3580c55c818b1749007e89b825300850056005808f00ca07bc0058007008a03dc06e83750baa17145ee85e3077e0c6c047806503ba09ac00a8a23174a2964193816f1486007c102885f00ae2c0c8e197ab01dd0056003800b011e102c0a0801505c901260058007011e03540399070808b002c01a8045011e044c0a482a7010a01b4abf40458036030402280d101fe03ba022c01b008318e407c401b8076001c00d814b079e010413f81228083002c88b91210916380a01dc0451b8d00debc482d720ed006e030805880270dec003c07500a6029c00382b9002603c400d8103033600442ea85cb009207a4042813f00dd006e0ca801381e2002c02980a7057205bc42f91c3010e017400381db00260bc400c8037053e047401d8319003605a4b13810b041500ee0058053014e0ae40b7885f2386001c0ed801305e200dc01d8727256e010201dc00b000e03642c2803b04150106005805d00a61c9c05382b9000e076c00982f10786010401b814b0492092c14f816f10be470c03a805b036a186c2928051025a053c2ea818f03de082c045853b02160ca41584037ac8600da03ac0530e4e029c003817500ea0ae40ed801305e20f0c020407580ba05d4003801900ea0324041818704d6580c09a808b8016014c05382b90b961724085884f158d020e0bb80530e4e065425a81f7037203aa03ac00b00ba006402c807509160c0405d82ea80eb016410380bb06c50186005824309160b9202ec00702ce057402e805880b7002c029872700c218e408040418c720462003c041000e0ae405381f2808301040b3827500a7) (ReplayFast.packedGroup 4 0x85d103ba066c0408107096a2f72000c00300020014020805102ce3c8c03880e903250016002808d0006006400080f30bc60344048827504ce010c0a5807b02561b2c0268171051e15642b58bb53106056411980b902490016000800301e603c40168005001a02a406880b5148e02dc51c805d0192005404a80a715020e349e94005801a04dc07880c30002000c07980f1031a2eb4021808d01a229e4006857f00ce099c048804f00f62c14026842f0aa5000e000802d000a000c03282748007000c078800d026e030a002c0f1000629e40028b9f001a00040168043175a0274004815f160a01fc8924003800a00340788001005a0174ce0885f1082000c02181cd000e02a40058ba32302028c03f8afe80170004016800d01e2001402e99c110be21040018007015202340218c730862023c005808b0d562ea42ea858502aa018a003c00114e62a04218800a8007001402e80013382217c420800d01e202dc016800300a209d405480b514e628e4523806d0786056a001c00501e20034000802d000e000c04786ab001e02a405a8a46801f09f40f3400381e2003409b800314e6011457f4007800a003400080b7005a0f0c0078ab5066e001a007c05d000267044358827001a023c3558089034100360078a27000200b4135814501e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39136 : (runProg 6 (evenMask 217) (s39136,get4 s39136 0) p39136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h82 h87 h88 h90 h116 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := (R u82 Z883 82)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s39136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R Z7600 u116 116),(R u1 Z3 1)⟩,⟨(R Z957 u23 23),Z4997,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6256 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2485,(R (R Z7008 u64 64) u70 70),Z2485,Z2485⟩⟩,⟨⟨Z184,Z3811,(R (R (R Z7681 u64 64) u88 88) u116 116),Z184⟩,⟨(R u87 Z1190 87),(R (R Z5312 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1950,(R Z6714 u70 70),Z1950,Z1950⟩,⟨Z2731,(R (R Z7183 u16 16) u116 116),Z2731,Z2731⟩⟩,⟨⟨Z455,Z4480,Z7783,Z455⟩,⟨Z1394,Z5693,Z1394,Z1394⟩,⟨Z2087,Z6829,Z2087,Z2087⟩,⟨(R Z2890 u88 88),(R Z7321 u16 16),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4792 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5807,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2269 107),(R (R Z6922 u16 16) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,(R Z7392 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7628,Z35⟩,⟨Z996,(R (R Z5040 u62 62) u126 126),Z996,Z996⟩,⟨Z1774,Z6422,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R Z7032 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R Z7707 u116 116),(R u65 Z233 65)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5378,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R Z1992 u70 70),Z6742,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2782 u126 126),Z7225,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4584 u62 62) u126 126),Z7804,(R u43 Z531 43)⟩,⟨Z1418,Z5721,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3011 43),(R (R (R Z7338 u16 16) u88 88) u116 116),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z724,(R Z4849 u8 8),Z724,Z724⟩,⟨Z1591,(R (R Z5848 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u45 Z2310 45),(R (R Z6954 u70 70) u116 116),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3324,(R Z7508 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R (R Z7647 u88 88) u116 116),(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),Z5247,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1837,(R Z6486 u88 88),Z1837,Z1837⟩,⟨Z2575,(R Z7109 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z328,Z4056,Z7735,Z328⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5417 u62 62) u126 126),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2029,(R Z6770 u16 16),Z2029,Z2029⟩,⟨Z2821,Z7248,Z2821,Z2821⟩⟩,⟨⟨Z589,(R (R Z4701 u62 62) u126 126),(R Z7829 u64 64),Z589⟩,⟨(R u124 Z1459 124),Z5753,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2205,Z6872,Z2205,Z2205⟩,⟨(R u124 Z3094 124),(R (R Z7357 u16 16) u116 116),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z776,(R (R (R Z4874 u8 8) u62 62) u126 126),Z776,Z776⟩,⟨(R u87 Z1615 87),Z5996,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2327 109),(R (R Z6973 u70 70) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3382,(R Z7552 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3759,(R Z7663 u88 88),(R Z164 u8 8)⟩,⟨Z1104,Z5276,Z1104,Z1104⟩,⟨(R Z1884 u116 116),Z6587,(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R Z2653 u60 60),(R Z7151 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z348,Z4236,(R (R Z7762 u64 64) u116 116),Z348⟩,⟨Z1360,Z5657,Z1360,Z1360⟩,⟨Z2057,Z6809,Z2057,Z2057⟩,⟨Z2850,(R (R Z7286 u64 64) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z612,(R Z4747 u8 8),(R Z7851 u64 64),Z612⟩,⟨Z1499,Z5779,Z1499,Z1499⟩,⟨(R u107 Z2233 107),(R Z6904 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3232 u64 64),(R Z7373 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z820,Z4921,Z820,Z820⟩,⟨Z1652,(R (R Z6084 u70 70) u116 116),Z1652,Z1652⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6990 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3501,Z7579,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7607 u116 116),(R u1 Z18 1)⟩,⟨(R u87 Z967 87),(R (R Z5010 u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1731,(R Z6268 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2492 49),(R Z7016 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z188,Z3818,(R (R Z7686 u64 64) u88 88),Z188⟩,⟨(R u87 Z1194 87),Z5358,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1960,(R (R Z6719 u70 70) u88 88),Z1960,Z1960⟩,⟨Z2757,(R (R Z7187 u16 16) u64 64),Z2757,Z2757⟩⟩,⟨⟨Z474,Z4516,(R Z7788 u116 116),Z474⟩,⟨Z1403,(R (R Z5703 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2091,Z6833,Z2091,Z2091⟩,⟨(R u49 Z2902 49),(R Z7325 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4798 u8 8),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1559 78),Z5818,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2273 107),(R (R Z6926 u16 16) u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3298,(R (R Z7396 u16 16) u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7634 u88 88),(R u1 Z40 1)⟩,⟨Z1006,Z5050,Z1006,Z1006⟩,⟨Z1780,(R Z6448 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z7041 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z257,Z3885,(R Z7713 u116 116),Z257⟩,⟨Z1254,Z5386,Z1254,Z1254⟩,⟨Z1996,Z6751,Z1996,Z1996⟩,⟨(R Z2786 u126 126),(R Z7229 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4600,(R (R Z7811 u64 64) u116 116),(R u107 Z548 107)⟩,⟨(R u26 Z1427 26),Z5731,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2155,Z6853,Z2155,Z2155⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4858 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1603 87),(R (R Z5862 u62 62) u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2314 109),(R (R Z6959 u70 70) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z7518,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R (R Z7651 u64 64) u88 88),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),Z5257,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1853,Z6506,Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z7114 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4092,Z7742,(R u87 Z332 87)⟩,⟨(R u26 Z1311 26),Z5473,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2041,(R Z6775 u16 16),Z2041,Z2041⟩,⟨(R u87 Z2828 87),(R Z7256 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z593,(R (R Z4715 u62 62) u126 126),(R (R Z7836 u64 64) u116 116),Z593⟩,⟨Z1468,Z5757,Z1468,Z1468⟩,⟨(R u43 Z2214 43),Z6878,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3101 124),(R (R Z7361 u16 16) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4879 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1621,(R Z6026 u64 64),Z1621,Z1621⟩,⟨(R u45 Z2331 45),(R (R (R Z6977 u70 70) u88 88) u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7562,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z172,Z3763,(R Z7669 u88 88),Z172⟩,⟨Z1111,(R (R Z5283 u62 62) u126 126),Z1111,Z1111⟩,⟨(R Z1888 u116 116),(R Z6600 u64 64),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u49 Z2688 49),(R (R Z7166 u64 64) u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z397,Z4272,(R Z7767 u64 64),Z397⟩,⟨Z1366,Z5664,Z1366,Z1366⟩,⟨Z2066,Z6814,Z2066,Z2066⟩,⟨Z2859,(R Z7307 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z616,(R Z4772 u8 8),Z616,Z616⟩,⟨Z1506,Z5785,Z1506,Z1506⟩,⟨(R u107 Z2237 107),(R Z6908 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3237,(R (R Z7378 u16 16) u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4935 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1658,(R (R Z6100 u64 64) u70 70),Z1658,Z1658⟩,⟨Z2435,(R Z6995 u70 70),Z2435,Z2435⟩,⟨Z3517,Z7586,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,Z7614,(R u65 Z23 65)⟩,⟨Z971,Z5016,Z971,Z971⟩,⟨Z1754,(R (R Z6292 u16 16) u64 64),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z3830,Z7693,Z192⟩,⟨(R (R u87 Z1198 87) u88 88),Z5366,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1970,(R Z6723 u70 70),Z1970,Z1970⟩,⟨Z2763,(R Z7215 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z496 78),Z4540,(R Z7793 u64 64),(R u78 Z496 78)⟩,⟨Z1409,Z5711,Z1409,Z1409⟩,⟨Z2095,(R Z6838 u64 64),Z2095,Z2095⟩,⟨(R u113 Z2934 113),(R Z7330 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4809 u8 8),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1575,Z5828,Z1575,Z1575⟩,⟨(R u107 Z2277 107),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3314 u126 126),Z7497,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3639,(R Z7639 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1014,Z5198,Z1014,Z1014⟩,⟨(R u43 Z1789 43),(R Z6466 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R Z7058 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z3984 u8 8),(R Z7723 u116 116),(R (R Z271 u8 8) u14 14)⟩,⟨Z1280,Z5397,Z1280,Z1280⟩,⟨Z2015,Z6758,Z2015,Z2015⟩,⟨Z2804,(R Z7234 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z557 107),Z4632,(R Z7818 u116 116),(R u107 Z557 107)⟩,⟨Z1445,Z5737,Z1445,Z1445⟩,⟨Z2178,(R Z6858 u116 116),Z2178,Z2178⟩,⟨(R u107 Z3042 107),(R Z7346 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z756,(R Z4863 u8 8),Z756,Z756⟩,⟨(R u87 Z1607 87),Z5964,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2319 109),(R Z6964 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,Z7532,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R (R Z7655 u88 88) u116 116),(R u65 Z128 65)⟩,⟨(R u87 Z1082 87),Z5261,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1859,(R Z6552 u116 116),Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z7124,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4116 u62 62) u126 126),(R Z7749 u116 116),(R u87 Z336 87)⟩,⟨(R u26 Z1319 26),(R (R Z5492 u62 62) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2047,Z6796,Z2047,Z2047⟩,⟨(R u87 Z2833 87),(R Z7267 u116 116),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z602,(R Z4734 u8 8),(R Z7841 u64 64),Z602⟩,⟨Z1487,(R (R Z5766 u62 62) u126 126),Z1487,Z1487⟩,⟨(R u43 Z2224 43),(R Z6883 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),(R (R Z7365 u16 16) u116 116),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z811,(R (R (R Z4887 u8 8) u62 62) u126 126),Z811,Z811⟩,⟨Z1630,(R Z6048 u70 70),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3460,(R Z7569 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z176,Z3773,(R (R Z7673 u88 88) u116 116),Z176⟩,⟨Z1130,Z5294,Z1130,Z1130⟩,⟨(R u109 Z1918 109),Z6658,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),(R Z7175 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4308 u62 62) u126 126),Z7772,(R (R Z403 u70 70) u88 88)⟩,⟨Z1382,(R (R Z5670 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2079,(R Z6820 u88 88),Z2079,Z2079⟩,⟨(R Z2866 u64 64),(R Z7312 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4779 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1515,Z5792,Z1515,Z1515⟩,⟨(R u107 Z2241 107),(R (R Z6912 u70 70) u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3242,(R (R Z7383 u16 16) u116 116),Z3242,Z3242⟩⟩,⟨⟨(R u82 Z922 82),Z4942,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1667,(R Z6186 u88 88),Z1667,Z1667⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7000 u64 64) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3525,Z7590,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3599,Z7621,(R u65 Z28 65)⟩,⟨(R Z986 u81 81),(R (R Z5027 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1769,(R Z6404 u88 88),Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,Z7701,(R u1 Z200 1)⟩,⟨Z1216,Z5372,Z1216,Z1216⟩,⟨Z1983,(R Z6729 u70 70),Z1983,Z1983⟩,⟨Z2773,Z7220,Z2773,Z2773⟩⟩,⟨⟨(R Z509 u90 90),Z4560,(R Z7798 u116 116),(R Z509 u90 90)⟩,⟨Z1413,Z5716,Z1413,Z1413⟩,⟨Z2099,Z6844,Z2099,Z2099⟩,⟨(R u124 Z2975 124),(R (R Z7334 u16 16) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4840 u8 8),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1582,Z5839,Z1582,Z1582⟩,⟨(R u45 Z2301 45),(R Z6950 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3320,(R Z7503 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3656,(R Z7643 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z5206 u62 62) u126 126),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u107 Z1827 107),(R (R Z6474 u88 88) u116 116),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z7090 u116 116),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z315,(R Z4032 u8 8),Z7728,Z315⟩,⟨Z1299,(R (R Z5406 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2021,(R Z6766 u16 16),Z2021,Z2021⟩,⟨(R u87 Z2817 87),Z7241,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z579,Z4676,(R Z7823 u116 116),Z579⟩,⟨(R u124 Z1449 124),Z5746,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2201,(R Z6868 u64 64),Z2201,Z2201⟩,⟨(R u124 Z3082 124),(R Z7353 u16 16),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z772,(R Z4868 u8 8),Z772,Z772⟩,⟨Z1611,(R Z5984 u88 88),Z1611,Z1611⟩,⟨(R u109 Z2323 109),(R Z6969 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R Z7538 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z156,Z3733,(R (R Z7659 u64 64) u88 88),Z156⟩,⟨Z1097,Z5267,Z1097,Z1097⟩,⟨Z1867,Z6576,Z1867,Z1867⟩,⟨(R Z2649 u60 60),(R Z7136 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z4212,Z7755,(R u87 Z343 87)⟩,⟨(R u26 (R Z1329 u18 18) 26),(R (R Z5504 u62 62) u126 126),(R u26 (R Z1329 u18 18) 26),(R u26 (R Z1329 u18 18) 26)⟩,⟨Z2051,(R Z6801 u116 116),Z2051,Z2051⟩,⟨Z2843,Z7274,Z2843,Z2843⟩⟩,⟨⟨Z607,(R Z4742 u8 8),(R (R Z7847 u64 64) u116 116),Z607⟩,⟨Z1494,(R (R Z5772 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2228 107),(R Z6899 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),(R (R Z7369 u16 16) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4897 u8 8),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6060 u70 70),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6985 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3465,(R Z7574 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z180,Z3795,(R (R Z7677 u64 64) u88 88),Z180⟩,⟨(R u87 Z1186 87),(R (R Z5305 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1931 109),(R Z6700 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R Z7179 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4356,Z7778,(R u65 Z437 65)⟩,⟨Z1388,Z5682,Z1388,Z1388⟩,⟨Z2083,(R (R Z6824 u88 88) u116 116),Z2083,Z2083⟩,⟨Z2880,(R Z7316 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4788 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1519,Z5798,Z1519,Z1519⟩,⟨(R u43 Z2246 43),(R (R Z6918 u16 16) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3258,(R (R Z7388 u16 16) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4951,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R Z1675 u88 88),(R Z6216 u116 116),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨Z2481,(R (R Z7004 u70 70) u116 116),Z2481,Z2481⟩,⟨Z3550,Z7595,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7601,(R u1 Z4 1)⟩,⟨(R Z958 u23 23),(R (R Z5000 u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6262 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2486,(R Z7010 u70 70),Z2486,Z2486⟩⟩,⟨⟨Z185,Z3813,(R Z7682 u88 88),Z185⟩,⟨(R u87 Z1191 87),Z5319,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1955,(R (R Z6715 u16 16) u70 70),Z1955,Z1955⟩,⟨Z2734,(R Z7184 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4496,Z7784,Z459⟩,⟨Z1395,(R (R Z5696 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2088,Z6830,Z2088,Z2088⟩,⟨(R (R Z2891 u88 88) u116 116),(R Z7322 u16 16),(R (R Z2891 u88 88) u116 116),(R (R Z2891 u88 88) u116 116)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4794 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1547,(R (R Z5809 u62 62) u126 126),Z1547,Z1547⟩,⟨(R u107 Z2270 107),(R (R Z6923 u16 16) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3295 124),(R Z7393 u16 16),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R Z7629 u64 64),(R u1 Z36 1)⟩,⟨Z997,(R (R Z5045 u62 62) u126 126),Z997,Z997⟩,⟨Z1775,(R Z6430 u116 116),Z1775,Z1775⟩,⟨(R u113 Z2518 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,Z7708,(R u65 Z237 65)⟩,⟨(R (R Z1225 u8 8) u23 23),(R (R Z5380 u62 62) u126 126),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R Z1993 u70 70),(R Z6743 u116 116),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2783,(R Z7226 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z542 107),Z4588,Z7805,(R u107 Z542 107)⟩,⟨Z1419,(R (R Z5723 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6850,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3018 43),(R (R Z7339 u16 16) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4850 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1599,(R (R Z5852 u62 62) u126 126),Z1599,Z1599⟩,⟨(R u45 Z2311 45),(R Z6955 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3325,(R Z7510 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R Z7648 u88 88),(R u65 Z115 65)⟩,⟨Z1067,Z5248,Z1067,Z1067⟩,⟨Z1847,(R Z6488 u88 88),Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R Z7111 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z329 87),Z4080,(R Z7736 u116 116),(R u87 Z329 87)⟩,⟨(R Z1306 u81 81),(R (R Z5452 u62 62) u126 126),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2032,(R Z6771 u16 16),Z2032,Z2032⟩,⟨(R u87 Z2822 87),Z7250,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4704 u62 62) u126 126),(R Z7831 u64 64),(R Z590 u16 16)⟩,⟨(R Z1460 u90 90),Z5754,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2206,(R Z6873 u64 64),Z2206,Z2206⟩,⟨(R u124 Z3097 124),(R Z7358 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4875 u8 8),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u87 Z1616 87),Z6006,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2328 109),(R (R Z6974 u70 70) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3388,Z7553,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z165,Z3760,(R (R Z7666 u64 64) u88 88),Z165⟩,⟨Z1105,Z5278,Z1105,Z1105⟩,⟨Z1885,(R Z6597 u64 64),Z1885,Z1885⟩,⟨(R Z2654 u60 60),(R Z7157 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z384,Z4240,Z7763,Z384⟩,⟨Z1361,Z5658,Z1361,Z1361⟩,⟨Z2060,Z6811,Z2060,Z2060⟩,⟨Z2852,Z7287,Z2852,Z2852⟩⟩,⟨⟨Z613,(R (R (R Z4749 u8 8) u62 62) u126 126),Z613,Z613⟩,⟨Z1500,(R (R Z5781 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u107 Z2234 107),(R (R Z6905 u70 70) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3234 u64 64),(R Z7374 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z821,Z4926,Z821,Z821⟩,⟨Z1654,(R Z6088 u70 70),Z1654,Z1654⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6991 u64 64) u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3505,Z7581,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7611 u64 64),(R u65 Z19 65)⟩,⟨(R u87 Z968 87),Z5011,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1742,(R Z6278 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R (R Z7017 u70 70) u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z3825,(R (R Z7687 u64 64) u88 88),Z189⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5361 u62 62) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1962,(R Z6720 u70 70),Z1962,Z1962⟩,⟨(R Z2758 u62 62),(R Z7203 u88 88),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u26 Z475 26),Z4520,(R (R Z7790 u64 64) u116 116),(R u26 Z475 26)⟩,⟨Z1404,(R (R Z5707 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2092,(R Z6834 u116 116),Z2092,Z2092⟩,⟨(R u113 Z2921 113),(R Z7326 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4805 u8 8),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5819,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z6927 u16 16) u70 70) u116 116),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3307 124),(R (R Z7397 u16 16) u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7636 u88 88),(R u1 Z42 1)⟩,⟨Z1007,(R (R Z5052 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1781,(R Z6452 u88 88),Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z7043,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3886,Z7714,(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1255 26),Z5391,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2002,(R Z6752 u88 88),Z2002,Z2002⟩,⟨Z2787,(R Z7231 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4616 u62 62) u126 126),(R Z7814 u64 64),(R u107 Z551 107)⟩,⟨Z1430,Z5733,Z1430,Z1430⟩,⟨Z2175,(R Z6855 u64 64),Z2175,Z2175⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7343 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z750,(R Z4859 u8 8),Z750,Z750⟩,⟨Z1604,(R (R Z5864 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u109 Z2315 109),(R Z6960 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R Z7526 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R Z7652 u88 88),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),Z5258,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1856,Z6518,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z7116 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z333,Z4096,(R Z7743 u116 116),Z333⟩,⟨(R u26 Z1313 26),(R (R Z5479 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2043,(R Z6777 u16 16),Z2043,Z2043⟩,⟨(R u87 Z2829 87),Z7261,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z594,(R (R Z4716 u62 62) u126 126),Z7837,Z594⟩,⟨Z1471,(R (R Z5759 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2221 43),Z6879,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7362 u16 16),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z808,(R (R (R Z4881 u8 8) u62 62) u126 126),Z808,Z808⟩,⟨Z1625,(R Z6034 u70 70),Z1625,Z1625⟩,⟨(R u45 Z2334 45),(R (R Z6978 u70 70) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,(R Z7563 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z173,Z3764,(R Z7670 u88 88),Z173⟩,⟨Z1115,Z5287,Z1115,Z1115⟩,⟨(R Z1889 u116 116),Z6640,(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u49 Z2694 49),Z7168,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4280,Z7769,(R (R Z400 u70 70) u88 88)⟩,⟨Z1367,Z5665,Z1367,Z1367⟩,⟨Z2076,(R Z6817 u64 64),Z2076,Z2076⟩,⟨(R Z2861 u64 64),(R (R Z7308 u16 16) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z617,(R Z4773 u8 8),Z617,Z617⟩,⟨Z1507,(R (R Z5788 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2238 107),(R Z6909 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3238,(R Z7379 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4936,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1661,(R Z6124 u88 88),Z1661,Z1661⟩,⟨(R Z2456 u64 64),(R (R Z6996 u70 70) u116 116),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3519,(R Z7587 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7617 u64 64),(R u65 Z24 65)⟩,⟨(R u87 Z979 87),(R (R Z5019 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R (R Z7022 u70 70) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z3831,(R Z7696 u64 64),Z193⟩,⟨(R (R u87 Z1199 87) u88 88),Z5367,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1972,(R Z6725 u70 70),Z1972,Z1972⟩,⟨Z2764,Z7216,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4548 u62 62) u126 126),(R Z7795 u64 64),(R u78 Z498 78)⟩,⟨Z1410,Z5712,Z1410,Z1410⟩,⟨Z2096,Z6839,Z2096,Z2096⟩,⟨(R u113 Z2937 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (R Z4811 u8 8) u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1576,(R (R Z5830 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6946 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3317,(R Z7500 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7640 u88 88),(R u65 Z65 65)⟩,⟨(R u82 Z1017 82),Z5202,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u107 Z1815 107),(R Z6468 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z7059 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4004 u8 8),(R Z7724 u116 116),(R Z272 u14 14)⟩,⟨Z1292,Z5399,Z1292,Z1292⟩,⟨Z2017,Z6760,Z2017,Z2017⟩,⟨(R Z2809 u23 23),(R Z7235 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4644 u62 62) u126 126),Z7819,(R u107 Z558 107)⟩,⟨(R u124 Z1446 124),(R (R Z5741 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2195,Z6859,Z2195,Z2195⟩,⟨(R u107 Z3044 107),(R (R Z7348 u16 16) u116 116),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z758,(R Z4864 u8 8),Z758,Z758⟩,⟨Z1608,(R Z5968 u16 16),Z1608,Z1608⟩,⟨(R u109 Z2320 109),(R Z6965 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,Z7533,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R Z7656 u88 88),(R u65 Z130 65)⟩,⟨(R u87 Z1083 87),Z5262,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1862,Z6554,Z1862,Z1862⟩,⟨(R Z2626 u116 116),Z7128,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u87 Z340 87),Z4120,Z7750,(R u87 Z340 87)⟩,⟨(R u26 Z1320 26),(R (R Z5497 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2048,Z6797,Z2048,Z2048⟩,⟨Z2834,Z7268,Z2834,Z2834⟩⟩,⟨⟨Z603,(R Z4735 u8 8),(R Z7843 u116 116),Z603⟩,⟨Z1488,Z5768,Z1488,Z1488⟩,⟨(R u43 Z2225 43),(R (R Z6889 u70 70) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),(R Z7366 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z812,(R (R (R Z4892 u8 8) u62 62) u126 126),Z812,Z812⟩,⟨Z1636,(R Z6050 u70 70),Z1636,Z1636⟩,⟨(R u109 Z2360 109),(R Z6982 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,(R Z7571 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z177,Z3774,(R Z7674 u88 88),Z177⟩,⟨(R u82 Z1139 82),(R (R Z5296 u62 62) u126 126),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u109 Z1924 109),(R Z6672 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4312,(R Z7775 u64 64),(R (R Z405 u70 70) u88 88)⟩,⟨Z1383,Z5671,Z1383,Z1383⟩,⟨Z2080,(R Z6821 u88 88),Z2080,Z2080⟩,⟨Z2868,(R Z7313 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u45 Z634 45),(R Z4780 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1516,(R (R Z5794 u62 62) u126 126),Z1516,Z1516⟩,⟨Z2242,(R Z6913 u70 70),Z2242,Z2242⟩,⟨Z3246,(R Z7384 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u82 Z925 82),Z4944,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1670,(R Z6188 u88 88),Z1670,Z1670⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7001 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3545,Z7591,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7622 u64 64),(R u65 Z30 65)⟩,⟨Z989,Z5032,Z989,Z989⟩,⟨Z1770,Z6406,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R Z7027 u70 70) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,Z7702,(R u1 Z206 1)⟩,⟨Z1219,Z5375,Z1219,Z1219⟩,⟨Z1986,(R (R Z6730 u64 64) u70 70),Z1986,Z1986⟩,⟨Z2776,Z7221,Z2776,Z2776⟩⟩,⟨⟨Z512,Z4568,Z7799,Z512⟩,⟨(R u26 Z1414 26),Z5718,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2100,Z6846,Z2100,Z2100⟩,⟨(R u124 Z2986 124),(R (R Z7335 u16 16) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4844 u8 8),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1584,(R (R Z5841 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u45 Z2307 45),(R Z6951 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3321,(R Z7505 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3660,(R Z7644 u88 88),Z88⟩,⟨Z1042,Z5207,Z1042,Z1042⟩,⟨(R u107 Z1828 107),(R (R Z6476 u88 88) u116 116),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z7095 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z318,(R (R (R Z4041 u8 8) u62 62) u126 126),(R Z7729 u64 64),Z318⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5410 u62 62) u126 126),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2023,(R (R Z6767 u16 16) u88 88),Z2023,Z2023⟩,⟨Z2818,(R Z7243 u116 116),Z2818,Z2818⟩⟩,⟨⟨(R Z586 u16 16),Z4680,(R Z7824 u116 116),(R Z586 u16 16)⟩,⟨Z1456,(R (R Z5748 u62 62) u126 126),Z1456,Z1456⟩,⟨Z2202,(R Z6869 u116 116),Z2202,Z2202⟩,⟨(R u124 Z3085 124),(R Z7354 u16 16),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z773,(R Z4869 u8 8),Z773,Z773⟩,⟨(R u87 Z1612 87),Z5988,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2324 109),(R (R Z6970 u64 64) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,(R Z7545 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3735,(R Z7660 u88 88),Z161⟩,⟨Z1098,Z5272,Z1098,Z1098⟩,⟨Z1870,(R Z6582 u116 116),Z1870,Z1870⟩,⟨(R Z2650 u60 60),Z7138,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z344,Z4216,Z7756,Z344⟩,⟨(R u26 Z1330 26),(R (R Z5508 u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2052,(R Z6805 u64 64),Z2052,Z2052⟩,⟨Z2844,Z7279,Z2844,Z2844⟩⟩,⟨⟨Z608,(R Z4743 u8 8),(R (R Z7848 u64 64) u116 116),Z608⟩,⟨Z1496,Z5773,Z1496,Z1496⟩,⟨(R u107 Z2229 107),(R (R Z6900 u64 64) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),(R Z7370 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z817 78),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6062 u70 70),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6986 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3467,(R Z7576 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z181,Z3799,(R (R Z7678 u88 88) u116 116),Z181⟩,⟨(R u87 Z1187 87),Z5306,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1936 109),Z6704,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2720 113),(R Z7180 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4364 u62 62) u126 126),Z7779,(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5685 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2084,(R Z6825 u88 88),Z2084,Z2084⟩,⟨(R Z2887 u116 116),(R Z7318 u16 16),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4789 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1520 26),(R (R Z5800 u62 62) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2247 43),(R (R Z6919 u16 16) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3260,(R (R Z7389 u16 16) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R Z4964 u62 62) u126 126),(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R u82 (R Z933 u81 81) 82) u90 90)⟩,⟨(R Z1676 u88 88),Z6218,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2482,(R Z7005 u70 70),Z2482,Z2482⟩,⟨Z3551,(R Z7596 u64 64),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,Z7603,(R u1 Z8 1)⟩,⟨(R Z959 u23 23),Z5002,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6264 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z7011 u70 70) u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3816,(R Z7683 u88 88),Z186⟩,⟨(R u87 Z1192 87),(R (R Z5325 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1956,(R Z6717 u70 70),Z1956,Z1956⟩,⟨Z2750,(R Z7185 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z463,(R (R Z4508 u62 62) u126 126),(R Z7786 u64 64),Z463⟩,⟨Z1397,(R (R Z5700 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2089,Z6831,Z2089,Z2089⟩,⟨(R (R Z2892 u88 88) u116 116),(R Z7323 u16 16),(R (R Z2892 u88 88) u116 116),(R (R Z2892 u88 88) u116 116)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4795 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1548 78),(R (R Z5812 u62 62) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6924 u16 16) u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3296 124),(R (R Z7394 u16 16) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7632 u64 64),(R u1 Z37 1)⟩,⟨Z998,Z5046,Z998,Z998⟩,⟨Z1778,Z6434,Z1778,Z1778⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7034 u70 70),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R Z7711 u64 64),(R u65 Z239 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5381,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R Z1994 u70 70),(R Z6747 u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2784 u126 126),(R Z7227 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4592,(R Z7807 u64 64),(R u107 Z545 107)⟩,⟨(R u26 Z1424 26),Z5724,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6851 u116 116),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7340 u16 16) u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4854 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1600 87),(R (R Z5855 u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2312 45),(R Z6957 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3326,(R (R Z7511 u64 64) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7649 u88 88),(R u65 Z116 65)⟩,⟨(R Z1068 u23 23),Z5253,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1849,(R (R Z6490 u64 64) u88 88),Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z7112 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z4084,Z7737,Z330⟩,⟨(R u26 Z1308 26),(R (R Z5462 u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2034,(R Z6772 u16 16),Z2034,Z2034⟩,⟨(R u87 Z2823 87),(R Z7252 u116 116),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z591 u16 16),Z4708,(R Z7833 u116 116),(R Z591 u16 16)⟩,⟨Z1466,Z5755,Z1466,Z1466⟩,⟨(R u43 Z2212 43),(R Z6874 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7359 u16 16),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4876 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1617,Z6008,Z1617,Z1617⟩,⟨Z2329,(R (R Z6975 u70 70) u88 88),Z2329,Z2329⟩,⟨Z3432,(R Z7556 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3761,(R Z7667 u88 88),(R Z166 u8 8)⟩,⟨Z1109,Z5280,Z1109,Z1109⟩,⟨(R Z1886 u116 116),(R Z6598 u64 64),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2681,Z7159,Z2681,Z2681⟩⟩,⟨⟨Z386,(R (R Z4248 u62 62) u126 126),Z7764,Z386⟩,⟨Z1362,(R (R Z5661 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2061,Z6812,Z2061,Z2061⟩,⟨Z2853,Z7288,Z2853,Z2853⟩⟩,⟨⟨Z614,(R Z4750 u8 8),Z614,Z614⟩,⟨Z1501,Z5782,Z1501,Z1501⟩,⟨(R u107 Z2235 107),(R Z6906 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3235 u64 64),(R Z7375 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z822,Z4927,Z822,Z822⟩,⟨Z1655,(R Z6094 u70 70),Z1655,Z1655⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6992 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3506,(R Z7583 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7612,(R u65 Z20 65)⟩,⟨(R u87 Z969 87),Z5013,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1743,(R Z6280 u16 16),Z1743,Z1743⟩,⟨(R u49 Z2497 49),(R Z7018 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z190,Z3826,Z7689,Z190⟩,⟨(R (R u87 Z1196 87) u88 88),Z5363,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1964,(R Z6721 u70 70),Z1964,Z1964⟩,⟨(R Z2759 u62 62),Z7211,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 Z486 78),Z4524,Z7791,(R u78 Z486 78)⟩,⟨Z1407,Z5709,Z1407,Z1407⟩,⟨Z2093,Z6835,Z2093,Z2093⟩,⟨(R u113 Z2924 113),(R (R Z7327 u16 16) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4806 u8 8),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1572,(R (R Z5821 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u107 Z2275 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3308 124),(R Z7489 u88 88),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7637 u88 88),(R u1 Z44 1)⟩,⟨Z1008,(R (R Z5056 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1782,(R Z6454 u88 88),Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z7045,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3910,(R Z7718 u116 116),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1258 26),Z5393,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2006,Z6754,Z2006,Z2006⟩,⟨Z2795,(R Z7232 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z554 107),Z4620,(R Z7816 u64 64),(R u107 Z554 107)⟩,⟨(R Z1438 u60 60),Z5734,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2176,Z6856,Z2176,Z2176⟩,⟨(R u107 Z3037 107),(R Z7344 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z753,(R Z4860 u8 8),Z753,Z753⟩,⟨Z1605,(R (R Z5868 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u109 Z2316 109),(R Z6961 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,(R Z7530 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R Z7653 u88 88),(R u65 Z126 65)⟩,⟨Z1076,Z5259,Z1076,Z1076⟩,⟨Z1857,Z6520,Z1857,Z1857⟩,⟨(R u113 Z2614 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4104,(R Z7747 u64 64),(R u87 Z334 87)⟩,⟨(R u26 Z1314 26),Z5484,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2044,(R (R Z6778 u16 16) u64 64),Z2044,Z2044⟩,⟨(R u87 Z2831 87),(R Z7264 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z597,Z4720,Z7838,Z597⟩,⟨Z1477,Z5761,Z1477,Z1477⟩,⟨(R u43 Z2222 43),(R Z6880 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R Z7363 u16 16),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z809,(R Z4884 u8 8),Z809,Z809⟩,⟨Z1626,(R (R Z6038 u16 16) u70 70),Z1626,Z1626⟩,⟨(R u109 Z2356 109),(R (R Z6979 u70 70) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3437,(R Z7567 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z174,Z3767,(R Z7671 u88 88),Z174⟩,⟨(R u82 Z1126 82),(R (R Z5290 u62 62) u126 126),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1890,Z6646,Z1890,Z1890⟩,⟨(R u49 Z2699 49),(R Z7169 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z401 u70 70),Z4284,Z7770,(R Z401 u70 70)⟩,⟨Z1371,Z5666,Z1371,Z1371⟩,⟨Z2077,(R Z6818 u88 88),Z2077,Z2077⟩,⟨(R Z2864 u64 64),(R Z7309 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z618,(R Z4774 u8 8),Z618,Z618⟩,⟨Z1513,Z5789,Z1513,Z1513⟩,⟨(R u107 Z2239 107),(R Z6910 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3239,(R Z7381 u16 16),Z3239,Z3239⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4940,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1663,(R Z6170 u16 16),Z1663,Z1663⟩,⟨(R Z2457 u16 16),(R Z6997 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3521,Z7588,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7618 u116 116),(R u65 Z25 65)⟩,⟨(R u87 Z980 87),Z5020,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1756,(R Z6356 u88 88),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z7023 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3854,Z7699,Z194⟩,⟨Z1212,Z5368,Z1212,Z1212⟩,⟨Z1975,(R (R Z6726 u70 70) u116 116),Z1975,Z1975⟩,⟨Z2770,Z7217,Z2770,Z2770⟩⟩,⟨⟨Z500,Z4552,(R Z7796 u64 64),Z500⟩,⟨Z1411,Z5713,Z1411,Z1411⟩,⟨Z2097,Z6842,Z2097,Z2097⟩,⟨Z2942,(R (R Z7332 u16 16) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z4838 u8 8),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1578,(R (R Z5833 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u45 Z2299 45),(R (R Z6947 u70 70) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R Z7501 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3653,(R Z7641 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1018 82),Z5203,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u107 Z1818 107),(R Z6470 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z7083 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4008 u8 8),(R (R Z7726 u64 64) u116 116),(R (R Z273 u8 8) u14 14)⟩,⟨Z1293,(R (R Z5401 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2018,(R Z6763 u64 64),Z2018,Z2018⟩,⟨(R Z2810 u23 23),(R Z7236 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z559,Z4648,Z7820,Z559⟩,⟨Z1447,Z5743,Z1447,Z1447⟩,⟨Z2196,(R Z6862 u64 64),Z2196,Z2196⟩,⟨(R u107 Z3045 107),(R Z7349 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z761,(R (R (R Z4866 u8 8) u62 62) u126 126),Z761,Z761⟩,⟨(R u87 Z1609 87),Z5978,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2321 109),(R (R Z6966 u70 70) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R Z7534 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7657 u88 88),Z139⟩,⟨(R Z1093 u81 81),Z5263,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1863,Z6556,Z1863,Z1863⟩,⟨Z2634,Z7131,Z2634,Z2634⟩⟩,⟨⟨Z341,Z4196,(R Z7753 u64 64),Z341⟩,⟨(R u26 Z1323 26),(R (R Z5501 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2049,Z6798,Z2049,Z2049⟩,⟨Z2840,(R Z7271 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z605,(R Z4740 u8 8),(R Z7844 u116 116),Z605⟩,⟨Z1489,Z5769,Z1489,Z1489⟩,⟨(R u107 Z2226 107),(R Z6892 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),(R Z7367 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4894 u8 8),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1646 u16 16),(R (R Z6056 u70 70) u88 88),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6983 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3463,(R Z7572 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z178,Z3793,(R Z7675 u88 88),Z178⟩,⟨(R (R Z1145 u70 70) u88 88),Z5298,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1925 109),(R (R Z6688 u64 64) u116 116),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),(R Z7177 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4336,Z7776,(R u1 Z414 1)⟩,⟨Z1385,Z5675,Z1385,Z1385⟩,⟨Z2081,(R Z6822 u88 88),Z2081,Z2081⟩,⟨Z2869,(R Z7314 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1517,Z5796,Z1517,Z1517⟩,⟨(R u43 Z2243 43),(R Z6915 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3252,(R Z7385 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),Z4947,(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨(R Z1672 u88 88),Z6206,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨Z2479,(R Z7002 u70 70),Z2479,Z2479⟩,⟨Z3546,(R Z7592 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7623 u116 116),(R u65 Z32 65)⟩,⟨Z994,(R (R Z5034 u62 62) u126 126),Z994,Z994⟩,⟨Z1771,Z6410,Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R (R Z7029 u70 70) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3875,(R Z7704 u64 64),(R u65 Z231 65)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5376,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z1990,Z6734,Z1990,Z1990⟩,⟨Z2779,(R Z7222 u116 116),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z519 43),Z4572,(R Z7802 u64 64),(R u43 Z519 43)⟩,⟨(R u26 Z1415 26),Z5719,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2101,(R Z6847 u64 64),Z2101,Z2101⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7336 u16 16) u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1585,Z5843,Z1585,Z1585⟩,⟨(R u45 Z2308 45),(R Z6952 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3322,(R Z7506 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R Z7645 u88 88),(R u1 Z89 1)⟩,⟨(R Z1063 u23 23),Z5217,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1830 107),(R Z6478 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z7106 u64 64),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z4043 u8 8) u62 62) u126 126),Z7733,(R (R Z321 u8 8) u23 23)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5411,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2025,(R Z6768 u16 16),Z2025,Z2025⟩,⟨Z2819,Z7244,Z2819,Z2819⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4688 u62 62) u126 126),(R (R Z7826 u64 64) u116 116),(R Z587 u16 16)⟩,⟨(R u124 Z1457 124),Z5749,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2203,Z6870,Z2203,Z2203⟩,⟨(R u124 Z3090 124),(R Z7355 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z774,(R Z4871 u8 8),Z774,Z774⟩,⟨(R u87 Z1613 87),Z5992,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2325 109),(R (R Z6971 u70 70) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3378,Z7546,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z7661 u88 88),(R Z162 u8 8)⟩,⟨Z1099,Z5273,Z1099,Z1099⟩,⟨Z1876,(R Z6584 u116 116),Z1876,Z1876⟩,⟨Z2651,Z7141,Z2651,Z2651⟩⟩,⟨⟨(R u87 Z345 87),Z4220,(R Z7759 u116 116),(R u87 Z345 87)⟩,⟨(R u26 (R Z1331 u18 18) 26),Z5653,(R u26 (R Z1331 u18 18) 26),(R u26 (R Z1331 u18 18) 26)⟩,⟨Z2054,(R Z6806 u88 88),Z2054,Z2054⟩,⟨Z2846,(R Z7283 u116 116),Z2846,Z2846⟩⟩,⟨⟨Z610,(R Z4744 u8 8),Z7849,Z610⟩,⟨Z1497,Z5774,Z1497,Z1497⟩,⟨(R u107 Z2230 107),(R (R Z6901 u16 16) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u126 126),(R Z7371 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4900 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6064 u70 70),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6987 u70 70) u116 116),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3498,(R (R Z7577 u64 64) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z182,Z3800,(R (R Z7679 u88 88) u116 116),Z182⟩,⟨(R u87 Z1188 87),(R (R Z5308 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1939,(R Z6708 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z7181 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4472,(R Z7781 u64 64),(R u65 Z446 65)⟩,⟨Z1391,Z5686,Z1391,Z1391⟩,⟨Z2085,(R Z6827 u88 88),Z2085,Z2085⟩,⟨(R (R Z2888 u88 88) u116 116),(R (R Z7319 u16 16) u64 64),(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4790 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1524 26),Z5803,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2249 43),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3261,(R (R Z7390 u16 16) u116 116),Z3261,Z3261⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u90 90),Z4991,(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R u82 (R Z934 u81 81) 82) u90 90)⟩,⟨(R Z1677 u88 88),(R Z6244 u16 16),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨Z2483,(R Z7006 u70 70),Z2483,Z2483⟩,⟨Z3555,Z7598,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3569,(R Z7604 u64 64),(R u1 Z11 1)⟩,⟨Z960,Z5007,Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6266 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z7015 u64 64) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3817,(R (R Z7684 u64 64) u88 88),Z187⟩,⟨(R u87 Z1193 87),Z5353,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1959,(R Z6718 u70 70),Z1959,Z1959⟩,⟨Z2753,(R Z7186 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u26 Z473 26),Z4512,(R Z7787 u116 116),(R u26 Z473 26)⟩,⟨Z1398,Z5701,Z1398,Z1398⟩,⟨Z2090,Z6832,Z2090,Z2090⟩,⟨Z2893,(R Z7324 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4797 u8 8) u62 62) u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1553 78),(R (R Z5816 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2272 107),(R (R Z6925 u16 16) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3297 124),(R Z7395 u16 16),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7633 u88 88),(R u1 Z39 1)⟩,⟨Z999,(R (R Z5049 u62 62) u126 126),Z999,Z999⟩,⟨Z1779,Z6442,Z1779,Z1779⟩,⟨Z2522,(R (R Z7036 u64 64) u70 70),Z2522,Z2522⟩⟩,⟨⟨(R Z244 u70 70),Z3884,Z7712,(R Z244 u70 70)⟩,⟨(R Z1227 u8 8),Z5384,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z1995 u70 70),(R Z6748 u16 16),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2785 u126 126),(R Z7228 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4596,(R Z7808 u116 116),(R u107 Z547 107)⟩,⟨(R u26 Z1425 26),(R (R Z5730 u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6852,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7341 u16 16) u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4857 u8 8) u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1602,(R (R Z5858 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u109 Z2313 109),(R (R Z6958 u64 64) u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7514,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R Z7650 u88 88),(R u65 Z117 65)⟩,⟨(R u87 Z1070 87),(R (R Z5256 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1850,(R (R Z6492 u64 64) u88 88),Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z7113 u88 88) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z4088,(R Z7740 u64 64),Z331⟩,⟨(R u26 Z1310 26),(R (R Z5471 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2038,(R (R Z6774 u16 16) u116 116),Z2038,Z2038⟩,⟨Z2827,Z7253,Z2827,Z2827⟩⟩,⟨⟨Z592,(R (R Z4713 u62 62) u126 126),(R Z7834 u116 116),Z592⟩,⟨Z1467,Z5756,Z1467,Z1467⟩,⟨(R u43 Z2213 43),(R (R Z6877 u64 64) u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7360 u16 16),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4878 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1618 87),(R Z6012 u116 116),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),(R (R Z6976 u70 70) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,(R (R Z7560 u64 64) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3762,(R (R Z7668 u88 88) u116 116),(R Z167 u8 8)⟩,⟨Z1110,Z5281,Z1110,Z1110⟩,⟨(R Z1887 u116 116),(R Z6599 u64 64),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u49 Z2682 49),(R Z7162 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z388,Z4252,(R Z7765 u64 64),Z388⟩,⟨Z1365,Z5662,Z1365,Z1365⟩,⟨Z2063,(R Z6813 u116 116),Z2063,Z2063⟩,⟨Z2856,(R Z7289 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z615,(R Z4768 u8 8),Z615,Z615⟩,⟨Z1503,(R (R Z5784 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u107 Z2236 107),(R Z6907 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3236 u64 64),(R (R Z7376 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z828,Z4932,Z828,Z828⟩,⟨Z1657,(R (R Z6098 u64 64) u70 70),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6994 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3510,Z7584,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7613 u116 116),(R u65 Z21 65)⟩,⟨Z970,Z5014,Z970,Z970⟩,⟨Z1744,(R Z6286 u16 16),Z1744,Z1744⟩,⟨(R u49 Z2505 49),(R Z7020 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3829,Z7691,Z191⟩,⟨(R (R u87 Z1197 87) u88 88),Z5364,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1967,(R Z6722 u70 70),Z1967,Z1967⟩,⟨(R Z2760 u62 62),(R Z7214 u64 64),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u78 Z492 78),Z4536,Z7792,(R u78 Z492 78)⟩,⟨Z1408,Z5710,Z1408,Z1408⟩,⟨Z2094,Z6836,Z2094,Z2094⟩,⟨(R u113 Z2928 113),(R Z7328 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4808 u8 8),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1573,(R (R Z5826 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6930 u16 16) u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3309 124),Z7490,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R (R Z7638 u88 88) u116 116),(R u65 Z63 65)⟩,⟨Z1009,Z5197,Z1009,Z1009⟩,⟨Z1784,(R Z6456 u88 88),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z7049,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3930,Z7719,(R Z270 u8 8)⟩,⟨(R u26 Z1261 26),(R (R Z5395 u62 62) u126 126),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2012,Z6756,Z2012,Z2012⟩,⟨Z2801,(R (R Z7233 u88 88) u116 116),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z556 107),Z4624,(R Z7817 u64 64),(R u107 Z556 107)⟩,⟨Z1444,(R (R Z5736 u62 62) u126 126),Z1444,Z1444⟩,⟨Z2177,Z6857,Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R Z7345 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z755,(R Z4861 u8 8),Z755,Z755⟩,⟨(R u87 Z1606 87),(R (R Z5871 u62 62) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2317 109),(R Z6962 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,Z7531,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R Z7654 u88 88),(R u65 Z127 65)⟩,⟨Z1077,Z5260,Z1077,Z1077⟩,⟨Z1858,Z6540,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z7123 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z4108,Z7748,Z335⟩,⟨(R u26 Z1317 26),(R (R Z5486 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2046,(R Z6794 u88 88),Z2046,Z2046⟩,⟨(R u87 Z2832 87),Z7265,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z599,(R (R Z4732 u62 62) u126 126),(R Z7839 u64 64),Z599⟩,⟨Z1480,Z5763,Z1480,Z1480⟩,⟨(R u43 Z2223 43),(R Z6882 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7364 u16 16),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z810,(R Z4885 u8 8),Z810,Z810⟩,⟨Z1627,(R (R Z6040 u16 16) u70 70),Z1627,Z1627⟩,⟨(R u109 Z2357 109),(R (R Z6980 u70 70) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3439,(R Z7568 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z175,Z3769,(R (R Z7672 u64 64) u88 88),Z175⟩,⟨(R u82 Z1128 82),Z5293,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u45 Z1892 45),Z6648,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z7174 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4300,(R Z7771 u116 116),(R (R Z402 u70 70) u88 88)⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨Z2078,(R Z6819 u88 88),Z2078,Z2078⟩,⟨(R Z2865 u64 64),(R Z7310 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4775 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1514,Z5791,Z1514,Z1514⟩,⟨(R u107 Z2240 107),(R Z6911 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3241,(R (R Z7382 u16 16) u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u82 Z921 82),Z4941,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1664,Z6182,Z1664,Z1664⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6999 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3524,Z7589,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7619,(R u65 Z27 65)⟩,⟨Z982,Z5024,Z982,Z982⟩,⟨Z1768,(R Z6402 u88 88),Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R Z7025 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R Z7700 u116 116),(R u1 Z195 1)⟩,⟨Z1214,(R (R Z5371 u62 62) u126 126),Z1214,Z1214⟩,⟨Z1981,(R Z6727 u70 70),Z1981,Z1981⟩,⟨Z2772,Z7218,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z503 78),Z4556,Z7797,(R u78 Z503 78)⟩,⟨Z1412,(R (R Z5715 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2098,(R Z6843 u116 116),Z2098,Z2098⟩,⟨Z2946,(R (R Z7333 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4839 u8 8),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1579,(R (R Z5837 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2300 45),(R Z6948 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3319,(R Z7502 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R (R Z7642 u64 64) u88 88),(R u65 Z70 65)⟩,⟨(R u82 Z1029 82),Z5204,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u107 Z1819 107),(R Z6472 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z7087,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,(R Z4012 u8 8),Z7727,Z300⟩,⟨Z1296,Z5404,Z1296,Z1296⟩,⟨Z2020,(R Z6765 u16 16),Z2020,Z2020⟩,⟨Z2815,(R (R Z7237 u64 64) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z565,(R (R Z4668 u62 62) u126 126),(R Z7822 u64 64),Z565⟩,⟨(R u124 Z1448 124),(R (R Z5745 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2200,Z6863,Z2200,Z2200⟩,⟨(R u124 Z3079 124),(R Z7351 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z767,(R Z4867 u8 8),Z767,Z767⟩,⟨Z1610,(R Z5982 u88 88),Z1610,Z1610⟩,⟨(R u109 Z2322 109),(R Z6967 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,Z7535,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7658 u88 88),Z141⟩,⟨Z1095,(R (R Z5266 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1864,Z6574,Z1864,Z1864⟩,⟨Z2647,Z7133,Z2647,Z2647⟩⟩,⟨⟨(R u87 Z342 87),Z4208,(R Z7754 u116 116),(R u87 Z342 87)⟩,⟨(R u26 Z1326 26),Z5502,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2050,Z6800,Z2050,Z2050⟩,⟨Z2841,Z7272,Z2841,Z2841⟩⟩,⟨⟨Z606,(R Z4741 u8 8),(R (R Z7845 u64 64) u116 116),Z606⟩,⟨Z1493,Z5770,Z1493,Z1493⟩,⟨(R u107 Z2227 107),(R Z6895 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),(R Z7368 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z815 78),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1647 u64 64),(R Z6058 u70 70),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6984 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3464,(R (R Z7573 u88 88) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z179,Z3794,(R Z7676 u88 88),Z179⟩,⟨(R u87 Z1185 87),(R (R Z5301 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1930 109),Z6694,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R Z7178 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4337,(R Z7777 u116 116),(R u65 Z434 65)⟩,⟨Z1387,(R (R Z5678 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2082,(R Z6823 u88 88),Z2082,Z2082⟩,⟨Z2874,(R (R Z7315 u16 16) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4783 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1518,Z5797,Z1518,Z1518⟩,⟨(R u43 Z2244 43),(R (R Z6916 u64 64) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3255,(R (R Z7387 u16 16) u64 64),Z3255,Z3255⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R Z4950 u62 62) u126 126),(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨(R Z1673 u88 88),Z6208,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨Z2480,(R Z7003 u70 70),Z2480,Z2480⟩,⟨Z3547,Z7593,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3615,(R (R Z7626 u64 64) u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨Z995,Z5035,Z995,Z995⟩,⟨Z1772,Z6414,Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R (R (R Z7030 u64 64) u70 70) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,Z7705,(R u65 Z232 65)⟩,⟨(R Z1223 u23 23),Z5377,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z1991 u70 70),(R Z6736 u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2781 u126 126),Z7223,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4576,(R Z7803 u116 116),(R u43 Z522 43)⟩,⟨(R u26 Z1416 26),Z5720,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6848,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,(R (R Z7337 u16 16) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4848 u8 8),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1588,(R (R Z5845 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u45 Z2309 45),(R Z6953 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3323,(R (R Z7507 u88 88) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R Z7646 u88 88),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),(R (R Z5220 u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1833,(R Z6482 u88 88),Z1833,Z1833⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z7108 u88 88),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R Z4044 u8 8) u62 62) u126 126),Z7734,(R (R Z323 u8 8) u23 23)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5413 u62 62) u126 126),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2028,(R Z6769 u16 16),Z2028,Z2028⟩,⟨(R u87 Z2820 87),(R Z7247 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z588 u16 16),Z4692,Z7828,(R Z588 u16 16)⟩,⟨(R u124 Z1458 124),(R (R Z5752 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2204,Z6871,Z2204,Z2204⟩,⟨(R u124 Z3091 124),(R Z7356 u16 16),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z775,(R Z4872 u8 8),Z775,Z775⟩,⟨Z1614,Z5994,Z1614,Z1614⟩,⟨(R u109 Z2326 109),(R (R Z6972 u70 70) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3380,(R Z7551 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3758,(R (R Z7662 u88 88) u116 116),(R Z163 u8 8)⟩,⟨Z1103,(R (R Z5275 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1878,Z6585,Z1878,Z1878⟩,⟨(R Z2652 u60 60),(R Z7144 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z346 87),Z4224,(R Z7760 u116 116),(R u87 Z346 87)⟩,⟨(R u26 (R Z1333 u18 18) 26),Z5654,(R u26 (R Z1333 u18 18) 26),(R u26 (R Z1333 u18 18) 26)⟩,⟨Z2055,Z6807,Z2055,Z2055⟩,⟨Z2847,(R Z7284 u116 116),Z2847,Z2847⟩⟩,⟨⟨Z611,(R Z4746 u8 8),(R Z7850 u64 64),Z611⟩,⟨Z1498,(R (R Z5777 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2232 107),(R Z6903 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,(R (R Z7372 u16 16) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6076 u70 70),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6988 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3500,Z7578,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z183,Z3810,(R (R Z7680 u88 88) u116 116),Z183⟩,⟨(R u87 Z1189 87),Z5309,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1943,(R Z6713 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z7182 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4476,(R Z7782 u116 116),(R u65 Z449 65)⟩,⟨Z1392,(R (R Z5691 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2086,(R (R Z6828 u64 64) u88 88),Z2086,Z2086⟩,⟨(R (R Z2889 u88 88) u116 116),(R (R Z7320 u16 16) u88 88),(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4791 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1530 26),(R (R Z5805 u62 62) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2251 43),(R (R Z6921 u16 16) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3262,(R (R (R Z7391 u16 16) u64 64) u116 116),Z3262,Z3262⟩⟩,⟨⟨Z936,Z4992,Z936,Z936⟩,⟨Z1678,(R Z6254 u16 16),Z1678,Z1678⟩,⟨Z2484,(R Z7007 u70 70),Z2484,Z2484⟩,⟨Z3557,Z7599,Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39136 ok39136)
