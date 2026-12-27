import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s18514 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102262903406650) (lf 90119) (lf 90119)) (node (lf 61026049810447) (lf 11812552746) (lf 61026049810447) (lf 61026049810447)) (lf 2056403) (lf 3514795)) (node (node (lf 109962438189188) (lf 950363984375562252) (lf 109962438189188) (lf 109962438189188)) (node (lf 466985) (lf 134153572876356) (lf 466985) (lf 466985)) (lf 15638257833) (lf 109955994992675)) (node (node (lf 1261056277933637652) (lf 97865662087176) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1441187619047702584) (lf 8389566549) (lf 94566321848350)) (node (node (lf 128104447402149) (lf 90169885884436) (lf 128104447402149) (lf 128104447402149)) (lf 130305886871749) (lf 3490073) (lf 92367299149864))) (node (node (node (lf 7158066364012550996100) (lf 109958679560256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089971177395601554) (lf 12349472824) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1892581) (lf 3506545)) (node (node (lf 5167751181) (lf 950362886474530852) (lf 5167751181) (lf 5167751181)) (lf 138001528610995) (lf 16040943819) (lf 102262903431226)) (node (node (lf 1548437) (lf 90169349013516) (lf 1548437) (lf 1548437)) (lf 117111478853765) (lf 2007273) (lf 918836583665713182)) (node (node (lf 8560118009301034107016) (lf 8781496937186935144468) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 131405532717199) (lf 3326247) (lf 900814490990870572))) (node (node (node (lf 11074117765) (lf 8456634432) (lf 11074117765) (lf 11074117765)) (node (lf 7852204069) (lf 8707709977384637136946) (lf 7852204069) (lf 7852204069)) (lf 7852630117) (lf 3441023)) (node (node (lf 113259295359110) (lf 1098994319501459506) (lf 113259295359110) (lf 113259295359110)) (lf 68723839311917) (lf 130307833036972) (lf 112163273293900)) (node (node (lf 1466531) (lf 103363488743436) (lf 1466531) (lf 1466531)) (lf 1646665) (lf 14020088513050138345532) (lf 109959484866590)) (node (node (lf 59926403964965) (lf 6789203550022498926628) (lf 59926403964965) (lf 59926403964965)) (lf 102762974726248130400632852) (lf 3440961) (lf 109955995140142))) (node (node (node (lf 13355835527) (lf 116556689178708) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669491) (lf 8707908139066776682552) (lf 135802102669491) (lf 135802102669491)) (lf 7449927719) (lf 116561319460894)) (node (node (lf 696341) (lf 1062977069569114216) (lf 696341) (lf 696341)) (lf 34638576148511) (lf 131407344877774) (lf 13087260796)) (node (node (lf 88859811120685952352403462) (lf 93468018163726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5302231115) (lf 3350935) (lf 8456732702)) (node (node (lf 103915728511141) (lf 104464611000356) (lf 103915728511141) (lf 103915728511141)) (lf 1728663) (lf 3440973) (lf 837769590544482358)))) (node (node (node (node (lf 1204357) (lf 918836586887086138) (lf 1204357) (lf 1204357)) (node (lf 11879678120) (lf 8707691958588081111082) (lf 11879678120) (lf 11879678120)) (lf 2056347) (lf 3342691)) (node (node (lf 2885804043) (lf 1062965519932293132) (lf 2885804043) (lf 2885804043)) (lf 1531963) (lf 128108474212521) (lf 13087244334)) (node (node (lf 2080595987) (lf 8707709954294892953608) (lf 2080595987) (lf 2080595987)) (lf 565315) (lf 2023543) (lf 4295344158)) (node (node (lf 101716705222821) (lf 801737500627714068) (lf 101716705222821) (lf 101716705222821)) (lf 129756131049668) (lf 3440927) (lf 94566321864748))) (node (node (node (lf 2483101701) (lf 954875276826345536) (lf 2483101701) (lf 2483101701)) (node (lf 3825623061) (lf 13154779204) (lf 3825623061) (lf 3825623061)) (lf 1876131) (lf 3187075)) (node (node (lf 11610988677) (lf 950362886877184042) (lf 11610988677) (lf 11610988677)) (lf 7010609527555859234970) (lf 1941613) (lf 113262784528448)) (node (node (lf 10551960965571011592206) (lf 792727002301153292) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 7822338331541218279556) (lf 135256306679992) (lf 102263037575198)) (node (node (lf 90068884532266470469812234) (lf 134150351650836) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 130855776895118) (lf 3309867) (lf 954857687458938924))) (node (node (node (lf 13221798021) (lf 109959485194312) (lf 13221798021) (lf 13221798021)) (node (lf 7852236821) (lf 7010609525898806263864) (lf 7852236821) (lf 7852236821)) (lf 6778560549) (lf 94568939094046)) (node (node (lf 113259295359110) (lf 950367286131720252) (lf 113259295359110) (lf 113259295359110)) (lf 1564735) (lf 62129856929871) (lf 113262784905294)) (node (node (lf 88255274378863047984037892) (lf 107761535320076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12101532535098123534344) (lf 14093884496544365527102) (lf 112157702848542)) (node (node (lf 33538124849165) (lf 9002812838871671652388) (lf 33538124849165) (lf 33538124849165)) (lf 117112082825364) (lf 3547567) (lf 7516717102))) (node (node (node (lf 1122313) (lf 116010289004552) (lf 1122313) (lf 1122313)) (node (lf 135802505322675) (lf 107764756545596) (lf 135802505322675) (lf 135802505322675)) (lf 15638257831) (lf 13087244318)) (node (node (lf 1237015) (lf 78074452492296) (lf 1237015) (lf 1237015)) (lf 69823216705567) (lf 202317723713640) (lf 918826688060915742)) (node (node (lf 819747502366670982) (lf 101164599672846) (lf 819747502366670982) (lf 819747502366670982)) (lf 15772278987) (lf 3244301) (lf 774711503340535848)) (node (node (lf 130304007577741) (lf 129753378816036) (lf 130304007577741) (lf 130304007577741)) (lf 135254024700054) (lf 3359055) (lf 927841584031465526)))) (node (node (node (node (lf 1204359) (lf 954865383100809274) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 8707709972986590625834) (lf 1466419) (lf 1466419)) (lf 8389369933) (lf 3178861)) (node (node (lf 11476787339) (lf 1071972719321268238) (lf 11476787339) (lf 11476787339)) (lf 67624059232299) (lf 7449976939) (lf 107214598438966)) (node (node (lf 1269899) (lf 129751499767816) (lf 1269899) (lf 1269899)) (lf 1613893) (lf 2023667) (lf 8456093726)) (node (node (lf 128105521160357) (lf 6789203541226405904404) (lf 128105521160357) (lf 128105521160357)) (lf 129756131000460) (lf 3178789) (lf 900814488306450476))) (node (node (node (lf 2483200005) (lf 954876376337989696) (lf 2483200005) (lf 2483200005)) (node (lf 7852236851) (lf 16376004724) (lf 7852236851) (lf 7852236851)) (lf 1990891) (lf 3416479)) (node (node (lf 1171471) (lf 116011094638652) (lf 1171471) (lf 1171471)) (lf 9224218816401005428890) (lf 62129722466349) (lf 13087146048)) (node (node (lf 86441664369572064459407374) (lf 8707628891700623392780) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1630279) (lf 8523833403) (lf 116553870213150)) (node (node (lf 837764100167843978) (lf 6789167521225479897124) (lf 837764100167843978) (lf 837764100167843978)) (lf 1745107) (lf 3359031) (lf 100063074762798))) (node (node (node (lf 2617319431) (lf 112158508449868) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 9002857885863061717048) (lf 31339772796967) (lf 31339772796967)) (lf 15638241445) (lf 107214597963806)) (node (node (lf 18253725704) (lf 1098994320172548156) (lf 18253725704) (lf 18253725704)) (lf 69823350956091) (lf 62129856700463) (lf 116556688949283)) (node (node (lf 8412490009117514285188) (lf 134149814779916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 128106595147913) (lf 3187075) (lf 113257214492702)) (node (node (lf 97318390292645) (lf 8707691955289546227748) (lf 97318390292645) (lf 97318390292645)) (lf 729111) (lf 3293509) (lf 109959619084334))) (node (node (node (lf 598025) (lf 1071972718918615048) (lf 598025) (lf 598025)) (node (lf 9076653869361651925142) (lf 134153036005436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15503777959) (lf 107213926957100)) (node (node (lf 3691241495) (lf 792724803009429512) (lf 3691241495) (lf 3691241495)) (lf 69823216607263) (lf 16443662515) (lf 92367298560030)) (node (node (lf 1384489) (lf 8781505941087655018510) (lf 1384489) (lf 1384489)) (lf 42336231399437) (lf 3440913) (lf 837761897989619752)) (node (node (lf 8707709976289488486564) (lf 1044931881714122790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 761931) (lf 3490127) (lf 100064014368822)))) (node (node (node (node (lf 1335435) (lf 102263038017594) (lf 1335435) (lf 1335435)) (node (lf 133603213631667) (lf 828760199782662194) (lf 133603213631667) (lf 133603213631667)) (lf 843877) (lf 3408241)) (node (node (lf 7453250302387237781643) (lf 950367283447365652) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 103916399648939) (lf 16846266603) (lf 954865381221621818)) (node (node (lf 1269909) (lf 6272631652368769122316) (lf 1269909) (lf 1269909)) (lf 97926681115943859833552900) (lf 16577781943) (lf 927841584031383582)) (node (node (lf 128104984289417) (lf 6936804515414115024916) (lf 128104984289417) (lf 128104984289417)) (lf 12322920488879339913230) (lf 3326245) (lf 94565516705836))) (node (node (node (lf 10000343173) (lf 116555749425216) (lf 10000343173) (lf 10000343173)) (node (lf 4094107685) (lf 8781478939281100046386) (lf 4094107685) (lf 4094107685)) (lf 8929278100447367282850) (lf 3539325)) (node (node (lf 5301854223) (lf 134154580000884) (lf 5301854223) (lf 5301854223)) (lf 4094124077) (lf 130307497500845) (lf 13087260736)) (node (node (lf 417827) (lf 6936777489418304241676) (lf 417827) (lf 417827)) (lf 13490512007) (lf 68727329366077) (lf 918844280247222302)) (node (node (lf 1053944578863022218) (lf 846773497975242788) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1744981) (lf 3506491) (lf 927843783054671918))) (node (node (node (lf 11208302727) (lf 113258020077646) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 127555697705016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443547845) (lf 112163272884254)) (node (node (lf 12013723795) (lf 1062965523690389572) (lf 12013723795) (lf 12013723795)) (lf 35738356146207) (lf 16040935654) (lf 13087244400)) (node (node (lf 88858040197222780681601030) (lf 90169483231246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1044945627757707400) (lf 3260675) (lf 116556554731550)) (node (node (lf 103915460059301) (lf 103365099356196) (lf 103915460059301) (lf 103915460059301)) (lf 974871) (lf 3457353) (lf 113258019799086))) (node (node (node (lf 92368171745412) (lf 116010289037324) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362543159) (lf 129755123646526) (lf 4362543159) (lf 4362543159)) (lf 62129454227497) (lf 102258474074147)) (node (node (lf 3825393673) (lf 93467615510536) (lf 3825393673) (lf 3825393673)) (lf 1564854) (lf 9224480056519836713138) (lf 918828887084204062)) (node (node (lf 57727112241161) (lf 130851414065166) (lf 57727112241161) (lf 57727112241161)) (lf 12249052438445024641036) (lf 3375385) (lf 92366493450280)) (node (node (lf 34637770743847) (lf 103365233573926) (lf 34637770743847) (lf 34637770743847)) (lf 614427) (lf 3490133) (lf 918836583665762362))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102263037624378) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 1062946280492073002) (lf 34637770711055) (lf 34637770711055)) (lf 1728667) (lf 3162467)) (node (node (lf 1138699) (lf 950367282910494732) (lf 1138699) (lf 1138699)) (node (lf 4362543145) (lf 129757942218856) (lf 4362543145) (lf 4362543145)) (lf 128108608430249) (lf 109955995164718)) (node (node (lf 1261056277933637640) (lf 101164197019656) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 175926223028284) (lf 16443662549) (lf 94566456066078)) (node (node (lf 101716705222823) (lf 9002749779680795328532) (lf 101716705222823) (lf 101716705222823)) (lf 112713566560397) (lf 3522841) (lf 92367433367592))) (node (node (node (lf 1089541) (lf 109959484866624) (lf 1089541) (lf 1089541)) (node (lf 1089973376418857106) (lf 12617908284) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925349) (lf 3539313)) (node (node (lf 9887797121270128132100) (lf 950362886608748582) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 105015911211163) (lf 16040943787) (lf 102263037575203)) (node (node (lf 1548429) (lf 8707601870102859120652) (lf 1548429) (lf 1548429)) (lf 125908377247941) (lf 2007225) (lf 954865381221548062)) (node (node (lf 90067113590792198824411146) (lf 9002857866071852417044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 131405532684431) (lf 3162411) (lf 900814491930394668))) (node (node (node (lf 13221601413) (lf 8456732736) (lf 13221601413) (lf 13221601413)) (node (lf 7852204053) (lf 8781496953679609561138) (lf 7852204053) (lf 7852204053)) (lf 7315693637) (lf 3473791)) (node (node (lf 113259295359110) (lf 950362887816708152) (lf 113259295359110) (lf 113259295359110)) (lf 8389107757) (lf 1067481769849749676) (lf 954876383787122766)) (node (node (lf 1351717) (lf 8707709956493916209164) (lf 1351717) (lf 1351717)) (lf 57729259970569) (lf 14020088509751603462204) (lf 109959619084318)) (node (node (lf 33538124898317) (lf 6936777502612443775012) (lf 33538124898317) (lf 33538124898317)) (lf 102762974708232082422267924) (lf 3473729) (lf 112155286831150))) (node (node (node (lf 11208417415) (lf 8456732784) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091751) (lf 104466221613116) (lf 105015777091751) (lf 105015777091751)) (lf 16040927463) (lf 10939662366)) (node (node (lf 14295408787) (lf 1099008065611399276) (lf 14295408787) (lf 14295408787)) (lf 69823216705591) (lf 62129856946281) (lf 774711497837576222)) (node (node (lf 100616656707719) (lf 11812323342) (lf 100616656707719) (lf 100616656707719)) (lf 13893214411) (lf 3514795) (lf 774711499179786280)) (node (node (lf 97318390243469) (lf 9002866882067200196644) (lf 97318390243469) (lf 97318390243469)) (lf 2023623) (lf 3457357) (lf 837769594571014198)))) (node (node (node (node (lf 1335429) (lf 918836587021303866) (lf 1335429) (lf 1335429)) (node (lf 1450156) (lf 7010609518202224869418) (lf 1450156) (lf 1450156)) (lf 137453047988378) (lf 3211625)) (node (node (lf 9597722763) (lf 1071972719187050508) (lf 9597722763) (lf 9597722763)) (lf 34638710399027) (lf 15638012073) (lf 10939777070)) (node (node (lf 2080595979) (lf 104462731952136) (lf 2080595979) (lf 2080595979)) (lf 1614019) (lf 8523800691) (lf 109955994992670)) (node (node (lf 97318121808009) (lf 828759098391986196) (lf 97318121808009) (lf 97318121808009)) (lf 112713499443340) (lf 3473695) (lf 819749694476828716))) (node (node (node (lf 4630585349) (lf 112157702848576) (lf 4630585349) (lf 4630585349)) (node (lf 7852204083) (lf 15570698344) (lf 7852204083) (lf 7852204083)) (lf 1925351) (lf 3219847)) (node (node (lf 13758472325) (lf 14161362986) (lf 13758472325) (lf 13758472325)) (lf 9224227824150620029098) (lf 62129722712141) (lf 7516717091)) (node (node (lf 10551960982613777399830) (lf 6789167508031340363788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8412634141899923931268) (lf 2056315) (lf 109955995140126)) (node (node (lf 90068884532267569981440010) (lf 792724804888477732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 130855776862350) (lf 3457327) (lf 94566456623148))) (node (node (node (lf 7231862348606289805445) (lf 109959619412040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7852040213) (lf 103366441533496) (lf 7852040213) (lf 7852040213)) (lf 15906709733) (lf 107213926793246)) (node (node (lf 1006739465) (lf 14161510460) (lf 1006739465) (lf 1006739465)) (lf 35738356244535) (lf 62129856897103) (lf 113262784921678)) (node (node (lf 95119098552453) (lf 127552744914956) (lf 95119098552453) (lf 95119098552453)) (lf 12101532535098123517960) (lf 14093884494345342271550) (lf 112158508154910)) (node (node (lf 59927477723173) (lf 6936804524210208047140) (lf 59927477723173) (lf 59927477723173)) (lf 134154714497172) (lf 3178821) (lf 8322023470))) (node (node (node (lf 73735) (lf 950362884595482632) (lf 73735) (lf 73735)) (node (lf 105015642742935) (lf 127555966140476) (lf 105015642742935) (lf 105015642742935)) (lf 16577847527) (lf 10939777054)) (node (node (lf 253975) (lf 81372987424776) (lf 253975) (lf 253975)) (lf 34638307647519) (lf 202317723697256) (lf 927833887449874462)) (node (node (lf 1035927981128999074) (lf 7010609502809062080526) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 13893197963) (lf 3326221) (lf 837761893560336424)) (node (node (lf 103915460010125) (lf 134151425392676) (lf 103915460010125) (lf 103915460010125)) (lf 5973385289) (lf 3408207) (lf 954863182198341686)))) (node (node (node (node (lf 1335431) (lf 954865383906115642) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 9002857878166480322602) (lf 3959873587) (lf 3959873587)) (lf 778319) (lf 3244397)) (node (node (lf 13624270987) (lf 116010289102868) (lf 13624270987) (lf 13624270987)) (lf 94905178124558541550665754) (lf 7315742763) (lf 107214598553654)) (node (node (lf 1532059) (lf 130851011411976) (lf 1532059) (lf 1532059)) (lf 46734412161093) (lf 2023655) (lf 837769590141796382)) (node (node (lf 128104447385737) (lf 6936777493816350752788) (lf 128104447385737) (lf 128104447385737)) (lf 12322920488879339946054) (lf 3195173) (lf 918828887084367916))) (node (node (node (lf 4630683653) (lf 113257214492736) (lf 4630683653) (lf 4630683653)) (node (lf 3422855189) (lf 6936804531906789441586) (lf 3422855189) (lf 3422855189)) (lf 1925315) (lf 3441021)) (node (node (lf 2080497675) (lf 1441875) (lf 2080497675) (lf 2080497675)) (lf 1548349) (lf 68726792233005) (lf 10939760704)) (node (node (lf 303139) (lf 846773496364630028) (lf 303139) (lf 303139)) (lf 5302198343) (lf 16846315707) (lf 7516717086)) (node (node (lf 1053944578930204834) (lf 6936741473815424745508) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1728707) (lf 3424567) (lf 100063880069166))) (node (node (node (lf 2617368583) (lf 112158642667596) (lf 2617368583) (lf 2617368583)) (node (lf 34638441930791) (lf 104465953177656) (lf 34638441930791) (lf 34638441930791)) (lf 16443613413) (lf 107214866432030)) (node (node (lf 18253709320) (lf 12751364158) (lf 18253709320) (lf 18253709320)) (lf 35738356211759) (lf 69826438324271) (lf 116556688949315)) (node (node (lf 1026913085091496068) (lf 81373390077966) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 128106595131529) (lf 3219847) (lf 113258019799070)) (node (node (lf 103915728511147) (lf 8781478931584518651940) (lf 103915728511147) (lf 103915728511147)) (lf 778263) (lf 3342661) (lf 954875276826345518))) (node (node (node (lf 4899282953) (lf 1098994316682887176) (lf 4899282953) (lf 4899282953)) (node (lf 9076626847213796245654) (lf 8781713131959281877052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076870068535266164902) (lf 927836086473162787)) (node (node (lf 12282159251) (lf 6936723444023752441864) (lf 12282159251) (lf 12282159251)) (lf 12819316918) (lf 16846348531) (lf 819749693805658142)) (node (node (lf 31338833174565) (lf 107761669537806) (lf 31338833174565) (lf 31338833174565)) (lf 51132458639373) (lf 3457297) (lf 837761898123837480)) (node (node (lf 8707709976289488486540) (lf 6936804525309719674918) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1007709) (lf 3375445) (lf 7527172402059630149686)))) (node (node (node (node (lf 1597579) (lf 102263038115898) (lf 1597579) (lf 1597579)) (node (lf 133603213598867) (lf 846774598292176946) (lf 133603213598867) (lf 133603213598867)) (lf 876645) (lf 3441009)) (node (node (lf 1155085) (lf 1044951121959649300) (lf 1155085) (lf 1155085)) (lf 138001394393267) (lf 15906726091) (lf 102262098051107)) (node (node (lf 1269901) (lf 792723703766220812) (lf 1269901) (lf 1269901)) (lf 117111747322053) (lf 2023669) (lf 100063074762782)) (node (node (lf 8560118009301034123428) (lf 101165002326036) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 100949364644899552838074382) (lf 3162407) (lf 94566322012204))) (node (node (node (lf 11074084997) (lf 116556554731584) (lf 11074084997) (lf 11074084997)) (node (lf 4094107669) (lf 9002839868166017318962) (lf 4094107669) (lf 4094107669)) (lf 1876069) (lf 3359103)) (node (node (lf 5301985295) (lf 950362887414054962) (lf 5301985295) (lf 5301985295)) (lf 8389107771) (lf 130307833233612) (lf 927853686511222860)) (node (node (lf 1351843) (lf 6936804511016068513804) (lf 1351843) (lf 1351843)) (lf 15503843527) (lf 14020088513050675347548) (lf 927851479636181022)) (node (node (lf 1417261) (lf 11812503588) (lf 1417261) (lf 1417261)) (lf 64327135043605) (lf 3350935) (lf 954865381221548078))) (node (node (node (lf 13355786375) (lf 113258154295374) (lf 13355786375) (lf 13355786375)) (node (lf 105015777091763) (lf 129754720993336) (lf 105015777091763) (lf 105015777091763)) (lf 16443547813) (lf 113260637044766)) (node (node (lf 12013756563) (lf 1098994320709419076) (lf 12013756563) (lf 12013756563)) (lf 69823350956079) (lf 131407344877774) (lf 10939777136)) (node (node (lf 88859811120685952419553314) (lf 6936723447322287325198) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 127556839325832) (lf 3285391) (lf 116556688949278)) (node (node (lf 95119232770189) (lf 8707709969688055742500) (lf 95119232770189) (lf 95119232770189)) (lf 103367511432038938879508502) (lf 3490121) (lf 8322416686))) (node (node (node (lf 109960357789828) (lf 950357387305697292) (lf 109960357789828) (lf 109960357789828)) (node (lf 466999) (lf 130854635290686) (lf 466999) (lf 466999)) (lf 62129453998121) (lf 102265520603182)) (node (node (lf 3825377289) (lf 11812274184) (lf 3825377289) (lf 3825377289)) (lf 35738356260921) (lf 2007157) (lf 927836086473162782)) (node (node (lf 57727112224777) (lf 6567779561946705330196) (lf 57727112224777) (lf 57727112224777)) (lf 12249124496039062568972) (lf 3408153) (lf 92367298756648)) (node (node (lf 25841409253391) (lf 8707709970787567370278) (lf 25841409253391) (lf 25841409253391)) (lf 1007643) (lf 3424599) (lf 927843783054721082))))) (node (node (node (node (node (lf 1106053) (lf 900822188377571386) (lf 1106053) (lf 1106053)) (node (lf 61027123585063) (lf 6936804527508742930474) (lf 61027123585063) (lf 61027123585063)) (lf 2056395) (lf 3195235)) (node (node (lf 1006739467) (lf 14161117196) (lf 1006739467) (lf 1006739467)) (node (lf 12416639145) (lf 134155988795496) (lf 12416639145) (lf 12416639145)) (lf 15638241481) (lf 112163272884270)) (node (node (lf 1261056277933621256) (lf 7010609499510527197192) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 175926223028280) (lf 16443547861) (lf 100059182383134)) (node (node (lf 97318121824393) (lf 6936723450620822208532) (lf 97318121824393) (lf 97318121824393)) (lf 130305886871693) (lf 3359007) (lf 94562295332908))) (node (node (node (lf 872488965) (lf 109959619084352) (lf 872488965) (lf 872488965)) (node (lf 4094107699) (lf 1062952877964492860) (lf 4094107699) (lf 4094107699)) (lf 1990885) (lf 3252619)) (node (node (lf 11610988683) (lf 950367284655325222) (lf 11610988683) (lf 11610988683)) (lf 138001528610987) (lf 16846250155) (lf 102265521160250)) (node (node (lf 12684796045) (lf 6936723446222775697420) (lf 12684796045) (lf 12684796045)) (lf 117111747289221) (lf 16443580601) (lf 102262098051102)) (node (node (lf 90068884532267570048622626) (lf 104463537258516) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 130855776895174) (lf 3195179) (lf 918828890439909420))) (node (node (node (lf 11074183301) (lf 918844282663174216) (lf 11074183301) (lf 11074183301)) (node (lf 4093943829) (lf 9002857882564526833714) (lf 4093943829) (lf 4093943829)) (lf 7315693605) (lf 3506559)) (node (node (lf 13825597578) (lf 950367285863284792) (lf 13825597578) (lf 13825597578)) (lf 12685107373) (lf 130307430383788) (lf 113257214492707)) (node (node (lf 3020234789) (lf 8781496932788888633356) (lf 3020234789) (lf 3020234789)) (lf 12101460469257547055112) (lf 14093884496544902529118) (lf 927853678659469342)) (node (node (lf 59927477723179) (lf 97867541135396) (lf 59927477723179) (lf 59927477723179)) (lf 134704470204565) (lf 3506497) (lf 113254932676654))) (node (node (node (lf 13356032135) (lf 950336496316022792) (lf 13356032135) (lf 13356032135)) (node (lf 105015642841255) (lf 8560145037491505184828) (lf 105015642841255) (lf 105015642841255)) (lf 16577798375) (lf 13087146014)) (node (node (lf 14295408773) (lf 6936606350433440595976) (lf 14295408773) (lf 14295408773)) (lf 34638576082975) (lf 1657386792662171752) (lf 92362064068638)) (node (node (lf 127005875314855) (lf 7010564466812788293646) (lf 127005875314855) (lf 127005875314855)) (lf 15772262603) (lf 3547567) (lf 7822194198753371848744)) (node (node (lf 130304007577765) (lf 107763145932836) (lf 130304007577765) (lf 130304007577765)) (lf 1630359) (lf 3490125) (lf 837769594705231926)))) (node (node (node (node (lf 1597573) (lf 927843786141843514) (lf 1597573) (lf 1597573)) (node (lf 1450152) (lf 7231970447087142141994) (lf 1450152) (lf 1450152)) (lf 6241820749) (lf 3309929)) (node (node (lf 11476770955) (lf 1098994316951322636) (lf 11476770955) (lf 11476770955)) (lf 34638710399019) (lf 1049465172316979368) (lf 13087260718)) (node (node (lf 3959676955) (lf 107761266884616) (lf 3959676955) (lf 3959676955)) (lf 1630403) (lf 8523800679) (lf 7516569630)) (node (node (lf 128104984289445) (lf 846773496901500948) (lf 128104984289445) (lf 128104984289445)) (lf 129756131049612) (lf 3490079) (lf 7600878308063751618604))) (node (node (node (lf 2483134469) (lf 112158508154944) (lf 2483134469) (lf 2483134469)) (node (lf 4094058533) (lf 15839133804) (lf 4094058533) (lf 4094058533)) (lf 1990887) (lf 3375485)) (node (node (lf 13758734477) (lf 116010423550002) (lf 13758734477) (lf 13758734477)) (lf 9224227824150620029082) (lf 68727060930637) (lf 10939662400)) (node (node (lf 10551960982613777399822) (lf 6936741460621285212172) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8412670170696942895236) (lf 8523849851) (lf 112155286831134)) (node (node (lf 102815948431499) (lf 91270471270436) (lf 102815948431499) (lf 102815948431499)) (lf 1071970524325265550) (lf 3277107) (lf 837769590141796398))) (node (node (node (lf 1105927) (lf 109959619510344) (lf 1105927) (lf 1105927)) (node (lf 11363716799950966112292) (lf 8707709980683172020280) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 16443580645) (lf 10939121694)) (node (node (lf 149534520999944) (lf 1062965523153518652) (lf 149534520999944) (lf 149534520999944)) (lf 35738356244527) (lf 69826572574799) (lf 116555749425187)) (node (node (lf 774711505958748292) (lf 129751768203276) (lf 774711505958748292) (lf 774711505958748292)) (lf 128106595147973) (lf 115457101795695841518534718) (lf 112158642372638)) (node (node (lf 59926403915789) (lf 7010591500505180471332) (lf 59926403915789) (lf 59926403915789)) (lf 729159) (lf 3195205) (lf 8456241198))) (node (node (node (lf 73733) (lf 14161084424) (lf 73733) (lf 73733)) (node (lf 7010591510958326464662) (lf 129754989428796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040911047) (lf 13087260702)) (node (node (lf 450583) (lf 792723703497785352) (lf 450583) (lf 450583)) (lf 69823216672815) (lf 1990771) (lf 954855485616750622)) (node (node (lf 1035920284480454790) (lf 103363622961166) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15772246155) (lf 3375377) (lf 927833887449923624)) (node (node (lf 130303739076749) (lf 6936741474914936373286) (lf 130303739076749) (lf 130303739076749)) (lf 729173) (lf 3440975) (lf 100063074844726)))) (node (node (node (node (lf 1597575) (lf 954865384040333370) (lf 1597575) (lf 1597575)) (node (lf 92487031319406406267060242) (lf 104465013653546) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1040479) (lf 3342701)) (node (node (lf 11476885643) (lf 950360686377500692) (lf 11476885643) (lf 11476885643)) (lf 105016045559987) (lf 7449960491) (lf 102265520652346)) (node (node (lf 12550627475) (lf 134149546344456) (lf 12550627475) (lf 12550627475)) (lf 97926681079912863791333380) (lf 2023607) (lf 100059853537310)) (node (node (lf 101716705222793) (lf 97866467393556) (lf 101716705222793) (lf 101716705222793)) (lf 12322848423038629232654) (lf 3227941) (lf 927836086473326636))) (node (node (node (lf 4630814725) (lf 113258019799104) (lf 4630814725) (lf 4630814725)) (node (lf 7852154917) (lf 7010591508201761865778) (lf 7852154917) (lf 7852154917)) (lf 1925283) (lf 3473789)) (node (node (lf 2080497671) (lf 1728688) (lf 2080497671) (lf 2080497671)) (lf 4362575931) (lf 110016824868412175078228012) (lf 13087244352)) (node (node (lf 319523) (lf 11812306956) (lf 319523) (lf 319523)) (lf 13893181639) (lf 16846250171) (lf 8322023454)) (node (node (lf 1053936882281627786) (lf 93469494558756) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1990867) (lf 3506487) (lf 100064014286894))) (node (node (node (lf 9597689991) (lf 112158642765900) (lf 9597689991) (lf 9597689991)) (node (lf 93694038668630720082395158) (lf 9002866893062316474424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15906676933) (lf 10939269150)) (node (node (lf 10134659219) (lf 14161526846) (lf 10134659219) (lf 10134659219)) (lf 35738356211743) (lf 69826438094895) (lf 8322416675)) (node (node (lf 1026915284114751620) (lf 792723703900438542) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 127556839325892) (lf 3227907) (lf 113258154016798)) (node (node (lf 97318390292621) (lf 9002839860469435924516) (lf 97318390292621) (lf 97318390292621)) (lf 974919) (lf 3375433) (lf 112157702848558))) (node (node (node (lf 110512261111943) (lf 950340894631034892) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653869361651826838) (lf 107764890763326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1908841) (lf 927836086473351212)) (node (node (lf 12282159239) (lf 91268592222216) (lf 12282159239) (lf 12282159239)) (lf 12819316918) (lf 16577880243) (lf 94562295316510)) (node (node (lf 22542605918217) (lf 127552879132686) (lf 22542605918217) (lf 22542605918217)) (lf 59928551661581) (lf 3490065) (lf 918826688061112360)) (node (node (lf 8707709974640019669132) (lf 101166210285606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 761883) (lf 3391829) (lf 900819989354315830)))) (node (node (node (node (lf 1335443) (lf 918844280247222336) (lf 1335443) (lf 1335443)) (node (lf 837769598262853778) (lf 11946819634) (lf 837769598262853778) (lf 837769598262853778)) (lf 876647) (lf 3457393)) (node (node (lf 5167489035) (lf 1062965520469164052) (lf 5167489035) (lf 5167489035)) (lf 138001394393259) (lf 15906726059) (lf 102262098124858)) (node (node (lf 1548443) (lf 6789140486433576091660) (lf 1548443) (lf 1548443)) (lf 125907840344261) (lf 16577896633) (lf 100064014286878)) (node (node (lf 8560118005452542083208) (lf 9002839851673342902292) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 131405532717255) (lf 3211559) (lf 94566456229932))) (node (node (node (lf 13221568645) (lf 116556688949312) (lf 13221568645) (lf 13221568645)) (node (lf 7852236857) (lf 7010609522600271380530) (lf 7852236857) (lf 7852236857)) (lf 7047258181) (lf 3383707)) (node (node (lf 43433863667727) (lf 950367285460631602) (lf 43433863667727) (lf 43433863667727)) (lf 4362575917) (lf 130307833233580) (lf 112157702848547)) (node (node (lf 1368227) (lf 101164465455116) (lf 1368227) (lf 1368227)) (lf 13893165191) (lf 14020088513050675347516) (lf 954873077803057182)) (node (node (lf 33538124898341) (lf 1044931881579905060) (lf 33538124898341) (lf 33538124898341)) (lf 102762974726248130400632900) (lf 3375425) (lf 102262903357486))) (node (node (node (lf 10134610055) (lf 113258154393678) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 130854232637496) (lf 101717107957927) (lf 101717107957927)) (lf 15369543845) (lf 113262784528414)) (node (node (lf 1220629) (lf 15839420524) (lf 1220629) (lf 1220629)) (lf 69823350956063) (lf 16040935630) (lf 13087260784)) (node (node (lf 88859811084653856798556166) (lf 91268994875406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127556839309448) (lf 3293443) (lf 8322416670)) (node (node (lf 130303739125925) (lf 8781496945983028166692) (lf 130303739125925) (lf 130303739125925)) (lf 1728711) (lf 3375437) (lf 8456634414))) (node (node (node (lf 900812293645844612) (lf 950360685840629772) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362543159) (lf 134153170223166) (lf 4362543159) (lf 4362543159)) (lf 13282160193960349040680) (lf 102259078152238)) (node (node (lf 1261038683465875464) (lf 1044931879700856840) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 1441187619047702584) (lf 8389566579) (lf 954857684640038942)) (node (node (lf 97318121824421) (lf 6789140490831622602772) (lf 97318121824421) (lf 97318121824421)) (lf 12249124504285601153036) (lf 3424537) (lf 7822320299542938452008)) (node (node (lf 61026049810471) (lf 127554489745446) (lf 61026049810471) (lf 61026049810471)) (lf 104576584825608356753915930) (lf 3391835) (lf 954865381221597242))))) (node (node (node (node (node (lf 1138821) (lf 900822188511789114) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594819598) (lf 101166478721066) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1663131) (lf 3309923)) (node (node (lf 2885787659) (lf 1044951121422778380) (lf 2885787659) (lf 2885787659)) (node (lf 12416630952) (lf 134156257230956) (lf 12416630952) (lf 12416630952)) (lf 15638241449) (lf 13087146030)) (node (node (lf 1269787) (lf 103363220307976) (lf 1269787) (lf 1269787)) (lf 175926223011896) (lf 134706416615636) (lf 102258474074142)) (node (node (lf 128104984289447) (lf 6936741465019331723284) (lf 128104984289447) (lf 128104984289447)) (lf 130305886822541) (lf 3408159) (lf 918828887084220460))) (node (node (node (lf 1409359877) (lf 927853678659469376) (lf 1409359877) (lf 1409359877)) (node (lf 3825623077) (lf 12752126014) (lf 3825623077) (lf 3825623077)) (lf 1876163) (lf 3449251)) (node (node (lf 13758472331) (lf 1062965521677123622) (lf 13758472331) (lf 13758472331)) (lf 138001260109995) (lf 15772246187) (lf 102263037648954)) (node (node (lf 103364428988556) (lf 91268860657676) (lf 103364428988556) (lf 103364428988556)) (lf 8412670172896167502018) (lf 1908921) (lf 102262903357470)) (node (node (lf 90068884478223274941366282) (lf 129752305074196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 113813011087502) (lf 3244331) (lf 927836089694666796))) (node (node (node (lf 13221666949) (lf 918844283468480584) (lf 13221666949) (lf 13221666949)) (node (lf 7852236837) (lf 104465550524466) (lf 7852236837) (lf 7852236837)) (lf 7852564517) (lf 3539327)) (node (node (lf 13825597574) (lf 1062965522885083192) (lf 13825597574) (lf 13825597574)) (lf 12685099180) (lf 1957999) (lf 113257214492739)) (node (node (lf 6778363941) (lf 104463000387596) (lf 6778363941) (lf 6778363941)) (lf 12101532526851584983048) (lf 14093884496544902398014) (lf 954875276826345502)) (node (node (lf 59926403964941) (lf 8781451909986754379812) (lf 59926403964941) (lf 59926403964941)) (lf 134154714497220) (lf 3522881) (lf 116553870213166))) (node (node (node (lf 7305658333200028598407) (lf 950340894362599432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015642841239) (lf 9002866895261339729980) (lf 105015642841239) (lf 105015642841239)) (lf 15638257863) (lf 10939760670)) (node (node (lf 116558232961156) (lf 76974940848136) (lf 116558232961156) (lf 116558232961156)) (lf 69823216705583) (lf 202317723713644) (lf 837761893560287262)) (node (node (lf 127005875298439) (lf 97866064740366) (lf 127005875298439) (lf 127005875298439)) (lf 13758980235) (lf 3178765) (lf 774711503206318120)) (node (node (lf 130304812916909) (lf 127554355527716) (lf 130304812916909) (lf 130304812916909)) (lf 2023575) (lf 3539277) (lf 918834384642506806)))) (node (node (node (node (lf 1138823) (lf 927843786276061242) (lf 1138823) (lf 1138823)) (node (lf 11879678120) (lf 103365502009386) (lf 11879678120) (lf 11879678120)) (lf 8389369941) (lf 3342697)) (node (node (lf 10403045515) (lf 14161133582) (lf 10403045515) (lf 10403045515)) (lf 33539064487979) (lf 1925227) (lf 100066497790006)) (node (node (lf 1269907) (lf 127552476479496) (lf 1269907) (lf 1269907)) (lf 1663171) (lf 8523800631) (lf 8321875998)) (node (node (lf 101716168319113) (lf 11812372500) (lf 101716168319113) (lf 101716168319113)) (lf 1062962225558880396) (lf 3522847) (lf 7822239236948668891180))) (node (node (node (lf 4630618117) (lf 112158642372672) (lf 4630618117) (lf 4630618117)) (node (lf 4094058517) (lf 15973351534) (lf 4094058517) (lf 4094058517)) (lf 1892547) (lf 3391869)) (node (node (lf 918828891447050372) (lf 116010826203192) (lf 918828891447050372) (lf 918828891447050372)) (lf 9224227824150619963546) (lf 68727060930605) (lf 7516741696)) (node (node (lf 10551960982613777367054) (lf 93467883945996) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8412670172895966150788) (lf 8389615675) (lf 113254932676638)) (node (node (lf 129205167038635) (lf 792727003911766052) (lf 129205167038635) (lf 129205167038635)) (lf 696403) (lf 3391797) (lf 100059853537326))) (node (node (node (lf 1006706695) (lf 927853681746493516) (lf 1006706695) (lf 1006706695)) (node (lf 1499191) (lf 8781496956978144444472) (lf 1499191) (lf 1499191)) (lf 15638241477) (lf 100066497314846)) (node (node (lf 18253725708) (lf 1071972722408276028) (lf 18253725708) (lf 18253725708)) (lf 35738356244511) (lf 69826572574767) (lf 116555749425219)) (node (node (lf 1026915284316102818) (lf 130851279847436) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 110514274869385) (lf 3162371) (lf 954876376337989662)) (node (node (lf 59927477723149) (lf 101166076067876) (lf 59927477723149) (lf 59927477723149)) (lf 974937) (lf 3227973) (lf 109959484866606))) (node (node (node (lf 335881) (lf 1062965519663857672) (lf 335881) (lf 335881)) (node (lf 9076653869361651925158) (lf 130854501072956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911015) (lf 94568939257900)) (node (node (lf 2080563207) (lf 90169080578056) (lf 2080563207) (lf 2080563207)) (lf 69823216672799) (lf 16846332147) (lf 92366493253662)) (node (node (lf 8486322021408760414342) (lf 104463134605326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1679437) (lf 3408145) (lf 837761893963087912)) (node (node (lf 6936768500368374268044) (lf 11812519974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 729161) (lf 3457359) (lf 100063880151094)))) (node (node (node (node (lf 1204363) (lf 102262903799866) (lf 1204363) (lf 1204363)) (node (lf 102816619585683) (lf 129753781469226) (lf 102816619585683) (lf 102816619585683)) (lf 778271) (lf 3375473)) (node (node (lf 13624500363) (lf 950362885400789012) (lf 13624500363) (lf 13624500363)) (lf 138001528627387) (lf 16040960235) (lf 954865381221548067)) (node (node (lf 12550627467) (lf 78074720927756) (lf 12550627467) (lf 12550627467)) (lf 97926681115941660810297348) (lf 16577880247) (lf 918834384642424862)) (node (node (lf 128105521225897) (lf 9002812830075578630164) (lf 128105521225897) (lf 128105521225897)) (lf 12322920488879339945998) (lf 3309861) (lf 954857684640202796))) (node (node (node (lf 9463472261) (lf 113258154016832) (lf 9463472261) (lf 9463472261)) (node (lf 7852154901) (lf 101167015591986) (lf 7852154901) (lf 7852154901)) (lf 1990851) (lf 3506557)) (node (node (lf 3154370575) (lf 129756533489772) (lf 3154370575) (lf 3154370575)) (lf 68723839311931) (lf 130307900154029) (lf 10939777088)) (node (node (lf 352291) (lf 1062946278478807052) (lf 352291) (lf 352291)) (lf 15503794375) (lf 138004951548090) (lf 8456241182)) (node (node (lf 8633913990596238000266) (lf 8707628904894762926116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1728659) (lf 3391803) (lf 102258876825646))) (node (node (node (lf 10134560903) (lf 954876379156611150) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855654) (lf 107764488110136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906676901) (lf 13086752798)) (node (node (lf 12013707411) (lf 14161576004) (lf 12013707411) (lf 12013707411)) (lf 69823350956087) (lf 131407344877774) (lf 8322416707)) (node (node (lf 1368103) (lf 7010501416418004992014) (lf 1368103) (lf 1368103)) (lf 110514207752328) (lf 3252619) (lf 116555749425182)) (node (node (lf 130304007577771) (lf 7010609514903689986084) (lf 130304007577771) (lf 130304007577771)) (lf 581655) (lf 3424585) (lf 112158508154926))) (node (node (node (lf 110512261111941) (lf 950350790235832332) (lf 110512261111941) (lf 110512261111941)) (node (lf 1515577) (lf 127556100358206) (lf 1515577) (lf 1515577)) (lf 62129454227529) (lf 94568939765804)) (node (node (lf 100065692762246) (lf 6936741458422261956616) (lf 100065692762246) (lf 100065692762246)) (lf 1564858) (lf 16846315699) (lf 900814488306286622)) (node (node (lf 57727112241189) (lf 129751902421006) (lf 57727112241189) (lf 57727112241189)) (lf 12249124504285601153092) (lf 3522833) (lf 954855485616947240)) (node (node (lf 8707709976289488437388) (lf 7010609516003201613862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1007691) (lf 3424597) (lf 918834387863830582)))) (node (node (node (node (lf 1597587) (lf 927851479636181056) (lf 1597587) (lf 1597587)) (node (lf 1089973376620322978) (lf 846777896827060280) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 106994141370981130044981282) (lf 3482023)) (node (node (lf 5167489029) (lf 116010289233956) (lf 5167489029) (lf 5167489029)) (lf 105015911276715) (lf 16846282987) (lf 102262903357475)) (node (node (lf 1220749) (lf 6936714439023520940044) (lf 1220749) (lf 1220749)) (lf 112713432342661) (lf 2023609) (lf 102258876825630)) (node (node (lf 8560118009301034123400) (lf 103364025614356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113813078204559) (lf 3227943) (lf 7527172396562072010796))) (node (node (node (lf 10000375941) (lf 8322416704) (lf 10000375941) (lf 10000375941)) (node (lf 3825508373) (lf 103366038880306) (lf 3825508373) (lf 3825508373)) (lf 7047258149) (lf 3408255)) (node (node (lf 9597698182) (lf 1062965522482430002) (lf 9597698182) (lf 9597698182)) (lf 8389140541) (lf 1067481769849749676) (lf 112157702848579)) (node (node (lf 1400995) (lf 8707691942095406694412) (lf 1400995) (lf 1400995)) (lf 15503777927) (lf 14020088513050675216444) (lf 109958679560222)) (node (node (lf 24741897609229) (lf 1062946280089419812) (lf 24741897609229) (lf 24741897609229)) (lf 102762089264516544363790356) (lf 3408193) (lf 102263037575214))) (node (node (node (lf 11208351879) (lf 116556554960980) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957911) (lf 134152767569976) (lf 101717107957911) (lf 101717107957911)) (lf 7047274535) (lf 116559171977246)) (node (node (lf 172037) (lf 16376291444) (lf 172037) (lf 172037)) (lf 34638576148527) (lf 16040902862) (lf 10939777148)) (node (node (lf 88859811120682653817520134) (lf 6936741461720796839950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1663051) (lf 3326211) (lf 8456634398)) (node (node (lf 130303739125901) (lf 9002857874867945439268) (lf 130303739125901) (lf 130303739125901)) (lf 2023635) (lf 3391821) (lf 8456732718))) (node (node (node (lf 109962438189190) (lf 950362884863918092) (lf 109962438189190) (lf 109962438189190)) (node (lf 532537) (lf 129755526299716) (lf 532537) (lf 532537)) (lf 108807456308923179341512744) (lf 10939269166)) (node (node (lf 1261056275651919880) (lf 1062946278210371592) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 1441187619047702584) (lf 8389566565) (lf 94565516541982)) (node (node (lf 92919941079177) (lf 6936714443421567451156) (lf 92919941079177) (lf 92919941079177)) (lf 12249124504285601103884) (lf 3473689) (lf 918826691282436136)) (node (node (lf 34637770743823) (lf 846773498377895978) (lf 34637770743823) (lf 34637770743823)) (lf 1728715) (lf 3318163) (lf 102262098100282))))))
set_option maxRecDepth 524288 in
private def p18514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c0fc820511d223e45758912962b091c1258907162704844754aa98282008c4778031005a23ac47380d7024a2b544838aa3848e2452197c02311de04cc436832f065a0dbc554890f08be05dc551815b000216b405180ad11cd2c3e0a0802311de087c10e84f101ae245412588ea8c23008c477814111f6184447c81bd120e2c360df8b098246239a308c1bb0c220b1c4834611804623bc0e481cb11ce2444046849d088116960fc828d034a068c20e800102c1154e24984b4891b119421c444183aa06da21dc3390041106604380a284a7008c4778447122a008c477843f159d05ce0168ad882df021c01188ef121604cc0b781a70346124c146843b122105be0b788f50b4a154c2ce8591004623bc016890b04a624442228a8902e605dc4818527121d094e01188ef0266110448a848d1512106421f815b121e094c308448d804623bc0b98177159e240a220c02311de091c21dc90703ce23ea0b7c5cb0b22008c477802d10da04f4584890f08d22c34480843b151205c4587890d0882244424689150482092c48188eb04ba05bc545806300ca13d41f4448d921a05c4278848c8c231494481448d88960c242468341062e0ee428344418612008c4778591005a2a240b886110b96124c1ba8441062a24541a0844d09192c46554848c961f11a409e802311de2c3c48a8241120609740b54b0f889e008c58788ee8877008c477843b088e112448a890d161f13c42838525078a240c11f88ea961b2c24487802311de089c11a89031617149448a4b098b22008c477802d087e2a240b88b07841a23ea238c25d027a13c428e8221002203640b7847107d12a860238aa0960b04f401188ef120e2adc11682471202245412e84f115152c0e24b84bc822b045c08a8020960310c426c454f8a9e000a57fc46309b12bf6278891495f7115c25e4af986160e1c19745838702102a2b2c5650b052bde202838c82a704ec228815295eb115c579c13b02a52bc603083e895df0c2c197478787220dd43c34aed80be05b2575c09109bd185622d814f8276053a2b0c5610c292ba6314859a959f1494487459f8276012422e815288831104184802f06ea0c6428084b48aaf155c2cf4609883e15843044023804623ea563cac711f12b0e24981a48d0b12ec301c4990936102a0d5c49709b1053621c802102ce05320aac8e712220c2c486839106ea1a120a6c4390042146407a8274804704ec0118acf1206180c4758229158608ec121814d120223e4483891502e205f40c684f1026e116c47a890f02aa117c004804115aa08844738289052a093c48585ad02b606ac56bc59d15a718ac2d24acb82fa04ec56581510842108c56b4acb800a001c0b6842b036905360118acb121a04ec0a78ad302992b9e48888f9157b12740da41ab810e06ac2478493097a24422d6c1f9157a23e22adc55b0b592b9608982ac957b08141018abc95c704ec0aa4ae18616012422e832a95bf0c2c024845d06592b7609d8451029d2b6e31485a295b3047c4734ad782da003c0da4603808a008c567890302760554212845108b624541158901151613b628a8528804704ec0f281e103c60744488890711ce23e401184ed121a11740a981891206180c4758ad915b62afc56b4adb878a08f448a4ad786162b5c1974ad981ae08944804ad780422b061b3838c957f00440734603920608ec48345cf953e049a2a8c5690c4a173a276c1e311ce00bc0f2891106ea110c18481e1120e074447c8023010e124c09b81bb027613b40a9842508b6245429c84b50c22184c2a885570b46173c0d4831905120a3c1dd8901158223aa276c1e311ce00bc0f2891106ea07840e888f9010e06ec09d817102fa063447a890f08be13b42a88abe89db244447384430612021c2498137120e166c2d18603157606a420f88e905120a3c27689010446004400b80be8047021c2498137037604ec00480230092011448688eb0612110c1ba80a30ace15a42a885570b46173c0d4831905120a3c1dd8901122a2b562788222959f062409d8acb121a2b3c0a78ad3808a23ac02088e70046001c184813b084610ec22b845b122224541ba83bb0632173c2ab8569036a23e4568c087038e028a567c189159b04ec0a64acb8276012422e8150959318942ca4ac5894e025c0db4ac3958623ac56289030312053c0a6842308b6001c48a81b7046e09244808ac78532241a562c23b0452090c4838901122a0a6422d84f1044600240aa4ac3808a05340aa8189084a116c4818915047a08ac483890105322b0606b8222957f159c0514abd91d2244c04884c5894606d2260c4c10846131255dc13700a607ec0ae4ab98ada031e31e8584818b031400780c6956f23bc483824511d52ad6028845f02b92ace0888ab1812e102a557c09308152ab6048849d0371176630f85d895570ec41f44aa9869a0fa2440c88107d12a9e1588aa58a6a14cc21c4aa388be057a550c30b078a116419744a1827611740aa449f8942127c2054a9f821e04440104a9d8c6217d22f8c13b027a06722b1c5630be10f4e1ec83d30a8d2a6e19a8a9986c60e9a54bc33507552a5619a83a689bf128c0dc44dd89be10ac26e4a938b0a18f42bc4a918a8e2a3e2c686010c890aae0d881b502261294253840a85530aac20482a8951b03c40954a8b81ae0882544c1330291) (ReplayFast.packedGroup 6 0x17242bb45e98c7a17a2082c13f157903f608283d101f92c8e0808b218c5e17021e3c3b1078d12d61d884b48c3b187c30e4b1f8b7a0c122d5c61f0b55165620b85948f0f0b3c07583010b021e1a58ec8eb0b7d2ade1748a91882a2a42551c415154509be1b1840a84db09b41f3826e95232a440954aa9825622be2c083048ed3131418145b78c6216da3b3c3af06260ef22d8c63d0b611d961fd8ac28b8f17242e347638c8617be30f85ee8b0b01c408143cb8ec6083c3b385850ed22adc13f8aa9057e14044578a1f0eca04841e54b1b81c203fa575c41505e22baa58cc24301fd2c5e13f830496270ed42054b0f80e20d22586c3b70762039a585c52d15851b8e03880fe8b1f17242c745b38c4e16ca317c6270af914462898511087116163b187690dc60b7413b8415156e03ac3b3852d057e0c042de85bf0b8218f431886270c761614317857d0a8e0fd429f83cf0a0204043b280dd161116562ca812a921b18c431785408b8b0b5c4868ace898b131431d458d8b1a17141814b0987620f2a1e3c31b078d2c1622584bc95fb0ec41e34a9381ae0872040ca93020101fe03f800501012ade55b876895db084c51e4aeb899e15222c2c4150b0916b615d853e8b0b161431d85ac8beb09fc2fa461387da0ebc30945c58c021712573c2bf097d17d61d783ed01d6038408085790af618f431885850bea04ac1fa83c095b318f431d4acf882a143c16b8546958f040c11d80fe9587105428782ef0a8d2ade3b1876709f62aa615f852d082a1b8c13f80eb05ba0c042de85bf0c7a18c42c2862f02560fd429f4aa38a8e243631d863d0b7a0c0247ac33506b523ae318862e8f0f105c167810d02551e162fc86010c6e14fa2fbc6270bed184e1e081010ba317d4318857a8b5b04ac1ec85468b4b0ec4282849f0871168e13c83008b3713ec29f45978c0216322cac3010b031614262c63d0b7912fe296853e829300d40a444b586360f22238c36b15290cbe04684c48633128c26c429b8c02160204ac095081500c601882539206080601188ef0472241c01188ef047e2c4a0adc49902b5068e21884bc82e705041328469030e05aa0b7c49703e9058624a82010112069a0aac469030e2bb206dc05d07d1020e04481fb034d014e28a848b0a5100c6018805300462ada029c031120e020c12e88f504b6242c12788fb004623bc09980db00a606ec0eb81e911f2239c0fc81550c5205ba0aac59b0b461692029c1410106097447a825b0062014c0aa84bf15b1055648585ad120e1e1415f878881b700c4483808304ba23d412d890b00a6085c0a0802311de24440e5811f11ce036c2d681550f0e24320aac04701ce241c01181a311dd036e01188ef0282014c041825f04b6085c12e88f5006224440b985910c52166c08f88e7005a04cc12789070396168c48585a511f2165c2ff85d1088a098443681ad02aa080c47481610772036c486830b008e2bc40104161804623bc0998083049e00c448381cb02e6164431485a304ba23d412d890b0b36169447c8053035a050447d8217023e239c2ca86250ad205841ba890d0616011c55f802082c3008c477802d0266028c000816102be079e0b8820c82c3117c48781970419055601188ef0266020c1278031120e24440e581730b2218a42d1825d11ea096c485859b0b4a23e402981ad0282097c10b811f11ce00b42cb85ff0ba2165431285690c261114130815503ce094c486839106ea1f0c05182bf000212d420e816084a7008c4778133008e0084026832f02c2113c22f890e83cf008c477802d1222111448383b901b624340d1c3c5154505ce01188ef02e600c4483802311de072c14d82471616243a06dc30906ea0c62018c08304ba23d412d890b00a60a2447d802311de04cc129829911f207e406d81a312222b0c2d386250b2a079c4738125004623bc09988eb0062092c0a4891502ee2b3a0f3c02311de04cc48588f503f22b0c2d1862902de082a0d1c1e70415036e02984bf1611020e029802311de020c48880db0396070456340db8106244401188ef01b6184448a844700a60a2409981a311ce00b42388907053223e424980870352169c3128595029205c4143447181b611c20d1c0db0c22245401188ef08e2092c483812511d5020e02981a30226020a308c14109e208820d1c0db02d3050427b82208107036c02988fb0282008c477886d02d20dbc2c1815b121a239c22480350106068c25fc02311de06fc0e48ac683470a240a0802311de04cc05185690ace189431485950b4605240b884710442241c2168299052a23e448581a303f205ac47a40838106021c47c81d7157905a606d88fb02d2079c48384718282008c477824715fa08821c2cae90b210a6e01188ef087e04cc0a48b05040905a606d81410442109421884be81b7014c01188ef002e036c0b4890705322c3447c41698376050401188ef037a072c573415b870a102a06dc02301ae2adc01188ef01ae23ac01880530436036c008828911f60504099886d04a60a6414a829b11f2242c0ad824b122a05a44888ac30b4e18942ca814902e214944878471040b05dc47a416983ce114c28383c90816160c24d84c282b707e447a818302d1014e3088141004623bc0998b0f049e096c12e890b11ea2aa4293890f087e117c0bb81490b2218a42cd815f02b6)) (q (ReplayFast.packedGroup 6 0xbc43204b65951e152a5b1c0b701a116b628085ac96c30b9c30f4b5d85d6190605b812e8b6b129c04b81b48b6716d42d98597079719041e54b5980822b8a2d6c52f0b592d2e00380a70b9d2d2605c81288f3b04343ce415b86ca0e2c1c4811b02b516662e98598968f1154195467181e219c255acab502512d0e49e824112412cc619a83a4965f11ec039834a9657101c1c645fd866617f227cc21909f12c6e2438438961711745774ab587ae0e5254ac399072e0f5c1fc812883372b642f4852d099a15141ea839880b301640cd4a9188c6136a3cec2e916511e6e27b8a8a877b0ef43cccb2b0a750ee631783b88f2f03845a48765881e1d923cac3110f2703741e4479187ae040a3c5c03d00f51d96070850107811bd62458487065519c60868a908cdf015403d45fd817217f2315c5ef0b15189e07086128c3f133c2a445f98a5a15122e8c5d101f917b61fb85448bd70fec20a45658af2158e0638ad907971d942fc40cd816e0bc40978a8f082901de3cd80cd0f2e1e7429683b10dea01dc3c8807107de2d7c1e5878b0a2a187c5b143cb95862da42b2864680ef1e6c06687970f3a14b437a80eb0f320f2c33786710c56122c3c984c1095a104403b85eb01622a6c3c5828500a62d0c2828ae313d208e411f8a6d02422d1a03bc07706422ad21f3c03707150f6e0538b2e877316242f685fc819b1e6c20783b90dea03ac3cc83cb0f3a14b40668793098212b45b288dd09160f6c03b85eb01622a6c3c582850a2a014c1f384fb07d214ec5a585630c6d17ae3c9897701721e5419a8a95152e0d541af84c706220ddc2ef861909cd03363ce879b0dea03342f5857915b22c2c3c5851507960a142bf85730af62a743c88071081e0fb431345eb8f2201c458d40cd8f3a1e6c20783ed0f320f2c337867109160f6c034807700ea2a7c59885790af615fc56c8a9d0ae62c2c3c582850a2a014c2f584fb01620ef4066831101362d82598c799081e1e741ed806916370fb40758b1a95370bbc5ac8ac28bd71e743cc8a9b0f2a133405c8979111e127c26b851308da2d7429443db8796122c1f683af01d6105c1ad8331066a1e5426680b9073217ac2f68a9d07b62cc428782850f152da6076827b02052d2e198833516950f9e1f283e706aa14a422c8aee965f0d9c1c5462b86362cbc25a807700ea047c3154b6780e20342305c3330729157e23e855f0c152cc655a835b06220f8c59883bc96972d2c3ca4b6587721e4c3c8807106262d7c53f803d06512d8e312807a8c4f189c5b0809b01a52d861c5839106ca12f424384530a512d7e10588fa96bb13ec1aa831107792d6e1b2840a8c0b03d43024b598c8a2d5e2cb812e96ab158c3104b538a5a10525a8c4ad09cd2d3e22c832a969b0d8c1d24a918a620b845484b4b86c20e5220fc55d083d2d262e880fe968f1e643cd8793098212b44d34b3d81d62cf2250c04909412d161b0839296871e6c3c98799098212b452d4b39899e0bb42a54b2f86362ad6245835c8c6314b457546278622189a315c38b01c60d9c0104629847227a2313c0e1077d189601c803d0791187e07a860f80b60fa2303c32315f9181607980208c0312b41bb83930bd217722d2c5030b4917f62098b38855704fc15545f5882e17d22fdc249165d05262248148888304fc2204083826a020a2a3c179156904b620b812c82b304d40ac4215827208520aec13502b9069e09b81a6835304dc0d441a5826e069218ac30906290c5e184831687870ebc1e1439588260e521e0c3af07810ef61d783bc882b10542a34131882e04c2094c417025104be20b812e8a9310542a44545882a15122a6c4150a990e6e209839a8733104c1cc439388260e4a1cbc413072d15d630085748bb718042ed45558c4a15522afc62b0abd173631585cc8b2718ac2c945e38c3e178a2b9c61f0ae50f6e31383da87fb18c41fe45df8c62177a2d7c6310b5d16ee2dd860e8ba716ec2e9454f8c52153a20fc607083d157e302841e87fb17f41fe43db8bf60f6a001c55f000515662ac80028aab15540014ab78a62043455b415f826a057a5a0c0f10257105c0954ad589e2036412f82208a9710542a54a9382822a4a0b0c13702c1014e1428052865f04fc1974aad827e2ab2565c14115a9137e09f84de864f0c2c193432d86160cb227cc3b509f1054609d8150836304fc0d8416d827a05b20b5c13d02d50f261d883c886530c2c194432b86160caa0dcc13f037106ce09f81b2836f04fc0db41b5827e06d2477c02311dd240601889008447050411142218282088210ec1410439087e0a0821e951705045454155827a0552562c13f15892aa60e88aca87970f2c1078aa90502288259fc03d07152aa61e5879900de083c2938b3f0f2201fc5544b3f8a46083c3cd8799146214043cb83c70f2613042568a2c967b03840804b3b86260d1259cc12907f20e5259bc36307192cd603780fc966700dc03c4b3189f614a2597c2430496272a596c6370bcb18042f24b2b8b9218da594c41701d604aa593c62f020518f62de83028baf189c2eb457d8afa189c2e083008c7718f420a863b0a8d0b8e298841505c6143c2a34b2581360df21dfc3af077d2aa623d88fc8bff105c55445718bae189c2b8455d800617fc2ae4abd81d60402546c06f020517e620b82ef1519172630085f88aef) (ReplayFast.packedGroup 6 0xc8602f80be80970ddc616853a807f0c84312803f176e012a095c58d0255155e2ab876c943f0c6c25a83db1706287c5f247b385b20b543d94c4981d6184a623c0eb02513116208854107ee0dda621c61d0c690e5605c8361072902be0ed80ae97430b140934b2588220b045d0462b83e207bc2548b24872b04bc315839484bf097c1f44b4587aa2d12620c3f5034306842b7443b861a10ea61bc0eb186d179e2bb85e6987f15b40684b918be62e4261ec121161130ee22a844b06a930e626383a490270c4c4094c37915e1f7a61ac5c1060930ce55c80ce98630ff42c34c2f85ca1f32616c31109f62bf23c2c0e10f0930ae296852f10052ac655882aa875f0d841d7490d8b7e0fec4864c29880e049a613c5e90735309626f8c13184704442054c218812049a605c04117f5287e3028a1e932326444e58a33046626621d6c3ff0759290e2108c0a886f10dc219830f1485307e0458c1a983b078c5d84c1b80aa02fa585c27504da145c11145b380922c2a12cc5b305de096260cc08b017d305e07580cc969f2c245a783c8982b028449b4c13812e06e250fc33915550dfe09d813f03dd085e11689d4829b050410b814c86f70dec1f8837e9433287c1178a189823303c22a840b0a6a12ea138c0d704e1303e22a849b0975303624e84ba981710ac25d4c09808a039a277c4ef0a6d301e19c807506b1301602a80789807294412289d481e709b413a80f304453006134826707d12ffe0f484c097fb109421884ba95c7115c571408185de0202057c08d015d067e0b2819e97f7116c57943cb8b120f2a0d0c5df06f1016602c81a097f321343ce880497ef0b945e7405980b201ea5fac0b7019d2fce17887bc8d2312cc050837c8c8303ac320468f8d1e1a440104bf188aa2e4a5f7c0b702592fb61fd812c978b18742e14ab781d62ada5e1c2d5059e1f925d5cbc3178a1ca25aac4d117562d545a84bab89a22eaa5f5c005000e02fa457c0b705b222bc0974be9856a1e1a5f3c2bd060d2b0e16e859507f62a8a040c0ed020202042bc83fb15b22b0a28cc51906762aaa5f2c0e301ca00825f1c4ad07e52f861ba8a2897bf26fc5cd8a0297bb0c341d983e897b704441b58098978b0b3c5e24bd9889e2bba149c63f0b6e0a4a1d7c3af081a0ff21dfc40d077d2f1616582d10e39184e2808612974b10445d2479787da1e5a54dc0f115352ef61788bc49673143c59c42578486095a5aec0f116b9150e22c8542959f14b45674bb380ae03da5d8c03b17791d9604881b082930fb43b24133826605224eec4cd176615222dcc2930b7216dc2cb863f13b92c6e1d583a9067a2ec2300c361082218023c2c5010f09290e29b840a94732eec4ce8227130505460c5815093e31344266868c93bb04344e9c2e9082a26f61ec812a91fb050c48f81cb12450a8e151840a91db23b447e89bd02ea27c24e3c18d08d11e663cc89c713a608b452749c7844e08944ee4799938e28e411c8a428883023422043c1881e1e641e04543878a0cb229ec48116350fce29e83f30a852f5e25784e695f3010c22a8af897a306c40d9800717a12f5605d875297a7050409f82b0970f02345c34547826a151a5e8c42302a111a6228804102a105ae234816a82b30e140ac4bcf821a2ca25e6c451032600ec0a84bcb899a1f625e4c2f110052f1e05c87c4978b0b7417787ae82db11a40b646eb817602dc37546718a1e19c25e1c2dd05ae0b443894bc185ee09c25dfc0510ed9057e028815e96c307f43b6c46102b91b9625b843882c32aec56b81608b77024426f45a18dca02e43b6447f88fe16ec2d04257847608fc4ef425584ae0f6412a4a3780522a224edc02d151126464ed8991048a27024edc22f045a25f24dbc4d50a9126ce4d9899b139e08cc51b49b39366265411f89c49367089c11489809357125c25d49438a622d82498c0ad024d23c649989b9039a2892476c8ed02f605dc47848ed935623b248fc931128624b40e0891e9287071c4d949319286276c0df8a109247248c0e181c9136d248e49881bd1245023e04780be936707344d949ab82f226aa5dec18b15992eee5dd8bbd1392090c4bd4bbd848208fc4cb4bbb9476264412589c09773115c0a745d38ba60c5a5dbc04500920f225dac42309b52ece1fb839297630dac010403f807e010c1e4479b855e1e6c1544b8f80822e3a5d7c40507112eb621f8a89070a05722ccc59906292eae1b083968c2703843094ba9899a152a5d3c07101f92e96256852f0a812dde0348356968303845bb4613881e184a040c0f101022d023c2c78507812e8e5648568974312cc2a04b9f83de2ab40fb4b9d973a2e7c4ff81c912512e7e0de81bf12652e764dc891b038626ba5cdc1bd0382289207bc0d501ed2afe0028abe973301145cbc45b15c52e56003801701cd2e4e0238aee972310341e0446588ce11941f44b8f88ae07b45714b8d81ae039a1dfc313077d2e2e27a8a8a971313c45454b77881e2dda5c3c1df02092e160d7843897070c8407283c896ef03b42808b76970308642834b7f91d614fa2e9c5d300052df6267854a96f7133c2744b7981220082035c60900d6000a57dc49d15f52dde13d861296eb1e7408682e90a62161c2c485b70c5e2dce07f8ac7020608a41494b7181c209ec0804b6f811a06d25b6c30f081501ce03980d096d7))) (q (q (ReplayFast.packedGroup 6 0x13341748c9b07311aee1d986c9051210dc18586bb1786198408c83c88d932f0c33446c38a6213342a446bb8a5e197231cc6cb0c721b22354c51517b918e631c86c30a5a1aa432ec3ed057e1e1231cc52d0d520c2c1878afd09f60afc31c853f07e6104425483890d7518e635486390b8e304c32e499d977628e4114823313a924fe0c9899c925710041f4491d923a24ac0e0893e996b20dc26887cc99670b3c40c4cb183c21852657c6031609180619983130c01325e22d8c9697f7063c5fd4b6781da2d9a61fc30516432c842c24b6780e20fbc13e89ad935a040a3c4c0eb115d0efe03883be8e031c0407580770f122d0e13f88ae963f0b5c2b1827d163d277656c85e9099a277259ec3e518692bb616e83968a9b12b42968c7f099a0b8c3164397899a0e5c05c854c95731da42a443bf84fe0efa371c27f167917361f786e2877302e419980eb07721612098c0eb016e1734098495196862542528cb310126306a2e6cab916cd151e13f8a50877f03841df447f81722a5461f42cb85962bb2015c17908be0d0c01584430b9a151c258847e995b0104566c1bb159932ae0dd84a0976306ec5d84ca9889e2bbe0218b0915dd054601d8150994f0d0403d4ca587a21612651c3ed0f092bae16e8c8c872f163c323858b0bde02e4266839695772aec5478aea96c70f3c081406b80da01aa31ec2dd13a60adc31e456d87a615b45b1469186c21a42599c0551665328659080fc986b122c1ad4abb816e04b6178812c8fdb2fbc55c8bf48f6301c4069471b8fda09fc38d80eb115e1ec24d6c62f186910760a0813d04d90006230849503fa0002041cae915b62aec20e808282f705ec4d6817913f905ee0a1817b13f9314e16e80eb072925ce4ba88e9068625ca4e4c4cf1392314a64fc44b09753136162820a98070ed41114b9b84a20e122a8c55101452dfe2108c4c85c31edc38482e10f5d28ce28a83e8937329bc53584e314d926664dc8b9b13fd17ee4cc85fb1805270612389c0846308c410b49cb939608ac12089c29397272c11a8a3296b7063456e43858052057c1c28a88853b044c14e8ab0829f06240a74b4583c22ec2522c039032a301214cc2990445277e22281cd13b516e6266852d16a2185c171c5e915b22d12149c531021a0ba42dc421384260a4c171461f8a5a187a4e4cc8d0b79265e5ad84388bd70f3c2f5492381aa039a48fc2dd191a18f248cc625169d053e0f0814e8927124c0d445d1923e174448c8247045a265a48fc91f1246277c11b89c2924708bc12489c8923f25ec4bf8231130524662e88993046a268a2e8c24b048a08cc522415d923e248c0e781c5123100060ae8001034d16161f78584877f17441df4a5181c217440a44a3b87ea2dfa12cc50f04b1030e00880170185246e2668c9e8b37166c58448f189e2087a2e6c43d0a8e0c542e6859c894b065403c43d791e2246a1e8c3d107ae0d2207cc3ef07ae03e41a441b7894a06da10bc2171392291411c8a3a842f085c4ef822714a1085e11282168c770f6431d4c9f8bd22b641cb4c9d84fe184a5a2cb450a89313e1d283a9067a02fa5bec3c90a0d267601d815292fb25f411b89d491e3267449b81c911e126760e581cd1265246e4df891b039e23c20d9c4a503651d8e1d883b50a0d17b616d8b7c872f0e641cb83d50bd91536097812d07ae0f641fc83fb07361d8c2a644df853e137a4ccc999133a091c4be4c13857e0b7413f8300981f0434167812c97d32fa417482cf106d2fa63fd82dd101d2a562f480c71529181e2828606978709fc5f44bab97862eaa27cc51709f12e0e1c08c0e877f0fac1df44a7894e304a5bbcc4f071510ee18d8b83096a0f6c06e80e308762ddc07f4c9b87aa153264cc48b06b1325e278850687a70bc41e94a8d85022a324e9c10d15b2031c29889d2988f02e46234bed88de0c621e9c0c717da0f4a64ac09106412fb605b8bec9927044c16289308f6b0b5416c87b499230cdc1aa4c8f84fe09ec3f74b7f87f62dfc2df463b8c7616f2646c0c715b215242a583fb1379322e22d85068b8b09dc29442798a5a0afc13c85c499130a142944c79858631e21e9cad9018e0bc41e98b6a990f14042c64c8588a6141a641c30f06160e3a640c53b047a15020a6c219029931fe296854096332c640814b57876e0ed411049dd8a960f544ee49b7936e191405e8b5698fb0cec1d34c7b8af2040a63cc4af0a8131de00a801b061a02fc1d34c7581d604ba057c041015d31ce17287e0978f02dc5e34c7186ce02625f7c2d917dd2db61d98b6c8fa322bc3e842b985722002637c113024d31b61b183a89743044c5d04c6b85820c1a55ac5e9018e0fec1fb8ab4864b0c941e44c6586c6319254ac0b9152931a625784ea967f2cfc0934c6786c62cc2589c439154a2c4a632c31b096a047c1c54c47821a311a614cc29071527f648789e702ea27f2631c4d50f91318619d83e898bf11545774bd382262f4a62ec2dd05b21f722a1c0470a85316e0228acc97870b745e14c5989f62c2262bc141027e0aa262ac04517f5314e16c830498a311542298afc989f115425e4c4d885612f259fc407167e2a7a409c43509791636161858c8f0b103c3c240db80c2036a402c80510262022625c2d501e217fa619cab901a11f6605c87d8976f30cc096476d85820c0a2c6c4af07e5) (ReplayFast.packedGroup 6 0xa96201812684d7125c26d4267876a0edc14a82228463225c07d886a802b00541188929038a24ca118c1cf038e27fa00ac9371406070c5124001818a005419a800118ca08341058c3505ee02b45d08b951835023e1f683c08003031400a833500022fac47a835500aa307c2528c050316023c10582f717420b141d08c3b17e20ec434240158462005212bc37511ad08c60628363000219b417b82f90416083464980ad050a0e2c2a185288117114c3b1401585f20bdc5f5866f0226005400080c5059202c4336820b041a0b1414285f10a5213ec04580e907ca09ac1338605033a024404982b1074a14ac263823104ae0a84411425785422074410872b104a2d44646861684630a9412b884d04fe08c2152c5ed04af0afc12b42a180e2008a12bc303157216f42df80c711d604bc1f9875f095a1d32045c20d0416044c062808b073e095c1f48763052f108421184d881170b1400a80c5054a0a84495808b04e60cec08f817d052e2a9212bc0c5073e0c8412b82728643017c190808f01260e7c1d2401b8762102a00ac015003602fa1f5c3eb0ecd0e8610581f5192a0e82243c0eb025e162431780e10b9911361b58c1a87430834105800103ea187c0ce429788a607d2045cbeb05420a5c139808b06410e7e1ee839f0815095e60083ff074908c618284c50a91085e08f81a58bf6069412b897f0482268a0afc2311396085a000c20b00020b1417b400185ee057c08c8001041a065c105815505f20e8409f8091054a0a7c0d780bf16da0174139844d09190e861d0815f023e08340c6820b17d603140fa844b090e046408f8b0d041a063410581f50896102c1d28449189e0cec00c8aa4890f0be408c8beb018a0c3c202836b06d20e7c5e982b10c0a123406b8aab01cd11360c68197089a08c6118852e8743057c08f820d031a082c231816f89b20c640b7415f85ee0be40af84010806082c09381d5056208340cb83b1000206342438b81034b17ec12b8239047a260a0afcbeb011602fc02e8061002a004c106818d0416119417b81131742075417c8c01154e11342e8408b801e006400d808b0b9d000626f815f041a06640b8820b037605541d08001114622a424a886a80030e8426381a502be08340c6820b03ea112c22286850002057c106818d041607d4222844b018a12dc1d2830d0676018405f801916260bda222c11305ed0e8617b820b02be0694106818d03ea065c00081130546233c20582a10f310a8e24b8afe834b047c344820d011600040cb80c502361a1c461823f112d00060af8689041a06340cb819902e2082c0dd8155018a0d8c1b583a1017e013415184a903ea047c17b82890002293c11f89a08003124400088f311ee06940fe85570b4d00062228a370b222ba456d85930002281407d89868b2727cc11f8984854708340cb819902e2082c15184df85120bda151c1bb054607a450889fb121229cc24ac49503fa069456b8bbe854706ec1518a6f09be23cc5b088f689bf137c492892d03fa2efa26fca0f010e145c4fc42a38b3a0a8c537444786822d1a151cad3054623cc47b849503490a8e2c9813315a628dc20d8447054606a40d2808712490a8e5098a0d1542281411f8986834b07f40d2415f8d1208340cb819902e2082c0dd8155018a075c0ea82a3094e0e8414f815f149a089c520415f888a057c49288e5128a24ec49c84611735057e4ef859115d229bc4fc8a4b120e28fc230825102bd0a8e0488c4f09be0a8c45d822711851a26106818d13b10a8e1d082a30b751a1e6278463093e136228bc49503fa145a336c51505f1198624a81fd010e145e5df8ad7034d0a8e15282a2891b145c2464659816e1f6232bc2dd139117b62f680eb0cae2d0c3ef465781d60b74329c27f187d17b6387875d0ec20b6c13f8305187e16f41ec8ad90bd910be1a1891085c32eac1704035806a10ba0ecc1d917a118e620886908c3f024460d44d78036135a2dcc1dd15f5112618784488b5b00ec5fd459983c6271a27cc4a31849096605d8b5481e303c412c44d780322d2a224cc77001910de20785ac886714cc27c442f889216640994427846e08cc4f543b3888a28da1ccc2db0c3d0bb617889b6824b0ecc21b40c989aa0b6c2a5400d801a0e643298639086610bc26b866d0cd2199432b84cd06160c3c2dc865901920494160864b015a0e2a092c125058a29ba092c6690cca10cc213864b097a12bc641812514e50326334830b0792324c330864b081e0b042578bd7188631fa006c00d0d72003431c8433003610bc00a86b109ae133406080b912f1003600686390866006c21380150dba030405c86e101921b0425d84ad12ed0326185830f0866109c1c4838b015a12f2006c0c90db214b416e800d0d5203a431c80b9025e163c32386870a9103265768638801b18e4006801f00360054064868f15da1a4a064c2d501e218e4064868d0d122b3c3228597017204ba064c639017a0b5400a842f0036032431c843309c20be4176897113e21b722afc0a1129910f621e855e8d0f135426686868d9313342878544825b02f409642ed89aa0bb44b846bb86262a0235ac3c917322bf211ac99d177608ac11a897c82bb23f40ae452f842e14bc4e089ca8a5f085c11e89ca87331aec32b810d0d7618e405c86b10d6a03ac2978b490d72163c323858b0bde)) (q (ReplayFast.packedGroup 6 0x23ac31781030a922e94263858500de0e7c39c86e9091623d21cfcb3718ce2d3463684b70e7a0e7c2778b0881bf14b406f865d04fe1c8c1838b090b7e13ec4758be307e6217439043478a5a0d1c1688bc30cba09fc1808aa30b7a16fc2e083d9079e2b64475862f0d862e94081865b0e9e1d14038843b0e750d1e358870701bf14b432e82dd13161ae434b869901bd051e01383f50d71037e1fa80268193000c1598121125214b418185bd0b7e170456c88eb0c5e2d4c1ec83cf0192166c1fa841102561d24331843b0ca61cfa064c0c90c7a10dc3ab40c98e4a1b8c40840038006037c064876104fe30da064c2c50e02044c1598123028e19a433380c9049a13044db424d86c62cdc1c581a316fe162422a8769092e08561ee8b4c81931d4c064870e828f0acc16e83030b7a031c63a89930196082c49a40df868e013e00182b304fe0c1c2de8ad9009e1e1c4a1870e809f0c1c2de80c70e4e03ac16e8aed123e31d461f880d098e02c454b8bf880070acc36a86d70eba03ac43182dd1786205c08982c50e0209fc35c89a106022b0c1fd81090216217c2de85bf0b820f3c285850f0a1a1d9c1d880c715d616bc317810301ba037c63a8b090b26013c27d85210a461c742ac855d0006156c3068215049a051c0a2860908fa124453049b78e96157e258855e93630b9c38449af818e02c463a49a38b7a304a4c5c2dd0a5a1ae460983f5131616fa4d0c2dd04fe038435c83fb0ecd26764758b249333104420f499780e223a24c9c27f131b03ac16e83030b8218bc5b18ac2931723ac2cd498992f2032c4a7492f925e032c4b04987847e292a4c2c92307d1257e5358907068629a20b5c03b15e501960c0806502d505b602f8c1880cb05b4032895e836b06ec0da460f80ae183a4afc0631465256e45188c304a222ea118c2311185080e4fc8a0f03fa29ba0ffc24114e107ee0fd81ff12b607e44af41ff840607fc4f6497f92d6270c114897e92d7089c11f899283f725ac4fb81fb141507060e08a6c9307196438741cd94da27640e689408383283c0e089d889af128c5484233947e2764119899e8373135c64981b892fb2fa439749718c0a09ca4a2c0c1128a2bc24aac0eb00e22c624a2c05d0181225e46888c90776225a195c341065524ee08d840a927306fc20c49378832211e5d189da883300b420c484583aa2dba2a8c0830b2204ca18ac02f0aa20c523dac1bb15c51e7e0dd84c08d531e7c42284af108d0b5e35487b505ad009e01384bf163a304a05dcbc70e5e02ec384493396420c02496c41118fd24ae39684ad0e6924a649589291966210239cc0710e71247648e882f059e202a495c7330ebe0b44392492985ba0ba43ff492585d22fca48ec2dd05d21fe2348c10d1861068e21281a2875f14c41d7863f0d2124560dd820a9213314438e48fd8a5a328a47bc14512a923ce178812d09aa2d92472c8e5095e12c441648e5907e12cc41548d787a61f22454c8ef162a24523e2c8a9099e13343e248a998c620ca426caa5109921762548b36909b2e14157454d882215321c2c175070920a61868b1a89af003c26b429d858a0a720bdc06902f50d1e1a387608fbf1ecc35487608fb3045c1b38b128d6b128435a46e18b062bf2064c0bb09aa0b6c37080c9157216f41ea83f7184d182e13f80fc868f2f0c40d43338666182c1c980cb09c60d1a386c2db0e191f4e16e87de8d7303ac09542d78d720b5c16987108f3309e438d4785891623d442d43c786360f1c281852119221e123c8c06f0506040a3c2c3b10c0e1da655289968a6b09bc29a8aa50a2231823b3caa306020f641e78b2289a320643df84d1101d1d1e1d88c510d091c7630184bc8e0b131c48f46e585b60b4438346a985b61aa2370c2db060503263b480c88d171a2c36ec4490041171627d85c48d530b5c5de8704898b2ce426286a88db30eec51842eb899a277417546cb97160fa2360c4fb00a51ae638e82db0e091ac626782db0a5a2ae226dc4b90dc910c6216843081f303e42e644318862136a354c2d306051a4e0758ac28c730f642c2428185022cd223fc4cd08fd1556202838a857715542d3849284270ba408685310576084a20fc8290c721f4a013c0eb05ba14b460984fd09fe09fc2de85bf0b822a8c2ca80c715d623ac31783cf0a1a04240858c7518fe2c6455e8491009e009c20f463984fe1e243a345dd86062a8c2e083d9079e2c9a171c639165a2c92025c4cd0a5a1044256836105c61774316804a8d230ba4361468f8d1e217426887de8d1f133c5e541538082054a346c13b028217422fdc5fb141224740df89d0861f28044dd81bd14450c36186830f074a0032270c99909c226fc0e289ae89c326640e58bde8827128c27043eb881a0faa1d7c413075d1a26346868913151a3650c86898d1208ec1148a1a8d132634112898888b7116c5ac468782260aba337ca8f16d5187e2168b0089cf0f4c26782eb8c2e139a0b4c2a902d20aba170cbab05bf0b8430f82df05d61c7a30fcc730e2917ee48e81c7039a26c22f8c3ef0bae18bc3c883448bdb02e4395459d810e05d40df85168b271414584458996ee13022abc3b71805150e16e852f937a2d4a12bc25711b914ae1448aac892b227447183bb11b1123629c886a87830f7c29443a1876a0ec464541918322054a190c34100fd) (q (ReplayFast.packedGroup 6 0xe5c41342ef98560bbc24885490c8a165c1f8872f0f3a1fea1f8c3470e62311c3fe43938a5a12bc1778bd70c2e18642f48ad911d6151463f83d507e2103c1c988308a5f14dc29f852f191d14fe13d87e88a6f09ec3f8452f8a5a0e7c30b8ad912361b2405c871489ff210c39a8397106912864a18708878717cc1e142138cde18c2108c20b145905162508c4d028a0324399883f10821ffc10882130e360a143bc80eb156e01bc4e983cf18f5084606481450ffe1ccc42082b30ce2274c149871b0af208440758ab70a2a16141e78821020601bc3bc8b3d178112860a280c9107e21041598a210a460484584841991fa20e2177c4cd0a7d098e1a3841e83a71f1465a4145828a0b140e985270a46032409082b3161213242488419050a0bbc1068a2704c623b4037802288330bd451381e114fa269412589e085df10643bd414582460512175c8fd0e610516064807703a6148c159811d02422c2427f84a9098208542a682ef050a14bc0a284a105d620d2297c1450e69128617887cb028b23f43bb806f028a23ba177c2ef05d6128227fc1d30a46032428f852702422c2403b855f058e1534107828509fe0bbc17584a1049a23d4183881c894320d43f48b411061083e03b820f145a23942578391166e0e3439a88350ef612841ff83670172251447b42ef89fa0bbc38a8b410e610bbe27e82ef01d6184c3f544ff91ca12bc59b88430e6a20d427e839683a713fc17b81d288330d1c3bb41d3823a048c064852f0762074c16280770d6a13bc14ec29d0bf5074e29781211612140c1e4811d0246032416383b314a6074c21a43b387621d1c25b85370b05074e0dd8a5b144212b40f081d3120624f44e78a0700de10645d183b28a5f14bc27fc2c509fd15364218737189220f229fc83111fa20d2297c0c9056613242488a5289ff082c5104435886a210a27ec73505de1fba174c2e9136113be1d889088997132c396804b0e5d132e48e804b17d113264218347107912461998347086b249439a43479856328a199c73105d21ff2095c4af0eda04ac1fa890c8617032c49e42cd859a1c4210ac363166e162424b82150c050c1e0388b5e828f321c21a40c9828e0324001806b82460474090830d001b0acc13f800d060e16f42df85c10b86031c2f48a9d11d6175c2b98149061612d458483c909f60c441f984a9071a2cdc1af83470e861d5419987b0801b0acc162824d001a09fc18385bd0b7e170c54e88eb0ae60524035858d0cee1c0c3d387a907720f1c3d1406b818e13ec27e84ff16121b4c368875b10ae03ac05c8a951692132426580d10212042c035430d85661244162830c8923130413f83070b7e2a744758149086a1e943d48c5917c510d62af858d18b2107a1a3cbc301d6203c2fe8806861b09fc18684ad060e16fc2ef8a9d11d605245f18c45185a0c2a186c74d1786202a185c75b178620520a3c14701920b8e3af87ab17860b1440c4147800606ec16381130192051c126800d0db61d7c42d827f01d60ee464e884b078e2182126c11306c6048c59b838b0b120c2c21a824c828f000c0dd84c10246051c259820b1829051e3a4827f0f121f52080c2dd028d03260648003061a0b8c013c2c5022614b4159802705ba0404006847d0c921bec32e827f0a9a133437e83070df20f1c2de85c10dee2b64317834688fb0034296865d04fe0c1c2df85c10b8623ac317861d0b1a2c9427d839f0cb61d3c3a28b09078e03745d3873a873f13345eb41018566044c162802705ba14b4080864b0c9209fc18385bf11d611f41cf86f888fb12b44964101858a044c159865d04fe0c1c2df88eb0b1a2c9427d810106c6048c090838b16120c2c32f824c820330f420f40278a5a0c0c55c85bd0b7e170426680c715b223ac3178b5307b20f3c08080270df6197424840278a5a14bc1fa8c790cea19cc0134101860616f456c8b53079e0f642e0862f0b7e23ac296847d09de192c324865d04fe040437e8c3f17c61bdc1e386f889df321c248c58d020313ec13f8101163230fc06e806f16121bb4029873c88fb0c0c2de8ad916a60f541e783d90b82175c2df88eb018e14b455c84c7025e14bc05883f518da2a5c63f84ad09c62c3c35442e3858a044c001852d05660b8c21d82dd0cca198c37f827f060e16fc4758b25073e1d2221dc52d0876199433186ff0cba09fc3b68757154616fc1ec88eb187e2c9439f83c70e9110ee296891f0606131c2de85bf0b82031c56c88eb0c5e2d4c29783d9079e0fd40978c7f0a7e02c46368a97087625543d0443b964a1aa413f858485c7044c17182dd0e190b8e006852d0876198c3a886ff0cba09fc171875715461d241e383d9187e1cfa21dc9a3086f031c56c8b530a5e0f641fa812f01721b1c3628026873f048c126430d81920acc00182c50f320e7c13c82c502260acc0918121061a0b74328864f0de60934260855f0e2d0c3613c852d06062ae42de85bf098e2b64475830d16a60f6421b83f5082204ac38b864f049910de63c859b0a7e14043c7439f84f20e7c16e87190de6133413f8be7178a2f5a1cfc2790a5a0c0c55c85bd0b7e133406388eb0e321e3459483f518f1037e215842d0a6d032606480df058d0d1e31c854481bf000c29682b302460474090834701be0b445e1865d04fe0c0455185bd0b7e17041ec83cf15b2) (ReplayFast.packedGroup 6 0x504356867f05f219b4106828501d107ee00182f70cfe195409f813b003204f40a08013017e02dc0fd8957045a2592173c2c905a20b9c333866304fe0afc17f85bd15b20e6432642e785a20b24001827f02760504182834901ba1744291899085a31adc164801d00160064009866b0dbe1a2c15f827f05fa16f406386408593000c09f814105920aa416886b70d4a0b3c33542d1827e050400182c905520b4434a82e70cfd0b4609f814100060b2415482db05a219ea149c29300060d8408f85230d190a4e00183610526000c09d8141023e2642149c00306c2047c09d8141052625fa1b0c13f02760dfc5ce807683e307c427080768693170431785bd15b2031c59485eb15790d1e2108bb4868b112409f8b7883eb02dc19241f381c2182a00ac01503e601da0aec1f502ba01da166c2cd0e0e1efc16e87b6859b0b3416c8bc8859b1ca416d871e84ab0b3c1664139826a04e412a420b81da2dc203bc0770e02000c15f820b14450cce291819c840f27341238a5481d302dc26786310c8619142d58597040e03a45b542b3827e2e12102ca2b056628b20bdc17b13fa0814477401f86ca0e32004c009003e035c4b8419f8902067a149c991052608ec112897a82cf059c0334325986631d2186c0eb16d61e743de415781d62dd2074c15701d209ca047c50101c2023a177c071069210f41a242eb882e1a445e742e982be2a4c0d2421b822e2a9408a8021055a086c42642e3880e0e2c0f6838885bf0e9c1d4833b06310b2e51486d9131d05a65d983e8822f045c00b8168858f08840af42c5899e17e2159c4e3145d05a60d68168853b000c5254293847225aa126c0190fb108460018a62841f0ad416541478006288a0a2c2d105d104960928b5c8253028425880cf0bce0dea092c5810b4504763c583e680b3210c4168801107e20ec41a82110e69009e02d8a9880070a4c0a384110566083c2568003004e30ac2a086370bca18b406382c700b2051431280eb049a0474090812512320f245848311069e148c28d837715560fe41b08b2902520b2416f897d016210742388604804f083c0a3824d004d051e16380eb049a0a4c001805900d220bc29681470ff2247417541478526000c12682c500ee05140898747105e0b1c10781230242051c31683d30f85083e1498003049a20ac20888410a5a0b1c0a282b30242083a0a2c2c7049a0a4c00182b3053a051417784ad05c6009e162802685c730ac26485410c5a18dc4e985c902921ff2013c00300ee130401342c7849a0a4c00182b3061a1cb44958737125a18b456c82c709421c7a163c00305c6093408982c50e8e0b1c03b430d80061cca171c29300060acc17142ef88322102163c0030e66009c396429d881e2662126c059049a189414e807b042a146c61e424d80b20a4c001806905660b8c07582c7107220f4126852d06661ff4175cbcf021a274c55b85870af20f3c2db8b72858f0acc001829305c603ac1638058849b0acc0018293058a09341c9807685c70bac39b42c780d21e5a14ec12109690a4e001884300b2098e034873500d715b43e540278246157a006c51b1611000e013800d00060b1c0dd806b05c50036001802702460484131830d0006098c09081230226009c0064263858a044c001802700b201a43d5827f0a8e0a7443040c9895e12cc3a4404f912622b411b88b8804f013c0138059056614b403482290649013e027802780b201a415982630a5a03241a382c50dfe009c13c86f28193044c16280c909de09fc14940c984c614b4162805900d20acc06482ef068f0b74192c27f0bb90bbe47e86fc819309fc131852d058a044c15980c905ba0c0455185bd07b204ac21d84368193098c2968c6b019226742df40c984c60b1408982b305de093406442ef88fa23f43ab4263858a044c02c806905661c0413f8263053b13bc149c2c50d6a0ec409181211612148c14e4263931a1d645f380e1194108a616e86e4842b015c02d8aaa8337066c30b4211821a0eba0a2c82f019323f420f4059819201643998121056620fc0a2882b0822210429688fd1072083e2cd88d70c59051602c80c9107e04840a282b3108223f441c84b5064a208202cc121023a048c0a280c90566016410882c5041e1d1c1e48b090a420854421882f095a0bba10ac215100210d439a829313a613fc07582290af223d42e68822842b2c2427d8277042a23d45a78ae100122b2c4d9421587e20852107c4c9041e12441318801105a1cd441d829313a603841f6822b1721098e13b8c2b04c612b4496862d15b215245a984c70a120bbc5fe8c850a52327c1b4860307ba0e92177c91101f6269a108c059019201dc26088e50421016602c82c502420474091814501920acc1778363166e0e2c18883471612140c1d94347856613241a388010e6a20ec14989d301c20fb411583c2868f0acc2648c2b068e1cc43fe810d15761f1a177c20f07620f2458484b50a36140c1d9838d06ce2514177881f064b01c410042ef840203ec03885ed12a508561f9862d042a1cbc4e987fa842b246c10080cb1299083e264849105de13fa02cc121023a048c0a280c90566085403b82770a5e145426586b509de2c2425a8325041e14841058058899701dc1c9883b01c2082c4c7439387261cdc41b883d0172321c6518ab50c590fc6265892b095a))))) (q (q (q (ReplayFast.packedGroup 6 0x7060208403039201041ff83b1009e2b7c1c781c103c20a920e0c02b07be0f8413984b90382038444a41c184f6070407083b1009e2b7c44c889b10ce0dd41a187f28383038443a41b590fa073c46141799176073c43d414f9146073c43b40418276100c2008041029e307409182b1055a2aa404681518002019a0a7c11f02a222ac0f180410762013c56f814f094212520a7c1e3024607140a7415183c6010409d8aa9011a110421d842302a2019a0a7c1e300820ec40278adf0942225a015c02b03c60624104402b83120ec40278adf038210f40f08cb1168a130c26081d902f2053c201840107fe0ed41db83dd07be0f84441823707ce221c14c8295044209744558881005621da0bcc3b1009e2b7c1da83b711b21054437849511c2088412e8343114e05e43be414f887a06240f08acd000e053c21181c7036a22aa0ecc4c3076a0edc11181d9082a08dc0e388aa887b0ec41db8c090549070621e81e480a7160446681c710fd013e0e083b10b0632ac0f0859f009211741da83b70a0e014c5ab80e7009d160e0e08cab038201241d885b308060edc0738448891b12344394469917a229414782510fc506060c084688b0307140e188888ab7128c1ba854b91b614e446444a390fe14e444641c18006070220cc0990db907061ac81c1054908de43a888d046e21ea20ac89d11c608dc45f435987620edc60441eb831a08320e4cb45024d07061ee811f038216640f18bb106b107061ee8357038224fc0e481eb027601041db80a50dba301c60588931162092445c41c9815e048c20a41c182760edc0e48419008232b425a8451180e070220cc1c907fe0f741c787b5087a00ec64c424b915621e40e188b08393100c0018449008a100c5868448834b288c0e489ba82bf069406b815e839702ac0e0c0a70db906f61258a568367183c03c406787c20f741db8066836307040d881c5039626d20d8ca17037a27a204ac4a3036602540d8441587e22e3c2ad407f99420c1201fc283060a16f456c85c10c5e01fc1ec8b530eba0a0c18285bd15b21704034862f01fa037403f83d90a962d4c0b88ba901c200fa03fc069050603f406e817102060f3c5a9875d079e152c5a983ed175200fe263807f0eb21d4c01f8c05152d090e07582dd060a17fc2de85c107f62b643178b63082906fe0df824287af06fc49b401781d21062004c0170011082e1f6820a860f04fc18341ef973a07ba095c2c102550ebe62b83ae83ef0f5c0fb456985f21e6a080c2bf02010d2616e83488ab722ac45881c5116d01ee1b1807a8693304c13f83488aa7154c4c14559814e0262176c0eb05d9154e32c8bd480cf019c36e42b38b3e32b4159454d913e22c40e588b68a8f01541a244298a82008a20dca2d039626ea1f3c86508150c1e23183e6828305040af411d86820d8c183807b804e047403d402780aa009a03ec34100f9092e1a18902848700b404389390ad2159c5648adb1512106c0d3423f89e22df20fcc1f9130227ac12189ce83f307e44d48241133507e611f824b14bd00ae0fc802a873f180c22a84288337066c1cf454192c6032c49a453f88ae107229ec4430aa514d61c8838b08ae0d9420e452f85fe2aaa288c473042d0ace21e8390837706ec58141fb837607ea03bc2b300ed0b8e171807689ff2e7c03b4117822e01da277c1bb16fd0c1e0dd8306834706ec0d142ab83760aaa0dcc1b900ed0ebe1d7807686ff0dfc03b44e183761c72082c1bb0209116e0dd845a89b706ec582416f82de01da265c1bb0b1113260dd8cae898706ec62d44c183762b720a8c1bb02a112f63158076897306ec5ad44b78376185225ac1bb16b106de0dd81b6836706ec0d944a3837616d2250c1bb172d1246649807689032e8403b447d83762ac2238c1bb179911a60dd8468889324c403b443d83762ee221dc1bb0ec910e60dd8b98865f06ec197443783762b1221ac4b700ed07b60f6807683cb079403b414b829601da0f0c1e100ed07ae0f5807683b7076c03b41e383c601da0f4c1e900ed077e0ef8076815b02b403b40a9815201da0eec1dd00ed07460e8807683af075c03b41d583aa01da0d7c1af00ed02960528076841306ec10441b1837606c2214c1bb098507de0fb8076884b12e403b41ef83de01da20ec1bb097906b60d6807685a701c4424412585a6049220cc2ff0a510fc645588b1037a227a1f3c4a3042d0ace22482b2878f112450f43c388922cfa1d9c44912e10ebe224884c872711243b4437f8892136a1bdc449078d0c2e224853485ff112428842fd88922c4a0a6c44902990ba62248be485cf112430242d1889214f208ac44902290b2622485a4852711242e7425388922a7a126c4491549086e2248aa6842f112421c41fb8852204a0e6c1cd03f6072c0e7892081ef0694010800501ed008601082e9034a057c545853301ae039c089801b049a047c2da815c8043112417481a502be2a2c29980d701d21094216824d042e057414f821b00ae008412981ff852607fc4ec4293847208f44f5425384a60c2c4b4424d85d206940af80d7151614cc073811315fa0f842c18bfc846b1124126402188920f8402e8115155e00820a2c145185e1cda103c207047a08e44f141fb93d207244a640c981921d74258874a8283048411a40e985ce0a4c16482d103f61acc32a800318ae) (ReplayFast.packedGroup 6 0x32c485426191de27d45038a5d0cc224f212bc25704c2260411c835884c3095c4cd425f93ce091c542414184c2097a010c14100421b2a0e1c1c3028d165e1ff804f07110d761ae803b0b2e23ea2d2c0cb0b050cce29083328b47032c0e345839292239c4a5835d0b0507160e28a2c8b3718bc2f8879501f9116e089824d00362e02217c5df08b50b3608982a684ab10bc53f422986ba25cc01d4225844a02f20a2c229028a0b32114c22904aa0b322cbca29068628aa2cac0db05d1164e15483bb01960ae2270c401081213822c6c59f03ed16260fb84530ae105de22f81771759054e08f81530a4e14840fc400386ba000c01d4583868600ea2c0c3b10dc10e4e45588d5051a0e4a2b8c1f7181a07ba2b5c8f5007501d603a803a8ad307941c84567866a00ea096c4af025915862ca8a3b0601156e0d781ad029906f60de8a588a9b2cdc06243fb91de0aa4116890087ef0a9c157821905f10bb665581f6829f053c1c38360809f0ec40278ade825b0b0412040bd86ba00ea017c2ed07f602f4176812d11e60fdc2c583d5005d152e1b18477966200ea039c57100e50a2e154890b0516240203dc07b05510f5e23b83d68a7b115c25d42db85b2190201dc2db0e8603ac01d827f0fa114e6256824085b70b6c38582db00761a0434181010f9d1446141806f04850b6e16d803b04fe1e2439f42db80760b6c1cc85110cae1d0216dc03b05b6191c2e38b168a6319bc1cc451184fe00ea260c27f0c4d084e1ee83ff11aa130445a403b90461cac41080eb104a084c3e04037806e00ec0fb45058226086a0d5c267035631b2281c0eb0b0913fe074800f000e2e5414944fd880e049a261ca5714b60dd449e44c180020e9a25ec8450361000e001895e8973000c61442238006088a103c003040d071600181c48497000c125414f8006053a045c003011512de001854c8947000c63744a180062b920d8c0030361125600185688893000c22443f180060fc2091c0030245124e0018686839b000c0e640218006008207bc00301ed07fe00181fe86c3000c1b0448d800613fa101c0030405045e00181168787000c1e141b9800606e21d7c003075d11a60018688841f000c107416f800605ba00ac00300290c3e001830e88b7000c25e44418006174221ec003137110ee0018bd283ef000c0fb44398006308221bc00318ad108e001879a83df000c0f7429380060a4a10dc0030435106e001887e882b000c45143e7800629921f0c00313ed0f060018a688777000c4b643b58006233a1d0c00311410e6e00189d682bb000c0ae41f1800607c21c9c00311950e3e0018a3c86b3000c4cf433f800621aa093c003024d0abe00182ae855b000c15642c980062412163c00314d50af600189f88573000c4a042b180062762154c003120d0a9e00182b0854b000c15442998006283a14ac003149109ee03786f0839f28b40018a23039e24d2139c26709b9059e19f816684db0d9c611426786c631f212ec11118e1018e19f83e900c611ca12bc00304ae273c11d89d884af000c122898682f324ec153817884a306641064241800629b2090c003024108de4dd822d143908ce074821683b30f7c0ec41a58006069411940958806044c04a416b831e05aa118c46d059108be4d6863b060903ce17b826d09e203cc4784207840e275c5338241149108ae24e841c844b242c53a834314ed088e2a682aa838b288c0e28a00838728040e1893483c3138c52e41d987ba0ed428841c9985614c440041c7929a252c271894e8383044c1c941b7889e2c420dac59f09162b7a0d2c1a5132a09144e241a5845e08b44c04179811a10dc0db893a82bf03a428185050a5e0cfc10b414f827604fc0f841238836288a090c1a5126903ee41380b90e5902be27e88428117057c1634053857a0b0c15c402f8bde0e6a015c8f514a22a5a012c02503c62ec40128123076200940f1802f009e2b7c1ff811f00a600ac0e288ab071202ba015c025023e00bc01588c710de03ec44e4053805608c2020c18b041900961d8804f15be009401783ff071e107c12b8884804b0094017c1e507be00ac25c808b0a5100961d883b71812009402083b1009e2b7c02981e3005e12d444b8423038a21144554053854a0096020802500560ec40278adf076a0edc1ef83e103c2048c14c8267044222ac13a81c702fa220c43a84b707762232020c0250762013c56f8359192e1252017c45b03c5009646e83ff0762013c56f8041071e00ac2018401004a05f455488ab02420ac4029814f18aa05e401788c9117a0894462402f82fa315455488ab005600bc1ba81d9118608ac45d41798762013c56f8178829f2aa4455817d054a04860f084c31962071c11b4025838204840e483ff0762013c56f8041071e100c200814f03a222ac15883a1004a05e6441887f10f6128c1478804804b100420181d1056222ac1ef83e1005609cc1ff83b1009e2b7c1c7802502f2232423488c482f30f7c1f08273005e0dd40ec895b0fed00961d8804f15be156c246854b004a074445581d91195053e0e083df07c200ac13983ff0762013c56f8041071e053c0bc81b50872094411181cf045708ac46842238762013c56f888309461fdc18987f483930704015818b039107660438ad10ace15ac56d8561092614f414785391181072662a893f0781)) (q (ReplayFast.packedGroup 6 0x3b4405880902021c82076c0f903360a1428a80ed00e2051417b80f3144e061448540ed81da04ac083819b01f20a140e4412b8336148407680c70ff203e4142812b03930d2405680e90a2a0d8c59b85670716109454c803b05ee0bbc178876301b60f0c27f827082571c7c40180710255066e07c82850a2a14a426a8071020e200c38f812b8ada1eda083c0f9050a1354038827f01fe206c121872681ff09fc15f829c81f300ac03687e10fca1c4c07587e30a621eb2076c02b01da0a1406380f910021fe461584af01721fec08e84d50ace0c2c276831105e213ec3fe83ed069902e64008803033602e438f40f9818e03e440d880900a603fc01583030b7a2774406811d0ace2d34382872681ff249439340f9805603b416080f9028a0c0a07cc4af050a16fc2e188eb0c3a0fcc27d84ed08ea31a2076c06d0fc21f8c015871305c203ac09540c7818e135403680f90fca1eb4076871281f3031c1b7802b01f212b426a828509da145417b8349028a159c1a7830b15420d4a07cc0c709aa206c3de872701db0d242b6856706a1031e07c8579018e03b440d830d0e4d03b607680f9039200ac142857f0c3a12b42758475020d03e607680ff005603e423a81c9050a041e27684fb00e2041c3df8729028a07d2083c4ad082201c4296853b0c5a18dc3198ad90b920e641f581070f750726038806d0fca1eb42b68712820f09fc2cd40f981f203fe40d80710f7a15b439340f981da00ac256807107de13ac30b8621018e2b642ed857505360d2c3d880f906220c4c04d80dd024e0f2408387230a862052076c0ed08ea13540158071100212b407f8c2b08220fbc2bd857f11d6176429d834b09f60c441898afd0ff903fe076847509aa00ac401807101fe175c30d8b7b0f6d03fe1f7834b07a20c4418980ff0f261ff2076c801082201b43f082850a2a00ac4018c2b0a5212b427d853b0c5a1c7c1e987b680db01b407681c904f21ca20e4c06d0e4d03b638f806d8056093c170806d1006158c1cb86170ff603b42b3880103922a6c0588a9907561fe42638b5081db01b412782e11006158c2bc82f501da140c2e6823b04210d562cf83c918aa2bf21a9c317024e101c08883e9074e03d405f435180d200ea1a7ca7917fe289a14dc29b0bb632921a6c40f077909c636e82e704e10d26015814505ee137453d84d1099a133c3dc4339892e132a198c3311676159a18bc403024d0bce10681ee84fb02b4195420b8ae6034209cc567061502d623a830a80db0b5413e83050b7a031c63a80b50b6204e42e0862f0b7e177c07688af1896042c08483f907ea041c5b38b1f049e0ce41058abd00fe0fb403680cb062e202c05682f3128d0c5e1be837908860c242e9420b81ba049c04d844910160df41bc8443061200cc2a785cb04160c5a1a0c56707550ce609587bc866f0ec42ca433589aa15aa134c03b17b20c02110c26909ea0882196c567074d088e14f855a837b06f405e4105820a088a04ac09508f908de11b8146865314cc1fb43278a2a322200ec1110ab1002600e800884bb029c12e431f86820c9a18ec34106590c6e1a0832880770d6c01d430b86aa00ea180c35700750bc618d803a85df0c7c01d42dd869e00ea16dc34d00750b4e241803a85030c7401d422f891200ea0a4c35100750386242803a819b0d4c01d407b867200ea017c337007500ae01581490eb900ae0a480e1005601a403782d30f02122c47a802e80570384015802f805e2162015c0cd005601ec070822f18ce131c575857903e508be16e822f016e1f6a117c487007500be01787da81c3052443140cd819a1c6c0158b4104161d742b28862819b0334038803b050201ec01580e102921d7436084c0829301ec015840f193a052428080eb0bee1d7c3198ae681c300ac070807b0dde1e0c1a48780819b01ec13f807b00560fb4117875f01d6040c2bc80c705b60332117c07b00560fb4121822f0eb90a0603d806f050600ac1f682810eba1d7c117c52d0e1a08ba140c07b00560fb407587910af2031c16d806f0506033612187dc80f72104399802b107e052446b85f2805701ec3998841005620fc29680cd0ef203ac1e78a8d11ae15e20abcab7079e055a066cc170f9100ae0b8807b108220fc296873301d61f241e982f1019a00bc5b585d5079e0f54286850b1066163c3238549098e134c140848b00550a0635586af05de00ea03dc3c700f6218442f86cd0d9e040203dc07b1786205c40c869b0d3a040203dc3b101d6044c62e807b050203a413f860706f600ec1dc8585072a15e41858363191a0f9461c428180f603ac13f8281007616142bc862f018e170416d8c130fb50a0614082bf04fe03ac45787da850301ec62e828104fe0cd448f8301098e16f44d783aa850301ec1e6827f05020e521e6c6bf0d7a0404428439590b21b1436381008503314c1ea869280f731740758863057e09fc03d8853097e15f414080dd161213ec2b0428181d62af407e8281079a01a43c183950f0912fe0758933007501ee36d811306f600ec03883b900f6216a1e3c7570b561d743af82790e36145413f82bf0a5a198c3b38301154603742df85c107b22c24475862f09f612fc2c2841100760f1c3a445ab8e1a1d7a260c0eb0bea130416e840d10a50eb61ee83ac89ab122c01d402f89aa00ba1acc96f128e) (q (ReplayFast.packedGroup 6 0xcec05f821701220444136823509ee035403681450111007e0568435003d00b60628015005a00f44cb402d818a223c17f8997002f183c6534015815a0dbc00782ef0502152c06280150202053c0fb849d05fe258c06288b50a82003c47d8935137603343078085005a28ac03c80a3087e05c4423401581d2003c05680a702ba10d41c0854b018a01fc106828105de005c00a844501ab0bf417b4017832a06140cc807505ba076400b40a7841a0a0417780ad027e075c1c683ff06ce0d9427e80a700ea0b7436e80d501ed029e056854b018a075c1c684fd06ca0d9c1ff813f05020bc4177802b157e1b7406a82ff07d20b6c0f981c70196244448784e3122501fe17882ef015a029c0eb838d15ee2cac253807f09f9029e106828105de02b4007815d04ba0e0421a80a7032a061403a82dd01ea01b41c980e9002f005c17f8293001205a207ac4a3054a044c0a68422814f0054053806d086e09342494089948e08441478a14810f262449780e30a2e0224043891681c72574065892681bf01740af40c385fe0852057c7df015d013e22a83b115f2013a060caef024d026656a851d07d1025e07a8a3281170adc29c407d90e22244065888a80f700840fc405783e22be40f7404f87622e4c18b4049808609f2017c043015a0c6a00ac2d30255003e22e8049001a013c2d9800f002a02940f181ed0276031c08f811b1612127c29182310a5e03640db40158092003400a401784a61062007c00f001a04ec024845d0656167c02780170d0a094c03d80750075005e02480158dea167a007c59f002a0634017800d08ba0124195800f0ad60312007c00d0092117409d859f0b660cac017801503a206240c6805b00ae003c1498aa1022202641b6801680b70044071829280af1b7403d803a802b00bc00a80570852003422e80490656013c09d80db018a01ec04581af05fd015e017800d0b66012409d8293022e0ba2017c00d0b661174024832b0b3e013c09d818b032601d416e8015018e0a4c1748097035a024455983a701bd00362cf804908ba00bc03e80c100ea016c02b831d001a2aaa060c0ad0182030c0f28428818701f422480ad1655030603e8449015a00bc22e804f0276036c595843505fd01f60178abf05e204641e280ad08ba167c027807d054204ec0c9816b042a03041b28016818302b41c68163081500be024802f194e0a82017c049015a04ec14982f1124600bc0f28435018613fc060416389e60dfa060c2f1085203040da856a81871174027813b02c500be02480ad08ba04ec14982f11246167c027838d005e2cdc1b280c302c70b7407b40c381ce135401584310186008c2d181f2822b28c40a3823d144100be017838d06ca08ca03bc16302ca045403b821b04ca0eba0b3c49f08d6085a08bc015012210a2082c47b145503de17f83e881db141403640df81be104a053c28b0b260d64146892e812b03f4105857e8117129c076407f971a0ab203ec08b084200bc21580f7002e107407281190b02037c03181e503ba2bd40c7807f0929018e0178095011604642c080df0856108420e838101d201f41938063035a045c0f780010039018e28983b105d20cdc139806280fb00bc04a808b0232160406f84210856005c289841d05e203941d880e9050e01f405382e9066e0b9c0b340f7805e144c2158421083a022c072842d01d2119c168852715ea2aac08c858101be03dc17380a7835a0bca04acafd011714841e283db01d20e2c17483b10a260d8c26e8062805f10b4210802f0a0e022c5958391078a049a045c42b084202b425a84bd024500be0178391175e10840568389096a0ffc04a81b0805f00bc21680a701d210ac168402f805e32ac053814b0b2e02b459b842b0842144c00b8189031e005421480c301b60d12017c0a701d2022c2898105015a2cac1c68b37024e2b041ff84dd005d04160e68383122a047c0f884b702f21102045c42d02ca11bc06381830115029e053820d03e900be023842108e6018c01740a7815a0acc0538209020a07c2017c02f05d20c720fac58d072107ce4bc897509c625da0e4c903019625a20dbc9b303c611a206cc0e901b20b9c308419f8ace09a20cdc039194d05862308160828301b42c9890110da0a3c20584a711f104ae017803a823b0a2424641078aae0044030805d043a0504585410183e20e1c0f740f9859a0a3c03640ed8b760e9203ec60f00f9031e102802a80ff0a140cf406d80fe031c037806d0ee600ac37380eb01da1dc203fc0c700fe01b43b986e704fe090a076c5310ed501fe0368283028a0c142e0862f03e601fc06e80c701da0d54079cb090a46095a03fc06d0506051403f40ed902a090c39140b9920208b4477406d80da1fe4401802b10021c7c25684e70f6d01ce1908567180a01e41d383ff0c1d01b605c80ad0e3e031c3b7802b100601bc03687e10a2a11fc3fd8363071601cc1f283dd0ace0cec0db832108f6243a039c0b9015a200c01580c70ede1c7c037847f0ff60d8c1c58311166e2d3454c80b101da0fbc0398b2e81db02b41b1838b05de3014151803a8173031c3b7802b00de082405c88010ff612bc08e83630ace0e9454c80ed1666046c434803b099223fa076c36306722cda063c02b025603b406386a30d3e0afc358867881db1a9c35082bf0d6219f2063c12b018e) (ReplayFast.packedGroup 6 0x1d8c283801505ba059c55540f7852e035c0ae800f0316000a07ac02b0052075c0ea81d1036204ec14b816f17da11ac07b861f01e903de0ea80f704220a1416b40f7832a03da07ac02d01d2067401c806d05ae0be4545839b052a089c1c7402b805203a40cc819703d600ac0ea80b905a204ac07a81af01ef00042c940f5820203dc27882d7040d00ae0f58197030e0664089802b02ba021e08f8256803303a40a880188057112c0ad82a302be0cfc20a841b11560e842ce83b48053137c0a28029056a09fc14a4029856a06540c4819703060b241cd83e707c200a421f845f00a20e140bb824f041e04940b180f5010e1d84082802a818311545c180d708ed013e17d8224801b0034027408b801a0302015c08b0055070e006831a8383003418f41bf801a09a20cfc00d033d06ee0068588837300342b841ab801a14f20d1c1e1005503ee00680fa831b00343cf40c9801a03220c0c2c5005504a6094802a80b3003402c417f8abe00aa0bdc1d3005505ce006892b00550596006874682c71314015404b809600aa0b0c68f0055057e006868482b700345ff414f8c0200aa0a4c00d0b6505060068ca8827b003464f413b887a00aa096c00d18bd04860068a42821f003409e4105801a2ff206dc2590055035e00689aa81ab00345c940cd8c6200aa063c00d1541030e267802a815b133401540ab895600aa053c4b10055028e256802a811b003425d4087801a1d32042c00d105d01fe006877480cf003420f4063801a1cb2030c00d0fcd014e272802a808b0034416404389d200aa01dc4eb005500d600687c2806300343a5800d005621545768511109e1dfc013856d0fad009e03480710669007e006802b0f3e04b200ec00d09660b0c1cf8240803310042018120802b0034021831b0656004e22c8b088023111c006c02b002601141068935002a258c042802718da0034515801d06de006401d8479062a004451440198dd6168200ac013041a009c00e8045002a10d4212836100c20312009c01d008a009c008839100a6075c04684b9003203140188039084a028c00f8171006a004c653405380320314013801d002200c40b8804500c6014c0f7817f13de28bc4b181611401018e0228027003a004425c8019018a00c401c8391084a0f6c0518555003e07040b280d700261b72029c02702e200640628045003a030c0088031030a014c0ca814509be278411c8a528033007400f8027008a31b45a68b37067a109405f801900c1014e022836f05720ac414c8203037d00ee0068104804f009c26e4031808a007400683910aaa0e2c1148583080e032c0a0835d0062075c08b4027808a0d8c1c58b37007600f401381ab194e02fc17884fe8077014c033803b003a01141b1838b001e2cdc212800d02c6011c031831c8077019c00e804506c60e2c007800d08de05ec1338b37023a14ac00081450075019e00e8045166e10d426c4053801a15aa01dc01d008a0d8c1c5800f001a0d6402983a30075014e022800d06de29dc4a38a1507ae2782022c0ad003b245402281c5008a0034063832f0039011600e8b87061e00741c3853f116a056a00ec0a700fd0036293800d0276021a006c045001a07ec26d80db06ca014c00e80cd04960fc405584710302019a066c0450896003427084db06ca24ec0534053916a0114225800d03f606ec264810f018a2d3419e81cb014d0036022844b015a007c1b082ff01aa07bc00680cd07b6028c2aa84b904de014c4a2842881ab01140ee808680a700e417f8017002605241748984808b03540228053028d04ee2cc818d0412030a046c00f03ba0e42022c045122a22d4046830f038a04ec22881a309de06e2046c045122a036c04681ce81b7112c115408d811a011448a88b5055501160568044810f036c043829c81b7021c4e782470113148452f40878a4207fa022c1c3008a075c08980db02ca048408b800102e602241c58363010d0226225843507020224216814e811310d404440db886a04ac074808985a20832022c1c3144201140a38239137501160af8113027607740f2800d008a028c2aa83db0242045c49f80d708521b7411080da810f0834128808902e2021c018403586de26ec01a8a2883870e44007815d166e135c00840d5815a0052036c0d500d901de03b806c82830a240a041078512041a0e0c2cd00d906e60e0806c836f116c03641b5865201b2029c28900a5051614481448363128c03641af894201b20d6c49500d905e6249806c80b30a2402c416b875e01b20b4c43300d9059621d806c82c71244036415f890201b20a7c2fd00d9053614484f8827b3044036412b8a6601b2090c2af00d9045e153806c8227044c0364101853e01b207bc21900d903d6144821e8027004c17f860e8017004c0058ca681ab088c1d940cd8a6a0b8a061c00f0ad102e60d7806c81130d1c2188463060e09ac0448390814f04842dc81c281470ffc1c54015802a0e42044c00f02b901fe1768390805b06b40364015801e07da008c015015a00b40588071002202e42c94011802a00f46538011015a007c007807f08aa0c8c0ae80e7037101fe009803d01860c72016c02b002a02b4007807f005a004c09e8019001604fc05f8ca712c2245c4ac897912ba1674474407f88aa113c2a681f2805b007c016806198da2d341b183dd00c2)))) (q (q (ReplayFast.packedGroup 6 0xb6451381f703e2047c08081a4808b06340914033801600c416c8045006606340538a2c808b00040f58041044900ce005803d14520c2402289350fda029408f81ed02da076c0858109017e263c51689ef14020134019813505750116018800b14520c2401e80b705b2027404f802b0b72280409b80450b162fbc097810901de15742d481a9091e06aa022c031005616e45008a2906ea15cc30e80d100d20d7423a806500a607f44f7403d801600c405b82d9021a2fdc3f6858b013602842b9861d01a201a401e835d023a28a4015847500ca16e41ba805313de07f4500403d806200041128a7508ea0dd401d40378016004416c80b7005200d64b181eb008208a2008c00b006202dc16c83110252003c0088029877625bc4ac82f9047208b44b4825b12cd00460058031062200a404d80b702520b6410980110812005c22a815e8053002c01887ed17ea0fd41fc81a08023002c01880b7062204a416c82130022005c04d893b0fda2fd41af8c408023001c05f800500220302003c0070222024c00d812c8033017c0834017801e07dc00089e10422091c1228a7d018e269200ac0190017002c39b803100161f3442180db106e028c00b80670029007601882b906ea0f0200bc1130016005c421801d0a4200c40058843014600a40b2844b107a057c28088de805301f412040178062044c0058017108614dc3f8801d1682028c41e816514b5005e28a80350062044c0058843003a028c294802914b62a0c120823b0472269c4f480c70082005a01ac0310a2a044c0058843003a028c29480291459005e23a8016805700c45f08a2c802f095405e4015816e2fdc172858b064a01a430e856b08ea00ea005c06f002a0c84005802b007a00d401b80170a36045201ac03100de062c02c80a3010a0902015c03100de01a446e8173014601aa005c06f002a0c84005810500560664168844b032606e424c8497093624ec0438c1f075900ae01884a9002a0fbc0378069007a0164208852d0096011401a87150a2a13b427d802b0a76125c24d8637074a176c1ee8331002e1894398403580b201bc00a80690a1e013c56c8034809f0fbc2bc8b68809700c401e80590a5a1044254806f002a002c03480eb0ada012c02785790c5a32042c2404f8ac61eba025c0310a5a104409084a909da13ec01584530a76126c24e862d13a606dc076403d80de005419083ef04ee148c00e8285009e1cd43f780f1084e020200ac063002a135401e8139010d0056031803d002a038406b813d093611dc043403d8182021a00ac03100c601fc01e818d00de0c2c09c83e3002a012c037806902ad01fe1ee800d061500f639a8063031a01bc01e83e30a120c2c55b8113021d018e031805984c601ba01ec1b3002a189401e813900b1018e01880a30482018c293852100fb296c11e8a8680c7021c018807d01d6028c120806f00d2159c09c831100fe131c04580310a5a1044051837700c617842f185450c5e18d428483cf0206171429d407f8ace0e94226834080fb01f4061870880fb00c403e81390622159c051824100fe022e1af83a7016204a400e800f010b18a452d407f806214b420880a300de01a41bb80630bc2151431783d9079e2b1a03ec0310097028c296872f0096023c398406f80fa01fc043856b09aa1dec0378b0680ff00c405180870ace15ac18084d50a4203042cf806c80fb01c41fd4077924204cc4a44063806218fc32185df0c3a0ddc029831101690116018872f015a053c0258730806b06043844031806a01140188035803a03fc031808501d600d45b58a8f0199019e08682e50261007e0ca8358803b007400cc01f057e051c00c820c80c3097c1634027808e070a00ec5230a3e0074042852d04ee018c075861300ce0ec458480e501ba01dc142806115360f2c07d862f004e03f203bc07f036601bc454401d8a46149c051801d010e01dc09c807d0a021aea043c0c5017605ec26e897880fb20f439887c700e215b203bc14900da11540e080c080db09040368a86803b028c29183b115fa2c2408c8165003a0904543800f00db091c4f4404f831e0c82016c11902bd00ae229808c805305940828c84804b091c51840158c1e01e405480390361002600c8029001207540e8801503620b5c17c827f139a081c1168b891469002600481e3010d002600c82bf006200a408981b1035a009414b800901ae07ac0ae40258052044c0d881ad036a006415f802b033207ac0ae8121089605ac0af800100fa0eb40b0401583ae00540c38bed04fe296c0d18a58802b00a40ea81b10172074400a80e900720674168833302d1005601680e905ce14541d9810104e900260748297001207540e8802d17da0c640d8819d08d600e40364009852e035c30f84dd022603a400a81b102ba003c0c5814b02fa00940b3849f00121364073851905ce2f6c2618001009d005630f829701d202a40f18077002900ae0148113036a05c408f802b0286062c0be827f04c100ae0ae8165190a13b200cc029005603d400c808b04fe0a72045c08b03d204ea045c11303620a140d6401982260a5c06b80d9032a06240c1815d0152029400c849f09b211b408f8003034a026404540d98c3e0a5c08980e901ee02a40f1801508de01dc17c816a802b0294054861f052e044c074819d023e07e44d9823f01b2) (ReplayFast.packedGroup 5 0x3e450e40038006004c0068455005a000c0098455003a24540f4843909fa001c06b83a8800f007448a801303ae000c0088001000e00ec50a821102f202fc1478019148d004e00e89150006004400b815d023e00ec0098405003e000401240138022005c01d815d023e026c00e89150006009c00980b100022edc08681788027004c1a04027802e0574008803b042624ec08d839d004e045c0bc8c0105f1009e00880170076057408f84df004b08444f082451349007e19680138092004c01740178016005400e891503aa000c008801f002e101416f401f802a002c00e820d004a000c0638047023224540ea813f00520ffc1b58033004e0e7401b82e9012e1ecc17c801f00f500de14b80d4804f011c414834100b6009a019c00b002a007448a80030022005e3e980168053011c205801b07ba0edc01383a70a8e06fa012c00b003a24540ea8003062e10e427e8127022605341678017075100760018147137600a40228455003a077c0dc401d80ae07bc08d81648007000c0a389bb0066009400e81ee804b26ec022814703be06ec0124033800626ec0a3802983ee007608f8245131d000e48a8003003a07a41068029030a00da014c00b00222454001801d03ae00ec1068171006607a401482b5041a0654128811304ae00e409c8ca702ca2afa01dc00b002a1f4a01bc187030608a42c181c901960802014c3fb125e038c01480cb0106164403b4033922a000c00e81d703d20f0415883bb0b260a6401982bd03ce1542019c185041900760188915002200cc1e082b10776090405980ab003a075414c81a70b4e2b240f38132806700cc4f28239048e295c2918a80806700cc4f4806d0472148c52d4033806224541ba803303aa08344908239098606540cb85828067057408f82570066091c1228523135100ce12b89810492148c4f54003801600c400080b1082e000c167810d181e29d44698211176e161c1b9837106ea0ff453c829103ae2852001c00b0002004401983c10562084416a803700060aa40aa82bd02ea01440ac8132806f02c40348055007a03442bb8623006e095c0cd8138806f11d40cc8153003a00ea019c00b00660bec01b89cf13ca00f447785270ad60d0c4f3403d948a065459981b0806f002c01982fb0162091c122803700d2025201bc037041a065c044403787f602f40de852315020d0c03040338002278411c8247048a294c53e89a5148a1494112401180160b641098011006e00f4019804b041a00044f082110472294c0cb81950449012e00582d9144e012c026809b03de040411b404d801600c402289350fda2fd40ef83f507f210bc2b7404b8016)) (q (ReplayFast.packedGroup 4 0x11d4002809b0162033c2bb86230086131c23b83690002000c05280a9183e067c06f80be800b001c00284fd024e0cb408880bf000e001427e832d08ee0c5c00080030ace002c02e856b06021194007816e800b000400380030ace0024002800b0ad60c040df80c7001e0ec400280970a4e0082005c015001600140038567000201d403983df012e1bc43b080af007d00260038567001200e402383008013005400380010006199c2b38009060215ac0df80c70182003c174815d0a4e02440ff81c912a1002600580010006001c03c800d0272003c06081f7094a0022006c199032608bc0dc40078062002c00a800100e20efc13f83fb0eb20ec4312859b194e170419e8305012e02ba001c915031a032451640018062000c003800d023e05fc0078001005624d2000c0310006001c006811f02fe003c00880010076004a000c11f0001003600580070006003448a800f03c606c41678013000300040f58041006a16940114013806229d453c8375128d00360188147145a263c053800f005624d4054823b0492288451881910b5a0d72003c00b0062000c0c681e503da16e40078147116628a449a8a0106e60dc40068439000e004c167829105d5004e27e8439131e051c089801b192e0924518400d800606340f288b508ae00b2003ca01028e) (q (ReplayFast.packedGroup 2 0x159c0028003023e02a4005800d00122c240a08759037e2ccc0cc82ca801b002c0038005183e15aa005c031002a00040028007023e000c04d856706820cb4263835f001615ac18580690622003c069856f0bbe0de420680f30eb1002e00a8001000e001404d8475008618842ba80d300d20cd413d4009800e) (ReplayFast.packedGroup 0 0x1000613740628979002a154a001c01502c1000600a8001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18514 : (runProg 6 (evenMask 217) (s18514,get4 s18514 0) p18514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h40 h64 h76 h78 h80 h87 h90 h112 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u79 := (R u112 (R u80 (R u78 Z807 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z819 78) 80) 112)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s18514 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5715 u96 96) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1164,(R (R (R Z7572 u24 24) u40 40) u104 104),Z1164,Z1164⟩,(R u109 Z2323 109),Z3763⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z6070,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R (R Z7821 u40 40) u104 104),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,(R u124 Z2663 124),(R Z4385 u87 87)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z6833 u40 40) u104 104),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R (R Z1648 u16 16) u64 64),(R u26 Z2965 26),(R (R Z5220 u79 79) u126 126)⟩,⟨⟨Z1019,(R (R Z7196 u40 40) u104 104),Z1019,Z1019⟩,Z1975,Z3437,(R (R Z5413 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5757 u96 96) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z7646 u24 24) u40 40) u104 104),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2506 113),Z3831⟩,⟨⟨(R u8 Z263 8),Z6314,(R u8 Z263 8),(R u8 Z263 8)⟩,Z1505,(R u113 Z2719 113),(R Z4547 u126 126)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z6940 u40 40) u104 104),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,Z1772,(R u128 (R u124 Z3089 124) 128),(R Z5260 u79 79)⟩,⟨⟨Z1041,Z7262,Z1041,Z1041⟩,Z2038,Z3506,(R Z5477 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5785 u96 96) u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1322 26),Z7701,(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u49 Z2527 49),Z3883⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z6526,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,Z1534,(R (R Z2784 u120 120) u126 126),(R Z4648 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7003 u40 40) u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1837,(R Z3182 u64 64),(R (R Z5283 u79 79) u126 126)⟩,⟨⟨Z1102,Z7434,Z1102,Z1102⟩,Z2178,Z3616,(R (R Z5542 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5859 u120 120) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1390,Z7759,Z1390,Z1390⟩,(R u49 Z2588 49),(R Z4232 u79 79)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z6674,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,Z1584,(R (R Z2839 u87 87) u127 127),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨Z962,(R (R Z7101 u40 40) u104 104),Z962,Z962⟩,(R u45 Z1892 45),Z3328,(R (R (R Z5312 u79 79) u126 126) u127 127)⟩,⟨⟨Z1132,(R (R Z7462 u40 40) u104 104),Z1132,Z1132⟩,(R u107 Z2234 107),Z3674,(R Z5653 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5730 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z7593,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,(R u109 Z2327 109),Z3774⟩,⟨⟨(R u1 Z206 1),Z6086,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1466,Z2670,(R (R Z4416 u87 87) u126 126)⟩,⟨⟨(R u45 Z631 45),Z6852,(R u45 Z631 45),(R u45 Z631 45)⟩,(R u49 (R u1 Z1688 1) 49),Z2999,(R (R (R Z5225 u79 79) u87 87) u96 96)⟩,⟨⟨Z1026,(R Z7227 u24 24),Z1026,Z1026⟩,(R (R Z1990 u104 104) u110 110),Z3463,(R (R Z5429 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5762 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1310 26),(R (R (R Z7667 u24 24) u40 40) u104 104),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u113 Z2510 113),Z3866⟩,⟨⟨(R u78 Z290 78),Z6414,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1513,Z2734,(R Z4564 u96 96)⟩,⟨⟨(R Z746 u16 16),(R Z6959 u24 24),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1779,(R u124 (R Z3102 u108 108) 124),(R (R Z5267 u79 79) u127 127)⟩,⟨⟨Z1067,(R (R Z7281 u40 40) u104 104),Z1067,Z1067⟩,(R (R Z2046 u104 104) u111 111),Z3524,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5812 u120 120) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1326 26),Z7733,(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u49 Z2532 49),(R Z4194 u79 79)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z6574,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,Z1572,Z2790,(R Z4668 u126 126)⟩,⟨⟨Z906,(R (R Z7016 u40 40) u104 104),Z906,Z906⟩,(R Z1862 u40 40),(R Z3235 u64 64),(R (R Z5288 u79 79) u120 120)⟩,⟨⟨Z1112,Z7442,Z1112,Z1112⟩,(R (R Z2203 u108 108) u110 110),Z3620,(R (R (R Z5547 u87 87) u96 96) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5982 u24 24),Z141,Z141⟩,⟨Z1399,(R (R Z7776 u40 40) u104 104),Z1399,Z1399⟩,(R u113 Z2605 113),(R (R Z4248 u79 79) u126 126)⟩,⟨⟨Z512,(R (R Z6742 u40 40) u104 104),Z512,Z512⟩,Z1588,(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z5200 u79 79)⟩,⟨⟨(R Z983 u87 87),(R (R Z7131 u40 40) u104 104),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u109 Z1930 109),Z3375,(R Z5326 u127 127)⟩,⟨⟨Z1137,(R (R Z7475 u40 40) u104 104),Z1137,Z1137⟩,(R (R (R u107 Z2241 107) u108 108) u111 111),Z3680,(R Z5665 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5739 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,Z7601,Z1254,Z1254⟩,(R u45 Z2337 45),Z3810⟩,⟨⟨(R u65 Z232 65),Z6158,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1475,(R u49 Z2682 49),(R Z4500 u120 120)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z6870 u40 40) u104 104),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1731,(R u124 (R u107 Z3028 107) 124),(R (R (R Z5234 u79 79) u87 87) u127 127)⟩,⟨⟨Z1030,Z7238,Z1030,Z1030⟩,(R (R Z1995 u104 104) u110 110),Z3488,(R Z5464 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5768 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1314 26),(R (R (R Z7676 u24 24) u40 40) u104 104),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u113 Z2515 113),Z3875⟩,⟨⟨Z300,(R Z6458 u24 24),Z300,Z300⟩,Z1517,Z2750,(R (R Z4576 u96 96) u120 120)⟩,⟨⟨Z750,Z6967,Z750,Z750⟩,Z1784,(R u45 Z3121 45),(R (R Z5271 u79 79) u96 96)⟩,⟨⟨(R Z1089 u87 87),Z7413,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u109 (R u107 Z2129 107) 109),Z3572,(R (R Z5528 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5833 u120 120) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,Z7739,Z1362,Z1362⟩,(R u113 Z2552 113),(R Z4208 u79 79)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z6594,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,Z1576,Z2797,(R Z4689 u127 127)⟩,⟨⟨Z932,(R (R Z7025 u40 40) u104 104),Z932,Z932⟩,Z1873,Z3318,(R (R Z5294 u79 79) u120 120)⟩,⟨⟨Z1122,Z7449,Z1122,Z1122⟩,(R u43 Z2214 43),Z3639,(R (R Z5558 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z6018,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1409,(R (R Z7785 u40 40) u104 104),Z1409,Z1409⟩,(R u113 Z2617 113),(R Z4332 u96 96)⟩,⟨⟨(R u43 Z531 43),(R Z6794 u24 24),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1592,(R u113 Z2928 113),(R (R Z5206 u79 79) u126 126)⟩,⟨⟨Z989,Z7149,Z989,Z989⟩,Z1950,Z3394,(R Z5371 u126 126)⟩,⟨⟨Z1143,(R Z7507 u24 24),Z1143,Z1143⟩,(R u45 Z2299 45),Z3686,(R (R Z5671 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5749 u120 120) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1293,(R Z7633 u24 24),Z1293,Z1293⟩,(R u49 Z2490 49),Z3827⟩,⟨⟨Z244,Z6206,Z244,Z244⟩,Z1497,(R u113 Z2712 113),Z4531⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z6933,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,Z1756,(R u107 Z3045 107),(R Z5251 u79 79)⟩,⟨⟨Z1034,Z7248,Z1034,Z1034⟩,(R Z2021 u40 40),Z3496,(R (R Z5469 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5775 u96 96) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1318 26),Z7694,(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u113 Z2521 113),Z3879⟩,⟨⟨(R u8 Z309 8),(R Z6486 u24 24),(R u8 Z309 8),(R u8 Z309 8)⟩,(R u26 Z1524 26),Z2779,(R (R Z4588 u96 96) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6983,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z1819 107),Z3176,(R Z5277 u79 79)⟩,⟨⟨(R Z1094 u87 87),(R Z7425 u24 24),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2155,Z3595,(R Z5535 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5848 u120 120) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1383,(R (R Z7754 u40 40) u104 104),Z1383,Z1383⟩,(R u113 Z2556 113),(R Z4224 u79 79)⟩,⟨⟨(R u65 Z446 65),Z6638,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1580,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨Z957,(R (R Z7076 u40 40) u104 104),Z957,Z957⟩,(R Z1887 u108 108),Z3323,(R (R Z5301 u79 79) u126 126)⟩,⟨⟨Z1126,(R (R Z7455 u40 40) u104 104),Z1126,Z1126⟩,(R u43 Z2224 43),Z3656,(R (R Z5570 u87 87) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z6054 u24 24),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1414 26),(R (R Z7804 u40 40) u104 104),(R u26 Z1414 26),(R u26 Z1414 26)⟩,Z2641,(R Z4377 u87 87)⟩,⟨⟨(R u12 Z573 12),(R (R Z6812 u40 40) u104 104),(R u12 Z573 12),(R u12 Z573 12)⟩,(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),Z2942,(R Z5214 u79 79)⟩,⟨⟨Z999,(R (R Z7160 u40 40) u104 104),Z999,Z999⟩,(R Z1965 u40 40),Z3432,(R (R Z5378 u96 96) u120 120)⟩,⟨⟨Z1159,(R (R Z7533 u40 40) u104 104),Z1159,Z1159⟩,(R u45 Z2310 45),Z3713,(R Z5709 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5716 u96 96) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1165,(R Z7574 u24 24),Z1165,Z1165⟩,(R u109 Z2324 109),Z3765⟩,⟨⟨Z194,Z6074,Z194,Z194⟩,⟨(R u12 Z1430 12),(R (R Z7833 u40 40) u104 104),(R u12 Z1430 12),(R u12 Z1430 12)⟩,Z2664,(R Z4387 u87 87)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z6842 u40 40) u104 104),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),(R u124 Z2975 124),(R (R Z5221 u79 79) u127 127)⟩,⟨⟨Z1020,Z7200,Z1020,Z1020⟩,Z1976,Z3439,(R (R Z5414 u120 120) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5759 u96 96) u126 126),Z35,Z35⟩,⟨(R Z1305 u90 90),(R (R (R Z7654 u24 24) u40 40) u104 104),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u113 Z2507 113),Z3832⟩,⟨⟨(R Z272 u14 14),Z6366,(R Z272 u14 14),(R Z272 u14 14)⟩,Z1506,(R u113 Z2720 113),(R Z4549 u127 127)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z6942,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,Z1774,(R u128 (R u124 Z3091 124) 128),(R Z5262 u79 79)⟩,⟨⟨Z1063,Z7263,Z1063,Z1063⟩,Z2041,Z3517,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1323 26),Z7702,(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u49 Z2528 49),Z3884⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6534,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u26 Z1537 26),(R Z2785 u126 126),Z4652⟩,⟨⟨Z883,Z7005,Z883,Z883⟩,Z1853,(R Z3184 u64 64),(R (R Z5284 u79 79) u127 127)⟩,⟨⟨Z1103,Z7435,Z1103,Z1103⟩,Z2179,Z3617,(R (R Z5543 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1391,(R (R Z7770 u40 40) u104 104),Z1391,Z1391⟩,(R u113 Z2602 113),(R (R Z4238 u79 79) u120 120)⟩,⟨⟨(R u78 Z492 78),Z6694,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1585,Z2841,(R Z5193 u79 79)⟩,⟨⟨Z970,(R (R (R Z7112 u24 24) u40 40) u104 104),Z970,Z970⟩,(R u109 Z1918 109),Z3337,(R Z5317 u96 96)⟩,⟨⟨Z1133,Z7466,Z1133,Z1133⟩,(R u107 Z2238 107),Z3675,(R Z5661 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5731 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120),Z7597,(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120)⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3794⟩,⟨⟨(R u65 Z221 65),Z6090,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1467,(R u124 Z2674 124),(R (R Z4418 u87 87) u127 127)⟩,⟨⟨(R u45 Z633 45),(R (R Z6857 u40 40) u104 104),(R u45 Z633 45),(R u45 Z633 45)⟩,(R u113 (R u65 Z1714 65) 113),(R u43 Z3011 43),(R (R Z5226 u79 79) u87 87)⟩,⟨⟨Z1027,(R Z7228 u24 24),Z1027,Z1027⟩,(R (R Z1991 u104 104) u110 110),Z3464,(R Z5444 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5764 u96 96) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1311 26),(R (R (R Z7673 u24 24) u40 40) u104 104),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u113 Z2511 113),Z3868⟩,⟨⟨(R u78 Z291 78),(R (R Z6426 u40 40) u104 104),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1514,Z2737,(R (R Z4573 u96 96) u120 120)⟩,⟨⟨(R Z747 u16 16),Z6961,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1780,Z3105,(R (R Z5268 u79 79) u96 96)⟩,⟨⟨Z1068,(R Z7399 u24 24),Z1068,Z1068⟩,(R (R Z2047 u104 104) u111 111),Z3540,(R (R Z5505 u120 120) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5813 u120 120) u127 127),Z87,Z87⟩,⟨(R u26 Z1327 26),(R (R Z7735 u40 40) u104 104),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u113 Z2549 113),(R Z4196 u79 79)⟩,⟨⟨(R u8 Z354 8),(R (R Z6578 u40 40) u104 104),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1573,Z2793,(R Z4672 u127 127)⟩,⟨⟨Z921,(R (R Z7022 u40 40) u104 104),Z921,Z921⟩,(R Z1863 u40 40),(R Z3236 u64 64),(R (R Z5290 u79 79) u126 126)⟩,⟨⟨Z1113,Z7444,Z1113,Z1113⟩,(R (R Z2204 u108 108) u110 110),Z3632,(R (R (R Z5549 u87 87) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z5994,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1403,(R (R Z7782 u40 40) u104 104),Z1403,Z1403⟩,(R u113 Z2612 113),(R (R Z4250 u79 79) u127 127)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z6758 u40 40) u104 104),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,Z1589,(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z5201 u79 79)⟩,⟨⟨(R Z984 u87 87),Z7137,(R Z984 u87 87),(R Z984 u87 87)⟩,(R u109 Z1931 109),Z3380,(R Z5329 u87 87)⟩,⟨⟨Z1138,(R (R Z7477 u40 40) u104 104),Z1138,Z1138⟩,(R u43 Z2244 43),Z3682,(R Z5666 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5741 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1255 26),Z7603,(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3813⟩,⟨⟨(R u65 Z233 65),(R Z6186 u24 24),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1489,(R u49 Z2688 49),(R Z4512 u127 127)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z6871 u40 40) u104 104),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1742,(R u124 (R u107 Z3033 107) 124),(R Z5247 u79 79)⟩,⟨⟨Z1031,Z7239,Z1031,Z1031⟩,(R Z2017 u40 40),Z3489,(R Z5465 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5770 u96 96) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1315 26),Z7688,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u113 Z2516 113),Z3876⟩,⟨⟨(R u8 Z302 8),(R (R (R Z6469 u24 24) u40 40) u104 104),(R u8 Z302 8),(R u8 Z302 8)⟩,Z1519,Z2754,(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6973 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z1789 43),(R u109 Z3150 109),(R (R (R Z5273 u79 79) u96 96) u120 120)⟩,⟨⟨(R Z1090 u87 87),Z7414,(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u109 (R u107 Z2139 107) 109),Z3575,(R (R Z5530 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5834 u120 120) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1365,(R (R Z7742 u40 40) u104 104),Z1365,Z1365⟩,(R u113 Z2553 113),(R Z4212 u79 79)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z6605 u40 40) u104 104),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,Z1577,Z2802,(R Z4691 u127 127)⟩,⟨⟨(R Z933 u90 90),(R (R Z7047 u40 40) u104 104),(R Z933 u90 90),(R Z933 u90 90)⟩,Z1879,Z3320,(R (R Z5296 u79 79) u126 126)⟩,⟨⟨Z1123,Z7450,Z1123,Z1123⟩,(R u43 Z2221 43),Z3641,(R Z5560 u87 87)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6022,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1410,Z7791,Z1410,Z1410⟩,Z2626,Z4341⟩,⟨⟨(R u107 Z554 107),Z6797,(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R (R Z1619 u79 79) u87 87) u96 96),(R u113 Z2930 113),(R Z5210 u79 79)⟩,⟨⟨Z991,(R (R Z7152 u40 40) u104 104),Z991,Z991⟩,Z1961,Z3395,(R Z5372 u127 127)⟩,⟨⟨Z1145,Z7522,Z1145,Z1145⟩,(R u45 Z2300 45),Z3707,Z5672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5752 u126 126) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1299,(R Z7634 u24 24),Z1299,Z1299⟩,(R u49 Z2491 49),Z3828⟩,⟨⟨Z247,Z6214,Z247,Z247⟩,Z1499,(R u113 Z2713 113),(R Z4537 u120 120)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z6934 u24 24),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,Z1768,(R u128 (R u124 Z3079 124) 128),(R (R Z5254 u79 79) u120 120)⟩,⟨⟨Z1037,(R (R Z7251 u40 40) u104 104),Z1037,Z1037⟩,Z2022,Z3498,(R (R Z5471 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5777 u96 96) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1319 26),Z7695,(R u26 Z1319 26),(R u26 Z1319 26)⟩,Z2522,Z3880⟩,⟨⟨(R u8 Z310 8),Z6498,(R u8 Z310 8),(R u8 Z310 8)⟩,(R u26 Z1526 26),(R (R Z2781 u120 120) u126 126),Z4624⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z1827 107),(R Z3179 u64 64),(R Z5278 u79 79)⟩,⟨⟨Z1095,(R (R (R Z7428 u24 24) u40 40) u104 104),Z1095,Z1095⟩,Z2175,Z3613,(R Z5536 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5849 u120 120) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1387,(R (R Z7755 u40 40) u104 104),Z1387,Z1387⟩,(R u113 Z2557 113),(R Z4226 u79 79)⟩,⟨⟨(R u65 Z449 65),Z6646,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1581,(R (R Z2836 u87 87) u120 120),(R (R Z4718 u120 120) u127 127)⟩,⟨⟨Z958,Z7086,Z958,Z958⟩,(R (R Z1888 u104 104) u108 108),Z3324,(R (R Z5302 u79 79) u127 127)⟩,⟨⟨Z1127,Z7457,Z1127,Z1127⟩,(R u43 Z2225 43),Z3658,(R (R (R Z5582 u87 87) u120 120) u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6058,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R (R Z7805 u40 40) u104 104),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,Z2647,(R Z4378 u87 87)⟩,⟨⟨(R u12 Z579 12),(R (R (R Z6823 u24 24) u40 40) u104 104),(R u12 Z579 12),(R u12 Z579 12)⟩,Z1626,Z2946,(R Z5215 u79 79)⟩,⟨⟨Z1005,Z7191,Z1005,Z1005⟩,(R Z1966 u40 40),Z3433,(R (R Z5380 u96 96) u126 126)⟩,⟨⟨Z1160,Z7535,Z1160,Z1160⟩,(R u45 Z2311 45),Z3719,(R Z5710 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5723 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1166,Z7588,Z1166,Z1166⟩,(R u109 Z2325 109),Z3767⟩,⟨⟨(R u1 Z195 1),(R (R Z6078 u40 40) u104 104),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u124 Z1448 124),(R (R Z7835 u40 40) u104 104),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u124 Z2668 124),(R Z4392 u87 87)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z6848,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),(R u124 Z2986 124),(R (R Z5223 u79 79) u87 87)⟩,⟨⟨Z1021,Z7206,Z1021,Z1021⟩,Z1979,Z3460,(R (R Z5421 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5760 u96 96) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1308 26),(R Z7656 u24 24),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2508 113),Z3854⟩,⟨⟨(R u78 Z281 78),Z6374,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1507,(R u113 Z2725 113),(R Z4550 u127 127)⟩,⟨⟨(R u78 Z714 78),Z6950,(R u78 Z714 78),(R u78 Z714 78)⟩,Z1775,(R u124 Z3093 124),(R (R Z5264 u79 79) u120 120)⟩,⟨⟨Z1064,(R (R Z7266 u40 40) u104 104),Z1064,Z1064⟩,(R (R Z2043 u104 104) u111 111),Z3519,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5792 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1324 26),Z7703,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u49 Z2529 49),Z3885⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z6542,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,(R u78 Z1553 78),(R (R Z2786 u120 120) u126 126),(R Z4657 u120 120)⟩,⟨⟨(R u26 Z894 26),Z7006,(R u26 Z894 26),(R u26 Z894 26)⟩,(R Z1859 u40 40),(R Z3232 u64 64),(R Z5285 u79 79)⟩,⟨⟨Z1104,(R (R Z7438 u40 40) u104 104),Z1104,Z1104⟩,Z2201,Z3618,(R (R Z5544 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5954,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1397,Z7771,Z1397,Z1397⟩,(R u113 Z2603 113),(R (R Z4240 u79 79) u120 120)⟩,⟨⟨(R u78 Z503 78),Z6722,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1586,(R (R Z2863 u24 24) u40 40),(R (R Z5194 u79 79) u87 87)⟩,⟨⟨Z971,Z7120,Z971,Z971⟩,(R u109 Z1924 109),Z3339,Z5321⟩,⟨⟨Z1134,(R (R Z7468 u40 40) u104 104),Z1134,Z1134⟩,(R u107 Z2239 107),Z3677,(R Z5662 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5736 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120),Z7598,(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120)⟩,(R u45 Z2334 45),Z3799⟩,⟨⟨(R u65 Z226 65),Z6094,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1468,(R Z2677 u120 120),(R (R Z4420 u87 87) u127 127)⟩,⟨⟨(R u45 Z634 45),(R (R Z6863 u40 40) u104 104),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u113 (R u65 Z1720 65) 113),(R u43 Z3016 43),(R (R (R Z5231 u79 79) u87 87) u120 120)⟩,⟨⟨Z1028,(R Z7229 u24 24),Z1028,Z1028⟩,(R (R Z1993 u104 104) u110 110),Z3465,Z5447⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5766 u96 96) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1312 26),(R (R (R Z7674 u24 24) u40 40) u104 104),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u113 Z2512 113),Z3873⟩,⟨⟨(R u78 Z293 78),(R Z6450 u24 24),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1515,Z2748,(R (R Z4574 u96 96) u120 120)⟩,⟨⟨(R Z748 u16 16),Z6962,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1781,(R u45 Z3108 45),(R (R Z5269 u79 79) u96 96)⟩,⟨⟨Z1076,(R (R Z7405 u40 40) u104 104),Z1076,Z1076⟩,(R Z2048 u111 111),Z3559,(R Z5521 u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z5816 u126 126) u127 127),Z88,Z88⟩,⟨(R u26 Z1329 26),Z7737,(R u26 Z1329 26),(R u26 Z1329 26)⟩,(R u113 Z2550 113),(R (R Z4198 u79 79) u87 87)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z6586,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,Z1574,Z2795,(R Z4677 u120 120)⟩,⟨⟨(R Z930 u90 90),(R (R Z7023 u40 40) u104 104),(R Z930 u90 90),(R Z930 u90 90)⟩,Z1866,Z3237,(R (R Z5291 u79 79) u127 127)⟩,⟨⟨Z1114,Z7445,Z1114,Z1114⟩,(R u43 Z2212 43),Z3633,(R (R (R Z5550 u87 87) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z6006 u40 40) u104 104),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1407,(R (R Z7783 u40 40) u104 104),Z1407,Z1407⟩,(R u113 Z2613 113),(R (R Z4252 u79 79) u127 127)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z6781 u24 24),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,Z1590,Z2893,(R Z5202 u79 79)⟩,⟨⟨(R Z985 u87 87),(R (R Z7139 u40 40) u104 104),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u109 Z1936 109),Z3392,(R Z5333 u87 87)⟩,⟨⟨Z1140,Z7492,Z1140,Z1140⟩,(R u43 (R u12 Z2246 12) 43),Z3683,(R (R Z5668 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5742 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1280,(R (R Z7606 u40 40) u104 104),Z1280,Z1280⟩,(R u45 (R u43 Z2394 43) 45),Z3817⟩,⟨⟨(R u65 Z237 65),Z6194,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1493,(R u49 Z2694 49),(R Z4514 u96 96)⟩,⟨⟨(R u109 Z663 109),(R (R Z6872 u40 40) u104 104),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1754,(R u124 (R u107 Z3035 107) 124),(R (R Z5248 u79 79) u96 96)⟩,⟨⟨Z1032,(R (R Z7242 u40 40) u104 104),Z1032,Z1032⟩,(R Z2018 u40 40),Z3491,(R Z5466 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5772 u96 96) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1316 26),Z7689,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2517 113),Z3877⟩,⟨⟨(R u8 Z305 8),(R (R (R Z6470 u24 24) u40 40) u104 104),(R u8 Z305 8),(R u8 Z305 8)⟩,(R u26 Z1520 26),Z2759,(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6976 u24 24) u40 40) u104 104),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z1815 107),(R u109 Z3151 109),(R (R (R Z5275 u79 79) u96 96) u126 126)⟩,⟨⟨(R Z1091 u87 87),(R (R Z7417 u40 40) u104 104),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3578,(R (R Z5531 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5837 u126 126) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1381,Z7746,Z1381,Z1381⟩,(R u113 Z2554 113),(R (R Z4214 u79 79) u96 96)⟩,⟨⟨(R u65 Z434 65),(R (R Z6606 u40 40) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1578,Z2807,(R (R Z4713 u120 120) u126 126)⟩,⟨⟨(R Z934 u90 90),(R Z7070 u24 24),(R Z934 u90 90),(R Z934 u90 90)⟩,(R (R Z1884 u104 104) u108 108),Z3321,(R (R Z5297 u79 79) u127 127)⟩,⟨⟨Z1124,Z7451,Z1124,Z1124⟩,(R u43 Z2222 43),Z3652,(R (R Z5562 u87 87) u120 120)⟩⟩,⟨⟨⟨Z177,Z6034,Z177,Z177⟩,⟨Z1411,(R (R Z7797 u40 40) u104 104),Z1411,Z1411⟩,Z2628,Z4343⟩,⟨⟨(R u107 Z558 107),(R (R Z6800 u40 40) u104 104),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R (R Z1621 u79 79) u96 96) u127 127),(R u113 Z2934 113),(R (R Z5212 u79 79) u96 96)⟩,⟨⟨Z992,(R (R Z7158 u40 40) u104 104),Z992,Z992⟩,Z1962,Z3397,(R Z5374 u96 96)⟩,⟨⟨Z1146,(R (R Z7525 u40 40) u104 104),Z1146,Z1146⟩,(R u45 Z2301 45),Z3708,(R Z5678 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5753 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1301 u90 90),(R (R (R Z7637 u24 24) u40 40) u104 104),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u49 Z2495 49),Z3829⟩,⟨⟨(R u8 Z251 8),Z6218,(R u8 Z251 8),(R u8 Z251 8)⟩,Z1501,(R u113 Z2714 113),(R Z4539 u120 120)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z6936,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,Z1769,(R u124 Z3082 124),(R (R Z5257 u79 79) u127 127)⟩,⟨⟨Z1039,Z7255,Z1039,Z1039⟩,Z2034,Z3500,(R (R Z5472 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5778 u96 96) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1320 26),Z7697,(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R u49 Z2525 49),Z3881⟩,⟨⟨Z320,Z6506,Z320,Z320⟩,(R u26 Z1530 26),(R (R Z2782 u120 120) u126 126),(R Z4633 u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6995 u40 40) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z1828 107),(R Z3180 u64 64),(R Z5279 u79 79)⟩,⟨⟨Z1100,(R Z7429 u24 24),Z1100,Z1100⟩,Z2176,Z3614,(R (R Z5540 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5852 u126 126) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,(R (R Z7756 u40 40) u104 104),Z1388,Z1388⟩,(R u113 Z2558 113),(R Z4228 u79 79)⟩,⟨⟨Z459,(R (R Z6658 u40 40) u104 104),Z459,Z459⟩,Z1582,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z4720 u120 120) u127 127)⟩,⟨⟨Z959,(R (R Z7089 u40 40) u104 104),Z959,Z959⟩,(R (R Z1889 u104 104) u108 108),Z3325,(R (R (R Z5308 u79 79) u120 120) u126 126)⟩,⟨⟨Z1128,Z7458,Z1128,Z1128⟩,(R u107 Z2232 107),Z3671,(R (R (R Z5583 u87 87) u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z6062,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z7806 u40 40) u104 104),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R Z2650 u60 60),(R Z4379 u87 87)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z6824 u24 24),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R (R Z1646 u16 16) u24 24),(R u26 Z2953 26),(R Z5216 u79 79)⟩,⟨⟨Z1016,Z7192,Z1016,Z1016⟩,(R Z1967 u40 40),Z3434,Z5384⟩,⟨⟨Z1161,(R (R Z7552 u40 40) u104 104),Z1161,Z1161⟩,(R u45 Z2312 45),Z3735,(R Z5711 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5724 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1173 u24 24),(R (R Z7591 u40 40) u104 104),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u109 Z2326 109),Z3773⟩,⟨⟨(R u1 Z200 1),Z6082,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R Z7838 u40 40) u104 104),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,(R u124 Z2669 124),(R (R Z4408 u87 87) u120 120)⟩,⟨⟨Z618,(R (R Z6850 u40 40) u104 104),Z618,Z618⟩,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z5224 u79 79) u87 87)⟩,⟨⟨Z1022,Z7218,Z1022,Z1022⟩,Z1988,Z3462,(R Z5423 u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5761 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1309 26),(R (R (R Z7661 u24 24) u40 40) u104 104),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u113 Z2509 113),Z3861⟩,⟨⟨(R u78 Z282 78),Z6386,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1510,(R u113 Z2726 113),(R Z4551 u127 127)⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R Z6953 u40 40) u104 104),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,Z1778,(R u128 (R u124 Z3096 124) 128),(R (R Z5266 u79 79) u126 126)⟩,⟨⟨Z1065,(R (R Z7279 u40 40) u104 104),Z1065,Z1065⟩,(R (R Z2044 u104 104) u111 111),Z3521,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5794 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1325 26),(R (R Z7706 u40 40) u104 104),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u49 Z2531 49),Z3886⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z6554,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,(R (R (R Z1567 u90 90) u96 96) u126 126),Z2787,(R Z4659 u120 120)⟩,⟨⟨(R u26 Z901 26),(R (R Z7010 u40 40) u104 104),(R u26 Z901 26),(R u26 Z901 26)⟩,(R Z1860 u40 40),(R Z3234 u64 64),(R Z5286 u79 79)⟩,⟨⟨Z1105,Z7441,Z1105,Z1105⟩,(R (R Z2202 u108 108) u110 110),Z3619,(R (R Z5545 u87 87) u96 96)⟩⟩,⟨⟨⟨Z139,Z5962,Z139,Z139⟩,⟨Z1398,Z7774,Z1398,Z1398⟩,(R u113 Z2604 113),(R (R Z4246 u79 79) u126 126)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z6725 u40 40) u104 104),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1587,(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z5197 u79 79)⟩,⟨⟨Z982,(R (R Z7122 u40 40) u104 104),Z982,Z982⟩,(R u109 Z1925 109),Z3372,(R Z5325 u126 126)⟩,⟨⟨Z1136,(R (R Z7474 u40 40) u104 104),Z1136,Z1136⟩,(R u107 Z2240 107),Z3679,(R Z5664 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5737 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R Z7599 u40 40) u104 104),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,(R u45 Z2335 45),Z3800⟩,⟨⟨(R u65 Z231 65),(R (R Z6146 u40 40) u104 104),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1471,Z2681,(R Z4498 u120 120)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z6869 u40 40) u104 104),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R u113 (R u65 Z1723 65) 113),(R u43 Z3018 43),(R (R (R Z5233 u79 79) u87 87) u126 126)⟩,⟨⟨Z1029,(R (R (R Z7232 u24 24) u40 40) u104 104),Z1029,Z1029⟩,(R Z1994 u110 110),Z3467,Z5448⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5767 u96 96) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1313 26),(R (R (R Z7675 u24 24) u40 40) u104 104),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u113 Z2513 113),Z3874⟩,⟨⟨(R Z296 u72 72),(R Z6454 u24 24),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1516,Z2749,(R (R Z4575 u96 96) u120 120)⟩,⟨⟨(R Z749 u16 16),(R (R Z6965 u40 40) u104 104),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1782,(R u45 Z3115 45),(R (R Z5270 u79 79) u96 96)⟩,⟨⟨Z1077,(R Z7411 u24 24),Z1077,Z1077⟩,(R u45 (R u43 Z2103 43) 45),Z3564,(R (R Z5522 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5821 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1360,Z7738,Z1360,Z1360⟩,(R u113 Z2551 113),(R Z4206 u79 79)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z6590,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,Z1575,Z2796,(R Z4679 u120 120)⟩,⟨⟨(R Z931 u90 90),(R (R Z7024 u40 40) u104 104),(R Z931 u90 90),(R Z931 u90 90)⟩,Z1867,Z3317,(R Z5292 u79 79)⟩,⟨⟨Z1115,(R (R Z7447 u40 40) u104 104),Z1115,Z1115⟩,(R u43 Z2213 43),Z3635,(R (R Z5557 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z6014,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1408,(R (R Z7784 u40 40) u104 104),Z1408,Z1408⟩,(R u113 Z2614 113),(R Z4330 u96 96)⟩,⟨⟨(R u43 Z530 43),(R (R Z6787 u40 40) u104 104),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1591,(R u113 Z2924 113),(R (R Z5204 u79 79) u120 120)⟩,⟨⟨Z986,(R (R Z7146 u40 40) u104 104),Z986,Z986⟩,Z1943,Z3393,(R Z5363 u96 96)⟩,⟨⟨Z1142,(R (R (R Z7506 u24 24) u40 40) u104 104),Z1142,Z1142⟩,(R u43 (R u12 Z2251 12) 43),Z3684,(R (R Z5670 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5748 u120 120) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1292,(R (R Z7619 u40 40) u104 104),Z1292,Z1292⟩,(R u45 (R u43 Z2395 43) 45),Z3826⟩,⟨⟨(R u65 Z239 65),Z6198,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1496,(R u113 Z2708 113),Z4529⟩,⟨⟨(R u109 Z664 109),(R (R Z6895 u40 40) u104 104),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1755,(R u107 Z3041 107),(R Z5250 u79 79)⟩,⟨⟨Z1033,Z7246,Z1033,Z1033⟩,(R Z2020 u40 40),Z3495,(R Z5467 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5773 u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1317 26),(R (R Z7691 u40 40) u104 104),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2518 113),Z3878⟩,⟨⟨(R u8 Z308 8),(R Z6478 u24 24),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1523,Z2770,(R (R Z4586 u96 96) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6978 u24 24),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u107 Z1818 107),(R (R Z3153 u126 126) u127 127),(R (R (R Z5276 u79 79) u96 96) u127 127)⟩,⟨⟨Z1093,Z7419,Z1093,Z1093⟩,(R u109 (R u107 Z2141 107) 109),Z3591,(R (R Z5532 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5842 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1382,(R (R Z7748 u40 40) u104 104),Z1382,Z1382⟩,(R u113 Z2555 113),(R (R Z4216 u79 79) u96 96)⟩,⟨⟨(R u65 Z440 65),(R (R Z6630 u40 40) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1579,(R (R Z2834 u120 120) u127 127),(R (R Z4715 u120 120) u126 126)⟩,⟨⟨Z936,Z7074,Z936,Z936⟩,(R (R Z1885 u104 104) u108 108),Z3322,(R (R Z5299 u79 79) u120 120)⟩,⟨⟨Z1125,Z7453,Z1125,Z1125⟩,(R u43 Z2223 43),Z3654,(R (R Z5564 u87 87) u126 126)⟩⟩,⟨⟨⟨Z183,Z6046,Z183,Z183⟩,⟨Z1413,(R (R Z7803 u40 40) u104 104),Z1413,Z1413⟩,Z2640,(R Z4366 u127 127)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6809,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),(R u113 Z2937 113),(R Z5213 u79 79)⟩,⟨⟨Z993,(R (R Z7159 u40 40) u104 104),Z993,Z993⟩,(R Z1964 u40 40),Z3399,(R Z5376 u96 96)⟩,⟨⟨Z1147,Z7531,Z1147,Z1147⟩,(R u45 Z2309 45),Z3710,(R Z5685 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5754 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1302 u90 90),(R Z7643 u24 24),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u49 Z2505 49),Z3830⟩,⟨⟨(R u8 Z260 8),(R Z6302 u24 24),(R u8 Z260 8),(R u8 Z260 8)⟩,Z1503,(R u113 Z2718 113),(R Z4545 u126 126)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z6937,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1770,(R u128 (R u124 Z3085 124) 128),(R (R Z5258 u79 79) u96 96)⟩,⟨⟨Z1040,(R (R Z7259 u40 40) u104 104),Z1040,Z1040⟩,Z2035,Z3501,Z5473⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5784 u96 96) u120 120) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1321 26),(R (R Z7699 u40 40) u104 104),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u49 Z2526 49),Z3882⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z6518,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,(R u26 Z1532 26),(R Z2783 u120 120),(R Z4635 u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6997,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z1830 107),(R Z3181 u64 64),(R (R Z5281 u79 79) u120 120)⟩,⟨⟨Z1101,(R Z7430 u24 24),Z1101,Z1101⟩,Z2177,Z3615,(R (R Z5541 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5858 u120 120) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1389,(R (R Z7757 u40 40) u104 104),Z1389,Z1389⟩,(R u49 Z2579 49),(R Z4230 u79 79)⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z6666 u40 40) u104 104),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,Z1583,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z4730 u126 126) u127 127)⟩,⟨⟨Z960,Z7098,Z960,Z960⟩,Z1890,Z3327,(R (R (R Z5309 u79 79) u120 120) u127 127)⟩,⟨⟨Z1131,Z7459,Z1131,Z1131⟩,(R u107 Z2233 107),Z3672,(R (R (R Z5586 u87 87) u126 126) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z6066,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R (R Z7819 u40 40) u104 104),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,Z2651,(R (R Z4382 u87 87) u96 96)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z6825 u24 24),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R (R Z1647 u24 24) u64 64),(R u26 Z2964 26),(R (R Z5218 u79 79) u120 120)⟩,⟨⟨Z1018,Z7193,Z1018,Z1018⟩,(R Z1969 u40 40),Z3436,(R Z5395 u126 126)⟩,⟨⟨Z1162,(R Z7569 u24 24),Z1162,Z1162⟩,(R u109 Z2322 109),Z3756,(R (R Z5713 u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18514 ok18514)
