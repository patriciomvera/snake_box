import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s28810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 13691224140) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 6567779555349635563528) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500755017) (lf 8781587024572645507120) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476885643) (lf 3244397) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 864785690750468140) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436465225) (lf 936838887815544844) (lf 5436465225) (lf 5436465225)) (lf 1080994218402152652)) (node (node (lf 1269909) (lf 16644595832) (lf 1269909) (lf 1269909)) (node (lf 4228341803) (lf 1080969472007602240) (lf 4228341803) (lf 4228341803)) (node (lf 2023647) (lf 7674611224670521081870) (lf 2023647) (lf 2023647)) (lf 1990771)) (node (node (lf 26940786647049) (lf 102266124582956) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575609) (lf 950357387842568212) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 9002803831672416895012) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 8389615675))) (node (node (node (lf 1335443) (lf 3195197) (lf 1335443) (lf 1335443)) (node (lf 61026184060971) (lf 139653010145376) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 6567833598545164107784) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 9002947954557074407474) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113259295359110) (lf 3375481) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852204069) (lf 105561438289966) (lf 7852204069) (lf 7852204069)) (node (lf 132505178595533) (lf 1044928579017981964) (lf 132505178595533) (lf 132505178595533)) (lf 132507192090831)) (node (node (lf 1581215) (lf 131954482479150) (lf 1581215) (lf 1581215)) (node (lf 8389140539) (lf 1117005965608026190) (lf 8389140539) (lf 8389140539)) (node (lf 16711950553) (lf 7674701296663068655630) (lf 16711950553) (lf 16711950553)) (lf 8389566549)) (node (node (lf 101716168335497) (lf 13825065006) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 950357389318963242) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 9002947946860493013028) (lf 1925351) (lf 1925351)) (lf 17114816759))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 86869740470302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990906280989769924) (lf 8781478916191355863048) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1925227) (lf 9002947961154144174142) (lf 1925227) (lf 1925227))) (node (node (lf 1225023082331209736) (lf 3473791) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 101717107859607) (lf 918834387863830582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 1098976173398310924) (lf 1990867) (lf 1990867)) (lf 62129856913489)) (node (node (lf 774711505958748292) (lf 1080976073842098252) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823350956087) (lf 950363984107126792) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 7010501419716539875348) (lf 1826971) (lf 1826971)) (lf 17114800375)) (node (node (lf 8560118009301034123400) (lf 139650191573046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503794375) (lf 1071972722945146948) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 8707655929791062081578) (lf 7315693637) (lf 7315693637)) (lf 16175079617))) (node (node (node (lf 4899020807) (lf 3440993) (lf 4899020807) (lf 4899020807)) (node (lf 132504104607917) (lf 8265069173412979130398) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532717255) (lf 801718802353078284) (lf 131405532717255) (lf 131405532717255)) (lf 68727060930637)) (node (node (lf 10671546503) (lf 13690830883) (lf 10671546503) (lf 10671546503)) (node (lf 3825655849) (lf 1008908579434659898) (lf 3825655849) (lf 3825655849)) (node (lf 729159) (lf 1099008059235991564) (lf 729159) (lf 729159)) (lf 132507192074449)) (node (node (lf 819747502366670982) (lf 136350046027806) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 140200686117047) (lf 116012436029452) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305037) (lf 9002947938064399990804) (lf 15101305037) (lf 15101305037)) (lf 136905775554745)) (node (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 6124958618387998687240) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 7010591507102250238000) (lf 7449944167) (lf 7449944167)) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 7315234829) (lf 131955220676686) (lf 7315234829) (lf 7315234829)) (node (lf 7181295691) (lf 8560027915313891016712) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642313) (lf 9003056039848619868208) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167489029) (lf 3211631) (lf 5167489029) (lf 5167489029)) (node (lf 3825623061) (lf 864791188308672558) (lf 3825623061) (lf 3825623061)) (node (lf 53331750395977) (lf 1098968476816801804) (lf 53331750395977) (lf 53331750395977)) (lf 1080994217999302828)) (node (node (lf 10551960965571011592206) (lf 17047249022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610995) (lf 8855355999663247949896) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023575) (lf 6789194530728616263694) (lf 2023575) (lf 2023575)) (lf 16846332147)) (node (node (lf 57727112224777) (lf 113261241024556) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953526449) (lf 950357388916310052) (lf 12953526449) (lf 12953526449)) (node (lf 1843409) (lf 9002812838871671652388) (lf 1843409) (lf 1843409)) (lf 17114816699))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 34637904994319) (lf 16644014200) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827885064449117683724) (lf 7674638242969750470664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835899561) (lf 8707746009480191049784) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739465) (lf 3506553) (lf 1006739465) (lf 1006739465)) (node (lf 958485) (lf 113258019799086) (lf 958485) (lf 958485)) (node (lf 123709085556937) (lf 801737494051029004) (lf 123709085556937) (lf 123709085556937)) (lf 140203773485263)) (node (node (lf 303139) (lf 900827140340645946) (lf 303139) (lf 303139)) (node (lf 532525) (lf 1117015861212676192) (lf 532525) (lf 532525)) (node (lf 761883) (lf 7674728318260832927758) (lf 761883) (lf 761883)) (lf 136355885498596)) (node (node (lf 128104984289445) (lf 16643981358) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 950367285326413872) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 8560081975002093977638) (lf 1990891) (lf 1990891)) (lf 17114783935))) (node (node (node (lf 2617368583) (lf 3490127) (lf 2617368583) (lf 2617368583)) (node (lf 3288719401) (lf 819742001921966110) (lf 3288719401) (lf 3288719401)) (node (lf 1062970472298815684) (lf 8560145008904202862600) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040960235) (lf 8781695128555888640080) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322675) (lf 9371954895824997842998) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 1062950674377408524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129722695729)) (node (node (lf 1026915284114751620) (lf 92369580261406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638576148527) (lf 1044951121154342920) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056395) (lf 6567833605142233874452) (lf 2056395) (lf 2056395)) (lf 16577880247)) (node (node (lf 90068884532267570048622626) (lf 113262180548666) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503777927) (lf 765686706262343688) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 7674674290458467172394) (lf 15906709733) (lf 15906709733)) (lf 139654084690112))) (node (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 131954281685160) (lf 864783491727212584) (lf 131954281685160) (lf 131954281685160)) (node (lf 8781650092566125297862) (lf 1044913185854963724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68726792233005)) (node (node (lf 2080595987) (lf 14227767331) (lf 2080595987) (lf 2080595987)) (node (lf 8120705081) (lf 8265042170506912530496) (lf 8120705081) (lf 8120705081)) (node (lf 974919) (lf 7010501416418004992014) (lf 974919) (lf 974919)) (lf 132507191877809)) (node (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 130856044576780) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810637) (lf 7674593222366639472676) (lf 1810637) (lf 1810637)) (lf 16712114393)) (node (node (lf 59926672416811) (lf 113263120072776) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 6789041405042750504968) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 8781478938181588418608) (lf 16040927463) (lf 16040927463)) (lf 3457297)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 123159530176596) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 7674593206973476683784) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 7231952437086679138354) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3154370575) (lf 3441009) (lf 3154370575) (lf 3154370575)) (node (lf 958515) (lf 1116994970222805038) (lf 958515) (lf 958515)) (node (lf 6510223437) (lf 936839987327189004) (lf 6510223437) (lf 6510223437)) (lf 69826572574799)) (node (node (lf 10671579287) (lf 1080971123556745246) (lf 10671579287) (lf 10671579287)) (node (lf 138001260109995) (lf 8265069198701746569292) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 8560081961807954444302) (lf 8120901717) (lf 8120901717)) (lf 16846315699)) (node (node (lf 57728185999369) (lf 136350985551916) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 1044951123033391140) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 8707691955289546227748) (lf 942187) (lf 942187)) (lf 8389566573))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 6715371534432717832222) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 6789203534629336137736) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 9002947957855609290808) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5435940873) (lf 3391869) (lf 5435940873) (lf 5435940873)) (node (lf 34638307680295) (lf 1117015860944044078) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322191048) (lf 936845484885409804) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1080995317913796814)) (node (node (lf 1351843) (lf 107214866972730) (lf 1351843) (lf 1351843)) (node (lf 1423205656265441324) (lf 950337595827666952) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 104576584825608356753915930) (lf 8781587005880947834894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136355885383892)) (node (node (lf 101716705222793) (lf 105565330604086) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 1044957720908464176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 9002839861568947552294) (lf 1990819) (lf 1990819)) (lf 9408965512754617893054))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (node (lf 4362477613) (lf 7527136360068471586846) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465358) (lf 8707745983091911983112) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 8781713156148537688168) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408773) (lf 13087719478) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 864793391358541882) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 1044939574134423564) (lf 119311307415701) (lf 119311307415701)) (lf 13577312605488510795824)) (node (node (lf 88859811120685952419553314) (lf 102265185058846) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216705567) (lf 1098994316682887176) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 9002803822876323872788) (lf 1810525) (lf 1810525)) (lf 9372063017957968363702)) (node (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 855758700151930888) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 8560226092389193351210) (lf 16443613413) (lf 16443613413)) (lf 3219847))) (node (node (node (lf 109962438189190) (lf 3309923) (lf 109962438189190) (lf 109962438189190)) (node (lf 92487031319406406267060242) (lf 92367298609192) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092016033906830) (lf 765693303332175884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 110016824881924623227781164)) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 136901614297257) (lf 918839885421969472) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777875) (lf 8781388847497343172622) (lf 1777875) (lf 1777875)) (lf 16175177937)) (node (node (lf 57727112241189) (lf 112161460944936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1144019871287656606) (lf 1004399483456716814) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778271) (lf 8560054952304818077732) (lf 778271) (lf 778271)) (lf 16712016057)) (node (node (lf 3020251149) (lf 136352864600136) (lf 3020251149) (lf 3020251149)) (node (lf 128106595131529) (lf 8707502788712033533960) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 8707718983484380266544) (lf 16577847527) (lf 16577847527)) (lf 3473695)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 129753983303844) (lf 139652204838996) (lf 129753983303844) (lf 129753983303844)) (node (lf 1679437) (lf 7674611221371986198536) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 7674701316454277955634) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113810124955787) (lf 3539313) (lf 113810124955787) (lf 113810124955787)) (node (lf 466981) (lf 927847081589604398) (lf 466981) (lf 466981)) (node (lf 7583965257) (lf 801734195516096524) (lf 7583965257) (lf 7583965257)) (lf 110621361578709332567834670)) (node (node (lf 12819095703) (lf 918828892922937388) (lf 12819095703) (lf 12819095703)) (node (lf 1126004372998013082) (lf 9371900865823608832078) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272277) (lf 6789203537927871021070) (lf 15101272277) (lf 15101272277)) (lf 68727597867109)) (node (node (lf 128104447402149) (lf 12482723886) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 1071972720797663268) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 9002866882067200196644) (lf 1925349) (lf 1925349)) (lf 14093884496544902398014))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585063) (lf 819741997224280094) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323589) (lf 7231952413996934955016) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 9003074058645175894072) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219405) (lf 3359103) (lf 5436219405) (lf 5436219405)) (node (lf 135802102669491) (lf 7084387493895012302902) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 1098975073886666764) (lf 696403) (lf 696403)) (lf 1974385)) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 950356287525617672) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 8781713106670514438158) (lf 2056413) (lf 2056413)) (lf 8121147495)) (node (node (lf 6789194545579406164104) (lf 123157516910646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 950363986925699122) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 6789194546121779052586) (lf 7852597349) (lf 7852597349)) (lf 17114734817))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 7583834161) (lf 9150449838557864919070) (lf 7583834161) (lf 7583834161)) (node (lf 131405666967755) (lf 9002947931467330224136) (lf 131405666967755) (lf 131405666967755)) (lf 15772246187)) (node (node (lf 2080563207) (lf 13087752250) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651826838) (lf 918836586887086138) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1044949469739221004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16175194349)) (node (node (lf 100616656707719) (lf 113260301500446) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216607263) (lf 122606955347980) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 7674674278363839266836) (lf 6241820749) (lf 6241820749)) (lf 13872496543863466033208)) (node (node (lf 1053944578930204834) (lf 112163071557696) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877768) (lf 1062924286097981448) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 7231925414389403238448) (lf 16443547813) (lf 16443547813)) (lf 3514795))) (node (node (node (lf 2885804043) (lf 3228009) (lf 2885804043) (lf 2885804043)) (node (lf 133603213598867) (lf 8265006128515753967656) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434573) (lf 765702099425329164) (lf 62127843434573) (lf 62127843434573)) (lf 132507057823949)) (node (node (lf 10671579275) (lf 16107462768) (lf 10671579275) (lf 10671579275)) (node (lf 1116998273120780456) (lf 9371873836529263165504) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1777815) (lf 7674593210272011567118) (lf 1777815) (lf 1777815)) (lf 16175145137)) (node (node (lf 31338833174537) (lf 11275305000) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592305) (lf 1062965520066510862) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 7010555471708161441828) (lf 1826975) (lf 1826975)) (lf 2056315)) (node (node (lf 26941055082509) (lf 116561923440716) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 7010429355525432049672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 8781532981377116962864) (lf 15503777959) (lf 15503777959)) (lf 3195173))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 90119) (lf 90119)) (node (lf 3020201997) (lf 139651667968076) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443753096) (lf 6789140484234552836104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642341) (lf 9002947953457562779696) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 918828887084220460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192783) (lf 1044925280483049484) (lf 62128917192783) (lf 62128917192783)) (lf 1080994218402152620)) (node (node (lf 1810581) (lf 1335420) (lf 1810581) (lf 1810581)) (node (lf 3959840811) (lf 1116998269026631744) (lf 3959840811) (lf 3959840811)) (node (lf 1826967) (lf 8560054940210190172174) (lf 1826967) (lf 1826967)) (lf 7852679219)) (node (node (lf 57727649128485) (lf 105564659515436) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575601) (lf 950352990869733412) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348688) (lf 6789203550022498926628) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 8523833403))) (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 34637904994343) (lf 136355548954736) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 6789194527430081380360) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 7674701319752812838968) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113260302033034) (lf 3408249) (lf 113260302033034) (lf 113260302033034)) (node (lf 7852204053) (lf 1144019866924613678) (lf 7852204053) (lf 7852204053)) (node (lf 123709085573321) (lf 1062942977795899404) (lf 123709085573321) (lf 123709085573321)) (lf 140203907735783)) (node (node (lf 1843359) (lf 10939760686) (lf 1843359) (lf 1843359)) (node (lf 483373) (lf 9372062995410194464846) (lf 483373) (lf 483373)) (node (lf 16711885001) (lf 8560145012202737745934) (lf 16711885001) (lf 16711885001)) (lf 136905641320661)) (node (node (lf 128105521160359) (lf 14227767342) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 950360687853895722) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 8781713118765142343716) (lf 1990887) (lf 1990887)) (lf 17114816751))) (node (node (node (lf 13221798021) (lf 3539277) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 6863008537417445982238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027697860) (lf 9002839845076273135624) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449976939) (lf 8707800059272789360708) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 954863184882860086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 882806686598234124) (lf 1728659) (lf 1728659)) (lf 62129856913457)) (node (node (lf 1026915284316102818) (lf 123158389555296) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356146207) (lf 950367282642059272) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 7674584206371291693076) (lf 1728715) (lf 1728715)) (lf 16712130791)) (node (node (lf 8560118009301034107016) (lf 105565599039546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490512007) (lf 1044951125986181200) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 8781442906086034505770) (lf 7315693605) (lf 7315693605)) (lf 139654621692128))) (node (node (node (lf 4899282953) (lf 3473761) (lf 4899282953) (lf 4899282953)) (node (lf 132504104607913) (lf 927828392979054622) (lf 132504104607913) (lf 132504104607913)) (node (lf 113813078204559) (lf 828740400519954444) (lf 113813078204559) (lf 113813078204559)) (lf 68727060930605)) (node (node (lf 12282224791) (lf 13690830915) (lf 12282224791) (lf 12282224791)) (node (lf 8120639543) (lf 1116994970491748410) (lf 8120639543) (lf 8120639543)) (node (lf 974937) (lf 7674512145478718750734) (lf 974937) (lf 974937)) (lf 132507192074417)) (node (node (lf 1035927981128999074) (lf 10604216350) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 105015911309471) (lf 127557509644300) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 9003056024455457079316) (lf 1843421) (lf 1843421)) (lf 16712130793)) (node (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 6272532570977943535624) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 7674674293757002055728) (lf 7047274567) (lf 7047274567)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 136353267253326) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 9002749773083725561864) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 8781713125362212110384) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5167751181) (lf 3244399) (lf 5167751181) (lf 5167751181)) (node (lf 7852204083) (lf 100063880069166) (lf 7852204083) (lf 7852204083)) (node (lf 62127843418185) (lf 792724797103849484) (lf 62127843418185) (lf 62127843418185)) (lf 1957999)) (node (node (lf 10551960982613777399830) (lf 107212987285534) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 8855446071655795523656) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002143725928598) (lf 7010555459613533536270) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443662515)) (node (node (lf 31339370061833) (lf 116559775957036) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581241) (lf 1004400584444756004) (lf 1581241) (lf 1581241)) (node (lf 843877) (lf 7010591500505180471332) (lf 843877) (lf 843877)) (lf 16846315707))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 61027123601455) (lf 139654620758136) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947084) (lf 8560081958509419560968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 8560226100085774745656) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3288457229) (lf 3187075) (lf 3288457229) (lf 3288457229)) (node (lf 7852040213) (lf 1080980466318344238) (lf 7852040213) (lf 7852040213)) (node (lf 132505178579145) (lf 828759092217905164) (lf 132505178579145) (lf 132505178579145)) (lf 140203773452495)) (node (node (lf 319523) (lf 918841538850160698) (lf 319523) (lf 319523)) (node (lf 1024065) (lf 9372063005305799114848) (lf 1024065) (lf 1024065)) (node (lf 1007691) (lf 8560172033800502018062) (lf 1007691) (lf 1007691)) (lf 136355885498580)) (node (node (lf 101716168319113) (lf 1015854) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907571875973) (lf 950373882396278832) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 9002803832771928522790) (lf 1925315) (lf 1925315)) (lf 17114718399))) (node (node (node (lf 9597689991) (lf 3539279) (lf 9597689991) (lf 9597689991)) (node (lf 4362477615) (lf 7084387480700872769566) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 9002866866674037407752) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 9003056057440805912656) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 1597486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1144014369366966326) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 1071957873766367244) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129722499121)) (node (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 1044957718224109576) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 6789194534027151147028) (lf 1663131) (lf 1663131)) (lf 17114783975)) (node (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 792708304429219848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 7674701312056231444522) (lf 16443580645) (lf 16443580645)) (lf 1144050660901912768))) (node (node (node (lf 92368171745412) (lf 3162467) (lf 92368171745412) (lf 92368171745412)) (node (lf 3959873587) (lf 918826688060964904) (lf 3959873587) (lf 3959873587)) (node (lf 8191291231262545068174) (lf 1062927584632881164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 110016824881924623630630956)) (node (node (lf 2080595979) (lf 14227767363) (lf 2080595979) (lf 2080595979)) (node (lf 8120639529) (lf 900825486912454720) (lf 8120639529) (lf 8120639529)) (node (lf 581655) (lf 7674584203072756809742) (lf 581655) (lf 581655)) (lf 16175177961)) (node (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (node (lf 864796144299327646) (lf 134154579509260) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794719) (lf 8560036937906308562980) (lf 794719) (lf 794719)) (lf 16712114361)) (node (node (lf 3020251173) (lf 116561655005256) (lf 3020251173) (lf 3020251173)) (node (lf 114912455598217) (lf 7010402333927667777544) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 9002839867066505691184) (lf 16577798375) (lf 16577798375)) (lf 3522833)))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1138823) (lf 1138823)) (node (lf 96768634470564) (lf 131955623329876) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893197963) (lf 8560036922513145774088) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 7674674294856513683506) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301854223) (lf 3457393) (lf 5301854223) (lf 5301854223)) (node (lf 3422855189) (lf 102262903357486) (lf 3422855189) (lf 3422855189)) (node (lf 7583965261) (lf 1044926379994693644) (lf 7583965261) (lf 7583965261)) (lf 69826572574767)) (node (node (lf 10671579279) (lf 107212987924510) (lf 10671579279) (lf 10671579279)) (node (lf 855786745484361882) (lf 8855365009061525962828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288969) (lf 8707655914397899292686) (lf 6510288969) (lf 6510288969)) (lf 9224480056519836713138)) (node (node (lf 97318121824421) (lf 11543740460) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 1044957720103157796) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 9002839860469435924516) (lf 876611) (lf 876611)) (lf 14020088513050675347548))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 61027123585067) (lf 7084306415907579953182) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323595) (lf 7674647250169005228040) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 8707908139066776682552) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5436219407) (lf 3416479) (lf 5436219407) (lf 5436219407)) (node (lf 105015777091763) (lf 123153624596526) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 1044931877552914444) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1144046262788374734)) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 950349690455752712) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 9002947934765865107470) (lf 1827037) (lf 1827037)) (lf 2023543)) (node (node (lf 128105521225897) (lf 112162400469046) (lf 128105521225897) (lf 128105521225897)) (node (lf 7822338331541218279556) (lf 1062965522348212272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 8560226090190170095654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17114800369))) (node (node (node (lf 10134610055) (lf 3490133) (lf 10134610055) (lf 10134610055)) (node (lf 7583703085) (lf 7600923336363444011038) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929432590) (lf 8560226073697495678984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040943819)) (node (node (lf 116558232961156) (lf 12482723875) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 9371810782835944980538) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 1062953972912341004) (lf 134704738771093) (lf 134704738771093)) (lf 13577312605488242360368)) (node (node (lf 88859811084653856798556166) (lf 105563719991326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638307647519) (lf 116009482878988) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 6789203541226405904404) (lf 6510321749) (lf 6510321749)) (lf 2039929)) (node (node (lf 129204227498123) (lf 12483264570) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 882780298318807048) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 8707800044979138199594) (lf 15906676933) (lf 15906676933)) (lf 3252619))) (node (node (node (lf 109962438189188) (lf 3342691) (lf 109962438189188) (lf 109962438189188)) (node (lf 102816619585683) (lf 1144006672784932904) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 792714901499052044) (lf 1712209) (lf 1712209)) (lf 132507057873101)) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 105565532897448) (lf 8265069192104676802624) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827033) (lf 6494001589552452780046) (lf 1827033) (lf 1827033)) (lf 16175177905)) (node (node (lf 31339370061863) (lf 116559507521576) (lf 31339370061863) (lf 31339370061863)) (node (lf 1144019321196298398) (lf 950373880114577422) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843423) (lf 8707628904894762926116) (lf 1843423) (lf 1843423)) (lf 16711884985)) (node (node (lf 7315234859) (lf 13422788680) (lf 7315234859) (lf 7315234859)) (node (lf 128107668971721) (lf 8781289765007005958152) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 7674728336952530599984) (lf 16040911047) (lf 16040911047)) (lf 3490079)))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 129754184655012) (lf 131956428636256) (lf 129754184655012) (lf 129754184655012)) (node (lf 59928551710789) (lf 8560054936911655288840) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205353373736) (lf 9002866889763781591090) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113810124955783) (lf 3359091) (lf 113810124955783) (lf 113810124955783)) (node (lf 466965) (lf 954868679756480558) (lf 466965) (lf 466965)) (node (lf 7584096337) (lf 828755793682972684) (lf 7584096337) (lf 7584096337)) (lf 110620845065368920025317422)) (node (node (lf 12819095695) (lf 107214866432046) (lf 12819095695) (lf 12819095695)) (node (lf 1126002723126591642) (lf 8855446074954330406990) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368585) (lf 7674647253467540111374) (lf 14564368585) (lf 14564368585)) (lf 68727597867093)) (node (node (lf 101716705222823) (lf 12885426222) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681079912863791333380) (lf 1099000915631702052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 8560226089090658467876) (lf 1990885) (lf 1990885)) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 837756396002197534) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960662733) (lf 7674674271766769500168) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150634525732254580904) (lf 7674728344649111994430) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436219401) (lf 3383707) (lf 5436219401) (lf 5436219401)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 942163) (lf 936846584397053964) (lf 942163) (lf 942163)) (lf 62129856946281)) (node (node (lf 88255274378863047984037892) (lf 1080971125838446656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956091) (lf 1004399483054063624) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 6493992585651732906004) (lf 1810587) (lf 1810587)) (lf 8121147447)) (node (node (lf 8560118009301034123428) (lf 131953610063926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 1099000916571226162) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 7231916403891613597738) (lf 7047258181) (lf 7047258181)) (lf 17114734785))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 91882494649641645491191848) (lf 864777998195752990) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912858300559) (lf 738668406630367244) (lf 114912858300559) (lf 114912858300559)) (lf 9224444023324234301610)) (node (node (lf 3691241495) (lf 12886237248) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 8855364999165921312826) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 1062963868517138444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192107217)) (node (node (lf 127005875314855) (lf 116558836432926) (lf 127005875314855) (lf 127005875314855)) (node (lf 96114251527134608856891438) (lf 116010288283660) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 8389369941) (lf 9002839851673342902292) (lf 8389369941) (lf 8389369941)) (lf 13872496543862660726840)) (node (node (lf 1053936882281627786) (lf 113262583201856) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614661) (lf 1071931485486940168) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 7674647272159237783600) (lf 15369543845) (lf 15369543845)) (lf 3178761))) (node (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 837769598262853778) (lf 8265069178910537269288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465229) (lf 792723697592205324) (lf 5436465229) (lf 5436465229)) (lf 132507057823917)) (node (node (lf 12550660251) (lf 16107044931) (lf 12550660251) (lf 12550660251)) (node (lf 136352328261800) (lf 9150539929242110165056) (lf 136352328261800) (lf 136352328261800)) (node (lf 1728711) (lf 8560036925811680657422) (lf 1728711) (lf 1728711)) (lf 132506789224625)) (node (node (lf 57728185999399) (lf 139649252048936) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362543153) (lf 1071972719321268238) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 7674638258362913259556) (lf 1843297) (lf 1843297)) (lf 8523849851)) (node (node (lf 59926672416805) (lf 123158993305676) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 7674512142180183867400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 9002893910262034235440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941))))) (node (node (node (node (node (lf 548871) (lf 3227943) (lf 548871) (lf 548871)) (node (lf 7315234853) (lf 116562057658446) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 7010501413119470108680) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 8707908134668730171440) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 909820593553129611) (lf 3342701) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 466995) (lf 94566321864748) (lf 466995) (lf 466995)) (node (lf 6510223439) (lf 1062939679260966924) (lf 6510223439) (lf 6510223439)) (lf 1080994218401956012)) (node (node (lf 14765211796) (lf 1597564) (lf 14765211796) (lf 14765211796)) (node (lf 34638576115755) (lf 1144019866925105216) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 8707628892800135020558) (lf 2023623) (lf 2023623)) (lf 111830139851395719213236274)) (node (node (lf 31338833158153) (lf 109962706092076) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575601) (lf 950356289404665892) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 7010564478907416199204) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17114816755))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 16107143280) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 7010555456314998652936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 9002866893062316474424) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113260302033030) (lf 3424633) (lf 113260302033030) (lf 113260302033030)) (node (lf 303125) (lf 954876376337989678) (lf 303125) (lf 303125)) (node (lf 132505178595529) (lf 1071950177184858124) (lf 132505178595529) (lf 132505178595529)) (lf 132507192058063)) (node (node (lf 1843393) (lf 13087244334) (lf 1843393) (lf 1843393)) (node (lf 1024059) (lf 9372026969911710318676) (lf 1024059) (lf 1024059)) (node (lf 761931) (lf 8707718964792682594318) (lf 761931) (lf 761931)) (lf 136905641205973)) (node (node (lf 101716705222821) (lf 15033172014) (lf 101716705222821) (lf 101716705222821)) (node (lf 112713432342661) (lf 1098994318964588586) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 6789194543922755797030) (lf 1892547) (lf 1892547)) (lf 17114816703))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 7084369466302363254814) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815690) (lf 7231979435594699227144) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742763) (lf 9002947964452679057476) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 9150593966940080570422) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 936849882931986444) (lf 1744981) (lf 1744981)) (lf 62129856716849)) (node (node (lf 8412490009117514285188) (lf 1144046259834699888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956079) (lf 950373879711924232) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056403) (lf 9002749779680795328532) (lf 2056403) (lf 2056403)) (lf 16712130743)) (node (node (lf 1400875) (lf 109963645616186) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 639585914816921608) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 9002803834970951778346) (lf 7852564517) (lf 7852564517)) (lf 139654621692096))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105564995944616) (lf 9150593953745941037086) (lf 105564995944616) (lf 105564995944616)) (node (lf 131405532717199) (lf 855761998686830604) (lf 131405532717199) (lf 131405532717199)) (lf 62129722466349)) (node (node (lf 12282159239) (lf 13691805772) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 9372062984415078187066) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 6125057700878335901710) (lf 729111) (lf 729111)) (lf 16175194321)) (node (node (lf 1035920284480454790) (lf 139648580960286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 140200551866551) (lf 129756532932620) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832804045) (lf 6494001601647080685604) (lf 14832804045) (lf 14832804045)) (lf 16712130745)) (node (node (lf 3288703019) (lf 12885917760) (lf 3288703019) (lf 3288703019)) (node (lf 128106595147913) (lf 6493893499862860808200) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 8560118009296671146032) (lf 7047274535) (lf 7047274535)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 13825441870) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 6494001586253917896712) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 9003074054247129382960) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 417829) (lf 1144014369366392878) (lf 417829) (lf 417829)) (node (lf 5436448841) (lf 828753594659684364) (lf 5436448841) (lf 5436448841)) (lf 62129856929839)) (node (node (lf 10551960982613777399822) (lf 878304192522305566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 1117002667073142856) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 7231916388498450808846) (lf 6510288981) (lf 6510288981)) (lf 16846348531)) (node (node (lf 57728186064937) (lf 123156845821996) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581233) (lf 950360687451242532) (lf 1581233) (lf 1581233)) (node (lf 876645) (lf 7674674287159932289060) (lf 876645) (lf 876645)) (lf 16846250171))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 34637770743847) (lf 17046683772) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939107644646129676) (lf 8707655911099364409352) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803273) (lf 8707800052675719594040) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435940877) (lf 3219847) (lf 5435940877) (lf 5435940877)) (node (lf 1499191) (lf 116556554731566) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 855780690384781324) (lf 132506252353741) (lf 132506252353741)) (lf 9372026984762366017742)) (node (node (lf 352291) (lf 1080971125435793466) (lf 352291) (lf 352291)) (node (lf 8389140525) (lf 116007603634184) (lf 8389140525) (lf 8389140525)) (node (lf 614427) (lf 8560226076996030562318) (lf 614427) (lf 614427)) (lf 1117027414004498644)) (node (node (lf 128105521160357) (lf 17046683694) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 1004417077924724784) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 7674674288259443916838) (lf 1925283) (lf 1925283)) (lf 140204578889919))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 9150422816960100646942) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465414) (lf 7674728314962298044424) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 8781713142954398154832) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 12214255651) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 7822284280641524072506) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 1098979471933243404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129454063665)) (node (node (lf 30239724216359) (lf 10603577374) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576082975) (lf 1062965519663857672) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 7674638249566820237332) (lf 2056347) (lf 2056347)) (lf 17114783927)) (node (node (lf 90068884532266470469812234) (lf 123157785346106) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 801715503818178568) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 7674728333653995716650) (lf 15638241477) (lf 15638241477)) (lf 136355549806784))) (node (node (node (lf 109960357789828) (lf 3195235) (lf 109960357789828) (lf 109960357789828)) (node (lf 7717969971) (lf 927833887449923624) (lf 7717969971) (lf 7717969971)) (node (lf 8781650092566125297806) (lf 1071934784021839884) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 110016382146554406048989228)) (node (node (lf 3959676955) (lf 14228676692) (lf 3959676955) (lf 3959676955)) (node (lf 106115288719529) (lf 8265060184905422045248) (lf 106115288719529) (lf 106115288719529)) (node (lf 974871) (lf 8560027918612425900046) (lf 974871) (lf 974871)) (lf 132507057856721)) (node (node (lf 31338833174565) (lf 105564391079976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1144019871287689398) (lf 950352989393338382) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 778319) (lf 6494019616045590200356) (lf 778319) (lf 778319)) (lf 136905641238713)) (node (node (lf 24741897609229) (lf 123158724870216) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 7674485120582419595272) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 7231979457584931782704) (lf 15638257863) (lf 15638257863)) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 136353669906516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772246155) (lf 6789167505832317108232) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 8560118010396182773810) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5301985295) (lf 3482023) (lf 5301985295) (lf 5301985295)) (node (lf 7852154917) (lf 1144016568389681198) (lf 7852154917) (lf 7852154917)) (node (lf 62128917192777) (lf 1062940778772611084) (lf 62128917192777) (lf 62128917192777)) (lf 62129856700463)) (node (node (lf 12819095707) (lf 1144021518340046878) (lf 12819095707) (lf 12819095707)) (node (lf 1126004372998078634) (lf 8855446073854818779212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120967257) (lf 8781442890692871716878) (lf 8120967257) (lf 8120967257)) (lf 2007157)) (node (node (lf 101716168335525) (lf 139649520484396) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 1062965521542905892) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 7674701308757696561188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810447) (lf 7600815249972386922526) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871749) (lf 9002812823478508863496) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 9003056044246666379320) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288440841) (lf 3441021) (lf 3288440841) (lf 3288440841)) (node (lf 101717107957927) (lf 1144037459110920238) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 1062946276330831884) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1144046262788341966)) (node (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 1004392885984198664) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 8707908115977032499214) (lf 1810643) (lf 1810643)) (lf 8121147507)) (node (node (lf 128104984289417) (lf 113261912113206) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412634141899923931268) (lf 1071972721602969648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8707908129171172032550) (lf 1876069) (lf 1876069)) (lf 17114800353))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 4362477609) (lf 7822284265248361283614) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644899552838074382) (lf 8707800026287440527368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040943787)) (node (node (lf 1237015) (lf 12483584058) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9150485882748046737466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 936856480001851404) (lf 134705007206549) (lf 134705007206549)) (lf 13577312604388730732592)) (node (node (lf 88859811120682653817520134) (lf 109961766567966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672815) (lf 122606552645644) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 7010564470111323176980) (lf 6510321741) (lf 6510321741)) (lf 13872496543863466164312)) (node (node (lf 129205167022219) (lf 139650460008506) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259970569) (lf 936823494652559368) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 8707908131370195288106) (lf 15906676901) (lf 15906676901)) (lf 3293443))) (node (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 133603213631667) (lf 9371765736944066543656) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 1062930883167813644) (lf 44535523156041) (lf 44535523156041)) (lf 132507057873069)) (node (node (lf 1532059) (lf 15033983072) (lf 1532059) (lf 1532059)) (node (lf 1116998273120780456) (lf 8855365002464456196160) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1777863) (lf 6789149494732342476814) (lf 1777863) (lf 1777863)) (lf 132507057660081)) (node (node (lf 26940786663433) (lf 123156577386536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 1004417075643023374) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 6567833613938326896676) (lf 1827023) (lf 1827023)) (lf 136904835801273)) (node (node (lf 59926403964941) (lf 139651399532616) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013001) (lf 9002650693891923230728) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 8560172052492199690288) (lf 16040911015) (lf 16040911015)) (lf 3522847)))) (node (node (node (node (lf 1335435) (lf 3326257) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 136354475212896) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 8707628889501600137224) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404841) (lf 8707746006181656166450) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86871016292486) (lf 3506547) (lf 86871016292486) (lf 86871016292486)) (node (lf 958521) (lf 1008911876090232878) (lf 958521) (lf 958521)) (node (lf 114912858317001) (lf 882798990016725004) (lf 114912858317001) (lf 114912858317001)) (lf 110621361574202983892762670)) (node (node (lf 105014032031887) (lf 107215269134382) (lf 105014032031887) (lf 105014032031887)) (node (lf 532539) (lf 1008919574550937678) (lf 532539) (lf 532539)) (node (lf 16711885013) (lf 7674674275065304383502) (lf 16711885013) (lf 16711885013)) (lf 8389599349)) (node (node (lf 97318121824393) (lf 13422362670) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 950356289807319082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 8707800041680603316260) (lf 1876163) (lf 1876163)) (lf 14093884494345342271550))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 864777994169073694) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 8560117987306438590472) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579047833768) (lf 8560172060188781084734) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1225023082331226124) (lf 3408255) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105015777091735) (lf 9371783759039157452854) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745107) (lf 1044932977064558604) (lf 1745107) (lf 1745107)) (lf 62129856946257)) (node (node (lf 95119098552453) (lf 107215269625920) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356211759) (lf 950360685572194312) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827019) (lf 6567779561946705330196) (lf 1827019) (lf 1827019)) (lf 8523800631)) (node (node (lf 8560081976655523119240) (lf 136351656640566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 950373883335802942) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 7674638261661448142890) (lf 7047258149) (lf 7047258149)) (lf 16712081633))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751766697) (lf 9371810767442782191646) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858267791) (lf 765690004797243404) (lf 114912858267791) (lf 114912858267791)) (lf 1941613)) (node (node (lf 10671546515) (lf 13087801408) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 9150512904345811009594) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 1071971067906097164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107185)) (node (node (lf 127004935774343) (lf 123155906297886) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115691405495) (lf 122607358050316) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369933) (lf 7674701299961603538964) (lf 8389369933) (lf 8389369933)) (lf 13872496542763149099064)) (node (node (lf 8633913990596238000266) (lf 116561118134336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 1098953083653816328) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 8560090987698906873904) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326217))) (node (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 927833890537193512) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750412361) (lf 828752495148040204) (lf 53331750412361) (lf 53331750412361)) (lf 132507057627309)) (node (node (lf 12550627475) (lf 16107724912) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 954868682440998976) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 6494019603950962294798) (lf 2023635) (lf 2023635)) (lf 16174948529)) (node (node (lf 57727112241161) (lf 11543101484) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047669808) (lf 950349691261059092) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 8560081973902582349860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8389615731)) (node (node (lf 3288702989) (lf 131955086458956) (lf 3288702989) (lf 3288702989)) (node (lf 8560226109437932765320) (lf 6125057697579801018376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 8560226095687728234544) (lf 1908841) (lf 1908841)) (lf 3309861))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 123159127523406) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 7674584199774221926408) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227497) (lf 8781695110963702595632) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5167489035) (lf 3162479) (lf 5167489035) (lf 5167489035)) (node (lf 3825623077) (lf 837769590141796398) (lf 3825623077) (lf 3825623077)) (node (lf 7583965263) (lf 1071946878649925644) (lf 7583965263) (lf 7583965263)) (lf 1067481769849749676)) (node (node (lf 1302559) (lf 17046986878) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 8265060189303468556360) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 8781415869095107444750) (lf 1630359) (lf 1630359)) (lf 16577896691)) (node (node (lf 57728185999397) (lf 112161729380396) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581247) (lf 1004399484933111844) (lf 1581247) (lf 1581247)) (node (lf 1843417) (lf 7674647265562168016932) (lf 1843417) (lf 1843417)) (lf 17114816747))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 139654083887216) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 7231916385199915925512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 7674728341350577111096) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927828394254614662) (lf 3449251) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 958501) (lf 1008919572671741998) (lf 958501) (lf 958501)) (node (lf 132506252353743) (lf 1098971775351734284) (lf 132506252353743) (lf 132506252353743)) (lf 140203907735759)) (node (node (lf 15033958558) (lf 139651063988270) (lf 15033958558) (lf 15033958558)) (node (lf 8389091373) (lf 1117009264142909524) (lf 8389091373) (lf 8389091373)) (node (lf 1007709) (lf 8781505941087655018510) (lf 1007709) (lf 1007709)) (lf 1117027414004498644)) (node (node (lf 97318121808009) (lf 16107044910) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 950363986791481392) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 7674638259462424887334) (lf 1892515) (lf 1892515)) (lf 17114783983))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 3288719405) (lf 9150404802561591132190) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097464516) (lf 7674701293364533772296) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960491) (lf 8707908152260916215888) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 1008906380411404342) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 1044936275599491084) (lf 64327135043605) (lf 64327135043605)) (lf 62129722695761)) (node (node (lf 1026913085091496068) (lf 139651063988348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956063) (lf 1004417075240370184) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 6494019607249497178132) (lf 1728667) (lf 1728667)) (lf 17114783987)) (node (node (lf 90067113590792198824411146) (lf 112162668904506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165191) (lf 738665108095467528) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 8560090984400371990570) (lf 6778560549) (lf 6778560549)) (lf 139654621561024))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 131954281685164) (lf 819747494782418984) (lf 131954281685164) (lf 131954281685164)) (node (lf 131405532684431) (lf 936826793187459084) (lf 131405532684431) (lf 131405532684431)) (lf 68726792429645)) (node (node (lf 819742003734659206) (lf 13826023502) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543145) (lf 7600959383852160712768) (lf 4362543145) (lf 4362543145)) (node (lf 778263) (lf 6493992582353198022670) (lf 778263) (lf 778263)) (lf 16175194289)) (node (node (lf 1035927981061849222) (lf 11274666024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200551866527) (lf 129757338238988) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810645) (lf 6789149506826970382372) (lf 1810645) (lf 1810645)) (lf 16712114409)) (node (node (lf 26941055131661) (lf 139650862661696) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 6567680476157833232392) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 8707691961886615994416) (lf 7449927719) (lf 7449927719)) (lf 3408145)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 139651802185806) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 6789149491433807593480) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 9003083061446384140336) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 417813) (lf 864793387331960878) (lf 417813) (lf 417813)) (node (lf 62128917192781) (lf 855775192826560524) (lf 62128917192781) (lf 62128917192781)) (lf 62129856897103)) (node (node (lf 10551960982613777367054) (lf 918841536971112478) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 9372062992111659581512) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 7674638246268285353998) (lf 5973385289) (lf 5973385289)) (lf 16577880243)) (node (node (lf 57727649128457) (lf 131952938975276) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 1004403882979688484) (lf 565315) (lf 565315)) (node (lf 876647) (lf 8560118002699601379364) (lf 876647) (lf 876647)) (lf 1144052310303654074))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 756691601904173086) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 9002803816279254106120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803241) (lf 8781587028970692018232) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288457225) (lf 3375485) (lf 3288457225) (lf 3288457225)) (node (lf 34638441930791) (lf 1144030862041055278) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353737) (lf 882802288551657484) (lf 132506252353737) (lf 132506252353737)) (lf 1144046262788374758)) (node (node (lf 417827) (lf 102265521143866) (lf 417827) (lf 417827)) (node (lf 1024045) (lf 122604673400840) (lf 1024045) (lf 1024045)) (node (lf 1007643) (lf 8707800029585975410702) (lf 1007643) (lf 1007643)) (lf 134706416615636)) (node (node (lf 128104447385737) (lf 102266795671606) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 1044951123838697520) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 8560118003799113007142) (lf 1990851) (lf 1990851)) (lf 140204578824383))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 7583703087) (lf 9371783745845017919518) (lf 7583703087) (lf 7583703087)) (node (lf 100948774286038799349235726) (lf 8560172030501967134728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 9003074071839315427408) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 12214362166) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 9150449853951027707962) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974708232082422267924) (lf 936853181466918924) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 111225344864161882050265136)) (node (node (lf 88858040197222780681601030) (lf 100066161770526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 1071972718918615048) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 8707655917696434176020) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16577781943)) (node (node (lf 102815948431499) (lf 131953878499386) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 828737101985054728) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 8781532978078582079530) (lf 15638241445) (lf 15638241445)) (lf 3187075))) (node (node (node (lf 900812293645844612) (lf 3228003) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7718002739) (lf 1008898681950552104) (lf 7718002739) (lf 7718002739)) (node (lf 8781650092566125265038) (lf 1098956382188716044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 110016824868412175078228012)) (node (node (lf 1302683) (lf 15033172003) (lf 1302683) (lf 1302683)) (node (lf 136902151184567) (lf 8855355995265201438784) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038938879508502) (lf 8707601871202370748430) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132507057856689)) (node (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1144019871287689374) (lf 950356287928270862) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1040479) (lf 7674611236765148987428) (lf 1040479) (lf 1040479)) (lf 16712016089)) (node (node (lf 59926403964965) (lf 131954818023496) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 8559928836122088685576) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 7674701315354766327856) (lf 15638257831) (lf 15638257831)) (lf 3408159)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 129754184655018) (lf 14228095060) (lf 129754184655018) (lf 129754184655018)) (node (lf 8634004080183119200394) (lf 7231889363602151653384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 9002839868166017318962) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863667727) (lf 3506545) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852154901) (lf 918839882200645678) (lf 7852154901) (lf 7852154901)) (node (lf 6510223433) (lf 792726996127137804) (lf 6510223433) (lf 6510223433)) (lf 69826438094895)) (node (node (lf 10671546511) (lf 1144021519011135528) (lf 10671546511) (lf 10671546511)) (node (lf 1126004372998078618) (lf 8855392031758801862734) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901705) (lf 9002803819577788989454) (lf 8120901705) (lf 8120901705)) (lf 68727597867123)) (node (node (lf 92919941079177) (lf 12214255662) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 1062972118612672548) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 8707718976887310499876) (lf 1892581) (lf 1892581)) (lf 14093884496544902529118))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 34637770711055) (lf 9371702681051725103134) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 7010591485112017682440) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063144) (lf 8781713129760258621496) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435924489) (lf 3506557) (lf 5435924489) (lf 5435924489)) (node (lf 101717107957911) (lf 1144050653250650158) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 1071953475719790604) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1144045712696983758)) (node (node (lf 1466531) (lf 954870336271843392) (lf 1466531) (lf 1466531)) (node (lf 35738356244527) (lf 950352988990685192) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810635) (lf 8781695092272004923406) (lf 1810635) (lf 1810635)) (lf 8523817079)) (node (node (lf 128105521160329) (lf 116560447045686) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 1098994319367241776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 6567833617236861780010) (lf 7315726437) (lf 7315726437)) (lf 17114800321))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 7583703081) (lf 8855301933377975222302) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 8781587002582412951560) (lf 114912858300615) (lf 114912858300615)) (lf 16846250155)) (node (node (lf 2080563219) (lf 12482797626) (lf 2080563219) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 8855355991966666555450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1062957271447273484) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107241)) (node (node (lf 88859811120685952352403462) (lf 112160789856286) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216672799) (lf 116009885581324) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 9002812830075578630164) (lf 8389402717) (lf 8389402717)) (lf 13872496543863466164280)) (node (node (lf 837764100167843978) (lf 109964048269376) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874249) (lf 1044909887320064008) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 6789203556619568693296) (lf 16443547845) (lf 16443547845)) (lf 3350935))) (node (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 7822284270745919422504) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 1098959680723648524) (lf 53331750412365) (lf 53331750412365)) (lf 130307900154029)) (node (node (lf 10671579283) (lf 16107044899) (lf 10671579283) (lf 10671579283)) (node (lf 136352328261814) (lf 927847084676726848) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023641) (lf 7010510423617259749390) (lf 2023641) (lf 2023641)) (lf 16175145169)) (node (node (lf 57727649128487) (lf 136350717116456) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592313) (lf 1044951121556996110) (lf 4362592313) (lf 4362592313)) (node (lf 2089183) (lf 6789194542823244169252) (lf 2089183) (lf 2089183)) (lf 9187586568371679461560)) (node (node (lf 3288703013) (lf 113263388508236) (lf 3288703013) (lf 3288703013)) (node (lf 128107132035209) (lf 6789068426640514777096) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 8707746005082144538672) (lf 16577781927) (lf 16577781927)) (lf 3178789)))) (node (node (node (node (lf 1597579) (lf 3195187) (lf 1597579) (lf 1597579)) (node (lf 34637904994347) (lf 15033401440) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535388872717) (lf 8781415865796572561416) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 8781532982476628590642) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394254614662) (lf 3252619) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825508373) (lf 1080969471201902638) (lf 3825508373) (lf 3825508373)) (node (lf 123709085573325) (lf 936842186350477324) (lf 123709085573325) (lf 123709085573325)) (lf 140203907735787)) (node (node (lf 8191210140077751713934) (lf 112163272884270) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362559533) (lf 9371954909019137376334) (lf 4362559533) (lf 4362559533)) (node (lf 15101272265) (lf 8560117990604973473806) (lf 15101272265) (lf 15101272265)) (lf 8121131093)) (node (node (lf 128104984289447) (lf 13690830894) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 1004399485335765034) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 8781587017975575740452) (lf 1876131) (lf 1876131)) (lf 115457101795695841518534718))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 91277957880799342247591950) (lf 1008893184392413214) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 8707691939896383438856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 8560226103384309628990) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1225023082331226120) (lf 3441023) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135802505339063) (lf 9150449851752004452406) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 1071954575231434764) (lf 1728707) (lf 1728707)) (lf 62129856946225)) (node (node (lf 125905692598437) (lf 1144021520621748288) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356211743) (lf 1004403881100640264) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 6789140490831622602772) (lf 2056415) (lf 2056415)) (lf 16712130803)) (node (node (lf 8560118005452542083208) (lf 12214829110) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893181639) (lf 950373883738456132) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 8560081977201117233194) (lf 7852630117) (lf 7852630117)) (lf 16712081601))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 132503030833321) (lf 8855355976573503766558) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405666967695) (lf 792711602964119564) (lf 131405666967695) (lf 131405666967695)) (lf 68726792478797)) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 927843786141843514) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 1062977062656868364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175194345)) (node (node (lf 127005875298439) (lf 131951999451166) (lf 127005875298439) (lf 127005875298439)) (node (lf 140200686117051) (lf 116010422517772) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 9002866873271107174420) (lf 15101305045) (lf 15101305045)) (lf 16712130805)) (node (node (lf 1053944578863022218) (lf 123158187999296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 6051171642093026263048) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 9002812845468741419056) (lf 1892455) (lf 1892455)) (lf 3178765))) (node (node (node (lf 13624270987) (lf 3195245) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 1008898683830009896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434569) (lf 855774093314916364) (lf 62127843434569) (lf 62127843434569)) (lf 130307497500845)) (node (node (lf 12550627467) (lf 16644333688) (lf 12550627467) (lf 12550627467)) (node (lf 4228341811) (lf 1008911877969543232) (lf 4228341811) (lf 4228341811)) (node (lf 1728663) (lf 7010528438015769264142) (lf 1728663) (lf 1728663)) (lf 8892402629997261095088)) (node (node (lf 31339370061861) (lf 100067101294636) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575609) (lf 950352989795991572) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 8707655926492527198244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8389615723)) (node (node (lf 7315267629) (lf 136353133035596) (lf 7315267629) (lf 7315267629)) (node (lf 8560262138234951729288) (lf 6493992579054663139336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642343) (lf 8707800048277673082928) (lf 66528037642343) (lf 66528037642343)) (lf 3326245))))))
set_option maxRecDepth 524288 in
private def p28810 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23420c8f078d023c16325864d0a9d398e5688c191d6e087c779880b0fa2200c40487cf106a205c1568ea917f6315409f81e102d23adc614829d06f6316412d86b90d92396c62985e903321d9c6088e631d46053c0a883cd098a135c00080050b160e746264ef39d6e3bcc6144f038c921aba10fcc19043e30a2780cad11d522fec06381311d9609ec62c82ad1dea0a7461d421f843a087c1628c469deb3bd460c4ad19d522fec0638eb7185204c41078c551e023b2c13d8c59053a1e4461d82ed0566311c1bc8ad09e03083c62a813f03c2031c01f81691d6e30a4098830706220c3c0e781d1188e0de478085af0e16009462c8045053a30ec0ca81ad1822314c11185e50d92054c12d88011156205a780ceb71852311c1bc8c550262395477c8c59053a1e4461d819505da30441118aa09df304c472a8c47018e00fc5a28b471df23bfc1ca854f09aa1cba77fc5b3004a057c77f491f97aa31541c88c4d0886108c48f4eff8b6600943a78efd81ca0b6277cc1311caa031c01f8eb718522d145a3819505da0adc15c8c1101a6088c269891d0a1616cc1e480249d5305a475b8c291d52306475f81e1041e04fc62a829b055230ec62c8195035a1c2c6088c530bca16dc3648ef9060e311c111837904b6206c3e988790c261d4c3944ef98e1604c413e82f10e513afe75f81310292002c0068ef9050216a40ee4ef9853630ec066830f0552316477d82f11d463b762b381049d6b2f5475b81fd18513aa675b8c291d52079c5ea4ea99dba0ab477c8efb18b20a8c61d81ad18a6071475b8195043a30440b48c291d6a17542ed8ea918aa31342118bd49d6b17940988149001a009c021827f17aa31342d48eb50832108c3438c549df704c42ec870b0292003413f4ef9827e0a6c61d82a918b21c2c3b587289def1d9c3944edd9dba071477ac1691d6e30a40ca81ad1822087462985e502a2200c3e8880b1de72f5403b81e7038d3ace0a885df0bce3acc2d98c570846192462a4ec9900622b44054141828a313409881431d920502778c64f03b53abe1168eaf18313bbe07a83169d5f08e411b8eae9ddb04c40a44eeb9d761f7a774c3910086176c1da4ee78f561f2a772c3910086176c1db4ee3860e1ad2766c1310b9e050a75dc8ab10113ade75b81311d7511260a485d91d71110e224853708853ade0988211041631545ea8c191d9a3adc62685db028e069461d8edd17f63b8c7728edf1dc13b9626b8eb89dc30e4477083b89dc7031c1428c329dc300942b4840f08893b7e00a80d29dbb0a6c61d4edb9cfa041276cc66f1daf023444187e390b61f8a76ac51b1da7159c26e4ed18fc23b3e44f88389d6f2f54019821118aa108c2e0838f0416306476680770c8a04b40f081311d9e051c2cd85d918b21e44337887d11021f3c3e98809107207341cf82fd0606131c6198eb717f53b3e5ea803304223154211820b183201dc0f0813102d2064c0d48c1118a6179476787cf1d653b3e62a8bd50b820e3c03b8645025a2004404886b1d4a072c0e6859517da08b417e83030e02311c6198281002a006c08d809c9d9b01dc322812d03c204c40068027008600fc6268bfb071e1704211808d0fbe1f843e787d3101220e40e6839f05fa0c0c2638c3318b23b2e38582809d9300fc5fd8bd5004e002c1c781310b3216d42ea85d918aa316421184c7073e20e43e987e103b63064763c07703ea0232762c1310281051609880430bb60512761c89f0ff53b0632c808303b93aee75d8bfb053630ec0d281431d7f17641548c589d7b17643858281001a052275dc03f028205240d285d918763ae614e8c589d6f031c140491980fa24640a4859903b53ad603b8eb30f9e20044048151038e0ab413582fd04f630ca759c7df01193ac63e9886f0b293abe5f68c571d5b01f4755c65503b53aa62da85d518aa191436481c91d4f19b440488ab10f91a265ea80ab17d91a1634285990d113a960968049045e054a3f2c7e5014b22ec3f640a38146004c0524ea38e161cb2750cc07054a2fea74fc0f31d3b020c2a74e9b80fe153a74cc07d0c9e077a31fc37d114a229c415421d982230a410e8c188c7b18fc2cb863c9d2f1bf41344e958ae612f428c850a9d2705dc0b58c089d2315cc24f840b08d539d62ba8e749d1f0fb41ee850a9d1b19543584e8b826e0c1c14085a903b13a2632b81da9c673a2436686cb1c653a266f286c71bcd3a1e18d8e858f1a1e2c2d940f99cca047c07c8024880717940aa43fd880613d41fe4e838722135c2eb83b89cff04c42ed81488ca7024473f46518ca619442a74e818822153c32884709cff253404a89589cfb03c40798024909f217c30dc8b3109d186630d858b0c3139ee07c80849cf3104c2384e77826204cc0df48498aee142c3d0854e8f5b15dc28587ad0a9d1f663ec884889cf13b427387989ceb0efc2374e738f121c441404e71981a308c0bd8c2a8d6b19540ef46b38d6a16843594e6f8e9a0dba736c57101da1e0c0868e6b8f3239a63f988671185399e285874f0b650c560eb81db01ea195c32c854e86270c542a683129ccb037407b811e9cc7172c31a4e618ad614342a985809cbf278c16f89bc9cbb036c08544278aaa12442134e5b98ae315435f8c289cb316b42cc8e57807e0522119c12d04660c040e44e55818e09fa729c1290275) (q (ReplayFast.packedGroup 6 0x21f4455886a828f173c0a343318baa0a8e0988146852f015c285428987220ee2137c05b0a1508a622184231505009e322812d00ee108c013421f80aa05920a4c07d0d69050e0b08163002616840ef414182c617bc62940c38262050a013cea7039500160988027000a0bf40a4814103c2087c0a3800d045231640618ecb041e30cc1818c1884530524098821f028e00fc1bf421f828207840a485d5045105060a08149804e001417e8131043e052461d8289186609ac62c82a3066109ae0988ebc8293087c013800505fa04c413585d90292003401f8ecb17f60a3c619426b843e009c002813118b209ac61984d5055230641bd8bfa84d706b462985b9032a30442f2821f02d2009c0028eb7026209bc135829717f600fc0a485d50bb63154626838f06f6306410e864502a2165440188ad10d90dee72c803f004e001417e813103ba398c439433197f600fc06381490b360a0210fc027000a04c410f8c19066230cc1bd8c3b09ab0bf41808c470566112613e827b0e16031c62c837f85522fea1bdc3311866009c00282fd02620a6c14e8bfb18b2031c7654331843e306401383030009087e09e81e102d2009c0028eb71852083c62a8bd5064a087c619828f050a1354148826b17f630ec62c8195035a20846088c530bca05442db86c9100e19c4145c7d71109087e0138005063a05a417e8eb7185204c414580c717f60aa414d8c5918761c2c0ca81ad04fa304462982ad0566087a145c027000a0c740b482fd1d6e30a40988ecb04f63164156829d187606540d682b31822314c10fcc470bca1b24111891904b504be4558800804f3adc6148131025604b40978c11183230cc01381951876087c09f829b053a0dec5fd8c59018e3b2c38581cf03a20c1c188830f1df1087e0958c11004e065461d812f186604b460c81311d7e2fec01f8448804f04b460c81311d6a08a42ea820f0285001675b8c290262001401381e10516050a013c00504e2313475b8c2902620cc42ea8143028e083c0068011004e00fc5ea8c1917f601dc154829b051e316461d8c330e1609fc156821f056a3bcc608880910161f3c3e888031d661ca40bb876d18a50cc6002822884e304c402185db028d09b62df838f0066108c1cf87210cdd08a60618c5918aa3adc614813117aa0a7414882a9187630cc5fd803f028e166c2e785db1caa314c6268443056a0acc2118c1104da311a061cc551d6e30a409885d9028e00340088027008600fc5ea8c4d08862fec211822901861904321864518ae306414d828f187630cc3858ecb04fe16cc18382b50bd2311c6088c5304db05dc1118a6a8453315461486b90d92396c62985e90ece18da061cc550b82108c1c785d90cda22043e98839073e131414d828f187630cc3b58ea2800b08a461983311d1608a461981691d6e30a40ca81ad1822314c2f28eb50e0604f4408820f18aa0a3c14885b70d922fec62c826d018600141c7859302a631344008e830f9e106443e866c84db1644136815110021f3c40b887d04b60cac33540c39d6e30a40d68c5318aa1b242db8bd5032a30442f28169168a2d1c1bf81511002200c3e787d1102e21bc40f886d04b609c42ca83790156030c3218c4717da034c62b82bd057e1c021bfc19518220ab4158837f188d21be40b88751d71204675a81ad18a6065460885e51d1608a4619816918323bd4779826d10161f444018153000a21bc62a85b7102121be0ca8c11035a314c2f281691d161c0c60c8ef310161f444018153000a000c000880d0fa621bc40487cf0fbe08a46198ef504da04f409f8eb517aa0a3c1488bfb18b22b446268e8308320232568c7df0b761654320864718ae1b6404684190d011c0e1148c330e0600fc1478bfa8e073ad40d68c53032a30442f28e8b045230cc09881490b6a17542ed85d918aa313462c838f0e0620444398c189233206c0a888058fa62012439c1310292176c62685d518aa3adc6148bd50886108c48c868890232b4432288110b2a1f5c4394ea983fa2f52731c1e11d6e30a4098800b02920a2e5ea85d504023152144c13105120a2c5fd8e6318b13a2e11484d51865208620c84231d06313226ac4d5188e0a1461d829118b220841bfc37f0ed60bda731c03f0bb20522410c5d909aa311c75b8c29168a2d1c142828f18762fec0ca81ad05e20af415f8c11044e089462b8bed0e621c0626984d70a160ff41c9805708ce17cc1e544d59d6e30a41118c11032a0cc61428c3a84533adc61481311d522fec01f80c709aa39640a4859b0b9e17542ec8e5518a6315462c86c90e0207fc198821f03b63a2c03e8c4704522fb2198c16904b620643e888210f220cc2568c64503911c067548bfb026200fc26a81490b3639542ec8c591d6e30a414e837918760acc62344d59d522fec063803f02d23adc614813103c22b4460c8f0109aa30ec0ca81ad1dea304410e8c53055a3bcc2f28e551012202c40685a30b5216bc380870b0f161f3c3e887d318b2205c43a880310de16e40a98005008a1654012864701fe315c18c8e631d73096c30983750ea60bda731c6b90f561aba26acea917f604c426a8e550e163ae226acf0115a2306409f81e11d522fec063803f02d23adc6148b45168e087c77988090f9e1f7c40b8e6317aa0a741bd807718b2096c35c80d309ae135407a8c4d0066) (ReplayFast.packedGroup 6 0x1e14389489f8aee1e241b387b089bb12f426e44d987421362442c40b088121e62e4868290eb12f426c487390ce2192039c0c704f501c6038800900e521be349879a900315bc400486b91762172400c58110ba22ec3f688b9100121464328867105d20ee3bd8e61104220e642e8835917622e2411c56f0e7a0d043cc48218ade1cf41ab879890330efc2004811916622c2405c8a710a1202625c850d099a200e4278e609003042c27687988fe7219c3f947fb8fda22ec414413b806e04ea3fcc51b0ace136a2fbc5f90bee142a3e8c6550d5d050609987d10586142c2fc81408fa304cc0b182f50e8620823b6c5d710dd1cb62e486368cd702042a7463b8bd206fa30bc5230a15009e01385df9876001414c8c068b1f193c0ec458b8b521a0a1dcc6ef0b9217bc0cf8636853f04dc16285ef033e058a14ac649043108de323823500f2072a117c5ef033e087a114c0530a15088e2f486ae839301e411781ca838f1b9c1c2826883470b1411141578e8a054629186330eed050602d8164809301f40ed402782820e2439681a3056a30441598c47055a05040028c07025201240a881e1041a30645ea822d02ae22ac0134157900220240e34151826e068c15a8c11056607246238eaf15020cac542404983460ad460882b3188e01241398137000a301c62a820517aa05447578157045231320abc04101a6001414a8c0682a3001460381370092068c15b82b304e60ad46088c5502a21fdc455880117aa00c409482ad040a202462381c718321ff442d883b0b860ae45a28b47039e055c11b8bed053e13141cf8c4d07220104268829700490a7e0028c070252068c156820502a21fdc4558809056a30441598c471002071c60c8049039e04dc0a0827317aa1fec44f87e111020a7c2118c4d0722010476f8024853f0014603803102520234001829f02aa05a40b882690df2314a14fc005180e170c2c785e50cda314c35c81b304d1055e0028c070252068c1568c55040a05443fb88ab10120ad460882b3188e20040e38c190092073c09b82b704e62f5401887fd10b620ec3fd889f0fc222042e182b9123e0a7c1dc8c4d0886108c54b808d0656000c337858f02ad0ee60028c070252010401280450772055c2e685e518a50a7e0028c07006231542e184c5073e313414ac4d7052905460028c070b16001460382050b8604a409d8151054e05a414f8c52873f0e3c211839e889304dc385827e880704dc388827e8473216c41d4151800a301c2de8129027620440a4c171182101260a08389039204dc0028c070252112415682b3056a311c60885df0806314c2de85e502e204ec3fb88ab100205540a88049045a08e45f68c190292315a201c141054306cc150429f853e31621dcc005180e04a45a28b4707720edc20c8e8f18a605c42018003011a2f52224c13708910abe2f2861683930014603820317a9071e11683010392071c2c7800302ad0a1e2f585b284671aec157414f80ee02320a0cc29000a301c0a7816b182205a415a8137030605020a7c811029d089609b801504fd088e09b85a10b52059c00a8282843b191c119414f985204dc608814f044a0874113822317da315c623807d1dc5053e6148005180e04a40a788ab0fee07dc1538c59050e31542e1858b02750a1e09b870b050e00146038129168a2d1c2e885df02763a842e385bd1caa313462982b90722010426b8e8f076d177e0028c070b1700c45ea414f982230a40a781a2855f190c335414f904620244008137000a301c09482ad055e0acc0a785df0b16163c2f38c470002000c0248c5717da3aa409d81cb0ff23064456865500fa20640ef82fd06f2096c1ad86b90f2a1aba0d1c1370c7609fc38581a318b11cb60028ea08c7700140638ea08b8b1ae434042af800a301c09482ad056a30440b58150804f01dc0028c07188e04a40138301038d0a1e15b80c904fd009e0138c1110161f4440187f7038a00146038031188e0a1c10c42a18ee20bea14fc76d05f50a4e35c8636850f00146038129034631642e882871ca6162c2de815118a60ac41578c3318761c2c3b68728850f17440028c07168a2d1c0b4816b02da05c46148c3b18a61bbc3b68ea10c6e18f414685a30b4e17b42f58c331caa1cb415b826d8a36142a0d1c005054e301a013c8350fee001460380311072314c2f781a318660a4c7298169050e31340138c5504da0a561538c5884db17246268169000a301c385826d0dde30a4394817f0eda30ea136c5c9071e18e41e6839d098a1cba013c38f000a301c3fb80311ca605a443e88350c8a009c211826d0d720e6c62c83cd0b9618e2143c5ef02660014603828718b20a8461d82b502c50a1e2e68005050e301a149c005180e16d42e285c718b23134143c70b0e521cbc3b684d718760a7c5fd41a39072314c2f78835000a301c1438293052a30ec5fd8c590eda068c2e5863b079a21ac626886f89ae1cc2435c005180e00c41c785c7073a131439848398fee001460380310b7a394c0c38811187520862fc850a903f01047414811826600146038ea1051a0a9c6198c59056a1c2c72a47d7913e21e23e9c6490d051f3e07f80fd00491c0e40688051d491c062d486ae8ce3175434145b98bc21b0c30945938cae153a2c8c1311cad135621e84350a9d0dfe2a48444828f04c40a3437b8b2a))) (q (q (ReplayFast.packedGroup 6 0x3e4e17187589f2314142004f8f877e11a2215c52b08553d863308f6108493e3643985829f17152c2224f89812604327c3c5530a1a12241cc8f189e433c842664f85877a3d527c1c3650f6129ae031860f14d53e063f6857e822b15e428284fb02293dfe13a8712822b1ec408a854e9e231cf47884f7d8c5216ca7bdc5db05113de642388629eef13ac2274ecb869603b47654f758d223dce229845109d63dc629681089edf0efc2594f6d906a21143bd86910f2e13a42294f6b8bd21ac22cac0070bfe16527b4c68b0f2d3d9e3888e54906720cc3c94f439e8623027b2c44d189a1e5a7b1c42b1ec314ac3c94f5f8a92111a7aec15b0e9e17ea7adc74d06d21ec27acc6330c520ed2784c0ed1e113d5e025806c9eab024c2b64f53908e1fc27a8c6930f353d3e3bd87969e9b13b43ac4f4b8a561e5a45bc397116d395e052883510a7395c4294f4988221a842344f478c8616dc30a866d1e8b21fc43b4f43908e11427a0c3110a9d3cfe0488359021e39a42b74f3d81f6047a79dc03900d93ca603e8e5c90430d5c79488209e7319743684f378e6e15ba79ac65108ca105a799c695012a34c2798c3991e453cbe207844090af215c43b4f2d8ba21a0a795c40d0a9d226e072889a9e53230c793c7f3021d3c963bd87929e47154c38d8e61109f213c26444cb89963c8630d885f0b013c7e626844c9d6b154c75a4f1d88b2153a78dc453189a1e6a78cc4cb0c36217c2bf47d98fb2225a78bc0dd00493c561998f138e6e3c463bd856e9e1f19843684f0d8bfa1dda785c5d707691cc620584688e571cc42cd872a9e131e0c1a58e6a9e0314b42274efd8b7a394a75ac57f10be186c75a4ef98aa61c6c2bf884f09993bde0da81b10eed032e06e80ca9deb19443584ef38b9a0ed2778c1591df939fe0218e7e9dc7029442e85849dc3101c2264eb58e3e1332749c04107693a0634983550f3939b6219854e923f18cc1fe48bb8ef621ba459c7450eed22b601c803d09b522ae028850a914f0eb443a48a58e2a227632e87929137037c012489580823b822b6c56d1d6903e62bc80f8862b04d418a485b81da216a404c5531011221e2ba8e808b1f0d44736456b8ad6247a09dc5c70275050e09a8142846716dc11941c9826a163a095c12b03910e7e2e0839e8f3305d4749410d8ae204322c2c56b0b09054e0958152839704b40e541cd825a07321cdc38f07350e761c7839c899f12e4267444f8ada113a266c4b90999132625c84c88b0715ac2c1456f8ade1e62084c5710211043e2b8810e8f3715bc3cd47978ade1e5a3cfc56f0f3d11562b6845488a715b4229444d8ada1132228c56d08a1215e4568856906f22b441b487f915a21fa3f4c8950fd121ee45388a490b322cc42c484191662102436c8bb10d914c645d8530902722ec4094827904e21ea41ec827107921c645588868e0b2274382486d91361c122cac8710b29215e43685948a63215c298485990b214c2754c78301da3aa276ac5e502ab04ac0aa457d8ad615f2769c5cb1ded3b2e06d810b8ae2042a2bfc56b0afd3b0618381d90b52075c00d82809d7f1c2c06482b704fd136628d856509b11e762b7879c80e704dc03947f9897a1fe211bc12d046d012609a804882af0bc40ab421f8266087a74cc1351d313af62fa8e8c9d1304d47444e798aea39e2739c1371ce51ad609a86b487630e441d843b787220eda389c4c10e25032e26180ca82cf04cc0b341d7826a075a0b2c13302c9058e099816282c304cc0b044df897a137a26dc4bd09b5105e1ca841687670e441d943b587220ed2235c57508d50f2e1c983ca83bf04d40ef41d9826a07620eec13503b9076e09a81da88db15d423644698aea11a2237c57508dd11c62ba84708f6315dc3d84c07800a301a619c02718650a0609b8280850704dc141427f826e09fa13dc13704f509f609b827c9cab04dc72a4ea786c63a9a458c747116108be099822e9d7304d47604e658af2399275bc03d0881047e2bc811e9d6b0424296844e9d57102c222485590aa1d62747c575077e142a45bc5fd07f120ce41988b68b0315ac2c042e585ca1cec3ac483f914e20fa45cc8bb0ade22e43cc4801900213942718e6a90b714543c183511001132e25c84ca8fab15c47474007800e216c3ea4e5d826a3aaa433c2a71b19214e2b883571cb920ce43388528fd720cc3f5484591762112759c1351de1136625e84d8912722544494ad18e9a2b4444f4e719b5206447384eaf80be1002756c4a51ce9205644a881495a31e241b280fb15a23a9a754c3511cd715bc7354ea78af2038c07d811e97f7102c2a748658a2a2192169c56b0aae1dec5fd42d185a214241694a6b94d61d52735ce6b02153a8e29c853b062d3a8625c871b09993a3e08587fb8ff60df2745c45f01453a0e35d87929147186c4514e63897a3b52450c4b90732132242ac835114113be45d885509dd396e3a3874b0b652146428837c9cb312f47694e578a5e2082418c83310612196730886510ce22a462cc71f0eb131364608847912a211a608c71d0eb12fee3cc88390b012b467568318950b145c304875a90df15bc1ac886e8afb144c24a857c950713042a74a81898612f40694a6b89d20f6248fc513092e15fa3fac8330fe921ae3a1873f0b6513762b184dc8fdb21ac3f649198f0e1e142d948b18982) (ReplayFast.packedGroup 6 0xe4c7e650ad8a3a42ae2b384daa153147426d50a781c60b62419c0e70a1513362ad883309993c3e2498f0ea14b157c26d50a389ae0eda7bec6211ef9428612986630da13be628a8ef8a13f1fd4462879a972f425c59a4923924624942d94b6781262a9a531c09514c52d565cb8b55040a2d9a84ec137026a0c6a84dc65b0b652ec6027806a966b2cd45d850998a8214fc2bb8579062e0aec1b850978bde058a5c3cb8716ba07dc5aa4b87840607f45c350958af2049a5cbc20304122e5a5c9c5010aee15cc2798b4b8f8e1f2437c8776966b2cd45a5818117252cd60c18b34889b101c3bd844c8e5b1bac3964bb1970e2cec0c48bb0966b063c59a4ad386b22b4a849c09315314246321866c94eb013c0b04a378bde0592518ca31146e0d4c53a4a3186b20d545184a35812a024451a4f098e7a3c22847c5571001420e2bb85730f91011e0239082a11b1ddc3e3508b8bea05920aac04702a942262ba85770d652dd62ba857901762dd2843c5e10c2942160278024a107179c0a950818d724192752c6770b6508de7528ec9046d41ee32a907aa0ff1b94359507d80fa1ad25bac0a316e929b6517809314d941ee2fa86b6900f209c40350798aea15dc83bc6b90d6541d62fa821ea0e7060c0c48c22a0e300ac729506f8baa083c34340498c9e0834024506d8062394a835c3eb1dd1354e8358d53054a360a835c28f051a34fa771c093090a3b8c08650698d2e1e6a833c69509061142832c6490d0110fe35283c508d10eb62b2840b094219e41d6843ea0c7026473d506187e2173401e83b688fb144c23e857ea0bf144c2c24f518f063d4282ec0552045416e2b48104889b120c34890590f2e138c274857f1ef2113282cc8c11186211c439844d09c215fa82bc21b03b141567168de30d9238aa829c2e3137141460ef8212a09f41346c78d6b02f23022826d04d02da0614609504d987a05bc6d7504b9126218a6b2c3cd0c693036606818302ee063c5fe4c0d9aca06240b88c0c9acb35945ff50499b02080c65c5047a08e32cc0fb8c82a08f080c0fe8d7ca08b07c40f58c80a087327c1018d6ea08341040f882031ae5410665181eb190940fe36b872c8227044c03d809c9f0302ac05c8f81021136e66eb8de1060a36e281ec65503b135960be8d64a07717542c850399e6a153a81bc0210046396a061c5d5018540d64e890338e3a274a818c491093627f2817c4510a4a15fa816c555091e15fa815c09b0132009242bc8570c2940a601f804309b5409e2d285ab0d6140962cc86b0a047059c3a585f50f6140862b388749cd7036c39d851506ae39ac7d6cfad0b01407e385901d8ba21ca280dc7290bae136a80cc5f702cd405e7329015023e03e42a583c708d5405628380e108d6404e2098024a023193420b4f1f8d2e0ef42038f1f0f3d3d9e18c8f67062510ae3c9808b0855403e41387fea01b036c7de89aaa0171cf41694fa98e422022790c5531e4103de7d4839a819703dc065500988be12ca803c4771e2f101c2284d5581c23c5a58cc28d1aa92abe58c8695155d401607884170a9d400e3c387b0a003075c7fd4fff9d861f827fec2131d32086a7fdcffb03ee07ac1018c969ff73fec63d81f11ad93fee0f281fd18f13fe606280e69b8b32e40f88dc49fef002476f4ff5807e3fce2ec8eec9fe3002c00d80d29fd714547f54fef80820a227f6c0db12c13fae2888a109fd315642664fe787e60f842854fe58bda17ac28548b9917215fa7f1c5790aee0dca7f0c58110c221ec6084fdf818e034a42ac71d0ef621542b74fdd8e6e1cec4e04ac98e6e1cec5644fdb8e1e39525ddc70b1ca92e6e18b8e8906252e2e5cd8bbb054e2e2a5cdc291051a2e6a735c5290a4e39aa7ecc25d04353f5e0e885b29fab0efc25284009fa7126c2c14fd181ea3ed27e7c3a901a21fe245cc8b910b93f36291862d07f13f2e03e80249f93019c01246718c9e19c241dc983024a20ea7e1ce611f5b395c42e498b872a153a41dcfad1f8620ec4c5898d132626444ca85530e361cdc7e3ce6110be218430d887b099a3f1614d87589077260c41d87bb131d3f0e4c1883b0f7e263a7ddc3591f753f0635384689077260c092883a9f7f39a43ce483b907626324c4c24f012202fa4c2c509023d20ee41d8fad131226144c58993092a1824730871b1df2218443d829b0eb926264c181211316264c4a589911cc2217441a87b713113d461a78f509f7b0d4c7ddc091021d3ee632c808303b53ede1a6810c900303b41a8878310013eae32485b29077262c4c98983071626347308fad0242252c42e8835107626264ca897f917625f241dc55b0e42398442f8811064a260441d835d0c36133442e8845014a126c3a687b70f12264439587b10d163edc4bf810909da0a6c432497f8a5a14bc22887931312198414d8987093a38c241dc72112fe20ec7d589950f6e26427d5c2e31f553ede048897c9f67002c7d94fb58f120c5a7d9c5691db53ec603a808c9ee3024c7b884509f5f15a42a74fad931614344c64fab9cc2218443d87590e7625fa7d4c83d0ffd3e9e35586a90b653e962e983b49f470f2c2854f0981b63c22457c8af0f253e8626488a30ea914c63c085309f3f012c0504f9d872e111a7bbcf7702113e6e2d187289f33103c22348a9915221cc2c04f978e121ca27cac7890f61)) (q (ReplayFast.packedGroup 6 0x22a680d8e588ff3398c3fc83a721d908f62aa8515047a1cec4f582e311522554244857f10c221ec3ac871d12c522a628a855511521d6442c87151a7527ae11e85150aaa12442bf89eb0e3a3b2a76ec5150aaa1c742c08ecb90c221ec39d85151f2534ee731895a93d714542aa84910afe2174052900c90af3b2c4ea47399e4626b211ec24d0e7208f44a789630a2a15544aa84890afe218441f887b10be20443dd89651dba256c20c87530e3a1dec21583250f2629ac4a589510cba252478b8fd8847b093439c823d13e6155424487bb0a2a215c516423d849a1ce428a8555047a12242bf885d014a0c944f587bb21de1cdc7e349eb849a43dc4f548178d161bfc258844b0d3621c440b825b1aa234ec2ec8a84a1ef159c879c0f502093c5e2b38ee9027e43b426f423d8a2a1554248857f10ba02943dd89f50e6e08f44ce49eb93d627cc76e8a1693d714542aa858110ba02943dd89eb09123b7450c8737047a268a4f5c9f511f227aa76ec5150aaa3b7278ac57f10ba02943dd8f168e731ce44a789630f7625943a988f912b6398c3fc83a721da3046192895091d71cdc60847398aaa1d4c78a87391cc61fe41d390ed21e623aa87ac85d014a1f6a475c9d310b623aa879c7bb0a2a160442e883521de200478990f186b22662877c32513a943b607a835d15091ce639c88e89e63155428a858110ba029424888eb0e6e20047e348eb8f7628b2474c5150aaa1eec516849110af1cdc2bf885d014a08f44d547398ea61cac3dd871d079a14542aa858110ba217c4308835102221ec39c87370ef623e43ac87550f261e5c47588e905d60a1432f86670bc212ec42b47398aaa14542c0886110f6217c30d885d108a029438e8a1909223a8439c871d053621642748f55141e12941c58e309e2b15547988e630ff20e9c28a858110ba20d44df8753064a1ca47cb89af0e1603d43dd83171e2a2702798cf31136d3c5e4e08fdd1e2d3cc63dd8f30a1d719d42d947db93aa1f6c1a689aca0731c6c21547db93aa1f6c4d64fc7847a26627b7c091048e02f2792c71b0cd23c92798c9c1137e23e638d88f89e2f08f44cb424d849a04844f04edd8e3e213a47dc3ff1ede0ff247cc7370a2a15547e348b98ef622e247bc87b0eb9093612689e090cb174c7f7475d8e763e4a20dc8110c361574288871b0992106c3ae484f89120e64427857e849b09344af47358bb21ca2126c24d14351a362e8826da0ca400c340424d944a1a3428a855d0b02217442f88350c3609340668ea114261c7419289cf04da289c7898359134d09b61ae80f501a2159c25e88fd11f210642bb874d0f1216d47ca854f2072226c328841708c21164136850b134e27bc2698489012234ca2dac5770f123a7418c424d8aba14542c0885d014a106481885b5144e1cdc12645b58aba14542c08325139e0d743a68f950d163f4413a80f511fa23e442e8845083240c44d380911e2e28247d385b51dba157428a858110ba024438e88fb11ee218443d885f0c3602945098ea10e6a14bc084873989da3f1239ac55d0a2a160442f861b1d423cc4436871d10d21fac430887b10221e4c14d865f084621943ab80bd0e721cd412488568837106c3c9468d944a1a342ae85150b02218443d89bb0e763042215c81110821574334842a950b3e5c3948275062d20b677484de8fb703b43adc09102191a3617189ba849b269c11ec359012222e40aac52f021903ae0488493049a0d0c870837d09ca13b406d80d9105220ac41680a5102621ec3f4810d0eb62a1405e80bf01d6182c2ff808b011201943ed812f1d760554121823d0d1a07323ecc69521ce1f6436850e989261a5487387d91e1d439e34a8f16a1cb0024005809ca1c7147c2518818a1c302441a187fb021d437e2c48e22a1bb0a0416d50db819e03440124fc98a3e128c1df83f9080200f47e450d9814a20d4086852f1e6d435e2118df29f43145c2ac83990e3e3e8286ac61d0c4a2462869cd7f03d63702868c71d0e3e2bf2867c393097e142a802c01b09864012866ccb9098e31ca865c0f308260212864c13702660b5a863c4fd09820a0416b4c598786017242cc51118b11d7625c855910b11d5e3ab84e30eb914c60768530a09b14448264f658d223d923a3c74d0e8e09fa82ac397216538ce71990549e63144c798482181b620825bac0af16e9431601c806aa0e7061c8394e818e7a3a02837c64f20dd3ef67f58a149e47036c7de486d8a1a3c8a25dc4bb10d91c1625d8704a147175c85148238ef6208a81fc5e9207d430e0268ff8a0c7104c8314f2f80fa075a09dc5691e5d04a6094813a873f00cc1cf50a58e1e16a42d186b10e221ec278cc50d0aa63c62809c519214915f6237846d078e404a24ac57d092a218c44986d484db12f413650c1897a159c79ac54f00fe3cd2858c3910b5e16742b390b0a17f1d0428550bd9ba607946ff50bb8a3a408285cc0f506be3ed285bc569088d42d645e88110f2542ce28c855f10e942c63948874a15f1e3c2a7504d8e361332723ce471bfa1afc7244eb58a2a3ad26d4c6af08e135ae60689450d2e2482606c6950d22249a3cccc0d1b521e646b58181182541168268d8ea0874114821410b86a215bc276810aa0af04e4102904086170c2c2a74215a0ae08527c4c3511f1136a66068c2b1afa05bc6d44fcd8722) (ReplayFast.packedGroup 6 0xc1c8608d1a885721040458669085640e4214871520aa277232fc99b0cbe44263dc89e6a20f195474e81db097a3fc408242b7856e142a26ec51909b944162748ee0a207147c1df84a307f53d8e42088111ec54406066810490871fac42147d98926093c3ec4eaf8bfa3aba87fc1cf042d43f607a90fb8ac6041287cc5d30b920fe2878c71b114143be1a68aa29d1f1d342b185731d1e0efc25180e5113639f4209854f0f4611a2876c3970e2a42ca873c7a30a9d3a7674e83148b2b180c2ca4fe18a723f82870c54b020942d611e89df215f0cac50f5085879217ea829c24b21c1413623c809721cd406e35a8d93202703cc2a74fe18a9a04127cdc5971f353f562a184709f8f16bc2d58395215d36a62d283930b560e546d44fa188e21b94235441b8ae203b43c0841a9f27012c04e423d824a08f27bdc0431ef53d560488108847b08f450f4f31818e0a0278ec3c70a151d4638387290b2e1d42785c16102c601642fb4eff8a32137478590129de71994129808b196938e635f8e2e9b27020c0ef4d51826204d41094a6b851a364a217c13704e63bfa214c4290a4a10ba32fc7370cbd23e61478dd6918f13dc27c82d6847b1c7411e463587d23bca11ec12504790e762888ea0847b0e7411e8635071623e46a8838d14d518d6463839d047a198435c83750ea60e2c47c86351c7233843e18387071a38340fe883b1fb200fc82980d30e9a031406382d48c6b231c11e839d0716040435c84190ea61a1412e87c3070e18d43c48fd1063204dc063820f0c9e073c340859d0b9206ec0e18039210918d633080cd0c6938de07a8789063136466f38e370d8a38b231ac9cd0f024134508439d824a0e72245c5d30c9a1a021cec38b118e033c0688567097a08f433086b90ea61f0c0808387071a0e748298d510e9a3bc46c8848b0a3618d26c8d0530e9a354477880cf01a2159c25e875309a618d685885311fa216d409b8024873b15dc2b384bd0cc21ae420c839d1c7218d428d8875074e3c1a31ac6b9083212dc798439d8ace12f426286610d72106440f8d6309a638a46648de72162107c71684b709660f3431a8d9104ae0e7231acecb0aee04c42ec8e5b1f2e3c743d8448b8d7210643a984b713da18242458e4f0c6a392a1cec0370b8e0e7411c87fd065e04a2798c4931c613c9632786808c6b172431a85a10d013c5e32781de9e2b00fc0694ef989ee13e416a4edd8e121e3a11ec375020e08f2765c5990b521ca2731c093089d358e39d901c950b012c03548f18ef623c2463c1250716231c1ba810704c60e345424d5f849e0244778809d1a2d34ee1528d92950b1c7469d8a849aa30bac4ba40df85a20b6406f82809a770a6c4578d50950b1c74535c8af1bd5231e3a988c70e5523e63a9872a918f049446348f385920b1c28548af849e269225dc781097622ba478d0b51e2523a6279854e918f159c8798530913b1c2c39a473b8b3616a43404531864a273211ec125047912ee2b88530847b093411e826312ba258c39d85150f76259417184bb06aa253239dc5150aaa03344a788c9118e30441ae87bb12ca1cdc3bd84910afe3be442f886112b6204443d871d0eb21e4c19782dd05d619744a5894904c223ba131c24d04c61cec76e87bb10b739ac516473b8e76098a405c5d51dd9098e1268263101614542aa84911e29202e126823d04c6202c474824d113a23c439b82dd10b523c6126889d0ef61cdc1ae85150aaa1c7447882610b0223e4169885f10c20d64408887b0f261d6432e82eb043604c44d188cb11de259a478c89d0e6e14541698359065e25f244ec7bb0a2a1554066889d05ba0bb44bd871d0922160477c885d10c22864052884510f620fc25e80d111e122763dd85150aaa033420c84910b023be442e885f10c228640528845102221ec41f84bd01a21c742158995113a25ec17588f194d61d643ab89f50e6613b427485fd0a363d545078e8f1faa0394035489d84c20d743dd871d120e242407a8753113a1d64477865d0de219ec3c98a850ef20a646d0906f063122762b384bd120e242407a873309da13a47788f5521b6283c20981cf0aea153c10b87791139202e4058f3090b714542aa8fe0901714542aa880b0e6e0b4c42d90f090171eec87744cd839e0c62131c23d049a26e413184cc8c0334ec7894263943e18044e6835d11e223d4066855d0ef61c744d2880b06b2139479b84bb117a0b74175861b102225d47508793065e098c508865d131a23be06880cf042e086c0e781d1027e009477f87491de1202e3bd8737101522d60ad81c0909b176415144bb8e6e215211ec23d12ba12ec11e873b8e760932416c5671037398c416473b8f76288450f80db0e76205e3bd880b9e7e26923fcc3c708e112ee11e84bb12b9199e2b3854e897708f44dc84bb143d197e048858e8c031cdc2c78091134912ee12684bb099b1eec51044bb8e3a157447988ef049a1d4c39b877b064a273407a835d0ff23b2c175897504c643dc3958a110c0218c41978285053613347508d5f1aa2358c333865f109a0d6412d88350976206c3cb85e11d611806175855d064a27343bd87370e3a10643a989ed1f420e642fe8601099221344058835116a3c4c3cb8f250f260d6414c829b0cba197c40b47f98ea6145c7f587f913d93b2e39b88551a770d644d249eb8ace)))) (q (q (q (ReplayFast.packedGroup 6 0x160442f871d10c221ec30d855706be0d6c412875d0d1626dc7ca8ea10e663f121adc7530e5614543c4835f0b02218443d885f0e3a0e2c24d88631126186c07a831906ea1d347c1838d0d16428441d81cf111e0d6c38c8f0f117e093c14d8fe913450d6e083899f1abe25c2084c51501be1e241af823f0b02218443d885d108a217c38e838b09362044052855701ea0bf42bb879506ea1d4c2b4838d111612f434e854f080a102c3ae88cf119a26d4049868f08a2113c1ad8108911714542c0885d108a217c38e849b10c221ec30d80a50aae03d4445875d136e3ad4066905a911703d43c4835f06323f4484e8f8304ea09cc82d80cd01a63a8400889a30bfe1a3c50248258a2a1604431889310ba029441287191e1e036c1278996904b26cc791899e8e3314542c088631126217c408855706ea15ec3308f631e1e1e4c2978f8082130424274852f1d051a767e882750f123e0c3a6856901ea0c6484e8577097a16d42a7839508163af416c84f901ca436c4f5460b890a3dc211fc0df0a2a289424d858510ba21a443180a510261fac449869d01ea1e241af8319038a3e0c1c5838d0d1626ac12780910da608fc05f85fd0c16052c02f81c112f11a7680689be8c07024c7b945ff8ad215dc2058fa7222e441a216c5150b0223dc43040df8a2a037c21690310b0a217405287188b2b0dd4083896a885b10b422580df0f2a15ec41289d30a2a126c2c288631126218443d885f1022217405289c70aaa235c46983750af619848198f630f26021c044852f0efe1df406b81091f02024436a8f0f0bfe180c758888b0d39035e27680d901ae16543aa482586ea041c46a442d81be10b4412496b84c627f2216c0ed0a2a0c94506842d140120961ba857b020e209446ac26315ad209628a849b0b0a21744228999138e41344e440df8a2a445424d858510ba029406f87199f6e0bb619289aa81bf145424d858510c6224c43487eb10ba2114052856913a6235446c89990aae093c0488f23017e26bc3a683610d1e27242058717138a182488580630da6198c4b5868b13020bb43d8825d222e1e1448c815b01bd1c5e205849d222611143458f388d1f024434a8f72881313ac229435b8126155c28a849b0b0a218443d885f1022217442284eb09da036c22784530a5a14ac204868f1dc63a0c1ad87170e323ac441251178ad219fc10d85db088d3ade75b81049d073a0c3aa5115939e14544d38a251f6e1fb42c04fb781da3eda889c40b093a3e3a888c40b0d562a0a216c4850aaa15fc42e80a5108a44421d6c3ad08592a0e2d98e851505444620380931eed443e2b483a1088140be3f880a5108e21748174fc1881612847e04fb781223eda886d0e1088136ce6298d9b02de36ca885c60909292a7e34b8a9ea2130f1428551038ba60a2287fc0f5213943ee175896c9f071d347c150a38082428a0acc15900b920be417887320bd3f2619f8fc898b3056462c50f1826e04d418950ed807e213247bc71d11ed43662e985d110e9212e42587f5021142d62e98682a0ab1684341460f85d6183a7b1c5570a2a041c1318661091e15fc7b1885e9d6f15a42a58eb71cf9414e2d686828453015c1144f618df21f322aec55d1ec140e60498aa89f9f092c05f4fc986862a1a7a6c1cf06353c7e02a809c8eaf156c1ce460f8c1e1d5a789c4fb0a9d3abe33e84448b03155c2c04e8f86860cfc54549e9890e12644f448f193de120450448bf89ca3d32448c6a70855223e175888e90ab21542a747fb81220d6486c442b8e9a0d947ca423d8122024c4d040eb847a03ac85a441b8bfa1c543aa40eb883610ac4488a2505d203ac12c88b701da0ce43fd810c81d703ac4d548b7812226aa448c7b90856106c1748a2d13560d1c125809106fa4364414488f8c161d5a31fc63f0eb121563c485b50fcf0c6432fc659082d15be12580bc8977414c4d6442d9d0a153a215c32b083510963458f948837279421589e10cc221542b189e5085627842b7842513ba147c33084930aba0efc251841b138603d44cd8091049e10b430d9101073910b63f3888f017e3abc36a441b8e3612e4330855d083612ec447865f0d1610b4787442593ca10ac4f08661084a21564ed80930fb2266a212c9e5085627842b78fcf097a147c33084930aba236c46e85630ae61d4c3e28e8f13620c944e180f50f12153c4cd84050122093c79187ef0fe221043f48425017e0e5c02f91028cbf101420389db09463e3a2b7c9e5085627844eb86090a2e1984249855d0e3a266c048824f0daa22344478891014a204443d87930eaa14bc2768108885b093c4cd442b9336279421587b913ce1dec39b84af0a3e197c4e1855d01220d6479f8f1309ca13ac45e88bf1182230c30d887b108e1fcc086852d10aa276c1df842d13ba1c6c26488b70ea910b63dc89e713ca1574216856f1305215623d844e8adf27943dc89e71e2622fc43d873711b6237487e871d10aa033c478875505d619742fe896d1f92097c87f442d9e2622f4420855d011619a447890ed085910ae4f2865f1386266c884809113ae123428b855d08321cdc3bd83591e3e15bc4ed88bd094e186c2158983207243c44ee50398ef61cdc2b788bf10f6275c28b80f511b623742b990fb10aa1c7417582e305ba23c43aa896d136219742fe828504be085c37f88ef061a) (ReplayFast.packedGroup 6 0x13042ff8f9489df2114052849b0d1e26a206bc57b020e035c1d6c375024d09062ec872e847f0bc43bb40d781ae0eb446984ef0e32289451689eb0482204c42e8845014a126c2ae835d142e2834205823f131626ac1ac824f136d090640982411075204e7308a168483218c44988690fd62174409849b04a626ac3498f6f048207d436844958c1a125238cc0cd0aae3ea44368a1910ba1dec27389a289df13bc5168a250936214c38c885c90a716142c1905f09c2138c293852513e6178c7b28a0c8e33289425e80f50ad20294422855d141a15d4205854f0ef2139c4d544ef9116147425e80f50ad2155c4298909120e289c24d8fd310ba217c43480a5108a1c6440887eb065e2654277835d05de26b4048824f0d1e02fc507805f0aea102c2f1854f13ea1e343c5806312f609744778981027e22944b548538aae1dec4bf8853131e3f4c42e885f014a211441a88111176232c241855c91970e341ae90f10e8a0bbc28e80d1097a27bc10d82130cba073c3c988e31196268486d889b054e2e3c78e49ef86ba43c43a282ef097a03d42b488cb134215d420585e3222e153c74282a30c42056c778806d0381263e2ab89ef0b0615ac242898e93df1dec42e89a709cf20d4052835909ce3eea429c9ef1fa62174052883510a527be4dd8fad1042144c049898f93de178c504497f8aae0cbc4c7849b0b06217441a897e93d7285c7e189be90db398443685829117098c4458a28936f0e1c1c5838d1bc20a646bc488b84c628ac3bd885710ba20d444543ad8f7e0eb24dac85d0b0523fe79187ed0b050eb61318a291456234c06683ad1f5228521d6ca2911fe240407a85690759234e07a905a875b0eb450588d3135126ce0638f14931700fc10780d304e60c4a4c0cf7d038525c62e8872e91df43c412e88ee92d71e2c3c68f7d1d0a1d0c3bb48f7872a0e4422348e3853a1e4a217c275085d238663380b51a1d234e1ac88d291af130c260827e91ab15dc3c4860b088a11042e98a8291a71dec83488d311861394439858091a741a446180971e4d233e3bd879a919b0f1423547f988161fe245bc5570aa62c9a447cf8d1185222e4d48a2b10de288a429c853137626fc45d899690db126c50948578efe126c511483786b241a2412c019003e0e4c04e846a8ff721140528093021e04342758f008eff160c2ab8a288efb15d420584a11e261cc23adc47722090b8e17189b089e713c42798e9c8adf02442b74759869a2ae23aac0912125113e38a844e8e0b103c042469d8cfa1114221840d1b26086410b825f04e1183e1a1875a8c1712fc4c545958bc628322c7c48515cd15c62f986b08adb102408244b9881611b220dc49b0b09105e2bd8126873b154c264437b86723f22169c40b1e2611c2131c03501af15ec0838126806b15ec083837501ae1ae4131803505a628042bd8375020e098c47088e30e6e14542ab85810ef6217442f886110e620d4408887b0f2e1c743c987590eaa0cbc1bd42d3806a035c1ce87370af60dd408386b904c6145420b83510b1e0b4c45b44178e6e14543a989d311a6235c2ab85810ef640d442e885f10c221cc41a881110f60cbc3cb87930eb21d541bdc5b70c860a142f0866d0e0a0dea1cec0d7006a105c20d839d142e39842ca885c873b00d439b85150aae1604169885f10c20d6430d887b0e3a1d6414d839d1345106e1ae90f101ea15a439b851508360d643fd82d310ba24142c283ad090a283220dc9ab06ba43c407a87370a2a155c2c0877b10be2184408887b11961c743ac8793065e0b74175865d12fa259c13088ef20b5105e73587370a2a26fc1698359132d0b9631883f8806b15ec1ba810701ae1ae413180350f76280a01ac57b06ea041c06b86b904c614542b8856905ca24244838a2d0b02217443080a5108a21ec3058fdd1382036c20b80f5006a12e41d68a0f090a024c7c2856d13ea0eec25584d90742146c20d83f8875b12f42ba840b094210fc1d640358a2a1604430887b10be186c42e871b0069182e28a82e5145a160442e856901ae182c07a869d097a1c64197899504c2416c1ae838b0c1d1c663bc8719141e1ce62ba8bfa8e33121404987188c1f034438e85150b02218443d885f1022155c48389090f2619741978995043623bc426897b09b2183c4fa4719908a0294297852b1eed1a7651685150b02217c30d8569143244043ab460b8a2a43d42c044db875e136a172c7bb01ad00d617280350ea9178e205849d221d035e06b87530af61f0a2cac7fb135515760498f748483093c04883590d260902277c739138112e64db8e6b1431113e1cb855c882f39ac42b44098ad2152c223423f8ad203347ce8f1881bf141402e40d78a2a15ec06f80f50f120d7c84e8fd1063208fc2c0885d10c20294422887b01ae23f42ca838d0e3a1d744dd8f8304ea1a2c2ff8a09090a024c1e7c4090c1500d62ab851509723a8443684ef006a16ec2f183cf06b718541cd8109906e21da06bc515047e1604430887b10be204442e80a50aae037c1ba857b0e3a04241ad875d1366233c46686611ec61e4c04480870a5e1dfc3be80d71eaa265a1adc35b097a0d7c07a85670b6a1e2418c85770a9e196420b83950a2a1604430887b0e3a0e2c24d909d0e9a3e0c1c690c108b2223c22789671de2436c082444f849e0244687435b8a2a)) (q (ReplayFast.packedGroup 6 0x284a7a5c519216120862b48391072a2082172c3910726147c25782e49abf028408f475b8eb62472427c50d109d29ae82b8a6a936f26dc6af8f43853a26da241c12311e911f623e84830b0523f619289048907237c23984831f9a23f27a0c7891e7315cc2b180f50c153c763a28f1c9e4f1d0444f87b3204d3c8e0508a0a9e4315e407d860a9e3b15cc29090ce930306bc4c04f1b86aa402a57cc5450a7e142a551caf90d2a2a8a789c67b21d53c063a2874d0f9521e678288789de317643c14ee382363e4a770c0ef0e7125fe004897e933b259c031899c9da32e6c0ed85a904fd18de31b831a88a3121c2284ecd8a3a3962228c3470d22114404984ea9d8b40a47f9490784de241a0b5cec51bc636b40b58d8c9d8b3b146bd81731ad13b160b6817f1b4d23be01688ee9d7b006401180e7219d3ad601c80d2823b12947c7407b823a01ec758c98b01453a8637e87cc907b078473f47dd809a01aa032c83d0fba0192741c5730aee1f2a309c5e50c2518662d4872e8b2317542c8882c8213042430c406d879a01b2740c711050111463fa88c50fe2211c049869108a139ae6aa850a88a70ef424084529cc71a5c78d482f905e0df272bc30f1e811f963198e5682a31d040a8410d86b204322b7c60f0fca15ba72bc5230801385e22f86b29bc304dc09982d091df16ec47740038bce191c1188002900f201c6b4817d1b65201e09c81891b65184e0a988070c2534a66968bed07aa34a26e6cdcd07aa30626c9c26301d536262e4868085a715d42b482d29b071ad40ef86570a5935b646b8e550e22153a55dc33f06722aea521c08d1dd6072a51cc5a905050dee1bd8d6d14860cdc51c4d6d866a0cf451d4afb9da20232544c1f51ad92a1e2cb9054860b4344581872115f50ac65478a3d06962a22116c305045a0ac454345718a1619442b84d7f8dfa099a69dd09f021d18de07a830d1d39185e31c86370e8a185a425c84b055234ea6afc2a71b05356e14889b69aaf06a476644cd804a1f3c2664d3f8236028a626c03903622a120a0c1411e152fee2e1820720d92e9e34b80951e861e5a5cbc845106a3b84274879685df0bbc3a282d4971f165c2f78b278e5e1dda591c73f1ca92c8679585b282cb016c0b24b0f89823e9a586c0c501a52b963d58ba6930b26143d847038cf216ca095c70302552b8e3d586b295bb12fc26085430a8a426a56dc5cd076d0506160814095af01dc56ac64503992ae6574848115e52ade55b82a5054e0a346ab4ab7956e0a3c1548d88956f34f41488d449523004c005806a94d7410410481f318f1285635f90908007054c00181ca9427038c296854d023d282e077811e941310442384a05802a006c05049f1972e3c2a4f7c331042e3b124f5c5690816128475749cf836201aa4e5c07d03bd25fe00580a092d725fc4b549c986ce03ec42ac7890aee21524e2d02320ba038408f49b7936e362414c8e16936f0a14535498f908a20d4228475b906a211434b875b0f2d262e234846d078e02724c0c03b028d25fe0fb8205040632d24b5c96b03fe082463d496b9afe07f464249078bee3e8a436c37505d2397a3cfc65703b1180e2aa84910b05161625e84c10e5d14b63a687b088a3114c22884e91e9513b6242860310ba21b42c244eb821e043427584ed0a5a14bc22a8c4d0f3d23be1ea839a91970c1c35a48b7841e202a447c88f1d01212e6ad82a71a7d180e42280a50c0513863f8902f108e138422945858b061614292884a8ff7155c2c145298ff6217429448a780a63fe2445c7250a3a229a17bc38b05ed0e76286839c8eff1d247bf448b886a122a32cc6591b25165606e901487b342d422043af875e0f642ca83251459165640083510216155c2a9885d0a52165450b43d9875e035c1ec89f521ea1c62273c791185d0f66400810b0aae217438c89f2875f0ebc06b84e713aa035c3bf89cb07b239823c1c70b0e5d1dfe06b85e30efe273c4e489d30126155c7b689b48eff126c2428ada87b321744cc815586b205521ddc2570c1a02fc1ec808f077613a47b4847089cf035c1d789d501ae139c42e8835139e274c45d8998875f041c2bd81270f7e0eba273c7191389042e0768835014a1e0c08543af9116035c13183af116e139c42e8e611429139e05284e71f6e200455b44e795c62b943bd84e715210ebe3bf80d704c6178c1d780a510ba1c645868b0f211e2b521d7c77f0bc6098c4f8849704c6035c3bf84bd0942102c2ba8569075e15347e388cb01a2033c22286730f1e16c44e888ef011e1b642be48ef81da04341a88a2a9197153482d43af897a102c25085690e7203cc2208445075e19cc33e81dd1016410c4c8477f81ae098c46584850efe217405289d101da3e2451548cb95ba2c8c8478b208d1f15dc8884155814a055427345298126121434785850a521494270810d1ea6398a452c07d1e3d212e272884a82ab02440aa486d8a52160a425c093109611421e7c093090a1a3c2c1833310ba1ec405288450d160f3a42bc6a70ef9214e286829b053a3c8241dce571369208633e84469027418401e83b70bae1dda38cc49720bd1a3e24285830ff621722ffc6f70dd6110a2aec091104113be8528e5481af15a407a80d70f1215dc30582630af6041c09387b706be1eec84e83191446215c1c6885d09de282c205854f09fa) (ReplayFast.packedGroup 6 0x17242ba854f1e0e127c47685c713160f1400e8e848fa3046c1c183710202439469f83950a92104c208846321fe0c6c44d8287018e049c74a80d28f5f244c080838304d206a41338d3f06ca1e243d7821906361f4420584111b111f4608081030aea35b23d7c6a91226040c1c1826904ce046c8728d3f041a01f404e80570fa2188c48b84bd0a862b6c3d78468922f34fc1c1811b122d1f4608d807d013a015c1c1826703a208343c490ff1a7e244c08181010d5209a43e88543122f232c0934911835206cc2e5890b9ab626da465c05300ae161c48847d18aea1e2430584691506173431587af888e162425b46a992260404081838304d206a40d982671a7e15d408d8e8b08ca17a42e3890b052a1ebc354854f21fe2a0c2e485cb043201f44658f43136e0a345c642958d5e1f4414a490b82363a2c2e38d3f08ca244c0808103070609a40d481b304ce15d41b5836f11fa41f448587af043243242a785c9161d244e48989158a8e14d408249138706046c09385871225212e425829b05320a746a24913823643942b1890f013a014c02b83831a7e15d428590f311f924462ba87a90a15243e009801d003e3b6a486c58908d1242e28387ab08d124262b1812691db0e0c476846892030f347d248fd9cde0daa47bc11b0706049a023c6470462011a47ac7450e820dc2478c647046201dc023c0471d92072a476c49f024d0c2e186830a850f1d2414348e7a19a32ba472c0fb1f69237e048903891b3048c04e48d187aa3152462c1210139222e2db85e104663d1430a47978dd24022158c37b056103de1278796806f00dc07b484f80fa3b8a412c555109d1ab626186ac8c33007c30c4671841e19c22e3c3950b8d14a60728528904736a401a465f8106197a3fac56511151a3e354868e8fb3195480d4797812a43a23bfc9e911e11d6e04a87d88b6b03fc2da46ad89fe431a30cc01d1f65171e41280348b4b0ba487d452980ce3162137cfe302ce016413744db8f161dfa1b9c5690ace0a221b6c07715f503de2e380f7025106361b6812106e505e66c7817d1acd05d62b284da82e705cc0ba8e71031a062c609417582e6303c6d2818f1b5d05ce0b9817902ea05dc61e417982e6308c0be8de482e705cc0bd8179185513b62cc8618890740c450d849313f50f3e248848d13d90e462e1907085cb322c65b823b18bd05361e683ca814f296c52a871b14b100d6172814d014e049401a88f485cb3dd40a68107014e1d4c47385af003e167400c8391079e24f449c8f391e961e2439389370e3603ac04f893501261f142568d3305ca120449943cf87220f3c1958942879f0e440a680a701d63dd405387531e9603d4008802301a6416c4724391814e098c0a6cf6511ea232409088c911fa236405387530af605343e3433f8d2e0d143ce414d8f123c842b38f710b5e029c3a9859d0e4e15ec47383910726053427c8509113e1f3437286df07f2237a0a6c36701f6007c00c8d5e814f029c24188c8814f053405388dc829b04941e740a7814e053448440a7920a1dec1a383cf1202029c78e80d511ce024c08787f5118a1e6c3de8920814f029c468414d879e1ed448040a7867e036c47380a7029a249c492882311861fcc049810e829b23f448d8f41079d029e00c85a502ce007c24180a7067e0dd448083cf0a4215cc47385ab012e05341b581df19ee33fc1188d270d6e1d0475e414d91ce025c19f8375079e3d0400c85a502ce007c24180a7079e239c2d586b706e23dbc6938cf7181a089c118814d1e7225146858cff122e097c74443cf879e23d2241c3cf090513864c789b488fb06340c38bfe879f23dc48088e708fa0f3c24285ab0b5e16942ce84ed12261ecc4a384e1124513b627685290f662452294c7b3124e1efc242893f068614a2276c48509da14a427083470f7e2472276c77b090a243c2128697121510962aa840720b22e5c3cb885d09c615fa1e7c6ad0af612cc00c801f013e239c24288fd0b561674340875b11da1d043c48f691a5e109448889410aaa0f3a212c485121a14a42768333084924364878661122523b62bd87c88d5b15ec2598019003e027c47385ab0b4a1edc35688ed0126243c4888915089a244a476c4851ad634c23adc59d0b561a044958931121a24b404986611a5d11f648088f7120a15ec47e839100220e4c00c847d09661d6c79989290a460fec1fc863300d51d6e090875b08fa239c49a893b089a3c9c49f475b88fa15ec1ba8f270f9111f609088e70f66155c242858310ba11f449a893f0ef61d6a23ec8e711fa23642ab87b311da11f27bbc52307fd138604b869706b21384275444d8aaa11323f6c7ed0ff5248634b89209ed3024c7b448f79202239c2428f751ee2242447b80110046034c46948f78ad20e4428e8875120a1c542ab877b0b06217c40887930cba23da490c69112413cce2bd88e7090a0f3425a88fd125a239c00f8019123602848138f329eeb23f446c410d812e04327b9c565215111f6482847d11a2242442e883510453dc63c48577072a12fc07a8fae9edf1a5c1aa8d2691db007c00c80a11d4d237e1c888e511be241447684750e3639161cc8e449edb36f40fb8d6e9ed302544854f65824623227b1c25906f93d4e28d902085cb0e4400883930032147c17284af1ea53d560718a0a9ea701ac1fd4a1386d2))) (q (q (ReplayFast.packedGroup 6 0x245c6a548f991f2245e14d82851a91244e4898b5d03e22e7a489c1e503fa2d620f1c1e303ca07fc0fe8ca2899f16c43a4802504ee1c4a0f7c5a30e9e43720e3c1c703dd088e7628874840f192436b822283df133c0f78207151107be63d81ef192d09f63a282d883bb09f413d85a900360772487c245017602bc470490981ea0c623f6c49b0fd9228e24d86d490b31e1438387b08e03168c380440382aa1a4c44686d086af0c4c2018318831728c41ab8a66830b159428e8874830306040c2818b1af906066f281811b1d1d6604a8e628e3f217430144cf838e434a1bdcabb148e0cd4526435383b63ee40ec80ff0a9d0d2638f88591146133a158c37b05621d641a4835314951d663ac8a4491ef07642da81da91eb3cd408f48e9890229ea472c36711c922fe35d909091531704019839a914b1aec7a3485780fa0282427c6e70f6120ae2de81891ca520a63238231039505be03b816f03da011a40cc28708d11f9628e83b68fab147428547af857a142a3cdcfbd1fd6143450e477990963cc4485463f82b60b62137c5f704dd178e28c88a88b8f254419b894c8a2f015480c44bf84aa29c21ecc3d90d0912ee48382d886af29cc1ab8a2e88c70bf474c418388c6060c0c08b4888c72ccc0c78b9085d31b6c83241fb83f62e741748b8316ae245423180b5166d051e0d6814683f70ba45c184c1098612fc0d28ba303f60a041428ba083f712ec59b8b570a8e15140fd8318897f151c2a284c1098612fc28b828104fe0acc18c451797420ba45c1828f05222dfc8768ba4897f2e8c25f829d174912fe1748b830a8e14d4876810489770ba45c1891508c700ec5404413807a440a1c1c3cd00e10a1e2f4828685770aec53a42e9854e0ba2184c7711ec10ba65d2829917461dac25e872a850f130425f85c91f5508be36e82018c921ac20fdc0a9016a2db403d8b9c83f31b9c3d587c483d313c447441e78aca11120f1c1e3041207cc64b41e3996a07c46e041c7838e07e410081e71ae5071e0e38c8503c6328a0e3c1e903f631e203dcd3f0706046c484807b077e08bc2f1849d22261b9c0e387ab0f8a1f941b790f31fe23e4a117cd3f00f60efc484822f023643942ba8383024e128c871858707f2206402589cf150a069c37387ab02260dbc879884f21f2219425e8f0680f70ba44848d3f07060c2414387c70f9a1e943d5840b0dfa01ec42b42879a7e102c4848383093e0a1c3e286f308890a1e3d5807b050d0c2669f840b121208bc1c1811b11ea23dc24f85870f6a1ef41b7837104d2234c178844121461dda174c9090706046c174837106d603d409382879a7e1e943e887ab023616242348543050d0ba648b88f706120d941c187c5122e23dc18485870b12046c1c184630e2a1cac25e85c705d2254c6c989d885d31b9c1b289090236228487283831a7e0914199841305d20df4414882b106a21ec79b88bf09762592209c0f50aea0914199852f0ef21f442a7909d0f5e104c18d889b062a142c12f87330b4a18fc27285170faa25522e3c8a513c5118e47b86e70de61e6c48b85870b122424117811b21ca34fc2ba83830b8e0ecc1da84bd0b3e118c1858a6b043217764c1832b1325118e25e811b21ca228469f85750826118c44d87af0a160afc48545c789b622842e390e50aea21d42ee80d3121e150c209841108c6027400b80531ccd243e872890f13151e6e48b88f70612161c2c48909023643941c18d3f1dd21e6c37389130a921e2c4c58735121e21d47f8491391ee34fc1c1811b21ca171c48489170b0e0c243cd86e71dd204c42c480f5114215d43e884690a86104c44d850b0e921cd443a80d321e51e6e1b287c48613046c8728f570b0e162407a8365114208bc1c18d3f048a0ccc04787bd11ea09a41788e770eee0c2406a8507058e226c03e807f063611a43bc868b123a244c490879b13cd248646088c311261fcc0878a511e1e295a48ec32b1227258c69d8a2c86130e0c134826701ea0d944848d3f0aea0c243e889130a161614465c5970b321aba184c11b114234fc186830915f20b5c1e2819311963a12489cd3f02361f4448987af05ad246e5df83d51785245e08d838306de245c3d2811b21ca34fc2ba8383097a049c77f8101050e199a48bc12702360e0c1b787ab1212171c8728d3f0b12034c48781050a96262a489c0551e3e044c03f87d108d1242608d83831211244624b849b1611199e25e8666921b046c09348a18032007c04e450f8a1e2282452c32b1451213e1c1826702360864452884e90333e3c40c84131f25213e1c1826904ce08bc10c884f037d23b6249849b160d232e2e882188fa315d427d84630a9d1ebe2ba88f30a8611a2356c1bf04d11076662841d19911aa62b48444845f1be4117460b956e212c15982f4883b107466145c7802a006c04e42879196104c04e422f870609a40d481b304ce08bc69f85750236244c08181010d520a1c1b585c704321724305854308163c1a305c36f0202040c093860b09f62432305c5750f4a153a2e3c101020615d403e81df0cb2195c356854e850f244c0808103070609a40d98267045e046c69f85750f5e0dc42e3813500fa0c3418381d1013a182c02982d712220a1a2e3c11b07061ebc354891304d206a413390e51a7e08642e487d1024e04040818a81070609a40d482670432) (ReplayFast.packedGroup 6 0x3e5c52a82d49bf709fc4854de7a1e2085c10d81cf03a204f42d9889b0c7d379620d8a26899b43c42664dc592a225344b28f5112bd0eee03183ba955725944a78f1b12991046789841115552e5e12b8b969b830d8c8784db18a263c6a270c09509c1163e24b858e972f093c5344b6d8d76380259bc6590a9d2aae09f85b281bb43c407d80dd1aaa0d5e0e7835689c3121434b84e0953f3b441ab42158cf6085253ec48514f921b635c8a9e8b2b0e542ca478d872a405a171c86d05c5178e2db8b9682b303940ac44118f1a1042288c4fd15550bbe00e8b3682830bbc0a0426f9fc609ba1a4c51106910db60fa836c8b5f1d0c5b644bb8aaa12ea267c5af099d157e2af85e2976306745d84daf849e228a1a8c9ab111e28b219dc33b06a136a619a8337132d353e6a78df7098e38326d2c1351f9603e26c9c4bd0a3a29ea587c569161d29161b48f5490873a9c52240bd8116199405e88430851363e0288e909ae735cc5144a89868e2a226c0c04d00a23a52171c2e31cbd2a8e5d58b39016e2d6a54fca9f15450d461a889529afb02a4662450f8e42143c4fa47af8b42168c3c742bf857e1eba6b9ca0101d6258a6b5c40f1315357e05c8c229ab737ec2118cb89a9702cc05c8bc49a9302dc62f4d458af62c9659289529a7f30ec5e780ad17d10596283816495cf02a46404489891234c405b8c6c891302c40548cdc88ef11dc64f80b118b911de05480b71a010b0e324845f1ed50b0616082c288eb2bb423a848908ee2b9a69dcb0d0a1509ee064827a9a4f00ec1514aa58ad244321cac393072a2a92574c5691d6d11d6574847515e528de08280ef024d06660cc85cf00b7016c84b46178e0e1cd202dc5ef146e016c30b4cff83c2076a06fc50901bd04261ea810911dd12de1e684b6915701344554cc9807621320a9c00102a5329e28e85231dc90dfe29c837e992f14e47af4c8b8a763e2a30bc0590c2d23b624c88ec991315a408286190a8e0c52642c5db00860a8c12f8eec8d4f3b5c1c445a58b4a1a9c4f14a4191be29023eac4bd0fa931e632a8f6a83b307840ec4c598c32234c0ef4c138af239aa606cd55023d1ade2f886b685070c44388828297ff226c16b4297813e0a5c029809e80073aec0014bc3879a0ed20a7c1ed029d232e32486dd041a07241a9878911961a0a30ac3cd0c292efe32281f502552e960a78ba39ffe41b25d0c5690e71053e018814e973f015442b4b9da09640b2161c2c30a1524462488910972f1aec8434afb841601f418a439b80662bec1cd480b83c2202a342c1e10d092e3e09180a2971b0f342584b1f88be3a3255ac65713951a4655a86930d212ad658f869515692e0e4eb806312d92dfe4aa806312912676048899c8eab1d54529809514792c964ec80eb13c52c0632786590cd6077a2c9c6590b252bd64fd895d01d62872309c6c90b6e184a2c5c59b0b152bbe32b878e84cf07841334abd8de63acc7fd46918d222a9a1aac3551e2119a61ac810d0d2e3efa331c6690cc619945784669960219a45774a9f953e1a4c3488a98953f2a7c57a488b9d0a222a49ac4bd157918fe3a7863e91eb15e447a4625a1aa189434f87b0924b2c9452448fb827e086a45fc39711f522a62c48cc491173f5c18c442588ee1092415c6bb111515f6492857c8d4f0dd449a43898b6e22fa184c389061100ae015882a8d47108c45446198026186234fc6a30d3e1a9c01a85b296db168c5c7480780be201a452c5e111492d660ad82d096af275419c8964966f03fc2078a82964b0cf452046a189aa42ca229c69708a5104635081d108212c862ba874f22112c5e22e850a961f1ce477a4b098742110a583c491107512fe12584be95b728147324abd8bee12f43fa856515773a145904aab8e8621ac7428f2a897711dc555900682831d1428e84bd02820b520abc7450a3a12f4178815709752abe25e90d91e0d050616d82f102812aae7bc8582954b11ac01a498f8cc2263a546c67720a1262e2b0898a95130d1419d8a3a8e7f1d0c39f8f1294cf299c55e83371519299e19e8a669503151c08f4a7b8a1605962fb816494e73c3436a4a71906a3d3a533c3351529295e7ed850a86830d141a0899694ab039444d87cf1e99294633f8ea4949b158424f8eaa948f1d343c48365109d2916732827e94631d341b490a693d3227c1b385091e790b7e16f89be936f0b7c4dc46b18b461ac24dac09520cd1ac62d486b0931f123c368498b895a3aba32dc5890dfd114e04a84528823104432d4403849e100a47fc98b11fe2c5c3498aa493172abc59248ff8d2e1a4455545a78b4e16b435844e58a92152c18b441b893623fa085c10b10ba106c27284e31d5125de29c8549088120e641c87fa8e0719cc38149478b9e17643bb49458caa17cc35b488f8936223a4a1c7410f6125060b88c0e927f086c10990d91e490b3e32f830a859b0b341678906927b0d6404b8e629277310c0be8db0927325b416f8968926f108420e49358b4a0b9c4bb49338b4a397a498c93103ee4122498cd8103fa3222493cf6d03d6249a496c4f509ee17ea495cdbf03e232ca494ccaf03e236ea493cf6d03ca35ea492c393072a11a401a4923924632ac0ff8cc8924708240fe8de69243195435b455988d23ca47dc846a8a1f1564287491d86b2288248bcdc503fa079465348f991f2)) (q (ReplayFast.packedGroup 6 0xa6414d82851a7901760af805c82ab02445b340db98620a3460140d78522375a06ac91101ad029609280a50242258c06d87bf01a9036e052812112ba02940aa80db0242257c4b28957129a1a4c1a8888d112e20d44398f4f09c640b206dc0db0242257c4b2894d0d26093c3bd849b119215a42ab838b0ff6138442e886110d2218c4ac8835107e1fac449840b0e2e37147a786d112aa0d7446984e30cba0eec22389492146097413941558f6e0356052817302422582052c0d5014a287a0a5c35d1211035e4768b0b091a2c5206ac0a50a6205543ca80db01ae1d14052812107160d743df8a1b115e269445d869301220d5c46088c3102a1fcc121814b01aa0b620aac0a501ae1edc51040d7814a05cc50e40a5814a05543ca80d7075e0984400824c84c31554500424d95b21c7c54940d781ae26ac38f8a0082ab05cc05280f794521edc51640a5849a02942ab80f702aa20041d789990e3e271a0aac7bf0fb61fb451340f781b609343a2838b0f7e03dc3bd80d701ea155c81887fb10ba217c0aa8811133e269c330844d0f26238c4d087150e4215d44d185670a3a43dc55790bb0eee034431a8e2c81ef036c126838b0f7e035c3a280a50aae0984122825d12f640c451380f7135a280c3fd866110be21a44318495108220443f5889313ea26246d78523077e017c2fe8777089e0ffa130c0a501b604841ae824d07161efc45080d701ea1d148188a2701ee26b450187fb0aea198442f886910c6186c3f58893131236bc02f85fd04c228642b3851d21ee24fc557877701a2251c151872311f50986390850f073a148c45f424d814a05cc09083af145626a438f89fe814b1edc0b980db0f76288c24d87fb10ba218c0528893049a27447db89a8849b035c21589a913fe1a2c1af417382e6287c0b981211ccd05ce090824d02e61d4c57a424d84c609340908c10849b0d84126826101b6048413185150b02217c430887b06ba20442ab8753071628ac464877b0e3a0bac3c989490cba23ec16a8fd8849b04840b9836104c614542c0886311261d4c1ba824d1456255c1a8894c86c305cc3a9812115ea04841318c110a2a1604431889304c6036c3dd817302420dd4215868b13fa255c4a6835f849e263a0b9c35f024205cc4ae427389b623ea0b9c27302e60d7c3a98a210ef61f0c33e89eb1612281c4d289ed077a120449e427386be04844ae817306be1d4c3cd8a1114421dec13988bd0c0105ce06d817309060d7c298417386be04844ae80db06be05cc3a9879b139a28443c082730fde39c2139c71b0ab615a430d8811085905ce1c583611bc242e4469842b1ee20e3413a827301a600e401f821b14a217d42f481b902e625d21afc5150b022174422883509920d7c27785290cfa27ac58482630ea60484229452984c604846e244ef86be132428a858110ba2114131875301b604841c5835d11a6378427782610cfa27ac410821b042e028c0e790db0a52114e515895512b2114c4a6452989b214a487644ef8ea61f0a264c0db02420d7c24183251cd5120e25e87bb06c215dc1c580f521721e245838e3711a610ac7b881d101a22c3c2cb842e86bf098c09084830a2a160442f861b11a603341af4483864a120a216c42d0ead120e131812112a110b62648793019a0e5c32e856c86bf1d5c4ad40db824a036a07bca03144e26b407b8a0e81b7048406d4351849e1a4c4c740db86a2036c1af8ac714920ebc5608a8b1595036e1a889b906a2036c21687bf1376253c4cb849b0ef620e4437442d86a20d7c4e0435186a2287c090842d0ef60d444d2855d12b910b61a8835f14410d46090842d06a2258a216c35106be036c3df85570242223a1a8c10706be0d442168a3086a30d7c06d80d7090628042aa87bf06a1120e06b835f01b6155c3df8483107637944d6442d864a26ba1afc7b701b7048406d835f09de0d7c06d8a29085a0c944e8442d8aae10b2277cac51fda2ca4595877b0e7a2992216c96101ae205a20dc9bd20b50d7e06d8a1d01b628a43dd85570835036e090842d13720d7c2168ac9143e036c4ae442d956214541af885b155629541afc42d15ea398c07a90b90f760d7c277442d885a2ac6131894e885b098c216896294cb299479f8ab090b7216c4b149bd8cfa322a20dc9bd1446106c4b044ef91ae1e242b488d30e7213ba49dc93b1c692a2e38f8a8a964f168c3108743164d164e2c981de9d23242c039884a9d1713942204e7781fe222e74287cf004a0c5c13c888a9bcf40640e048fb91f6379a16ac2d509b539c67db89a49cdf39bc28383c701f139be73c84710a963032584c4ab161128c651689d31e12258a475ce6f14610bae17588ea9cdf10ac83a8ea686a30d44512488f92ca223c4a640d581aa3eea583c35f0f12397a52fc5550aa627e2126c24d14bd08562cc813f0429275685d8ff6935f14c41d7855713aa26bc58389c69cd7098c4a84e6784c6258a731c9cd064a287a53ac54b0a76110248ec0c904fd0d5e48e895c844b10e410d4163a186142a07fc0ff00360d5a0b0c16302c2168c1124a2b92ca098c515485b90b628a238fc1550e3d27f612689fc911f257c447894e93e329d44f84e5f803e004c005801b0999205e51589bd160e27fa06dca2101b6205a52ac42d10b5106e20d89a89143228441142d5a1e204fc09e889d0c2e) (ReplayFast.packedGroup 6 0x208e0f08ff490430784760481783c22b420a2c1e1028920560f08eb884d70784135481183c23bea403c1e11d1119de33b83ac842308441d6413d827a0eb2400c1e11dd9083e10783ac8417082c1d6420d841a0eb20e8c1d10759074e0e983ac84cb078413241d783c2075a33ac6750759097e12f83ac8cfb19f41d6468783c21a1a10dc21b075919fe33f83ac827f04fc1d6467b8cf60eb2109c21307591a0e0f08682862b078418a41cf839e0eb2279c869106213ca3f7c7170eed1fb60fd81e503d62e123edc4c7051e351c0f88c728f9f0a3c63844c7898e32a40f28c98898f07f40f88db686c30d840fe81ff19ae33842638c7486bf0d7c48b43619a9e0824473435f86be0d844734003825e000a227c65509b10b6631b82d88023004422747bb8022222a3dbc0111cdd104600884108f37004481544cd802213323c9c0111b491e060088ae88eff00445ff477b8022304a3acc01118191d5e00889348c4b0044312473f80222aea177c01105dd1c7e008873e8e370044528451180221442381c0110e051c5e008886a8dc7004478946cd80223552347c0110d1d1ab60088a82885f004421746398022436a31bc011113518d60088f7c8c3700443e745df80223e9a2d9c0111cb516b600889188b57004476d45a9802239f22adc0111d0903e600880f889c7004474344d9802216ca012c01100490a562cf90528317156c102820919010546284818b1d22138c44f884b1216395406a8151052a136407d878b0b461cec28184ff161d138e74880d502a20a540c587c909b3142427c86d90dd6227c84642959096037400481231ff1062e42580dd00123fe20a8c84b01ba242c72a800b01aa02941d68abd0b150356748884b0432242c187850301aa35b4081884a81ab242c748884b01ba0864183830f001239543c585a30a12140c27f818b075a029410d8ff9024613643d8884f04d22c3c3e6829502a2035430088671c61136642580dd00123fe4091818b075a086c05284f90a122d2a14ac7b108b242920c5ce9110960374485800904320c1c005850903c2062c7ca896b0a1213e47fc812102462d2a06ec0dd1d22212c4858e550f16140c06380d301ea199c2d48fb90431062e72e821881bb00442d485271d22212c4858e550f16168c2cd8509014a086410d83071cee037402c804d052a097c42782e10df2138c0c585ad20890a560088e911096242c72a878b0a06031c06980f50cce13e481082950862159c27f873909b2149c2cd85a30b5208641838e77009a16ac2ef877f0c030a6414e8da08bbf1dfc1dac5df1afa347214ac0110a4e212c4858e550b36168c74885a90f16140c06380d301ea199c10c83071cee013402c821b014a13e481083b50cbe0a5431a84a50d590a5600885a91096242c72a859b1d221e2c28180c701a603d433382190cbe13e481083b50a4e168c1838e77009a037410d8567014a16ac28384011cea1b8c14a81270f6a138c6a2832b1d1e2492170c93905c20b9c4d845a98022149c748884b1216031c72a878b01a6159c2d5850301ea199c27c90210b52168c2cd850709fe13547d286870e761bcc10983070cbe39dc75684a5009a1b5c20045dd802215a417745b1879a18e22d6c93b054e359c0be8c028b57004428184ff00a61f3c74d802486770cec8778a5c89c7138c14e82991b310b5e2fb82d68b3b00442858c13022e39ea2c0c5d10f0515b639588b08abb1d043e644df8aca3dcc80e84de845f17d4117416582ca10022adcd9d0406336a23dc55d0ab611ec2428b148abb121c249849b1621156e58d8491162514c63a68133026e0da407182da8a531e2487f45278a4e071e0e388da8a4f0cac4814525956e143e3b587c6870304d40988d510701071e05283ad026a04dc0e38313065e0c8c49743819ff60eb20e3c0a5075a16c42d681350262167c09b8385038e1a0c3df8381203a242a1caceb90f3e143c0eb43938b2e409210bc011026a3f2a0edc2031ae100d65ce898e803f30b41ea8df68023004446e832b120900661e88c4880230e3405285ab003e00640ed80a5075a00442ce8eed038d006605280350b560e4c00f859d00321a1c3418fc1118a0e520f1c1e3042e0eb2277c7211049128652f8582872b00d441184a10729086610c8a6b07590d1e2778a3b152a0d1c54744ef89de0d0c56944ef949e0d1452543ad93260eb41958982875b048427783ad04c6252a287c6671fe10eb61d68990875f1e2407a85770c6e3f421d6c3af075a1edc4c143ad875a13ba1d7c9950a1e252c2778795075e261c38f897c875b15ec1d6450f82421772279c85306f913be2ee81251319138e6c582a71c49138638a879114e513262ab88b8892b20dc241ce6909d511d6242834509c2149c292875909d22e9a212c245084a10b2229c3df07de142a227c1351fad11362268dfd1c0a1af4703444d889a1b1c3608e0a889b2db46ff442d9c8e1b143658e50884b1b0c3668e4c877b0ef405580b319890ef668e80b918c505264038db30292301a1ddc58f08e90dd61ba8c5b041233ba1bac205040631aa1b0c1e518e2131c64e435f83fa07c46a384c71b750d5e206844485d71dec21242d580fa3ee4744854e84e70c3c27942239cfe088a130c4e314e1008e0068023018e2ffa12eca8d043509364ce8b7e8487188445a41739aa6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c29a844082970e341c5814b014a193c34385d511be174414e893082970e3435b8591014a208c7f0814b098e09ac3e780a5071a164435b88231fc2052c0fe87da84d702940f2838d0d6e164405288231fc224420a5c0a504d6052c408491187160e1c484826b11f107b637886eb0db207c40fe80331b7a36fc0f68dc28b2302941c6824d071a029448b86b70b223dec1af89f901161fbe052838b053a1fba483c1fd125123be4778ca48cd719ac65048ef83ca32da470cb5b03ee2d4a46fc8df040607f46bb48df995607dc63e48c3840635ea45ec84b018e242a0f6c41f03d911f60c8847c82ab0e3435b409582aa28fc04a8a60916f341c68186c11a0101966cb820319a500b61ea88ef005a019245ac88b06b6244244ac8ab00d5205e66d81f11ba5200e4018ca104123752401c1f303e2337a0edc1db03e207ac64147f391160c2c30947ef99360794655466b83ca32ca309c88b0f3e19ac0eb41db83b63282253ceb1094e028a1adc8b9001622da0bbc1770c2507b6360835a839707b40e547c183da2e923dcc5270fdd008e00d802284e70c44139421584be085205ec25301790e164f786b683f30e140fc479d88e625423abc0b111c114c629888168e6f1c444c8444f826a113a35bcffb042519e609b870b09b1194e09987568c33149c44a4511a1122c3a05ec493017914062808510892b025c34b8494843725ac10d41138226084a30ac3711ecd13ae09187bd00e215ec1958d72895b1b640f14483800a0cfe6af8bce80e3048c03842cd9ff6044e379821880e301c4256840b0ac23aac45a84410de61b64089883d1ff5044e2b084ad0ae6044a038c2cd00e2120c19f87c11541120e3dc87c116090cfe1668071047a1ef40928a5b16062bdc39b83590d2e120c3ce42cd8f7a1ee40388a2d145208f450689ab0e6e0d1434b833f11861fcc2758962847b08f452040718f82028c3dc87bd095a15cc038832f0cfa22f420d825f056a161c45a821b0702243c2a1840d035e065c0d5865b077a1adc17188ab00460092126c1e3107e3fea11ec8df14c505f6329823d1299059633e8442828b111440a8a6a80e3161c25681450cfa110c13884ad028a106c33e8443008222d420688bd111e048c09287bd08321ae410d82190df21b9c09a80a303be01c40b282fb02fa169430c8d3f049a38ac68f80ad198d09362f281710b7a00ac3ff824d104e1852126c17112de09341eb8d1c82cb150c2b98f0b02ca0b3431b84e50596241a0bec67910062f7c6788ceb07ae05f2401c803178e02b4603480381622b9a33ccc0919da02c46cd417d99ca33bc5ef817d114901c60a2867d095a106c221804100e243145848ede8c33323467a80ad1b5905162568561028a200c2568561028a186408081250f7a1bcc33c80710b4a0bec4ae8329170519e63798ffb0dd612b44c98679152222e233cc4350de63fec1c086eb0ce619e42b084ad0ae6100427d83c109aa1ab43cf499387fa0fe402890c4900711144458a6a8c33186408280f519161bcc1d64145828a200a4c8c31115dd26364c689e5063e274a4c6c32d064e270a4c5c98b170a07fc5ca498b83ee08145d9498795e2123457541139116156423684fb078e044c16a498388d211bc08d84e4877b0ef46558d09015a378a4b2c04b042d243e05d8005121e25924bec88b062a13ec2ac496591c22f924b0c13f04350ad609e821a81770ad405d495f9e7604124aecc0303ee308a4adccdb03fe32c2433c07d10ce20da30dc61b0635243e4a8890f000925665968b2f0a9d255659d8b390a9d25464878d4a889f17a4227494f85ba242a4a5c04b1b1d2526071827a80df0f34037417f82fe30aa3f0c5270e3e1f8247dc0150012134c06948e1816602b45e542b5816223ea05dc8e1017635220b0c2b502c124e60c08939031235da3f0c707203916363878f30839700c403b814f0fc21f7c7618ebb1ca616340e5494791621c6a49fc43b1cd924f62fd871a92771d3416d4939831e060249ac67d072924be24289f6924b12442498a1a82eb12f428e81750ef5204e78285d30d0d15762ae8f9488a7175c409858508a524662cb8b26922320f4223417581a205d2482c6d718f1240e1b387a5166d23ee48788e1015232c2226c5d50d0510b62ea87d2884b113421286c9085923de38b87d491db1bfc31787c691cf17ec26c48038186110a1adc5bb07a217841ad439d90060e72471c51d155d237646d8a24872b28941ca88db865e02921caca25065627820f0c1e107291f4e0f087d2852b078414a43af83c20eba16ac1e105a90eb60f0900084e70784139401180220eb212ec25d0759088e0f082228f771eec1d64215842a0eb220dc41b075923267fe83ac882310441d64225844a0eb207fc0ff0759231672f83ac899b13341d640a5814a0eb2460c1e1153d22fe0f08a86917b35ac1d648bb83c232222c5c1e10b151c7e38f83ac8e371c6c1d648b983c23aca45ac98b075915660f0855886a707841a941dd83c20772457c1e111ed0f660f083d890f3078443c46e38dc60eb22c8c1e10b2122860f08d56913707846bf479f83c21e7a447c9eb0759222e0f08fb890df07847f9486b83c23cb2433c1e117351a7634e83ac90b7078474e483f83c240ea0e4c1e1039120ee0f0903c9073078479440c383c2030a41bc1e11e5d) (ReplayFast.packedGroup 6 0xebc272829b01fa034a14dc103088e208c1118f53217613d43e183cf123e1b94258886708e109ce01f80c701a609cc111415581ea20f408289990ad2159c778836113f2022c14d829d18ed052e052814b107e416a061c1e301860e1c18940f7814a03dc197832315c103de46d80f682170e2c1c680a502aa07744b540f78242258c4e98263145203dc3df810b11b9113622686710c96193448984c70a9d25364838c2c923f247c104895a923f37fc0fe8cda83bb05cc0ee890a919b21ac35948c19b9a3742348c691143501761e4805c9177103c809486b8816233241dc0f30e0920de41b8d41051e361241bc2a5163120861e4850b00b217ea402c6e715c51fb6152829b1b191e7e199831305610abe2de8171055d1026204905a82a71794761880502a63bf2343ca7d14fd16662d687c68b2b012c42b81e28afb1e2455a44a786ce1d6224ac1df0b66227a236c7ab024a1f121ddc0311df90c463748e1684d30e3437c8268861f06d416ac38d04d109f60b481f7871a3a5a0f4c3cd214507862e5867883bb208c35b864f10d61bc42e88687108e2e1c2b4888b1042216c140870909ae25c20ecc49503ee07f464041d79af60a346ed41d589821fb409a864f09b1061e29384d8828b13f40c3411d8f7e2532032c9e10432086c44580650dce1bf4091811d06ea11b42758754823b222c03e8839094d019610c89e1023a051403281d51076075c41b879f01021f1c4c289a283ab05140ee82190436222c4f08b55023a0754188830f0f8e213c27e81030a9d07567e887c6828b08644f0811d028a075c18381d4828b07745aa8219028a02040f04145828a086c4f0811d148e1f1a0a2c01b043207a40a2821903b2278408e81d58f8e239409341458432006c0f4890b13c2166432b865503aa0864040821b11162d5433386fd028a086c37e89bd04ca06cc005828907fa086c10c807d0036002c09a86fd133a15f413e41e9860e28e40ec41dd84322adc42581e9060e0acc0ee41e9823a278410c821b16aa1f1c45d8fe1109e141442589bd04ca06cc44586fd133a15644b783ba823b1ef410d89fd03162d5410c87b30f7e1b9c37c826503d226f4178811d156e230c41085950a72151416a80b106e9208629d854701ea184a2cac18b118608645aa810310b602dc4a8411d91161cdc41088d703ba03d4333854f0ad2049c2ca8adb023a0ca419789868b2b07744108265026a09fc460859b0026002c03e82890f26165448f83bb86520eea0f4c21911162d54425890b0e6e04040818d6d03d222ca4fec473133a086a4facd5b1c1927066218deb016a33324a0c0b501562fd20bdc51d01a505e60bd8178927324e44e04179a09e05e44a08c0282f306240bc49ef987e30e42118bce93db0f3474949eb8356349a276c00b09d9267e2b488b492df13dc7c8495786520cbc57e48078ba224aa07ec01b1116184c40380fd0a9d13b62768cfe9257193c3414817902e08240f98c9e85570aac5fc43cb8796142a155cc050556312a00cc019188e38ec1ea8e3e8033006462283d71c7900661e98018922f07f45ec490783fe08245e547ef83e636f2381c96f03e233f2335cdbd03e232c21aec66b03fa24aa140c569088107b637586d9210a1c0a061c0a502aa052c4ab883d018605a4140858b06b60e3405289170fde07b4483428182aa0294405800d107e0a0413f835d133e0d6c052495790461c2c120883d09bd0f3e1e7895682ab055405289ed014a2784327814b0ad20e344f549ed86221e7a4f5cb87108e0d4a4f0c38d043524de01d880a847f147411f48e78aea2c5a0e9c7230e4a18e40e984d88d6b077c35a90028b8f171c4a9441f883a107c49b8e28869f305c0fa8bd286830d3c1a08a66830f13ec26088e682f7413c0c3817a93a312cc48749cd8a0e13fc8738470938f336c66c86bb19b9270661e9073180526f60d88264937726ec36386c11b4526ee6ce86bb1b3d26e63b3872a890702d4241473f81ea15a439f495795ea27fc13189568797015c7f3845d079526b64d68270935f1c2c76942c7858e09ea4d6c6331dc926a601985c108463b62150c38d0541269e24f87b520fd0d3e4cd89c3069e279a0f7c74f0bf6141c0f742db8c6e0b6a3c7c64b0f1d269629387230e4a23dc1e484d893470ccc29682b08427084c580821a934326846cc82911b092686153828d1c35230e4618c0b05223002461c28d054e30d206bc29d01ad1f9e3f3854e892b230c658435986b212524cfcfe11211267637e86f30315081605880ad17b208145e342f585ea265a0a2c569028926667f08eee932f22f46fd431f889205ca13ec27d063e0cb456f848515c126565e781f1182901960328209040a31fa2c7c49101821fa4431860284fb163c55c419185ba0b842d280e304f905ee0bd819117f9210e08f88431291264e17e807293230e3444d437b93220dec52c834b157d26461bd8ace92df317c0f28c5c92bb25745c082a517112576147828d16f925465a9828d16bd25364a688e1865623824a6c9e5064a270a470c31d13a5211e47081fd04062e1222ac84708a924c66de83031bb524a6038839492232edc5a880b516d5237e46f8b6503fe2d6a46fc1fd04122eca408c08500491f6e25e84c31e291f3e25e84c31e2a24522c8c8a10352029413444c783f607c40f28b5a84d7)) (q (ReplayFast.packedGroup 6 0x333c0548c46805700ac0548d2519d233dc69182af072100ae63f8c8f19a200ac157d00f055d0b4651d82d1015e02d463242d197a202ac5f5422d85a236b46e48e13045a388a478cc071b5a372471788f119891fb636586bd1bd115062a081048cd715dc3a5850a85731fb415c82991a850ae63f68d58856f366c1538e4a83fb0ae415b40dd9216037452b41e58cd607f40f28c9e87a7331466183d3179d0f5e6e683d107ae305a1fec3fd070e268c50c8a51185128661e883d7184d268e1fe83871bfa30ac1e98df483e30ff40f8838685031d9c52541dd83ba222c140494d89fe2a0248bc0a9138d07c648b893903e2373248bccd903e237421a7c1a9034e0d3a483c94d120e245a49cccd517aa33641fe8a188fdf1fbc85e44a389460e1a16cc9df05b106560ca87498ed60bea13bc7490076006c13b89eb0efd23462c48bec9167268c19d47bb8eee1efa0bdc0c702f61ddc4598b2286b70d6c107447d98c202d45f342bb83420aea0c0d0f10f7505fe49c847d030205fc604455381ea0c6a1a3c8d11c85006600c810c8677154c19d834692bf07244bb455395122d5a265cf77070d0d2e2a984ca866b0cd41a5895e87ab381c1ea8df894a71f24524c5771491007e00f8e048e9f16b43e446a780ea1a9a16bc74f05ad29466f983d51bf9293e28e82290c71076e82183d703b5292e3b581be87ff0ffc1c34a498f1203d449f44ab89560e1a520c7a30f91279e12c89e6947f09c410d4a3d8fe622ba51dcc25195a02a46854a39a1da28de10d85d113fd28ce2ef847094631bc43e44a2b92861f22513c5770f9128963df87410f91288e47b84f2944316cc2794a1b92a619843264a1987aa0e1a350c4bd0d41283e0778369148a3d6c3cd84c311e9280e0fd8301177927fe10d8f250d6d019e033838693fb084422149f989861dea25dc68b097527ce0e4888e877f0efc1c349d5839219f228fc51f070d25ee0e881cf085d23fe3488f1911fd200e4ba897b1b6225e22cac21b03c601f444780a1014603bc82d90ed04e227520bac88f083e097c31781e302ea2e7c2ca81c082eb01f412f8381111e1d942b480a10146278c02b81751fed107e0918a4d0145055620f81548b33301c1468c32869f200c1e883d7069e3142052c0a50b311e7e052879e8b8f02942e34341814a0d024abc0a512ad2636052898c93cf02945cb49a3814a268a1bdc0a506f50646052819085eb029417a450f814a143a499c0a51265169605285a48c2b029430a49e5814a3a82476c0a511d91576052855c8677029419d4347814a0d1a4f1c0a5146d0b8e05282e290db02944364755814a1d52486c0a51219029e05280a68cc7029433149e1814a3b9a158c0a5056123f605288fc8c17029430549df814a3c024eec0a51d05276e0528f60860b029418249d9814a420a4ebc0a51725270e0529098937b029453c4265814a09924dac0a515d926c60528a98933702944ed4999814a294a4c7c0a515e5261e05289dc930b029457b4971814a2bfa4b7c0a515f925b60528b0292d70294578495f814a28ca4adc0a514ed254e05289d892a302944f14923814a26c2475c0a513cd237e052896c91bb02944e142fb814a0bea3e2c0a50f891f2605287c88f9702943e5436f814a0dba46dc0a5154122f60528a9691370294534485b814a2a6a3f2c0a515391f1e052899a8e6f029451e46a5814a296a339c0a512a50be605282f886e302941b846698d4a24b229dc0a506360c6413a837089d71ef42754525814a2c92275c0a500e2048c2bd84eb1649133e39584ce86a71ecc39541c9839214ec2a385410a9a07742928673107a0d4c35b452583ba10f641e821a83bb029437981c91136322a0e4c83d0f8e1bcc0388669059a077426f81c883bb1f1c16681c900e21f1c2e986730de60e0433482cd0f661cdc0ee87730ed61c5c3759047108e10e40ec8b870db210f42ad882101fa029433487370a4a010406983a1070e0f5c4af88c28f8f20f410c888b0d52029444d821a8cd32e1c10d884709a914be26b872e8a57148c3f244f3814a1f1a274c0a5212911565aa885b04310d6650b89ab143e13cc516410d87fa0e1a04bc3590a5e025c1ac810d0cd214ac3f884e908a91d660528758916b102c448cf8f070d21be052898f0d161572433cc4705fe30ca302c6050f8120fe0f186b7100f17543404387900e0e1a419c4eb0729052e27d8543177a052c5d544f3868a398412584f2900f0cac4f947cd814a22443e647c3854e35ea133c0a504cd105e05284168f7f02943e6475989d61f12326c0a513c9192e05282fb11d513b601d821a89bf02943c487c6896302940ae815f05f105ce052852502e5107645e884b02f61ee2203c67909c50f3e0778758875f02942b48a36871b40144194127814a049a1c5c0a513bd0e1e05289d686d70294566832515f90b8605282e085e70294179436190d63c0c25c432386461adc403821a8647208c41e832306c2159445a4361904620f419184ed10dd0c8e0f1858b09be25c214dc5270026002c7f885aa84e702941b541559c4e38b4211841c829701ec2354125880e26d2090c82505523e1a085ce8d04310296052810a81ef07c46e140a5824a0292061ccb90f2232d2052c38d014a03dc06180f502960e2c1c3892302aa040c1398eef0a7e237c01f883d0242) (ReplayFast.packedGroup 6 0x322c2d185a10b2e079c0ef852f0b2e010429587430b42149c20e804f004a130c06380c51716142c0b0c3c10c720eda027c5970a561d0c2d183c90bf6013c0b080591386194c1db838683cf110c009801b081e079c30c42f58c3a110c64282190392097c1bf80710b4616842cb8f9b09e60bd4523874b0f62077c34e860b0026006c2b286188d231b9c30ec0710b46165c293861d084a1a7c2f885f309e6110c10d862b0392329c02187cf0d220edc2b284450d3a14f4207850b0ef618dc1b8891d09c91a46291838707f206ac1d089188c3b1874315ca3f0885179e6c887ed1c72378a224cd311a5a1aec6974327987602a468e42d181460b42190ce0905223772172c3c10c460ffa162c527019218dc224419f8dca117c1e6416d82d20b52059c6b905a902c612c824f136102b623983950932121c249849b0162067c0b680b3015a0b1435e86c105ca337c1878cb485cb296419082d519662d6c5ae85c900b60b94553812302f90c860b4832719660fc431581af195e1adc1908c7a864f05a4133819d041a06d46498ca1046f179c11b42c5815a02cc65b82d5034e06c46438299199505b623983950162067c249816d18da02e468a82d504ce069c0b481b519e234dc36385bd1a721f0410688b682db0e54058819f0d8a1af4360816d1a6a344c0da826882db0e5436086c508e61264058819f09260b1416a8d1116de2dc42e4805b19e605b4495870282db317c1f88d0d006605b4673867119fa191c03b8231148505b601b816d077a1dc417d42c582d20b1468883f1035e18ac68686b719ce0c864958036858b05a41ca8267033a069c10681b5116e33b463482c519f502c61ca8473016e02c405d848905aa099c35e86c118d631a410881b318b60a64631419f872a0c8435e86c1033e02b43ab8bd917ae0b54133821103662f1c14c8bce833f0e5436086bd0f3a124c5f28bc517e22fbc16a8267041a08440cf81690d2a2f7c5f082c58462072a04ac3210d82126452c849b090e1ae43ce8aa70d220b1446e89e9012a2f945f78a8f05a90c865ed80ad17e50b1617e84870932296424d8321131e26142b981230ac60c9c4cc8091069a2fcc5988beb0d7a21b41398bf10f4a0b14580869486430c845064a7393620c8455442c5890e1ae43ce8a7317ca0b540b4879d0926121c1818a7317ce2fcc5f28bc5058a1af45f08bf1046208440e58bde94e702b411e8bdb064208d44d84695979202b45f1463b91ba30cc5a283030a9e196460c439189120e441908a0d0d2a26aa1c8c99b0d2a1f1a078c36f0f6a15ec07880f30a9609cc55f852714e50abe1c882ae845f097c100822f0c752306086801909322a5c4604abf91ba25b6192831d12da1a94075896a957b06a40d3834f02192aee1db8ab987820e1a55ac6b904cd2ac6197832913092aae2ae87c891930bf44644aa191ba238454fc3250c992a7629187be8db71b6c2ea843920c92a6e27c850707f12a66246849713692a5e1998301152b38dc46e4a9386022372548c3c311560e1a547c63313b52a3610781af08491bfe2a9830311b910ae21588dc8a8341f4234406f915601ba212c4250dfe0e52299c5330a81090e178824295171d141148158951318b41ca4a878c3e296a541c383077e2a14035846b0a8622aa309cb7116de184c3814a818a6e438253fc4a30e1d257e1bf895f0cf9299e533839494fb09c485590ed204129ce2b4851f0952110453983a5004929e65d58b5b015a2dba53bc5df08d129ce3a685770026005c07283c30a1613042a187cf0d52097413382d50e36019c311838694e30f0c03383fa94d70edc28f4a6388162732158c27301460ac469049d3872a18b453148dd93a60cac46e4a6985aa1ada533c3a10956110a532c7b30729298e2528a61877e0fe252ec25f0729296e1e083f894b30efc2374a3d897a293a4f0c5230e1f0efc1c342c985921c3c13f49cd877e11aa4bdc30712f5165633e8594892b04d424a41ed802e07b24c5c575139922ee694810c8eb315dc51e46a18ae61a8229dc071075d129e3c5853a81f703ec253446d88da278218fc31f109518f63e78afa869714341a541718eb213ca0a9c17102a507560ea898a896b15a445d40fd898603f211fc745047d0b3607980848047008401141f583ea2b5a089c2cd02250f361e684b487630f341d843b7879a0eda1d9c3cd076510061e6863c870f10041c343f987f20e1a1fdc3fb070d0ea61d48386893b12741c344a5894a0e1a1f4c3e9070d0fae1f5838687430e841c343a5874a0e1a1f6c3ed070d0f8e1f1838687bf0f7c1c343dd87ba0e1a1edc3db070d18c631883868c5b18b41c3406980d20e1a311c623070d0e9e1d3838687470e8c1c343ab87560e1a315c62b070d187e30f838687cb0f941c346278c4e0e1a1f9c3f3070d0f861f0838687e30fc41c343f787ee0e1a1f3c3e7070d0fd61fa838687df0fbc1c3451b8a360e1a1e1c3c3070d0f061e083868a47148c1c349038aee240a329c51d0ca527c68448ef4882304c420843ad82d227c212ec3ad04b9295e7518e8a94ab38dc2a983651ca929466c682851b0d292e2a4854b0cbe0c6251dc6b90f7d286627d8fd48c6718cc1c344af895e0e1a4d1c747113d025e34b80968217080408544a989520e1a1c8c39117a202b45f54391816202dc63242af9a42))) (q (q (ReplayFast.packedGroup 6 0x3f7c18b415d82da1f020adc85b10121f920abc2f705c638ca0aac05901a5050612f896080b3033c505852701a21e6c07784bd0206048c2bc815502ae1ecc0ad8741072a004c03f85b50faa199c739814100b21fd42d683c1079a01b40ae405982aa055c2bc80ef1416056c03f86670f0e1d043ea807d00261ecc1ca851d0a4e040c557883f0432099c16a813f034e16b402c83c082ab048c3df80cf1416149c068879b01de12f408181230af205d40aa811300fa0c540f6816582ca19f40f8c6fd043505560ba80cf14160344081812302aa13ca0f6c07d0b26137c3f341558a4e1e6c25e80ef0af2055403e83150b2621547e881650e8e1b9444f41559c6e055443a822314fa1cd412f84ad10b1055627b851b02aa1ec442784ac82ab23742a48e7303da17542238b8d03e2169417d8155063a0c944b541f18baa078c2e78215034e2af40f841ed8f461e1427b84f50a4e0a8c40080a504be18947ae81e3125a0b8c17b86f1032e0f4c2418db882eb033c505852701a21e6c07784bd0206048c2bc84d102ea044c41e8271190a04fc0f1867d09e607b45e1866710920f04052417580fa164c10b84df04520c5c3a384f282af149c07784bd0206048c50585790a3a1f2411f90bb02ae1fd44ea81c902ea29f4089807d0b261404527423f9416048c067852701de03443e4851d097a15e439287230ed61d7c1148a3d0f2601fc089866710460a8c12f81e30f1e1b8c31f8f6682af282c0918103019e149c07780d10f921e6c25e8579103e07b40ab811300fa164c72b8a4f03df1d944854157903e282c09180cf0a4e03443e4851d0f3612f42bc8271107a321409f81571eb22f0c28b81ef01ff03fc550422d863a2a7a0f7c527097a18e452780670eca07020f6c65f00fe044c8088c8503c505760398101141615e424c8567097a016400980550b26056c17182f70459056e29384bd0e82293a0a6c05f09320abc17f8d1b015232ea02cc5270c721ae409185790202034406784bd14161e4c03f80990cce0f343d087bf0faa14740a6859700b23f945e188c080b3013c0ae89d500de1f242d0859701ce289c02c84d102b61ee416e8743072a0e8406784bd0a4e293c25a81270f121e9473981170bee24ec0afc8dd1cc61c644348831153e36a47b1406f80b2165c027815d13aa039c26885a102b61ee434180d102461ed408086a10f5e0174108820f066206ac121861480bb013c0ae89d501ce1ed402c81010d421ebc2b985a10b2e1a0c26884350a4e017411f806f039e03fc35b807b059901be3a184bd0c7228f4466882080bb013c0ae89d501ce1ed402c81010d421ebc2b9859709a216843dc87430d060e8406884bd0a4e0bcc037815f0c7228f431b805c82b7013c0ae89d501ce1d0c2d085970d06016406885a30a4e17b431a87710662056c3da8e9502021a843d781510c6e057e0e78a6882b7013c06885a302ba275407385270b4218d41988771086a016451387c902b61e243bc415b8202199a073c15d09a20e8402c80d1019e12f40278527072a27743df87c502461d2c08086a109321e8c3c487a51ce6237407384011fca056c0d681b705420bdc35b8867017601f431b415b96b20b8c86188a70769039e24c882100da039c0f782e305ee38ac86f860906f5039e2fc85f70e62039c0ad82c10b4a22a4051832682bb01640688565009e149c0c290b3027621d431c84f702ba1efc0f6804e82bb168c0ae84b102be0cc44cb41ed8b4607b202cc04f0b4640743b384d70276149c06885a10aca110429e804f0b46407431c89a50c6e0b1425e874309a60f243bd8059115628f42058977104211fc19882f302f225a40f683950a5e232c402855300320cd446e452f93ce0ff223fc47f121e06f223fc8cb0dba154c1ca827311821aca027c5a30b2e013c39785651916110c26b810483370e841fc416180a60272027c04f088505663008e30809f066c0b085e90bda1cc42d1852f0a4e168431a85eb0c46013c1ca85970ad2086c0d981b508fe322c10c86a9020a196424c81cf0a8614f402083b70c721344114815905c60ed223fcab108fe062a0cdc1610bd2168c29785270b4218d4311804f072a165c41e87cf035206b409e85e7076e322c35482e320b614f420784d10c6e3f920b0c19b107a14bc09e87cf0ad21114755853d0c16058230cc77b024d05862b4883d088a103c29e8c8b20b614bc09e87cf009e165c29387bf0f8a0bd43a58619084a064c0b046198ad2322c02787bf02461f14222840f20b614bc09e87cf0b46149c2f9846d0cd6107c31b90c3121e0abc72a820b0f3d182e2d085970e8614ac3dc81a50356078c4878a050452085a290c9f900490bd628f8519076d066e2b4852f009e165c293819b05ea1d0c30585730f6a148464584451d5604140f385430d660582305c52f05ea066c3a18569009e165c2938c8b088a3aac08281e70a8614f409380410d9a14ac2b8816085eb013c3df85730a5e066c2b4804f0b46165c2938c8b043608642228eab020a150c20786590082182c3e2874b02c2201417a85708c1729ac28e85190f7d066e2d1815b0bea10940cd89968a5f013c16a862a87db010420083ed1fca10761d08b0c82c301042cb85fb1042058217ac637018a09fc272404f8c3a1be422181c908361a4417a861d0886321410c81c904be) (ReplayFast.packedGroup 6 0xb1214ac2ff1b520a5412782c5864a236a14acd75006e3762126c0ef03b60e040918569004213fc2bc86cd007e1adc10d85931172295c33e8a5283b7008407e80ef02aa048c2b485090a0e13fc27c857903b60b54126820d1e0a1c1418987bf0f92237414a85490f4602b416282cd08720c5e43382af05b30c0423b42cd88820f3416642c58072149c3bd4295862623743df84ff0af224fc26a81ed0b4e1ac4366863500720bea126c0ef0ad2008427f8579049a325c7cc83170b260864098803f0d99093609181db042e0f3401080410839085e2b480210a12141c27f84f901de15e4221837f008212d418b877b0b2604c410c41db8ad20084284850709fe13e407785790dfa1bcc4af8443096a0c5c02085930ef604c4089415584ce1bf437981c9088504a60988295043103f608b80219416012401c804b150a01b401081ab189a1adc10d80fd042e1bc436c80c702520efc4c1819081fb282c0248039150a00840d58155009601b409180ef0af21adc10b84c3018e03f429187650a160f7c1f183b48377376c17f8dee81fb01f43e582f703b6360a010c15501fa00820aaca0b0092012c01c806d150a048c31886330f7d03f65058049009600e40368a8500b2040c09180ef0af204cc0cb819d0d6e086c03e821701fa3c5c063831709be1e2c16285230b5e1b8a010ca0b0092012c01c806d150a01640918579004204c44d981a702aa04a404c83bf094a3d240dd813f111e3dec1fc86690a4613642b684f28377040c4be824c82ab01640108049141600e4025806d02463ad400d84c3153a05541df8a0482ab04c4512877a8043282c024804b007201b4542805f0206023c09180ef0af206ec122837b0a4e008423983e3017e1fac44c83c9098603bc502845b064d0086505804900722a140dd85790206012c1bd8021072e0ed4024803902a900862bc8a0b0206012401c804b150a06ec1bd824500da016409180ef0a4e008475a83b507662812010c1230a4e282c024804b007201b402f8103011e03bc23983e307ea02fc3f487eb10c622641e48049007201640918579019a006c01084c305b2142c1a4834b0ff6285a1a4c733019a0e2c50889b701ba0d243af8a1c87930f8c239839500962594012821900fe197436887bf0f920c9c345854512850ed65058049009600e40368123140a0efc54e83f886f71bf41bd43b380721e6c1f583df0986031c1d98219082610d419343b3858a0c5c0c8437b8226097c03e821712fa28121b5c973069625d218ec80312cd07be3af81ee85f7043400c830105fe0f5c6e342438cbe40440f141ed94561efa024c1ed009201647fb8ff10206048c50580ef0486028410d86b71e2e0bec2a283170b0224441538b33170a02d45a942fb9e2e0b1418b8739018e23d417d424383da01647f881030246282c077857913661f6c12182c5062e164a121ca0b02521f6c02c89b301de048c081804903da090c293857903c63c1418988dd064a17541ca812301de1efc3e4880706d625c446d8ba110a6093c2d68db9078a1dcc33542439fee3fc42bc80a1063a23741ca82590f9215743c4846508be2a8c2a741ed8092016409181ed0f66090c1a7c32b06b1090e066812300b201240f68ff71fe2282c326832f04860284447895307163e1c4c342439416028411fc62d094a27820f6c059024603bc55081db1366086c36c823f09e5076e26f8316809301647fb8ff10206048c5058579009207b437e86f30df2028412184f313c20cd412f897d03b6205c41e834e866b018c46f8331865625e2121c6e7024603bc3d98aa1047f137c18b80c7134507b602485270206048c50580ef0af20e54094826705aa1efc3e48741047e116c22f845d113e250c2a287850f0e2be415183271e621da43b98ef903da057c0c9894e847f048c3e487bf0e8201647f885270206282c07785790662010412187d1078a0efc11f85ac8663048c3e487bf072a0cd44428330866b13c427d84c10a860fec53b84990c52246a198c1230f921efc3a08a0b01de15e4198876f0c4218a428585ad0fa10cc61ca8123141603bc460857d0d6a23d455542cd8c660ffa0c8c6590a8104a602c8ff71fe23c8a024c24500b23fdc7f881030246282c077857901420124094826703221e243e441918a92151404788dd032211cc22e80bf0fd2218c16684b7064f1efc3e4852310910b3624e87191cc506461ca8527059a219c75589770cee19fc24c87bf077e1c5c12141298092152402c8ff71fe2282c050810302461bf4373895f08d20efc09481131366001418988e1153104a637e8549087e151407785790b2618f472b857d12fa230c12f850f043e064406d404980b23fdc7f88a0b0142040c09180ef0af21f4402486fd0dce1be43be84690a8604a42c98317018e009c0698041021a125c24689fa82531be437e81131212321400288dd021a0c7454c404980b23fdc7f88a0b0142040c09180ef0af2099c16a8169064e153c4ac84c30f9e2ccc5a080d300822d0c09487fd04720cc40248909152607ea198cb43072a2d3422386a3096e12645a243278246282c077840b08ca116c16688dd062e031c17dc9a30f910b361ca8867124a126c18e89b4858b15f43e442a38ede1d8c7f283ca8487010406984c30a16148c295823f876619fc75541ed925a136409f81be82eb)) (q (ReplayFast.packedGroup 6 0x308c2ca8215179d01166118c3d187e1b241ca85b703fe0114125832b0dca31042f08643046621f444088710fae1a642dc87950ea605c2022cc23187a30fc0ff8267008a070409f813d184630fc36483950dca31040ff8b3f167a0154255882b114a178c2528325104e237440e825b0456088461b8c15059e0dcc4f74055984630fc36483950dca31045e781e3042a30fc0ff805500fa028404e888f02362f0c61b89ef045622f2022cc23187a30fc3648395008a1b941414045987e011461186c9072a1b946208bcf01562fa444d822b044e30dc0c68c0e808b30fc611824b06f230dc5e781e301562fa403e811b031a29bc517809d181e098c022817684cf070c133821a8507308c61e8c3f0d92196c1ca42679846279c126c6f1072907862f481e0844717a432a81e198060a9c06d81e11885085e1528bf6840b0c0c61841db98462f3c1028c3f03c6085c0ed8c3a842f17a43708b1f042b02ac5f44205842a08145f44215984602ac5e742058dae0b0c61180b9979e02e461d41db8d961b7c1ca419b98860a9c601418d80aa046c04e800b00fa0e120b2c573024d05463868aee829b3f8401c854d0a7e151429c8021061a1fcc2c98013003601ac10a87a5031a3a0432b814d0a7e15141c086d91dba086c0d58197118e1ee416b80a4829b195c5468edd09e60bc448540d58f461ebc49040218042141c0a681230342237407e80d511ca13947d087c881ab03bc07e8103034223740b281350246053401080e3018a141c27f857917760a0c72b8ba11d3e1b34020803f0072210c2cd8151033613fc22a80d482a3141c27c839503da27fc22c83fb0932009c0a882a1127202a445d40d58436035412f82f28343008408b82fd03170534010850709fe040c0c581650246142427c81a1040a1bf40ed42058cb211aa0edc0ef020605940a680210a0e13fc2bc81db1cf2164a0edc02109fe059409181030af229043ec41a1826a15e410d803f0ef61e343db8e9f0dca29020c5c165029a0084283864f1396062c0cdc6d90de211ba0c5c021029a059407781030246193c4e5865913161f220b2c18b11ba048c0b2418b8042038c0778f6682cb0bf40a6802101c2038c28384ff09f203bc293827b20c61b3431c8041007e00e408986b70432263416a816507fe0bec25b8433174219fc3e481170f0a28ca0b2c5270b92059432485e9040e061c4dc88b082cb17243df86210e9e07b20a6c15f029a044c081814d02ca008427c818b14fa088c12f418b807e2c320a6c021022e059416a8137024612cc0af802101c2141c27f84f901de15e4081814d00720c3c0d3806d04320fe42e98f06829b03bc0818137024612cc23d839502be0084071850709f215e40c5819b00820fec6b68f6711ba0534433419b82be0084284850709fe13e42bc85270b39062e1578549149618ec16c88dc82cb057c35b803f070204dc01085090a0e13fc27c85790b3a292c550415f8042038442b8065804213fc07781370cbe15e4081854f0cae048c07085090a0e13e4032815f02ca207c384819b0342243c10d86eb0ba2062c394876b038506865c686f707fd066e01c806b00da18c41fc86f10dca086c2ec81970bf6061a0b2c15f00ca008406280e309fe03bc09b865f0af2040c2a78283026a0384284850709f2066c01c877b00d601b431881651536076c10d890b0db2204c2e981a10bf6073c2d683411341076e0d583bd0eee0b8a0b2c02101c200e403684f907d605920cdc15f00ca008406280e309fe03bc09b865f0af2040c2a78283026a048c284850709f2066c5c686f10dee0ffc10d8041107a06ec3bd419b8176243c461415f80ca008427f80ef026e197c2bc81030a9e048c070847b096602ec0af819b0d1230a20cdc10309f200e4035819b04362abc586419b8a1213e40d581af0f75057e32b87c9146e28e43d188af151a243a032c02109fe03bc09b865f0af2040c2a78657018a038c1418135024603840cd8065072a11ec16a84b302be207c38487bf0f9218d44e48a9b11ba164c0a6800b00da219a0afc2d50246142427c87bf1dee099c10680e30a12141c27f84f902be1dc406a415f89660e543bb838705ba1f244e4815e80cb0084070813701de13fc32f85790206153c0cd80c501c60a0c37986f90dfa019412f818b05e6242a0c5c02101c6195c06282830246207c54d83830316137c3b582e1066a036a0c5c383055e237476e82ff0f6624cc17c83d31a3202a4618406589fe0c540c5806506ea002c40f820500da2a6a0cdc4f9007e082c41e882302cb408458641378042038c06284ff01de15e40cd81370246045c0ed86cd008200fc4a488431ece15a418a8165214a1f220edc4b5050620ea0cdc0210a12141c27f84f901fa076c1c0824d00821dec41d819b039206ee0e78aa08337008427c850901fa048c0ed824d09fe141c1c080410ef615e425a883b0cae0e5c07080cd072a085c21c82950f9202ec0e787a311ba02b443381bb00da0fc412782590336216c1a587e4842f0084091824d0082085c1e6841c852b174c341424d81fa076c1c081230ad2008407185090a0e13fc27c8579049a12d441d8f990276195c3788a31072a1efc1e6867114921e8c3c288dd0ad21064457871b0c3e17ec1d6829482b7093c12c815a852b0a541628d79006e37b2162c24f04b2) (ReplayFast.packedGroup 6 0xdcc13887cf0262102c2068435025e08a448789f102fa06a422440b9826206bc4f58d81033610343dc80b883371aa40cd854e82e3162409341518e1a05c2024c09f0a763fdc1d085db00860edc33e827104be078c038809f002a01244b2818b024d012633e827104be223c04f84d103c601c400985db00860dcc3e7813102020124028804d02ca049c2858137028e10340b641478a16153c18587ad02a1012603885db00860dcc3e78131121e10c40b281270d9a01241858aa0813f176c021837304e204c42d5809f076e18e40a3825f0cfa067e0dd81e2828f010c2ed8373026216ac04f83b70c72051c03681e7041e20ec33b818b024e15cc03782ef1541062e08b81c4828f010c2ed8373026216ac04f83b709a218e43e7843900da051c28185070a12062c2078131041620ec2ce841f024d062e098863903c6073c03e8589024e04640c541478262010c2ed83730b56027c1db8639087209c40a385890262010c2ed83730b56078c2d487cf024e055e02489030f91051e10581a71076107c0e28126813f010c2ed8373026216ac2d487cf07422c340cf809f095210c41ed8326813f010c2ed8373026216ac1d08b0d033e051c108867702ae0a6c04f419b8e1a1c6a04fc0430bb60dcc09885ab07422c3448781c50336027c4d689e0838b046c024419b91b21efa0abc5db0f9e04c41f783df02ae059405c850a82cb15e40b241578e2e276428541478086176c1b981310b560e84586819f072a034c14d82710f9e1aa4027819b1d560dfc29e840d028e069c0d7819707be09dc0ab871707de142a0a3c39501a607140d48633028e078c2678e8d05c6179a0e2c3950d62281405680050347245c224419f874226cc2ed804306e609c4098825f00e219f444784ab0c62078c21286a903360dfc32a853d02da1c4c3b683530a561dac83d84530381066e0278445081a061a0c6c4a5072905ee1b388dc82ef239446e41718ca217c426c416d8e2e28820aec1e300fa243a0a9c4990c1a37f20a7c50b025f1c5c05cc5b30f8901562738c2c805f0d9446e400181720154621814f02a608441058c3f182a2f3c2df87910c8a01dc4d48c39052230c40ae8001005e02245fb866f10fa09c40978ebb02d206a40c981f5187a303c17e8ed5055a01ca0aec14f0172054c5e78211187e082c60a864500aa310c3c88077135230e42ed80430b7e05740b6866f083210847bd8bc3187620b41f4817b0b121efa0b6c055188602e40a78153042230fc3c8820b182a2f3c3228077135230e402185db167e2cf443e88831d761f8c0fa808d05fa0c0420c8421186e3dec5e18c3b105a146c1ed82c70b1a142a0aec14f0172054c5e78211187e082c60a864500aa310c3c880771352321461c415380aa066a0a7c14f02a6300a0a7c995017205740b68c3e80ab053c61f805502db08245e7405582da305405c820b1806015410b40db8dfa0e5202ac16d182a02e410580550bae135c06d405582e21ff411c816d182a02e41058bcf029e30fc61c839f098a015406dc78301b501560b68c1501722f3c1058c03006205c43fe87e3029e27bc046807517d21ffc1458c3f0b2e172c61e8055071231043748b1e82e305b460a80b90416300c5e78031029e30fc2e182a517f62fdc0b480db05aa1ae40b88c410c8605dc61c89ef0cda22044418ecf0fc60e7c04684c500ea1e0c5f485970b96087c0bc41778bae135c3c14171977605a40b68c1501722cfc59e82230dd205e402a908b059607a447d8a9082db053c0e28219029e05c461c89ef02d905c60b8814f187e02e45e785d90086207c5e18bf7051e30c444e884d190a18cc0b48193072a30f460786c70bca1aec5df8c3b18822fa418887b50f2d05c60a78c3f01722f3c20c816d1872010c0b8889d109a3bc464281690352064c1d08395187a303c24c85e50d762efc61d8c4117d2269c0cf4171883205b461c85d9026207146188303051e23745fb84d7048203d42d184e282db053c61f81f3179e01dc019836d1d8e0e7c3ef84c51d763bc41028ad4829f02e40a78211132a0576108867120de1bd40ee414f8172300c0a78c15041a054e1018bce829f036c05c8c030ba2054c0a786f3180630f42de80b9179e1a0420c815c82a702e40f58bcf00ee19043248c4102a6303c0b88c3d02da1fdc75d81cd043a0bf40d18c3682db19d40b683ba82e302e43b383b882a7192462081eb179e01dc1188829101a054c61e8767203d053e05c86ef180607ac5e780770ba2078433c8681188217bc20c8c0f029e3bac41440b9984601140ed8c41067e30ec05c8c3f0d7e04f637b839481730cfc61d8589008a0cfc61d86ed0f7e308c022833f18762cfc59e8bcf01562fa41518117024d011661180450171015661d8c3d18720f440864045987a308c13380450de20e5433882530d8630546208bcf0db602ac03b858918722fa42dd845f033e12cc20c839a808b099c61e80450b12308c0b48c3f0d920e540ff86e51882015409e823311023b3c1388c390d462f3a09ec5e1187e16dc36481ff0f22310c8768bf702e21d4c308813d10ed05c644e828f1861015661f8c230d920e543728c410c86178412481690b6e01545c6844b0d36222461f81ff027b21fc50a827113dd015661f8643072a308c0ff84190cda21f443886990f2a308c61f81ff09e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1406e82d5043501be36681608057001403783e707d60f6c1f4815100560e9c1d483a10ace12f410d821904be12cc09b81bf010605740a387be82bb15d42a5854d01ea1f642384147820a221c40f87b8826f01bc01583a1000a054410d825f096615d410c813507d60f6c1d38567097a04dc09380ef030604144438021023223da09bc02b00de0e842598575097a0f6c1f583e705ee0afc09381831ea900ae09380dd0055047608d80fc81bb054400281f0805703bc2bc815100de0fa41ed83eb07ce00141ca802b096610dc218822502e2416c09b811b0232051c40280dd023a1aec5b18b7701522d2208ecb65169a02a45bc40dd969e2dec0548b68805701bc24e83db07ce0014015859b0b3e175c1d587bf01ba15e44ef80e30a162be429a8a0f0f9103762bc811d02fe03743b2815d0a15037606e884a82ff130c46b80d312b905760778b0d020904762bc85350f921d043bd850b00362c3413f8ab6805703bc2bc8151023a01bc1f483db07d60f9c2398005072e3fbc1448fe1122a086c10c800b048a0b543e487bf0ea61d0428580e30232045c4e286b505020574326817f00560aaa0bfc17f03222acc19e8ac683230e741548f1882ff2ab419e8ac282bb0e54195838b0942218c449886f12a5054603783db000a174c21c817f094a049c0c8886502ba3f840a889ff03da01ec238419181de12942ba84390ba612f42b38f068313192450441838ace03bc0c58104810704cc2b3808282ff10e437884b282bb152c29b8fef020905462e982e8823b01bc1f483eb000a05a408e815082af3f840f6411d84fa001403783e707d60f6c1f4815d000a01bc1f583e9166a05fc0b483db07ce0e5412b8157023905c60028439043105760b486fd02fe2cd408e818302af2ebc5c28189167105460fb8798823b0b047854111929a142c088854e81bf15e41858f3c81ab001410d90f30ba627b2052c005076219ec10d406f814a01bc00286f1043502e62b3809f21e5029637e806f8b1200141e684b7087210dc0378224813f0084093406f800a049c0778105004201ec0778105004208643e489030f562862029c0050435013e03e8f9e809b188c55c40058bb6010c0248bc304e201340028f590c621efa002c04d000a0844024906f0262010c2ed83731ef601bc5e182710f9e013c832848b00a602141e1806708e22742042c5a91021014e02985a909d23c1a029c51b0786019c1c38127013612ca027c00500923dec2ed80431786146c1b987cf02620594027881b0b561f843788a90809f040402480050cea0134108906f0262010c2ed83731ef601bc5e1851b0f9e013c3788ab9121e014c371818b0f66129c08e40538086176c3e78131070e2ae448783c3004a01fc052854e809f2f0c1ef8127004204640b6850a809b001410880490262010c2ed83731ef62f0c13887cf0ae6013427581230ae6146c39d90651e0e153407a85a9020222cc1e180670abe0e1c54584a304e60b42026c5db00862f0c7bd837304e21f3c7ac86311ac63c1c080882c800b013409880430bb60dcc0248f7b00de2f0c28d82710f9e013c642820b0352064c0298085000a432c1df802501be1862002c395026212cc23d8387157200141e185a913e2068a042c51b010612cc051838701de141c0e28104810701bc3cd812680a709c402781a9009a01247bd85db00862f0c28d812300a629fc05140538092010c2ed8373026209c47bd8bc3009a013c10581a50352064c642806f00a6004c2d5881f01e6048c2b9851b010a10543dc8083024615ec55f408381e6021420a85492196012402185db06e604c400985ab103e3dec0378bc30a3609c40b487cf0272231430d82c90106141c1e083db0ae2061c05684db05c623c2041c8f3071901be00a80cf0b55014e28d8025078616241c3404f809a01247bd85db00862f0c28d837304e21f3c09881e3009e004c1e1805300de048c0418589121d020e2b980491ef6176c0218bc30a361f3c098822901460f0c251819103a204ba037c0130786014c09380130d9a03bc0ab810480a718c41c384af094a197c4f18165024e014c185802080a704040b28592809f078c02680491ef6176c0218bc30a360dcc3e781310b5216ac31c81650106073c03e815d1d3e23741ed804f095e049c0d08119028d013e02785891481013e2388589096501360248f7b0bb6010c5e1837304e21f3c09881a7035e41ac03383df03c610942d5863902ca020c0e7807d1d3e11ac06a404984e2010c2ed809f009e416c077804900ce01440268127076e3a5426e875f0c2d01260248053042210e44874053809e416c07781270a9616243544049809e416c07785330092027c2ed80430f9e04c4029812705ea08a403783b71cb21c1c39a89a50cee107a037c4a9191619dc0974059864a08f2027c101013e3fdc1d084d10092004c2ed804306e61f3c098816500de048c36680590236013c21883cd0a9e0f1c3fc81510a15013e0248395013e3fdc1d0849909a2135c2ed804306e609c43e781310172102c2068435009e05b44558005121e27c40d481a2817304c435482110cee243c0d789eb11561ee4073819a80df01241ca809f1fee0e8424c81650202134426b85db00860dcc13887cf0262049c0b8806f017206ec354819b042208a448741bb80920e5404f85db0086) (ReplayFast.packedGroup 6 0x12ac09381650202008408c890d00060fd41f187c90f521f6c28540038956000c3d287c88007010c25584190f7e1f243d585230f520da41b3807311ba011427d83e1127e09bc0f182d502d2000c019806100e20c0c65e40718c8e22942f08c6b02563252030c303197d00ce6518ca1114a3292001c0430832000c01980a91a0a341c4528d028067307460d88a5183d000e02180830832000c0308033114a0c0c70e4033989e02a4695400380ee00cc1cd808d0b8216ec3ef8db500063942022c5230086020c1ff850b008a173c30f8adc80ab013402183af0a4e00a424e84ab0ad2020c10c86b70866049c0b281010042046402a8a3113ca1eac3d2852305aa04541664055843210cc25583e307ee00e402a8545064d015635b8043127e13f42608bb114621eac49e404d80e2010c1d780290ad2020c09381010042013485b865906ce00a402a404d89560e54021867f0cee083c1068a310f7e1eac481804d17222e643618b8480e3049c09c807100860ebc01484ab083215e40778021016a086435b82d502d200dc518804301061eac3d28bc1127d02d602183af0042243407780cd0a4e00a42b480c3041a28c43d580b48187010c1d7802101de15e401484ab0ad2020c85b8f990a86164c1b387c880e3049c038868b00860ebc0668527005212742558569010611cc20c857901de057c08c890d016a083416a90b71f3205a42a1840d0cb200dc1b3836311fe18e4068851b10ea030c1e187510ef502d609c84ab072a010c0418419043619fc33b8a310f7e240c4f483690a4613ec25e804d028a0ffc0a182bb02d21ee401b871502b62ea2038c13900e102be11a81ca80e3010c014849d075e1adc038883b09560b5410c86770cfe1a2c2938083015e02d454e82e4816b0f04311819d00d2019c2fd8025206e1f22057c2190a4e00a425581270af2010c33f867709b21304077893f0f0a1f22038c0a300f603f2030cdcf0606387a022c61f0ece251a014c5690086020c01483cd0816111c09380ef20b6008408d8a310f4a1eac16940298dfa00a2016c063063a25a2014c043010619f420490b70a7a10341c0821b007e15a47cc81270d9a078c32c86e500420d9c038830706c6046c37b85430d7213cc0618ff7005221343b4876b1bcd00a63a9804301061064022877305e640640b4802d052201840578029038a26aa057c941015e31ba030cbf5185e02ac5ee402d805a2f3461080ab17cd00b620c8061016a37640168320816b02bc23e4045883202d406b829d0522011470a8e11031e042205ac9c1050a330461a80b51bbd030e31c89a5030901c633e821b007e0e041c1806d028201445118ff6808726440ee817d03ba010c01f81e103c6079c03880c283cf078c37887bf064606141af895683c3267c0eec6b7043610ec32788470eb21624518417d933e202c0f140c3887611341ca8253093e048c07a80a302fa184a02ac4ab0f9100a600f80550f22030c01483d51a2e1a9c70441db869a0ce43e341d1937a0e744ad41cf92f61dfa0e2ce0f1a2e08ec6d541bf81ea084a0ddc67d00a506be00289fc8347074446e41a18bd208020c8c3930d6217a422782010322110a0cdc79313d20c1c0b940f781ee23ba0c9c1d90ce20792029c05308850646002821882ff25c41a5896e82eb10f422141718a462a1a099c6eb026617fa0b7c1cf11b9058e1d2810c82c32eac5d786c11769053e2b48b01070904ce0e4805280fb130c069891480f31e8c103404d8982187c0c3400f8246020c007808f097205f2007c395009a12640918083000a01f403c8017026600740078135013a01b46808c6719d634c467c816f17d901f62e985cd083e112203cc395009a126409185730106057402b8587029d015e2b484b90e62102c27d8057078a027426c807d01e612d42ee87110f0a058446e833b00f105762b4867706ad053e09180a301060e540268499000a053c01e804117da43f41c888dc829f048c0518395093233ac5b98573076e04bc0788bed0722237487e84d7054e34ca078c8ab00d901360918573072a10640418005074a147c1d188b5014602b402686b70702086c05d864f025e03c46878d3111a21b0c1f88d2c81e3020c05180c5017600140498c29196235ec1f888ab00ea00c46fe806b011a16f40b48ba28127093c0588259012503165d58b7301562d82026c527000a031410c8677086a048c04188b5014602b40ae82d50ad20e8c28f83a50ae6053c026871b0982058407a80f082c3153c35687a506dd053e28f81b1033a06d403383df028a058a062c2d5074615a428f83a50ae6020c09a820d088a150c207840d1502058403383df004a03140a741618246020c45a80a3015a15a41068445150210342078543026a0e8c1d0851f074a15cc1ca8ff7004a0314097850b07ba11244e380a918aa314c35d8c5682bb0e841d2856901060574106844506fe322c32c81751501057616a83a30a3e0e940418005043220ec21a867702ba06c40ce806707be058446e8a030a4e058e0918573010a04bc0a8802302c5058687e831301ea10bc7b3415d809a0c5c46e90f10ab6242203cce190606372a023c48908ee0574023807900ee319a0aeccf9015232420a8c3730b55051e28c8126826f17bc55c409381261cda06ec1fd1d7e142c3b082f681071624015c02b02a2)) (q (ReplayFast.packedGroup 6 0x126023818b00b5011e02480f502661724023827b015a000c0c9404981ea01e409980470186131c02440798ae615dc0304049826603d42e4804704f615a4001822501de028c45a84990325011e09985c90ad203d4001815d070204bc02386b7009229d409d826b12ee110455287390a7a06d40d4890f023a0a5a023c381026615a407a80470006083c0dc8441010215cc007828700f2084a040c1cf037204cc07a80470006083c2b4825d08c6020405d82c512aa30a41898094839f000c2b481b9088204cc10780f507e2072e24c805a837307d402341b58b0e1dbc51d41a9807204bc078801707ca18e469d41338006014c023800303c6077435440f5808e04cc00180f5031608640fa86a8831f24a4093418b800606a413281ae808f011c0adc15b026504a6279816d03bd011e02381290bd2000c2b4815d011a0644084840b05020852023c0470932000c45a80ad01460474105416b80060014107844282b3000c046820b02b21aa2094c047016f04a406184990006110c1d09061156a094c001821b120e243c05b8839196a1af465b41298252051c2e4825b04ce2ad4263891305ad051e10c88a103c5011e001804704a62ad45d68bab028e249c3f781310b9e096c13382d6828f011c55a8003123e030e2e482ba80b7000c02d8d8d054e0a3471889af1c25016e00182990c0226bc528404783d205ac106814700b615a40468003031e087406180b500f60a7c0c584410816011a0c5c5c90cee083405a84350316168c38589d70409062e33b818a831f19dc0e58527031718d4059416b83d2051c2b482090b92000c35b816b12ee072c0c7844f0042003c093416b83d2051c35b816f070215a4104808d0cee17240018159077a03145d0890502d6048c24a806082d7051c04680030ad208241c08159018a2e84001816b053235ea0b5c00301260a6467541598ad2000c08e80a308161ce43e88818828f15a4104808d000604c41078211009200fc220826b12ee04ec29e80c3016a2604063890f004a0b240c58229028e26ca02dc569011a07a400181b5088225dc205805b041a0ee406180b500f6011e00180b305f206440b48047004d016e0018569036a110429e826b03d217240ac89e705f6016c0b5803682b31adc00181b512ee08742b48441081604ec10481e90b92056417f85eb0bde06e47cf8039077a073c171415982d2000c09d803702b218e428d8a70806f000c20c8d7b006e37ca0acc72b000609641828158836b15a410481e90cee172421a82170a4e06d410381fe842f010400182ff01ce0eda103c08d0ad2000c31183f1040a2eb45ba8b4683ff172400189e705262eb45d58306836b02cc046856903d217240da81ff045e085c10341ff801e276a0f4c00306fe322c221805303fe001410c80b30ad2041475582fd001e276c02081a30b9a18cc31a871703d20edc389807701710c6628f83f8862b18cc1e183fe802f1ae400b40298d7200a217ec6b918f1073e0e788dc83431ae40d041bb83760e52085c6b90215064635c81908337066c46e41938d72064a099c1330729053e17e814e86271ae4520400f8d72003a0abc6b902ad037e06f88dc81ab035446e40a5814a0e5205cc0b911b904be35c812e86231ae42c8414d829a0e52187c2fd0c750c3635c84b6847f08fc1ca41298d7204a2185c6b909650c1e35c83ec815b1ae4056430194aa237217fc6b91ac90bee35c840081cf1ae4073414182820e5217cc6b9061d0ac617e82b085df257c1ca42e98aa62372172c9f307290b8635c8a3685b30bf419d42d78e7e237216ac6b913fd0b4e35c883e85a3101c46e42cf8c962372166c2fd0f5d07260e4839485971ae440342c78f9a2372161c6b906c103ee07d88dc85831ae423642bf85fa171a15dc6b912550ab617e88b284270bf410942ab933a0e52151c2fd0f1d0a8635c8392853b43f446e42958d72169a089c11307290a3e35c88e285171ae4216428991da0e52100c6b904010a1638f839485071ae434242818a52237213ec6b90d6109ee35c87d284f3370446e40118022237212ec2fd04b906060c088dc84ef106c1ca4275872a104446e4273918a2372137c4cd11b909b635c851080b71ae402d42678d7222fa12fc2fd04f5066635c819884b71ae42c5425785fa2c02124c6b90cc5090634f8394847b0bbc46e423b93d2237211cc6b90e0108d635c868c84670bf447e422b8d720f62113c6b91e0d089635c887884471b8c1ca42218d72362210fc6b915c5087687f88dc842f1a3c46e421591aa2372105c8d311b9082687988dc840b1ab446e42039f420e520ffd09d11b907f617e87d883f71ae413641f78d72122a0fac2fd0cb107ce35c873a83e31ae46b141ed9fa223720f5c7bd0729079e75388dc83c314c446e41df913e23720eec2fd1029072e3c588dc838b09e446e418f861a23720c2c78911b905f633a839482bf1bec1ca415b8df20e520a2c6e70729050e36c8394827318bc1ca411585fa077a084c6b90d5d03f633d839481eb1bbc1ca40d78dd60e52061c31911b902d618d88dc811b03d446e4077860e2372039c27511b901c635c87c480c31ae43e4405586c62372026c577217d01163f18fb0808707ec1818bb8802f005c09788aa80670bcc17083350001000e2c4800280533f942d84003875e015402685270052) (ReplayFast.packedGroup 6 0x8c02e86070736049c0078df2804728d4536401d802e02cc00189e700862eb402380530cee19fc1c080950102015a00bc043008e00a4001801d012a02b4018800f0886008c10680171a62343c3618d2c802f011c00180430062003c2218023041a05ac2b48aa5003a02540568573004e00e433f826b024605740b48093006e161c00b806c8047007404a8569008602b40188573008e003c01381690006011401186b7032e0b146d38e011a1e08dc6de4045800615a402180470062003c552801d012a02b42b980270072110c33f813b04d625dc0ae82e9043a031c0128587002d008e021801d012a02b40018047035e15a40188573001e009c0ce81b1154a00e4221867f027609ac4bb812302ba00a4156804500b208cc2c3801701e22a6c01140598006365414c8e22808b000c02c82b08047008c86480248063010c00e8095008e00a40018061024e08ec01884250d5206bc0fa82188063010c00e8095015a0184023812700b61e9411d80790ad2000c018820d018a095a018c0470086007404a80ad024e0ebc030823b1426000c01881af13260b1449840318086007404a80ad02d200a400184190062392466c8d9b1ba202bc69640318d6e010c0b4801d012a02b40308047024e016c3d280ef047601e42b48003008a00c46b78d9f19d60c0c32385e1015230cc095819d1ad101160b4804700062d8464f8cdd18ce135432385e1004e04ac0ce8c90806316f402380290006106401883bb0f821ff402288b6812b0204051401d8006011c0ae8569008615d425c88b50e623aac0408499078e19fc04e801d00ad010e021804900b50176014800302a5016e04f83ae808741e402380030ac2010c83b87b5012a016c05380ab0932009c002805d0216039c02190770ac2029c83c809500b602ac24c802700ba1ed413e855e8157029c02d8029000604341d0805c814f016c014800302c6016c04a80430ac241e40238499004e0014020810b008e41e42b0809500b612640138005005216842fa80ab014e09140de89e6814f126402d80950006029c05d8c288157316410c40a789320254001805b008641dc3da8047041a0a741608316804f011c0148003088625dc22088bb1272152c05580a9061e0ff4013820d0169016e00180a7007a016a053c04320ee41e40148003014e12f428c87a701620e842218a5b0401029e0018029014e010c22182010be60c6483b82950542011c33b85b304d641e4058c58701e1029e04a804305420a5483b856120f2011c001800505ea0edc08583df0b4217c410f87a30186029c058866b002e18dc86187808163000c261802500ce279c0598a78814f010c13e90770f6a0a8439380950ac241e40238003081e09cc22284b50a8e1c1410680c5090e29cc0588ae5176e0d3419b80a681872534088840f0ef502560218b8e80bb010c1508047000a042c014800305ea2aea021c561008e000c2058441000a017404a80c3119201ec02140c3800615842058441007a252c0368a628087000c2b0840b0882017401e8047149a19fc17a894b000a025446489cf08c641e4091806d013a0e8400e80f300861e8c2ef84c109a9010e02386770cfe41e4014823900e20b6415187b909aa1e0c02140958ac2000c2058441149a017401e894b012a048c036809d07420a6a05bc5210139025602386770cfe41e4001886b058608f43d5818080bb030c04a80b7008e000c2b0840b08820014526867f0052082c020805d076d02de2b08003012a1aac023840b088200140618499005217d40a4886b149a232423182cd00f602dc5018ee105b102560238a4d0cee41e408487b5012a08341608a95024641e40238a4d0cee042404a80b302d2083405b81db057d030e01480030a3e1c3a05bc047000615842058441000a00a415780b708ce147c1c340b78052000c20c84991c7e333c6e586051b29025602380030ac2102c2208005149a19fc1c0871b0b5a13040df873880931eac030404782aa000c02381c90276025445c8048812b000c02381c90886011c0e48029000602541fe8937008e044a04ac251048e1f1a023c2530052000c0248193008e1adc1ae828b0d8203da023c003009215a40234049800605d2023c64f111608aa014c003008e00a40ad8049012a247c354814703ba02da024c15b0052011c001804900a502560d982648053035c01480470ee201c2014c04700521dc417b4049836602ca014c0d70b92011c00180950052141c0728771018606dc02483fb0a4e0e841d28b0d02a1030e0238771008e025401482bd0b92000c149903f04ce28ec296800f12ed025602387750092147c51d40498b920bfc2f4822d085500a63a685770b92011c0018095093200a42858af90a8601240d981b717562d1429382c502b202ea014c4fb0bda00a417882fe812b17240238003012a17b41df83dd0276030c3b882928187011c0d681b30342097421540958e9a15dc2e480470a16130402481b3035a188c0ea85270e35012602380030ee21cb451d903f04ce003c135404781ea011c02480b2810303bc08e905a809303d402380490316072a024c09501ea000c31186331476048c024808101460644056408181ea28ec28f807100f215a4001840b116a298c75584410f4e1e8c1d28527050e020204ac047156a03d2040c26d045216a202dc0391549))) (q (q (ReplayFast.packedGroup 6 0xf4035800f0e8a2a0a006c047002e007c0118383008a009c3ca805700360174009806b001a00ec0b9801505e60c7a00ac9150076148c077857901c61d1428583e305720acc4bf811e8027149c00f80470012004c02583cf001e0bb402a400f8a4e004c0048047003e012c1e78015002e008c1c18a890a460bcc18f8271199200b4007877700b6036c164832b097e23e2011c3830a4615e4010803900d61f7400a80511fee29f43ea82c903dd007e0018023002e015c018806d092e1c6443487eb006628044bc825500c60304614808b0106093409e8c270846007a019c32b006300c411f899b009e1f1a018c003002e237c031805712a61244022864d038e011c2bc805909de00cc2cc898701c61d140418b8d097a159c28e87d5215242ec4738b21078e115c06880cf03a60212011c003002e015c0238579048a01b424b807305e6038c3a2806512a6237c0188063130e16646c9815f005a008a032c07500c901ce02b806d092e091400b807300ea237c03180db0b3101d602b8497002e009c1a2882f05ce0cc2039c9670f8e018c173800080db08fc02e80678f8e019619589aa80bb013c029c99b06562832027c003004e015c23a869712a60bac326402381b6052200dc003092224ba00bc01700b2297200bc017003604e4022822d00b2008c0e181bd05e2013c0298523005604dc0b34053800602942b380d4809f04e400b80230386006c086807500a5008e00b80470036016409c8005121e04340c1804e802f006c00b8a5d008e15e4011805d0436019c01b806480cf011c0118579007a0196039804f808a013a02ec0450036005c023857900460014039804f804e1e541a780528047011400d801714ba0e0409c80270f2a011c291806700d201740118005027e06ac1fc81710a0a1ddc02781e3128a0a22027c003008e03bc0be906f045a0b42011c003008e011400d801714ba019c034805d00460e0409c80ef0af21adc10d865f009e05f407e8285018a050c0368a9b02e20534111854f00ca040c116819a80db148c2bc83df02a201e4285405d80060e042bc801d077e001410d80fd050a104c0a880790fa9008e00180570922254c1958a00802f000c02b8023002e12444a9832d1401008e0d3811311160aac00180570922125c24289f7077e156200dc05d01b6006c12684ec8037017400d818d00462a0403680510096080a011c00300ba008c126821b20d6006c0c68823217601f2011ca5d0046000c02380ef0036063402e8579010601cc040853700ae144c2398a5f0afe217441a8045004e1e5403680e100a2012c505847106661a2c467835900a50206082803900fb3fdc0364073897a159c28e90bb115a1d7c078405d8036063402380590106014c03a805d00e6159c85480798232008203ac045004e1e541a7876b217501ce00d818d008e0164029808314ba04e42bc81c30382017425e851d21761c8c2fb822d04e9017602280270f2a0d3a00dc0590035009628587d500f9006e0018045171a148c09c8083004a006c27d84c3097a245475a83fe804b29741c080830a4604e4023850701c60ffc03486cd023203fa00dc0030036011409c8b8d0056009452e824d033d009652e8381004a008e12682b48037297400d822d0045006e0018a5d0036090c0238045171a0e0409c802b0a4615e402e813f0e2e142c1e08187049a078c032c01b0142045406f81c50206032a02eca5d049a086a015c52300ce0f0c18a802b070d016e0018333004e015c02389530c9a261c248850d064a132402a873d12450166194832f0c99014e00180570a26125c02989530c9a15fc42e883509de261c3268027008e0c943e383551246015402c40278006016c475864d00ae254c2488555008e29944a885150e3a15fc430887b064a1d74013892280b708b4001832b00ae011c022805b03ce023c02e8a65058e10ac50084bb141901761958a2c80b70cac0018057140226ac4df82df0c06092c19e885080b3159c01080ef0209015e02290af0715014e00185570aaa25aa023c127008b000c0f581230af620cc2924043824619ca01bc003120100c641287210c9900b628e8a7c8053258c5068a2d012e26aa013c27902ee0b3c21581e100e6050c0a082408047068c0be81e2803b148c4e94017800607940ec906f123d003e1c1806b07860fe2001c0470006003c0dd8145008e003c49a8003037606bc10c813508860e5c52e892902ba0b9413b86a9012a033402085430a7a103c0fa802314ce0e8c0b68127002e1b340f38129003a0daa011c00f1252049c0238003001e24d464581bb035e086435481f50a86110c172809504ee15a40118a5d1252008448181e7070600b400185988047008c007818e8047011c00789350052000c0dd81af043204d4221839714ba322c17789290af215a4172808104ee1aa403280410a8607d408c890303ce01dc27981ef002e008c343802714ce0e8c2918ab905ae1c4c38a832b03a1009e24b88e88047003c494801d0902125c503401d808e003c00181bb14ba06bc014852314f60bcc0bc401787060fbc44a400f8006010c0078499015a22d404a400f8006005c4f380b3003a02ec614802900862eb4023805302c2003c091806100b60ebc11d87a50072053a007c003002e279c0598cb1003a343c03a8043097200a46fe80470832) (ReplayFast.packedGroup 6 0xf402b807b003238ec2fe8423002d002e00180270012015c01e8343029602440838575004608b4013803d1a42002c675801f054e0a341528d331a362eec671400b804e00f40054023804e000c02b803d1a1e03dc03888ba8013000c0138091068600f408383970166001401180091a42002e675837105320a3468e82b31a3500260018027072e02440598057007a0d0c0a58575001214e42a680250ba60252004c003004e02441cb80b30686041c012857500160274004803700c1002e00580f300fe199c03c4025804e001401e821b00f6365415382a51c8201746ae4023804e007408381270af61ed40758a28803f009c0c2808d007a10ac0178d2100ca158c093401d8656000a008c05d0571000e32683250005003e2ea8072800700d4475800300861ed41c540038af6003c0088003005e027a001c003001e00440368e5502ee105a008c003001e010c3a080110c92077c20b4011804e1554008856b10c6224c001800f00861d0432e804502163b3420b81df0d1600c400f88db09de216a008c003002202040218523001e1d040858777003a009c30188631126000c02585d30102010c291800f0e82042c3bb80c30502197402288db00ea007c4c2803114c21a2c015842b05e500462bd8003001e010c3a086490141003e01a88ea8007009c2bd860310ba2114022804300360154001800f19b63354027801311b625bc078801f073226142c78523077e017c1fd400f804e003c07280b0801f003c3264003804e01542bd801b050206143018863112621a43f580450086022c009802511b6007c03180030056029c0f1816f00de04242fe861f0c4e1d9c01180110d1622c403b894280df007c140805f09da02fc03e808f01f61a92015c0270af6000c0c2860310d21fac02286330056042402f8069024e02fc0bd8177011e03e4064826e80c7009c301885d108a236c0788985003e25bc02280430092029c04283990a4618cc5304049804e435c6ff4025804e15ec00d808b00260154301886311260114027800f004a01246ff801f003a216c4298e2c8093009c0228245014e069c07b80b5068e0432012c027009e01146ce801d053238b2007c0270af6006c02187410c06218c449800f04360914031400f8af6000c02480550086003c05381a701ee132a007c0430af6000c29180490036004c02a8741050205940f1816f004a01bc00780ca80df009c00d89f51de205dc0934025804e010c2bd80030a46006c3a0860310c6224c02280250196007405e402583c605bc02180030a46012400d874105020594007c2b5004a01bc0074055804e010c2bd801b0e8206140b2860310c6224c046839700aa022c002821b048a004c042806380c61a2c050c1df024d02162bd896f02fe0aa41ce40138026049a02ac027072e15ec301885f108201142148427014a013c20280050106199c64082a502fd010e4a8805504c6010a02ac043020e02b2021c043002901260018048806b0214013864d0f8e0e2c02a801f017600d4130888c810b009c3e380d5007a048c0508672805b0e1c04183fe804f009c195802c80b701b41068300801f003c00d401d8656016c1c5801d00b600540b2803b005a0cbc04285672176020c062408580b6005400d8765005a261c2868325024e077c3e3868b003e00d202dc02d003a059406887b50ee61dc42b1804f007a048c2c480c500b6021453089870e42391202dc0a30eaa02bc02d8d30810b021406e85d301ce018206ec0dd1c9d0316027801d21763b3408080c5065e393c00280dd854e367206dc04100720432068c57b024602b2035c1010206025200ec1110ac615cc3a4876b003a01ac09885d9034a185c44e81950b0a3e5c3958ecb05ee034428c8e9f20520b6c08a802e80d71dac035876b003a0444091857b0432036c17b80df0855036e06d876b003a158c2b981f90f46161c3958f9b097a03fc0fe808d03da153c23080dc82231dac00a410980060422085c5d1009501c60d380a680c3174c03880611121042607a8083077e132a024c3bf01e90036024800c81ff042c00640fd82ae003207bc3110019000e001830d001903d60068003061503c6092800c81cf000c1d840e5956a003206fc00312d9036e006800305c1035e006800305a903560018a1b0019034600182d30019033e0068003059503364dd800c8197279c00640c5801a000c14740c380060a0c00640c184fa003201ac035001902f6270800c81770d4400640b591460032059c0bd001902c6779800c815f21b400640ad80061492055c1990019029e059800c814b003400182488143100c0064097801a000c11a4095801a000c113409388a20032042c0031ef502060018221001901f64c4800c80f3000c88140758eb60032039c00d000607ea038c1f7001901b600181f3001901ae006800303e101960018f3480c73c3c0064061801a000c840405d8006207a02dd0770019015e12c800c80ab1a4c00640518cca0032027c6610019012e00185c50019011e23c800c808b123c006403d8926003201dc49b001900ce367800c80631b44006402d8006254a013c0031401008e369800c803f093c006401d80e2003200dc0610019005e36a800c802b28ec006401382f602e2007c0fb024d003600680270f2a0114279400d802e007c1c18523008e15e4006818d003a)) (q (ReplayFast.packedGroup 5 0xadc02d80a7018e033417880c104fd003e0078da10552350a007c2a7054a3582005c76b0021002600b8001001a016402480f5175a2eac00d8015001e1e9400c86b7001200142ea806b1a9a42b4005401980020034327835b02160062007c0490002003407a801500361d0404b800f0031005e000800d00b2012407a821b000a005a006c03b008a010a000c059000e128c01180ef009211cc00083bf005219745188015001a1d0404b85230eee008407e82dd020a00943458551148a00c444b889910e620c42c1802f005600cc02340298052003600384a300460efc00d8015001a148c08d8a1902320132014c023077e0084012802300423f840778001077e047c73284f901c200b4014826f09da01a40534029804603bc08f80e304be00041df802301de047c27c802d0042001c041804900ce00d40148df1195a012c6f6402980e220da00ec01d0051000e0498002804f03ac013404b8846009a024c0570005011e00e8ac6808b011c0134043803a2c7201fc01d145900f600e8962806f00745144035866e000a019c33d000500be1be80028057007455940018056000c00384a307e6008c0008057077e2d6c00d80150ee20134655811906ee32b2000c023000e0fcc25183bf0056000404d809900660e04017821a80670e042e480d7005f00543b18025007e02da000c003004e00ac000800707d2015c1df8d0d084600bc68940018046001c1f983f709460efc054802b000100be0c480808057001c25180150c6609a2000c00300ae2ce400d80150ee20134000811906ee3092011c0070946049a003c00700460efc0158a59023a0092015c0070246008c1df802f139a00ac540402f82460094015c00d004100960918915022e006c00a85230099001e00e800712c5008e00e800712c6007e116801d004e048c00f817b0172287c0908a16803f048c00d40198f86380a00bc0491961002e77882a91c0500260018027007a015c6de86ff1bb5001e0338027000600f402b85750686052c004800b002e001c00f80a700f6365414c8e23036606c400c401f804e000c1a1803d00ae37bc35b807703ad001e0018027068600f402b801f000e030c0288dfe803f01ec07b80710031001e0138003007a015c6588027000600f402b8df3071e005c0488343010e0224024835b1b7a04b400f87f10c1e043c07480d9000e203c0e68641019d007e0138003007a015c024835b1b7a37cc21187e911263f3c02f83fd0bfa02ac01982311b4d005e001802701220d0c01e805701da3edc2b787f101161fa44498fcf00be005c1fe88c91be601242fe80ab06b6108c0198da7046236f200bc0270006) (ReplayFast.packedGroup 3 0x6007c0004003824e15ec01e8027006e1ed400e8589000d00060028123000a15ec000803d00a6009c00180370f6a00fa002c0590002002407a800b000a003407b810c801b0024038800b802a148c00080f5001a149c005800f0ece1dac54d810d07f20ae41e1822d0072006c093811d02f603e2007c00101ea00240068601001e004415380131c620c2406d400b802a000407a800d0016003c02080110027006c00080f5001a08b4153828d1c42031c00980d28023000400680f5001e180400a801b001201646d08d8d045a0a4418481851b0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28810 : (runProg 6 (evenMask 217) (s28810,get4 s28810 0) p28810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h64 h70 h76 h78 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,(R (R (R Z5034 u12 12) u76 76) u126 126),Z1111,Z1111⟩,⟨Z1888,Z6782,Z1888,Z1888⟩,⟨Z2636,Z7675,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1305 u90 90),(R Z5421 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2056 8),(R Z6940 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2781 u126 126)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4112 u12 12) u76 76),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u30 Z1468 30),(R Z5784 u126 126),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2236 107),Z7101,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2893⟩,⟨⟨Z1001,(R (R Z4955 u12 12) u76 76),Z1001,Z1001⟩,⟨(R u128 Z1658 128),Z6190,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7432,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3599,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1152,(R (R Z5050 u12 12) u76 76),Z1152,Z1152⟩,⟨Z1959,Z6818,Z1959,Z1959⟩,⟨Z2663,Z7721,Z2663,Z2663⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3858,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1322 26),(R (R Z5549 u87 87) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2078,(R Z6966 u70 70),Z2078,Z2078⟩,Z2816⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4408 u87 87),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u30 Z1523 30),(R Z5850 u126 126),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2274 107),Z7146,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u26 Z2965 26)⟩,⟨⟨Z1023,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1023,Z1023⟩,⟨Z1768,Z6406,Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z7477,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1172,(R (R Z5233 u87 87) u126 126),Z1172,Z1172⟩,⟨(R Z1991 u70 70),Z6845,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2681,Z7806,Z2681,Z2681⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3884,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1394,(R Z5685 u126 126),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6990 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2846⟩,⟨⟨(R Z930 u90 90),Z4636,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1579,Z5998,Z1579,Z1579⟩,⟨(R u109 Z2321 109),Z7194,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z1040,(R (R Z5001 u12 12) u76 76),Z1040,Z1040⟩,⟨(R u107 Z1818 107),Z6642,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z7574,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3760,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1242,Z5293,Z1242,Z1242⟩,⟨Z2034,(R Z6890 u70 70),Z2034,Z2034⟩,Z2748⟩,⟨⟨(R u107 Z556 107),(R (R Z4089 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1415 26),(R Z5745 u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2212 43),(R Z7032 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2872⟩,⟨⟨(R Z983 u87 87),(R (R Z4934 u12 12) u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1605,(R Z6078 u70 70),Z1605,Z1605⟩,⟨(R u109 Z2357 109),Z7281,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3082⟩,⟨⟨Z1095,(R (R Z5017 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1869,Z6734,Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z7644,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1115 30),(R (R Z5038 u12 12) u76 76),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u45 Z1904 45),Z6788,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2645,Z7680,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z260 8),Z3820,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u26 Z1310 26),(R Z5522 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2060,(R Z6944 u70 70),Z2060,Z2060⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z746 u16 16),(R (R Z4120 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1505,Z5792,Z1505,Z1505⟩,⟨(R u107 Z2240 107),Z7108,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u113 Z2924 113)⟩,⟨⟨Z1005,(R (R Z4959 u12 12) u76 76),Z1005,Z1005⟩,⟨(R u128 Z1669 128),Z6306,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7442,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1156,(R (R (R Z5054 u12 12) u76 76) u126 126),Z1156,Z1156⟩,⟨Z1966,Z6823,Z1966,Z1966⟩,⟨Z2669,Z7750,Z2669,Z2669⟩⟩,⟨⟨(R u8 Z354 8),Z3863,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R (R Z5570 u87 87) u126 126),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨Z2086,(R Z6971 u70 70),Z2086,Z2086⟩,Z2827⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4520,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 (R u26 Z1530 26) 30),(R Z5866 u126 126),(R u30 (R u26 Z1530 26) 30),(R u30 (R u26 Z1530 26) 30)⟩,⟨(R u45 Z2301 45),Z7152,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨Z1028,(R (R (R Z4976 u12 12) u76 76) u87 87),Z1028,Z1028⟩,⟨Z1772,Z6466,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z7507,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1207 8),(R Z5256 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1995 u70 70),Z6858,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2708 113),Z7834,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4056 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,Z5701,Z1399,Z1399⟩,⟨Z2176,(R Z6997 u70 70),Z2176,Z2176⟩,Z2853⟩,⟨⟨(R Z934 u90 90),(R (R Z4921 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1583,Z6010,Z1583,Z1583⟩,⟨(R u109 Z2325 109),Z7227,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z1064,(R (R Z5005 u12 12) u76 76),Z1064,Z1064⟩,⟨(R u107 Z1830 107),(R Z6718 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),Z7591,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u128 (R Z3314 u126 126) 128)⟩⟩,⟨⟨⟨Z183,Z3764,Z183,Z183⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5330 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2043,(R Z6896 u70 70),Z2043,Z2043⟩,Z2754⟩,⟨⟨(R u45 Z631 45),(R (R Z4097 u12 12) u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1426 26),Z5756,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2222 43),Z7074,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2876⟩,⟨⟨Z989,(R (R Z4940 u12 12) u76 76),Z989,Z989⟩,⟨Z1617,(R Z6090 u70 70),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7405,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u128 Z3090 128)⟩,⟨⟨Z1099,(R (R Z5022 u12 12) u76 76),Z1099,Z1099⟩,⟨Z1875,Z6738,Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z7649,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,(R (R Z5042 u12 12) u76 76),Z1134,Z1134⟩,⟨(R u109 Z1930 109),Z6800,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2649,Z7690,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z308 8),Z3828,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u30 (R u26 Z1314 26) 30),(R Z5539 u87 87),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨(R u8 Z2064 8),(R Z6953 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2795⟩,⟨⟨(R u80 Z751 80),Z4240,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1510,Z5818,Z1510,Z1510⟩,⟨(R u43 Z2245 43),Z7113,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u113 Z2937 113)⟩,⟨⟨Z1009,(R (R Z4963 u12 12) u76 76),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6330,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z7449,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1161,Z5196,Z1161,Z1161⟩,⟨Z1970,Z6829,Z1970,Z1970⟩,⟨Z2673,Z7757,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z360 8),Z3874,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1371,(R Z5578 u87 87),Z1371,Z1371⟩,⟨(R Z2097 u72 72),(R Z6976 u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4548 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 (R Z1543 u14 14) 30),Z5958,(R u30 (R Z1543 u14 14) 30),(R u30 (R Z1543 u14 14) 30)⟩,⟨(R u45 Z2312 45),Z7160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨Z1032,(R (R Z4992 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1778,Z6476,Z1778,Z1778⟩,⟨(R u113 Z2519 113),Z7529,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1215 8),Z5269,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2020,Z6865,Z2020,Z2020⟩,⟨(R u113 Z2718 113),Z7843,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4076 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,(R Z5715 u126 126),Z1407,Z1407⟩,⟨Z2196,(R Z7011 u70 70),Z2196,Z2196⟩,(R Z2864 u64 64)⟩,⟨⟨Z958,(R (R Z4926 u12 12) u76 76),Z958,Z958⟩,⟨Z1588,Z6022,Z1588,Z1588⟩,⟨Z2329,Z7236,Z2329,Z2329⟩,Z3047⟩,⟨⟨Z1077,(R (R Z5009 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1849,(R Z6723 u70 70),Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z7618,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3320⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3773,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1280,(R (R Z5338 u87 87) u126 126),Z1280,Z1280⟩,⟨Z2048,(R Z6904 u70 70),Z2048,Z2048⟩,Z2760⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4102 u12 12) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1448,(R Z5766 u126 126),Z1448,Z1448⟩,⟨(R u107 Z2226 107),Z7079,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z2880 128)⟩,⟨⟨Z993,(R (R Z4944 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1623 u87 87),Z6124,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7418,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u30 Z1103 30),(R (R Z5026 u12 12) u76 76),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1879,Z6744,Z1879,Z1879⟩,⟨(R u113 Z2612 113),Z7663,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z5046 u12 12) u76 76),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1943,Z6812,Z1943,Z1943⟩,⟨Z2653,Z7706,Z2653,Z2653⟩⟩,⟨⟨Z341,Z3832,Z341,Z341⟩,⟨(R u30 (R u26 Z1318 26) 30),(R Z5544 u87 87),(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨(R u8 Z2068 8),(R Z6960 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2809⟩,⟨⟨(R u80 Z756 80),Z4338,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1516 u94 94),Z5842,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2269 107),Z7118,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2957⟩,⟨⟨Z1019,(R (R (R Z4968 u12 12) u76 76) u87 87),Z1019,Z1019⟩,⟨Z1742,Z6338,Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z7466,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1166,(R Z5223 u87 87),Z1166,Z1166⟩,⟨Z1981,Z6841,Z1981,Z1981⟩,⟨Z2677,Z7764,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z369 8),Z3880,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6980 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2840⟩,⟨⟨Z883,Z4572,Z883,Z883⟩,⟨Z1575,Z5982,Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z7167,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u43 Z3007 43)⟩,⟨⟨Z1036,(R (R Z4997 u12 12) u76 76),Z1036,Z1036⟩,⟨Z1782,Z6502,Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z7568,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1221 8),Z5274,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2025,Z6872,Z2025,Z2025⟩,(R u113 Z2726 113)⟩,⟨⟨(R u43 Z530 43),(R (R Z4080 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1411,(R Z5730 u126 126),Z1411,Z1411⟩,⟨Z2202,(R Z7022 u70 70),Z2202,Z2202⟩,(R u128 Z2868 128)⟩,⟨⟨Z970,(R (R Z4930 u12 12) u76 76),Z970,Z970⟩,⟨Z1592,(R Z6052 u70 70),Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z7251,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z1090 u87 87),(R (R Z5013 u12 12) u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1862,(R Z6727 u70 70),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z7636,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3795,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1299,Z5377,Z1299,Z1299⟩,⟨Z2052,(R Z6933 u70 70),Z2052,Z2052⟩,Z2772⟩,⟨⟨(R u109 Z659 109),(R (R Z4106 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1464 u76 76),Z5773,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2230 107),Z7089,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z2884 128)⟩,⟨⟨Z997,(R (R (R Z4950 u12 12) u76 76) u126 126),Z997,Z997⟩,⟨(R u30 Z1627 30),Z6154,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7426,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3105⟩,⟨⟨Z1107,(R (R Z5030 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1884,Z6756,Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z7670,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u30 Z1112 30),(R (R Z5035 u12 12) u76 76),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1889,Z6783,Z1889,Z1889⟩,⟨Z2639,Z7676,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,(R Z5423 u87 87),Z1306,Z1306⟩,⟨Z2057,(R Z6941 u70 70),Z2057,Z2057⟩,(R Z2782 u126 126)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u30 Z1471 30),(R Z5786 u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2237 107),Z7102,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z1002,(R (R Z4956 u12 12) u76 76),Z1002,Z1002⟩,⟨(R u80 Z1659 80),Z6298,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7434,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1153,(R (R Z5051 u12 12) u76 76),Z1153,Z1153⟩,⟨Z1962,Z6819,Z1962,Z1962⟩,⟨Z2664,Z7742,Z2664,Z2664⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3859,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1323 26),(R Z5550 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2080,(R Z6967 u70 70),Z2080,Z2080⟩,Z2818⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4414 u87 87) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u30 (R u26 Z1524 26) 30),Z5851,(R u30 (R u26 Z1524 26) 30),(R u30 (R u26 Z1524 26) 30)⟩,⟨(R u107 Z2276 107),Z7147,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2975⟩,⟨⟨Z1024,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1024,Z1024⟩,⟨Z1769,Z6410,Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z7483,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3679,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1173,Z5247,Z1173,Z1173⟩,⟨(R Z1992 u70 70),Z6846,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2682 49),Z7819,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨Z1395,(R Z5696 u126 126),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6994 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2847⟩,⟨⟨(R Z931 u90 90),(R Z4704 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1580,Z6002,Z1580,Z1580⟩,⟨(R u109 Z2322 109),Z7196,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z1041,(R (R Z5002 u12 12) u76 76),Z1041,Z1041⟩,⟨(R u107 Z1819 107),Z6654,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z7575,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3761,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1245,(R Z5296 u126 126),Z1245,Z1245⟩,⟨Z2035,(R Z6891 u70 70),Z2035,Z2035⟩,Z2749⟩,⟨⟨(R u107 Z557 107),(R (R Z4091 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1417 26),(R Z5750 u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2213 43),Z7047,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2873⟩,⟨⟨(R Z984 u87 87),(R (R (R Z4935 u12 12) u76 76) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1610,(R Z6082 u70 70),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7285,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u128 Z3083 128)⟩,⟨⟨Z1096,(R (R Z5018 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1870,Z6735,Z1870,Z1870⟩,⟨(R u49 Z2578 49),Z7646,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R (R Z5039 u12 12) u76 76),Z1122,Z1122⟩,⟨(R u109 Z1918 109),Z6791,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,Z7682,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z263 8),Z3821,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1311 26),(R (R Z5530 u87 87) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2061,(R Z6947 u70 70),Z2061,Z2061⟩,Z2787⟩,⟨⟨(R Z747 u16 16),(R Z4200 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,Z5807,Z1506,Z1506⟩,⟨(R u107 Z2241 107),Z7110,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u113 Z2928 113)⟩,⟨⟨Z1006,(R (R Z4960 u12 12) u76 76),Z1006,Z1006⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6308,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u49 Z2490 49),Z7445,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1157,(R (R Z5055 u12 12) u76 76),Z1157,Z1157⟩,⟨Z1967,Z6824,Z1967,Z1967⟩,⟨Z2670,Z7754,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z356 8),Z3866,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1327 26),(R Z5573 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2087,(R Z6972 u70 70),Z2087,Z2087⟩,Z2830⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4524,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 (R u26 Z1532 26) 30),Z5867,(R u30 (R u26 Z1532 26) 30),(R u30 (R u26 Z1532 26) 30)⟩,⟨(R u45 Z2309 45),Z7153,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨Z1029,(R (R (R (R Z4977 u12 12) u76 76) u87 87) u126 126),Z1029,Z1029⟩,⟨Z1773,Z6470,Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z7510,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1209 8),Z5258,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1996,Z6861,Z1996,Z1996⟩,⟨(R u113 Z2712 113),Z7835,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z455,(R (R (R Z4068 u12 12) u76 76) u87 87),Z455,Z455⟩,⟨Z1401,(R Z5707 u126 126),Z1401,Z1401⟩,⟨Z2177,(R Z6998 u70 70),Z2177,Z2177⟩,Z2856⟩,⟨⟨Z936,(R (R Z4922 u12 12) u76 76),Z936,Z936⟩,⟨Z1584,Z6012,Z1584,Z1584⟩,⟨(R u109 Z2326 109),Z7228,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z1065,(R (R Z5006 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1833,(R Z6719 u70 70),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z7606,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3765,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1255 26),(R Z5332 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2044,(R Z6897 u70 70),Z2044,Z2044⟩,Z2756⟩,⟨⟨(R u45 Z633 45),(R (R Z4099 u12 12) u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u26 Z1428 26),(R Z5759 u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2223 43),Z7076,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z2877 128)⟩,⟨⟨Z990,(R (R Z4941 u12 12) u76 76),Z990,Z990⟩,⟨(R Z1619 u87 87),(R Z6094 u70 70),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7406,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u30 Z1100 30),(R (R Z5023 u12 12) u76 76),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1876,Z6740,Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z7650,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z5043 u12 12) u76 76),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u109 Z1931 109),Z6801,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,Z7691,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z309 8),Z3829,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1315 26),(R (R Z5540 u87 87) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2065 8),(R Z6954 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2796⟩,⟨⟨(R u80 Z752 80),(R Z4248 u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1513 u94 94),Z5819,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2247 43),Z7114,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2942⟩,⟨⟨Z1016,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6332,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2500 49),Z7451,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1163,Z5198,Z1163,Z1163⟩,⟨Z1972,Z6833,Z1972,Z1972⟩,⟨Z2674,Z7759,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z363 8),Z3875,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1387,(R (R Z5579 u87 87) u126 126),Z1387,Z1387⟩,⟨(R Z2099 u72 72),(R Z6977 u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,Z5970,Z1572,Z1572⟩,⟨(R u109 Z2313 109),Z7161,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2999⟩,⟨⟨Z1033,(R (R Z4994 u12 12) u76 76),Z1033,Z1033⟩,⟨Z1779,Z6478,Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z7552,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1217 8),Z5270,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2021,Z6869,Z2021,Z2021⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4077 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1408,Z5716,Z1408,Z1408⟩,⟨Z2197,(R Z7012 u70 70),Z2197,Z2197⟩,(R Z2865 u64 64)⟩,⟨⟨Z959,(R (R Z4927 u12 12) u76 76),Z959,Z959⟩,⟨Z1589,(R Z6042 u70 70),Z1589,Z1589⟩,⟨(R u45 Z2330 45),Z7238,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3052⟩,⟨⟨Z1078,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1078,Z1078⟩,⟨Z1850,(R Z6724 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z7619,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3322⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3774,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1292,(R Z5339 u87 87),Z1292,Z1292⟩,⟨Z2049,(R Z6905 u70 70),Z2049,Z2049⟩,Z2763⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4103 u12 12) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5769,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2227 107),Z7083,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z2881 128)⟩,⟨⟨Z994,(R (R Z4946 u12 12) u76 76),Z994,Z994⟩,⟨(R Z1624 u87 87),Z6146,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7419,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u30 Z1104 30),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1880,Z6745,Z1880,Z1880⟩,⟨(R u113 Z2613 113),Z7667,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z5047 u12 12) u76 76),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1949,Z6813,Z1949,Z1949⟩,⟨Z2654,Z7710,Z2654,Z2654⟩⟩,⟨⟨Z344,Z3833,Z344,Z344⟩,⟨(R u30 (R u26 Z1319 26) 30),(R Z5545 u87 87),(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨(R u8 Z2069 8),(R Z6961 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2810⟩,⟨⟨(R u80 Z758 80),(R Z4380 u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1517 u94 94),Z5843,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2270 107),Z7122,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2958⟩,⟨⟨Z1020,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1020,Z1020⟩,⟨Z1754,Z6344,Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z7474,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z5224 u87 87),Z1167,Z1167⟩,⟨Z1983,Z6842,Z1983,Z1983⟩,⟨Z2678,Z7797,Z2678,Z2678⟩⟩,⟨⟨(R u8 Z372 8),Z3881,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1391,Z5660,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6986 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2841⟩,⟨⟨Z906,Z4576,Z906,Z906⟩,⟨Z1576,Z5984,Z1576,Z1576⟩,⟨(R u109 Z2317 109),Z7190,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z1037,(R (R Z4998 u12 12) u76 76),Z1037,Z1037⟩,⟨Z1784,Z6528,Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z7571,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1223,(R Z5275 u126 126),Z1223,Z1223⟩,⟨Z2026,(R Z6886 u70 70),Z2026,Z2026⟩,Z2731⟩,⟨⟨(R u43 Z531 43),(R (R Z4082 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,Z5734,Z1412,Z1412⟩,⟨Z2203,(R Z7023 u70 70),Z2203,Z2203⟩,Z2869⟩,⟨⟨Z971,(R (R Z4931 u12 12) u76 76),Z971,Z971⟩,⟨Z1594,(R Z6054 u70 70),Z1594,Z1594⟩,⟨(R u45 Z2335 45),Z7255,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5014 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1864,(R Z6728 u70 70),Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z7637,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1301 u90 90),Z5398,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2053 8),(R Z6934 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2773⟩,⟨⟨(R u109 Z660 109),(R (R Z4107 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5776,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u107 Z2232 107),Z7090,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2885⟩,⟨⟨Z998,(R (R Z4951 u12 12) u76 76),Z998,Z998⟩,⟨(R u30 Z1636 30),Z6158,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2435,Z7428,Z2435,Z2435⟩,(R u45 Z3108 45)⟩,⟨⟨Z1108,(R (R Z5031 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1885,Z6758,Z1885,Z1885⟩,⟨Z2626,Z7671,Z2626,Z2626⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u30 Z1113 30),(R (R Z5036 u12 12) u76 76),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1890,Z6785,Z1890,Z1890⟩,⟨Z2640,Z7678,Z2640,Z2640⟩⟩,⟨⟨(R Z244 u70 70),Z3817,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u30 (R u26 Z1308 26) 30),(R (R Z5429 u87 87) u126 126),(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨(R u8 Z2058 8),(R Z6942 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2784 u126 126)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R (R Z4116 u12 12) u76 76) u126 126),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1477,(R Z5788 u126 126),Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z7103,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2916⟩,⟨⟨Z1003,(R (R Z4957 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u128 Z1660 128),Z6302,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7436,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1154,Z1154⟩,⟨Z1964,Z6821,Z1964,Z1964⟩,⟨Z2667,Z7746,Z2667,Z2667⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3860,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u30 (R u26 Z1324 26) 30),(R Z5566 u87 87),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨Z2081,(R Z6968 u70 70),Z2081,Z2081⟩,Z2819⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4416 u87 87) u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u30 (R u26 Z1526 26) 30),Z5859,(R u30 (R u26 Z1526 26) 30),(R u30 (R u26 Z1526 26) 30)⟩,⟨(R u45 Z2299 45),Z7148,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2986⟩,⟨⟨Z1026,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1026,Z1026⟩,⟨Z1770,Z6442,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z7502,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1201,Z5248,Z1201,Z1201⟩,⟨(R Z1993 u70 70),Z6856,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2688 49),Z7821,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,Z5699,Z1397,Z1397⟩,⟨Z2155,(R Z6995 u70 70),Z2155,Z2155⟩,Z2850⟩,⟨⟨Z932,Z4720,Z932,Z932⟩,⟨Z1581,Z6006,Z1581,Z1581⟩,⟨(R u109 Z2323 109),Z7200,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z1042,(R (R Z5003 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R Z6713 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z7576,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u128 (R Z3312 u126 126) 128)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3762,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5304,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2038,(R Z6893 u70 70),Z2038,Z2038⟩,Z2750⟩,⟨⟨(R u107 Z558 107),(R (R Z4092 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1422,Z5751,Z1422,Z1422⟩,⟨(R u43 Z2214 43),Z7068,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z2874 128)⟩,⟨⟨(R Z985 u87 87),(R (R Z4936 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1611,(R Z6086 u70 70),Z1611,Z1611⟩,⟨(R u109 Z2360 109),Z7399,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u30 Z1097 30),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1873,Z6736,Z1873,Z1873⟩,⟨(R u49 Z2579 49),Z7647,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1125,Z1125⟩,⟨(R u109 Z1924 109),Z6794,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,Z7683,Z2647,Z2647⟩⟩,⟨⟨(R Z272 u14 14),Z3826,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 (R u26 Z1312 26) 30),(R Z5531 u87 87),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨(R u8 Z2062 8),(R Z6949 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2791⟩,⟨⟨(R Z748 u16 16),Z4212,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,(R Z5814 u126 126),Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z7111,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u113 Z2930 113)⟩,⟨⟨Z1007,(R (R Z4961 u12 12) u76 76),Z1007,Z1007⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6310,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2491 49),Z7447,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1159,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1159,Z1159⟩,⟨Z1968,Z6825,Z1968,Z1968⟩,⟨Z2671,Z7755,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z357 8),Z3868,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1360,(R (R Z5575 u87 87) u126 126),Z1360,Z1360⟩,⟨Z2089,(R Z6974 u70 70),Z2089,Z2089⟩,Z2834⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4540,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1534 30),(R Z5954 u70 70),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2310 45),Z7158,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z2996 u90 90)⟩,⟨⟨Z1030,(R (R (R Z4978 u12 12) u76 76) u87 87),Z1030,Z1030⟩,⟨Z1774,Z6472,Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z7525,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3250⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1210,Z5265,Z1210,Z1210⟩,⟨Z2017,Z6863,Z2017,Z2017⟩,⟨(R u113 Z2713 113),Z7837,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,(R (R Z4073 u12 12) u76 76),Z459,Z459⟩,⟨Z1403,Z5711,Z1403,Z1403⟩,⟨Z2178,(R Z6999 u70 70),Z2178,Z2178⟩,Z2859⟩,⟨⟨Z941,(R (R (R Z4923 u12 12) u76 76) u87 87),Z941,Z941⟩,⟨Z1586,Z6014,Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z7232,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z1067,(R (R Z5007 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1837,(R Z6720 u70 70),Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z7612,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u128 (R Z3316 u126 126) 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3767,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1258 26),(R Z5333 u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2046,(R Z6898 u70 70),Z2046,Z2046⟩,Z2757⟩,⟨⟨(R u45 Z634 45),(R (R Z4100 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1444,Z5763,Z1444,Z1444⟩,⟨(R u43 Z2224 43),Z7077,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2878⟩,⟨⟨Z991,(R (R Z4942 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1620 u87 87),Z6118,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7411,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3093⟩,⟨⟨Z1101,(R (R Z5024 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1877,Z6742,Z1877,Z1877⟩,⟨(R u113 Z2604 113),Z7660,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u94 94),(R (R Z5044 u12 12) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1936 109),Z6808,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2651,Z7692,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z310 8),Z3830,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1316 26),(R Z5541 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2066,(R Z6955 u70 70),Z2066,Z2066⟩,Z2797⟩,⟨⟨(R u80 Z753 80),Z4252,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1514 u94 94),Z5828,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2248 43),Z7115,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2946⟩,⟨⟨Z1017,(R (R Z4965 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6334,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z7462,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1164,Z5201,Z1164,Z1164⟩,⟨Z1975,Z6837,Z1975,Z1975⟩,⟨Z2675,Z7761,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z365 8),Z3876,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1388,(R Z5580 u87 87),Z1388,Z1388⟩,⟨(R Z2100 u72 72),(R Z6978 u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4560,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,Z5972,Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z7163,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 Z3002 43)⟩,⟨⟨Z1034,(R (R Z4995 u12 12) u76 76),Z1034,Z1034⟩,⟨Z1780,Z6482,Z1780,Z1780⟩,⟨Z2522,Z7557,Z2522,Z2522⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1218 8),Z5271,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2022,Z6870,Z2022,Z2022⟩,(R u113 Z2720 113)⟩,⟨⟨Z512,(R (R Z4078 u12 12) u76 76),Z512,Z512⟩,⟨Z1409,Z5722,Z1409,Z1409⟩,⟨Z2200,(R Z7016 u70 70),Z2200,Z2200⟩,(R Z2866 u64 64)⟩,⟨⟨Z960,(R (R Z4928 u12 12) u76 76),Z960,Z960⟩,⟨Z1590,(R Z6044 u70 70),Z1590,Z1590⟩,⟨(R u45 Z2331 45),Z7240,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z1088,(R (R Z5011 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1853,(R Z6725 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z7623,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1293,Z5362,Z1293,Z1293⟩,⟨Z2050,(R Z6913 u70 70),Z2050,Z2050⟩,Z2764⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4104 u12 12) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1461 u90 90),Z5770,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2228 107),Z7085,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2882⟩,⟨⟨Z995,(R (R Z4947 u12 12) u76 76),Z995,Z995⟩,⟨Z1625,Z6148,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7423,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3098⟩,⟨⟨Z1105,(R (R Z5028 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1881,Z6746,Z1881,Z1881⟩,⟨(R u113 Z2614 113),Z7668,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3551,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1149,(R (R Z5048 u12 12) u76 76),Z1149,Z1149⟩,⟨Z1955,Z6814,Z1955,Z1955⟩,⟨Z2661,Z7714,Z2661,Z2661⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3840,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u30 (R u26 Z1320 26) 30),(R Z5546 u87 87),(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨Z2076,(R Z6964 u70 70),Z2076,Z2076⟩,Z2813⟩,⟨⟨Z764,(R Z4384 u87 87),Z764,Z764⟩,⟨(R u30 (R u26 Z1520 26) 30),(R Z5845 u126 126),(R u30 (R u26 Z1520 26) 30),(R u30 (R u26 Z1520 26) 30)⟩,⟨(R u107 Z2271 107),Z7131,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u26 Z2959 26)⟩,⟨⟨Z1021,(R (R (R Z4970 u12 12) u76 76) u87 87),Z1021,Z1021⟩,⟨Z1755,Z6402,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z7475,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1169,(R Z5225 u87 87),Z1169,Z1169⟩,⟨Z1986,Z6843,Z1986,Z1986⟩,⟨Z2679,Z7798,Z2679,Z2679⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3882,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1392,Z5662,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6987 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2843⟩,⟨⟨Z921,(R Z4584 u126 126),Z921,Z921⟩,⟨Z1577,Z5990,Z1577,Z1577⟩,⟨(R u109 Z2319 109),Z7191,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z1038,(R (R Z4999 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u43 Z1789 43),Z6606,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z7572,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u128 Z3307 128)⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1238,Z5276,Z1238,Z1238⟩,⟨Z2029,(R Z6888 u70 70),Z2029,Z2029⟩,Z2734⟩,⟨⟨(R u107 Z551 107),(R (R Z4084 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,Z5735,Z1413,Z1413⟩,⟨Z2204,(R Z7024 u70 70),Z2204,Z2204⟩,Z2870⟩,⟨⟨Z972,(R (R Z4932 u12 12) u76 76),Z972,Z972⟩,⟨Z1599,(R Z6056 u70 70),Z1599,Z1599⟩,⟨(R u45 Z2337 45),Z7266,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z1093,(R (R Z5015 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1866,(R Z6729 u70 70),Z1866,Z1866⟩,⟨Z2574,Z7638,Z2574,Z2574⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1302 u90 90),(R Z5401 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2054,(R Z6936 u70 70),Z2054,Z2054⟩,Z2776⟩,⟨⟨(R u109 Z663 109),(R (R Z4108 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,(R Z5777 u126 126),Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z7095,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z2886 128)⟩,⟨⟨Z999,(R (R (R Z4952 u12 12) u76 76) u87 87),Z999,Z999⟩,⟨(R (R Z1650 u16 16) u64 64),Z6174,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z7429,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u30 Z1109 30),(R (R Z5032 u12 12) u76 76),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1886,Z6779,Z1886,Z1886⟩,⟨Z2628,Z7673,Z2628,Z2628⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z5037 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u45 Z1892 45),Z6787,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2641,Z7679,Z2641,Z2641⟩⟩,⟨⟨(R u8 Z251 8),Z3818,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u26 Z1309 26),(R Z5521 u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2059 8),(R Z6943 u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2785 u126 126)⟩,⟨⟨Z724,(R (R Z4118 u12 12) u76 76),Z724,Z724⟩,⟨Z1503,Z5791,Z1503,Z1503⟩,⟨(R u107 Z2239 107),Z7104,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z1004,(R (R Z4958 u12 12) u76 76),Z1004,Z1004⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6304,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7438,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z1155,(R (R Z5053 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1965,Z6822,Z1965,Z1965⟩,⟨Z2668,Z7748,Z2668,Z2668⟩⟩,⟨⟨(R Z352 u87 87),Z3861,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R Z5567 u87 87),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨Z2083,(R Z6969 u70 70),Z2083,Z2083⟩,Z2821⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4420 u87 87),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u30 Z1528 30),(R Z5860 u126 126),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2300 45),Z7149,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z2993 u126 126)⟩,⟨⟨Z1027,(R (R (R Z4975 u12 12) u76 76) u87 87),Z1027,Z1027⟩,⟨Z1771,Z6462,Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z7506,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1204 8),Z5255,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1994 u70 70),Z6857,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2694 49),Z7833,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4054 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R Z5700 u126 126),Z1398,Z1398⟩,⟨Z2175,(R Z6996 u70 70),Z2175,Z2175⟩,Z2852⟩,⟨⟨(R Z933 u90 90),(R Z4732 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1582,Z6008,Z1582,Z1582⟩,⟨(R u109 Z2324 109),Z7215,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z1063,(R (R Z5004 u12 12) u76 76),Z1063,Z1063⟩,⟨(R u107 Z1828 107),(R Z6716 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z7583,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u128 (R Z3313 u126 126) 128)⟩⟩,⟨⟨⟨Z177,Z3763,Z177,Z177⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5328 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2041,(R Z6895 u70 70),Z2041,Z2041⟩,Z2751⟩,⟨⟨(R Z559 u76 76),(R (R Z4096 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u26 Z1424 26),Z5754,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2221 43),Z7070,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u128 Z2875 128)⟩,⟨⟨(R Z988 u87 87),(R (R (R Z4938 u12 12) u76 76) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1614,(R Z6088 u70 70),Z1614,Z1614⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7401,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u128 Z3089 128)⟩,⟨⟨Z1098,(R (R Z5020 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1874,Z6737,Z1874,Z1874⟩,⟨(R u49 Z2588 49),Z7648,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R (R Z5041 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z6796,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,Z7685,Z2648,Z2648⟩⟩,⟨⟨Z300,Z3827,Z300,Z300⟩,⟨(R u30 (R u26 Z1313 26) 30),(R Z5532 u87 87),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨Z2063,(R Z6951 u70 70),Z2063,Z2063⟩,Z2793⟩,⟨⟨(R Z749 u16 16),Z4224,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,Z5815,Z1509,Z1509⟩,⟨(R u43 Z2244 43),Z7112,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z1008,(R (R Z4962 u12 12) u76 76),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6312,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z7448,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,(R Z5194 u87 87),Z1160,Z1160⟩,⟨Z1969,Z6827,Z1969,Z1969⟩,⟨Z2672,Z7756,Z2672,Z2672⟩⟩,⟨⟨(R u8 Z359 8),Z3873,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1365,(R Z5576 u87 87),Z1365,Z1365⟩,⟨Z2092,(R Z6975 u70 70),Z2092,Z2092⟩,(R Z2835 u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4546 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 (R u26 Z1537 26) 30),(R Z5956 u70 70),(R u30 (R u26 Z1537 26) 30),(R u30 (R u26 Z1537 26) 30)⟩,⟨(R u45 Z2311 45),Z7159,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z1031,(R (R Z4991 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1775,Z6474,Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z7526,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1211 8),Z5267,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2018,Z6864,Z2018,Z2018⟩,⟨(R u113 Z2714 113),Z7838,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4075 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1404,Z5714,Z1404,Z1404⟩,⟨Z2179,(R Z7010 u70 70),Z2179,Z2179⟩,Z2863⟩,⟨⟨Z957,(R (R Z4925 u12 12) u76 76),Z957,Z957⟩,⟨Z1587,Z6018,Z1587,Z1587⟩,⟨(R u109 Z2328 109),Z7234,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z1076,(R (R Z5008 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1840,(R Z6721 u70 70),Z1840,Z1840⟩,⟨(R u113 Z2552 113),Z7615,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3318⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3769,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1261 26),(R Z5335 u87 87),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2047,(R Z6899 u70 70),Z2047,Z2047⟩,Z2759⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4101 u12 12) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1446,Z5764,Z1446,Z1446⟩,⟨(R u43 Z2225 43),Z7078,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2879⟩,⟨⟨Z992,(R (R Z4943 u12 12) u76 76),Z992,Z992⟩,⟨(R Z1622 u87 87),Z6122,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7417,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u128 Z3095 128)⟩,⟨⟨Z1102,(R (R Z5025 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1878,Z6743,Z1878,Z1878⟩,⟨(R u113 Z2605 113),Z7661,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R (R Z5045 u12 12) u76 76) u126 126),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1939,Z6811,Z1939,Z1939⟩,⟨Z2652,Z7695,Z2652,Z2652⟩⟩,⟨⟨Z320,Z3831,Z320,Z320⟩,⟨(R u26 Z1317 26),(R Z5543 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2067 8),(R Z6959 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2807⟩,⟨⟨(R u80 Z755 80),Z4312,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1515 u94 94),Z5839,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2250 43),Z7116,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2947⟩,⟨⟨Z1018,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1018,Z1018⟩,⟨Z1731,Z6336,Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z7464,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1165,Z5207,Z1165,Z1165⟩,⟨Z1980,Z6840,Z1980,Z1980⟩,⟨Z2676,Z7763,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z366 8),Z3878,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1389,(R Z5585 u87 87),Z1389,Z1389⟩,⟨(R Z2101 u72 72),(R Z6979 u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1574,Z5978,Z1574,Z1574⟩,⟨(R u109 Z2315 109),Z7164,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z1035,(R (R Z4996 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1781,Z6486,Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z7567,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1220 8),Z5273,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2023,Z6871,Z2023,Z2023⟩,(R u113 Z2725 113)⟩,⟨⟨(R u43 Z525 43),(R (R Z4079 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1410,Z5728,Z1410,Z1410⟩,⟨Z2201,(R Z7018 u70 70),Z2201,Z2201⟩,Z2867⟩,⟨⟨Z962,(R (R Z4929 u12 12) u76 76),Z962,Z962⟩,⟨Z1591,(R Z6050 u70 70),Z1591,Z1591⟩,⟨(R u45 Z2332 45),Z7246,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z1089 u87 87),(R (R Z5012 u12 12) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1856,(R Z6726 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z7633,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1296,Z5376,Z1296,Z1296⟩,⟨Z2051,(R Z6915 u70 70),Z2051,Z2051⟩,Z2770⟩,⟨⟨(R u109 Z657 109),(R (R Z4105 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5772 u126 126),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u107 Z2229 107),Z7087,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z2883 128)⟩,⟨⟨Z996,(R (R Z4949 u12 12) u76 76),Z996,Z996⟩,⟨(R u30 Z1626 30),Z6150,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7424,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3102⟩,⟨⟨(R u30 Z1106 30),(R (R Z5029 u12 12) u76 76),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1882,Z6754,Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z7669,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3555,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1150,(R (R (R Z5049 u12 12) u76 76) u126 126),Z1150,Z1150⟩,⟨Z1956,Z6815,Z1956,Z1956⟩,⟨Z2662,Z7715,Z2662,Z2662⟩⟩,⟨⟨(R Z348 u72 72),Z3854,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1321 26),(R Z5547 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2077,(R Z6965 u70 70),Z2077,Z2077⟩,Z2815⟩,⟨⟨Z776,(R Z4392 u87 87),Z776,Z776⟩,⟨(R u30 Z1521 30),Z5846,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2273 107),Z7132,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u26 Z2962 26)⟩,⟨⟨Z1022,(R (R (R Z4971 u12 12) u76 76) u87 87),Z1022,Z1022⟩,⟨Z1756,Z6404,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z7476,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1171,(R Z5230 u87 87),Z1171,Z1171⟩,⟨Z1990,Z6844,Z1990,Z1990⟩,⟨Z2680,Z7803,Z2680,Z2680⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3883,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1393,Z5669,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6989 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2844⟩,⟨⟨Z922,Z4588,Z922,Z922⟩,⟨Z1578,Z5992,Z1578,Z1578⟩,⟨(R u109 Z2320 109),Z7192,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z1039,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1039,Z1039⟩,⟨(R u107 Z1815 107),Z6630,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z7573,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u128 Z3308 128)⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1240,Z5288,Z1240,Z1240⟩,⟨Z2032,(R Z6889 u70 70),Z2032,Z2032⟩,Z2742⟩,⟨⟨(R u107 Z554 107),(R (R Z4088 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1414 26),(R Z5736 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2206,(R Z7027 u70 70),Z2206,Z2206⟩,(R u128 Z2871 128)⟩,⟨⟨Z982,(R (R Z4933 u12 12) u76 76),Z982,Z982⟩,⟨Z1602,(R Z6058 u70 70),Z1602,Z1602⟩,⟨(R u109 Z2356 109),Z7270,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3079 128)⟩,⟨⟨(R Z1094 u87 87),(R (R Z5016 u12 12) u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1867,Z6733,Z1867,Z1867⟩,⟨Z2575,Z7641,Z2575,Z2575⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3811,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u90 90),(R Z5410 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2055,(R Z6938 u70 70),Z2055,Z2055⟩,Z2779⟩,⟨⟨(R u109 Z664 109),(R (R Z4110 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1467 30),(R Z5781 u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2234 107),Z7099,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2889⟩,⟨⟨Z1000,(R (R Z4954 u12 12) u76 76),Z1000,Z1000⟩,⟨(R u80 Z1657 80),Z6182,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R Z2457 u16 16),Z7430,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u30 Z1110 30),(R (R Z5033 u12 12) u76 76),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1887,Z6781,Z1887,Z1887⟩,⟨Z2633,Z7674,Z2633,Z2633⟩,Z3496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28810 ok28810)
