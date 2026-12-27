import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s31802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 11342766245) (lf 927853678659469340) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 1135020369217814606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 855787294299766820) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 92919001325701) (lf 1144013272338382900) (lf 92919001325701) (lf 92919001325701)) (node (lf 1089971177462849698) (lf 94569274638376) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 15101272265) (lf 127552476479496) (lf 15101272265) (lf 15101272265)) (node (lf 9372063017957968363702) (lf 15570108472) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12013723795) (lf 1008889885857382424) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 1080973873275338796) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 1062952875682791438) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 1135017067461705752) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503794375) (lf 112163071557696) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388457) (lf 103365502828586) (lf 132506789388457) (lf 132506789388457)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 13087473688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7084306415907579953182) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 9371954909019137376334) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 846774597621006374) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 1638595) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716797751741415444) (lf 123156577386536) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1810635) (lf 936836692819181580) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 1071984267280367720) (lf 2056315) (lf 2056315))) (node (node (lf 98966046916740) (lf 6641584554839210524696) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592287) (lf 131953475846196) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 738671706507608084) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 12953329823) (lf 109961766223900) (lf 12953329823) (lf 12953329823)) (node (lf 7181295691) (lf 131955086458956) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 127554087092280) (lf 16040960235) (lf 16040960235)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 112163272884252) (lf 11074117765) (lf 11074117765)) (node (lf 15906218125) (lf 900819991635869726) (lf 15906218125) (lf 15906218125)) (node (lf 1531287651154952212) (lf 122608164306980) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 68727597867061) (lf 103365501976618) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080497671) (lf 17047249022) (lf 2080497671) (lf 2080497671)) (node (lf 1499191) (lf 1135017068535447592) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 97865930522636) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 130857722298476) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282224791) (lf 8855247886883911794712) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 8265069185507607035956) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1062952876085444628) (lf 15906676901) (lf 15906676901)) (lf 3227941)) (node (node (lf 1351717) (lf 109963242799132) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 138555109113976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 936856485370658884) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260771))) (node (node (node (lf 13356032135) (lf 1116985077504344104) (lf 13356032135) (lf 13356032135)) (node (lf 16174653609) (lf 8265006123018195828766) (lf 16174653609) (lf 16174653609)) (node (lf 2023635) (lf 801728703729385480) (lf 2023635) (lf 2023635)) (node (lf 1135043461982748852) (lf 11945836594) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1712271) (lf 1135019269370642508) (lf 1712271) (lf 1712271)) (node (lf 31339772813337) (lf 8264952087519248678956) (lf 31339772813337) (lf 31339772813337)) (node (lf 2089183) (lf 134149814779916) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550)) (node (node (lf 972861642219094152) (lf 131951596797976) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663171) (lf 139650191573046) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1044925284241702948) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935)) (node (node (lf 127005875314855) (lf 16912449564) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898083468) (lf 9371873836529263165504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 16375873652) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 1080977167783411740) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192783) (lf 1144037464077221984) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 1062952877159186468) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13490266249) (lf 878307492667850806) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 8855247895680004816936) (lf 1482805) (lf 1482805)) (node (lf 14564270233) (lf 6567707499954620760076) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164312) (lf 936853188714823742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1946329107) (lf 6198817661073102192664) (lf 1946329107) (lf 1946329107)) (node (lf 139101174472885) (lf 9372026947921477763116) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876131) (lf 738678309751390228) (lf 1876131) (lf 1876131)) (lf 3227913)) (node (node (lf 10551960982613777399830) (lf 9298077831044803428376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035271) (lf 136352327729216) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 1098971778305130538) (lf 136905372803273) (lf 136905372803273)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 1008913529116033048) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 9150359766565317345310) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948557) (lf 9372081032898448162936) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 855787294433984550) (lf 16175145169) (lf 16175145169))) (node (node (lf 9887797112474035109892) (lf 13826023502) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 99517816152213) (lf 139649252048936) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826971) (lf 1098966279404814348) (lf 1826971) (lf 1826971)) (node (lf 8523833459) (lf 15839232108) (lf 8523833459) (lf 8523833459))) (node (node (lf 1677910023) (lf 8264898033328603856920) (lf 1677910023) (lf 1677910023)) (node (lf 8523341879) (lf 7527136372163099492404) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 6567806583544469602324) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 15100813465) (lf 1144001175226662940) (lf 15100813465) (lf 15100813465)) (node (lf 13758980235) (lf 123159127523406) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1310776) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 138551552344092) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 105563719991326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 778311) (lf 1827004) (lf 778311) (lf 778311)) (node (lf 112434676557187077582389300) (lf 882808892466692138) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671480967) (lf 1008911880586788928) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 9298077839840896450600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 882808890453426188) (lf 8389369933) (lf 8389369933)) (lf 139104664395965)) (node (node (lf 31337759285257) (lf 100065759117336) (lf 31337759285257) (lf 31337759285257)) (node (lf 21475369022) (lf 9371954894725486215220) (lf 21475369022) (lf 21475369022)) (node (lf 7449944167) (lf 114359142055956) (lf 7449944167) (lf 7449944167)) (lf 3326247)) (node (node (lf 88255274414891845003001860) (lf 12214255644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323589) (lf 927851487286640704) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1062963872007028816) (lf 139104127639757) (lf 139104127639757)) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 1008913530458210348) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817449) (lf 9371810767442782191646) (lf 16174817449) (lf 16174817449)) (node (lf 1826967) (lf 1062937482117349384) (lf 1826967) (lf 1826967)) (node (lf 8523800691) (lf 12617924658) (lf 8523800691) (lf 8523800691))) (node (node (lf 1319053) (lf 1117024659922944112) (lf 1319053) (lf 1319053)) (node (lf 66524816023607) (lf 100067101294636) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585320401457348696) (lf 1098966279539032078) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443678942)) (node (node (lf 2080612379) (lf 900825488791437336) (lf 2080612379) (lf 2080612379)) (node (lf 125907840344261) (lf 9298023804341949300790) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820840) (lf 765703206855852070) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473729)) (node (node (lf 1035927981061849222) (lf 927847081589604380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465414) (lf 9298239982621621616704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 6567806592340562624548) (lf 8523751535) (lf 8523751535)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 1117024657037197340) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085573325) (lf 1135043458961997944) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792662171752) (lf 104464611000356) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885787659) (lf 1008913531129298998) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 100066832859176) (lf 29140480991253) (lf 29140480991253)) (node (lf 761883) (lf 738678309214519308) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 12752224318) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1946329093) (lf 86871619387416) (lf 1946329093) (lf 1946329093)) (node (lf 138551351550132) (lf 8264961099116549947444) (lf 138551351550132) (lf 138551351550132)) (node (lf 1892515) (lf 87970862792724) (lf 1892515) (lf 1892515)) (lf 3195149)) (node (node (lf 8191075032088930599054) (lf 9150666008041444212760) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035209) (lf 13826064462) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 855781796473192498) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 286748) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 900818892124225566) (lf 15906218155) (lf 15906218155)) (node (lf 16175079633) (lf 1004407179904008204) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 104464745218086) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472331) (lf 16107724912) (lf 13758472331) (lf 13758472331)) (node (lf 134702859460773) (lf 8265006128515753967656) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056395) (lf 7231862344203410636812) (lf 2056395) (lf 2056395)) (node (lf 16980599019) (lf 114361960628286) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691241495) (lf 9150359763266782461976) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117047) (lf 9371810779537410097204) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852564517) (lf 8707664924895688933396) (lf 7852564517) (lf 7852564517)) (lf 3522845)) (node (node (lf 303139) (lf 109962437394460) (lf 303139) (lf 303139)) (node (lf 59928551710789) (lf 139651802185806) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 127555966599272) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (node (lf 4228210703) (lf 123155906297886) (lf 4228210703) (lf 4228210703)) (node (lf 974871) (lf 7231754255613330292744) (lf 974871) (lf 974871)) (node (lf 139104933028069) (lf 1071960076816597034) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9597722761) (lf 1135012670153392192) (lf 9597722761) (lf 9597722761)) (node (lf 855784546461073558) (lf 9150666016837537234984) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980386013) (lf 1071960074803331084) (lf 16980386013) (lf 16980386013)) (lf 1139548161054572732)) (node (node (lf 10330573028832560988168) (lf 9150404799263056248856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691421857) (lf 105565330604086) (lf 106115691421857) (lf 106115691421857)) (node (lf 16577798375) (lf 134150351650836) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 6641602578041397330052) (lf 1135007169977434140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793800333) (lf 1135017070146060352) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 1062977066146562152) (lf 139104396091565) (lf 139104396091565)) (lf 3342701))) (node (node (node (lf 1188972293469052932) (lf 12080930868) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1466419) (lf 1135017067864358942) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 90169080578056) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 134152364916786) (lf 17114800375) (lf 17114800375))) (node (node (lf 1712265) (lf 1144052856904466556) (lf 1712265) (lf 1712265)) (node (lf 35737953542185) (lf 112161729380396) (lf 35737953542185) (lf 35737953542185)) (node (lf 1013431976714764496) (lf 7010510423617259749390) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9408965512754617893054)) (node (node (lf 2080595979) (lf 8855301930079440338968) (lf 2080595979) (lf 2080595979)) (node (lf 8412634141899923931268) (lf 1135017069474971702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605860028456) (lf 855775199403425830) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178821)) (node (node (lf 57727112241189) (lf 1135012667535654940) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644899552838074382) (lf 927853686846767180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735787) (lf 846774597486788644) (lf 140203907735787) (lf 140203907735787)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 878300893584719896) (lf 1335435) (lf 1335435)) (node (lf 128654404575394) (lf 1144052852273938460) (lf 128654404575394) (lf 128654404575394)) (node (lf 14027448521) (lf 9298239989218691383372) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107241) (lf 130852890460196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403045515) (lf 12886237248) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864357) (lf 9297978760649094119464) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007643) (lf 87970325921804) (lf 1007643) (lf 1007643)) (node (lf 136905708437720) (lf 1062963873886077008) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 99516071190661) (lf 8855148807692109463576) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 13423247412) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1062937482922655764) (lf 1990851) (lf 1990851)) (lf 3391763)) (node (node (lf 8191210140077751713934) (lf 9372062965723380514840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262138234951729288) (lf 16913072252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579047833768) (lf 11946688562) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 105564055535644) (lf 10000343173) (lf 10000343173)) (node (lf 11611185293) (lf 9150395795362336374814) (lf 11611185293) (lf 11611185293)) (node (lf 7852302357) (lf 116012436684880) (lf 7852302357) (lf 7852302357)) (node (lf 8121131123) (lf 846774597889441834) (lf 8121131123) (lf 8121131123))) (node (node (lf 112711552835717) (lf 16913031292) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 918844286421270568) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810525) (lf 846770197829599244) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 129756331606096) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282175639) (lf 900818891721572376) (lf 12282175639) (lf 12282175639)) (node (lf 139650863194294) (lf 8855355988668131672116) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638241477) (lf 1062930883168108564) (lf 15638241477) (lf 15638241477)) (lf 3473695)) (node (node (lf 1351843) (lf 1080958476085461020) (lf 1351843) (lf 1351843)) (node (lf 59928820162573) (lf 139653010145376) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 1540256) (lf 68727060930637) (lf 68727060930637)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (node (lf 7449600015) (lf 139648580960286) (lf 7449600015) (lf 7449600015)) (node (lf 1777863) (lf 81372987424776) (lf 1777863) (lf 1777863)) (node (lf 1135043461982863588) (lf 129753781469226) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171593) (lf 123158724870211) (lf 1171593) (lf 1171593)) (node (lf 1107989974220062870) (lf 9372080988917983051816) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1040479) (lf 114358605185036) (lf 1040479) (lf 1040479)) (lf 2089087)) (node (node (lf 119307280490633) (lf 13423018008) (lf 119307280490633) (lf 119307280490633)) (node (lf 565315) (lf 123157516910646) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 90170691354660) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 13825064988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8117504253868195217548) (lf 9150503900445091135552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 1071986464424575084) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3441009))) (node (node (node (lf 110511187370119) (lf 1008913530995081268) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920812058490978322) (lf 9150666011339979096094) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729113) (lf 9127264264) (lf 729113) (lf 729113)) (node (lf 16577880247) (lf 130854501072952) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 819738698689249304) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 136350985551916) (lf 66524279119913) (lf 66524279119913)) (node (lf 1013431976446263456) (lf 7010564466812788293646) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3285391)) (node (node (lf 1279038238836817932) (lf 918844285347528728) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912860231) (lf 9298167919530025418806) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915945) (lf 1098969579281874982) (lf 136904835915945) (lf 136904835915945)) (lf 3293509)) (node (node (lf 31338833158153) (lf 131954818023452) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 1135019269706186828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 103365099323428) (lf 140203773452495) (lf 140203773452495)) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 1080976068271767580) (lf 11342766217) (lf 11342766217)) (node (lf 1712209) (lf 1144027568472571982) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341966) (lf 882808892064038948) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 110511187370117) (lf 1144021519816441908) (lf 110511187370117) (lf 110511187370117)) (node (lf 8929043885775664726162) (lf 98967321215016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 720654015100207116) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 1099008059235991608) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1116976278524887064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1117002670294368300) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 1071960074937548814) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 1279072873654419468) (lf 1144024266716463128) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13490512007) (lf 113262583201856) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899593) (lf 882798996190953514) (lf 136904835899593) (lf 136904835899593)) (lf 3457357))) (node (node (node (lf 1089541) (lf 864780748853870616) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 8855193846986918133790) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432137) (lf 9372081009808703979598) (lf 14027432137) (lf 14027432137)) (node (lf 16175194321) (lf 103365233541158) (lf 16175194321) (lf 16175194321))) (node (node (lf 1155085) (lf 13691543628) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 131952670539816) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056413) (lf 1044923083876270092) (lf 2056413) (lf 2056413)) (node (lf 8523849851) (lf 15570796648) (lf 8523849851) (lf 8523849851))) (node (node (lf 98966248267908) (lf 92369177608216) (lf 98966248267908) (lf 98966248267908)) (node (lf 8523358271) (lf 136351522422836) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 846766899831537684) (lf 7852597349) (lf 7852597349)) (lf 3490073)) (node (node (lf 15100813471) (lf 918821190502694940) (lf 15100813471) (lf 15100813471)) (node (lf 5302214667) (lf 136353133035596) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 129753110380600) (lf 16846266603) (lf 16846266603)) (lf 3490135))) (node (node (node (lf 13221601413) (lf 123158389325852) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 7527091324072197799966) (lf 103915460010125) (lf 103915460010125)) (node (lf 729159) (lf 1004407181514620964) (lf 729159) (lf 729159)) (node (lf 8121131061) (lf 1098971775351849002) (lf 8121131061) (lf 8121131061))) (node (node (lf 5301854223) (lf 109964049014848) (lf 5301854223) (lf 5301854223)) (node (lf 34638441930803) (lf 1144024267790204968) (lf 34638441930803) (lf 34638441930803)) (node (lf 761933) (lf 103363488710668) (lf 761933) (lf 761933)) (node (lf 1711436585663037532) (lf 134156257230956) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12282159239) (lf 9150395792063801491480) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028280) (lf 9371873829932193398836) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 1098981673104474132) (lf 16443547845) (lf 16443547845)) (lf 3309861)) (node (node (lf 29140078370853) (lf 1080962874132037660) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886871749) (lf 139654620758136) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824868412175078228012) (lf 1062957274937262148) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 878301994438541356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581229) (lf 8855301933377975222302) (lf 1581229) (lf 1581229)) (node (lf 1728663) (lf 87970057486344) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 855787295239290930) (lf 2023543) (lf 2023543))) (node (node (lf 10805682313) (lf 1008919577168183374) (lf 10805682313) (lf 10805682313)) (node (lf 66524279136309) (lf 9150395803058917769260) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826975) (lf 720657313769357326) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718)) (node (node (lf 972865490711134344) (lf 136349643374616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 900825490804703286) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1062939682751217700) (lf 1908841) (lf 1908841)) (lf 3375425)) (node (node (lf 819747502366670982) (lf 17046683676) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 846768000416923684) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195253)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 1117005965339246620) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 1117024662405972080) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 1071960076413943844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 110512261243017) (lf 1008906378532012067) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638579237) (lf 9150395800859894513704) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711884953) (lf 666609714423037964) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164280) (lf 1044939579771912254) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139004497941) (lf 6346391613663047041048) (lf 29139004497941) (lf 29139004497941)) (node (lf 139101174472877) (lf 100067638165556) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 747685509006147604) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 10551960982613777399822) (lf 9371864807339775852568) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035269) (lf 138551351017536) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 11409817642) (lf 136905372803241) (lf 136905372803241)) (lf 3490127))) (node (node (node (lf 4630585349) (lf 1080971123154092056) (lf 4630585349) (lf 4630585349)) (node (lf 11611234469) (lf 6715425577628246376478) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353737) (lf 116011094343692) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 1062952877293404198) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887797121270128132100) (lf 15033720928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322573477) (lf 900825489865179176) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 10738565132) (lf 1728715) (lf 1728715)) (node (lf 8523833451) (lf 15973449838) (lf 8523833451) (lf 8523833451))) (node (node (lf 3691192343) (lf 8855193843688383250456) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672799) (lf 8855301945472603127860) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693637) (lf 765693304271880212) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 123708011454617) (lf 810740295393411100) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893197963) (lf 131955220676686) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 104466222415934) (lf 16040943787) (lf 16040943787)) (lf 3539291))) (node (node (node (lf 1105927) (lf 139651063988252) (lf 1105927) (lf 1105927)) (node (lf 4228210727) (lf 13423067166) (lf 4228210727) (lf 4228210727)) (node (lf 778263) (lf 1062972120357503038) (lf 778263) (lf 778263)) (node (lf 139104933028083) (lf 936852087995236394) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 1008913531800387648) (lf 13892706439) (lf 13892706439)) (node (lf 93696104703966975552176150) (lf 8265069178910537269288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241755165) (lf 936852085981970444) (lf 6241755165) (lf 6241755165)) (lf 139104127525053)) (node (node (lf 10330428896601853558792) (lf 7084369463003828371480) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223028280) (lf 9150666023434607001652) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 9003074038853966594068) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 99517413531813) (lf 864791188308672540) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724033677) (lf 1008916280579457088) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1071971071261786192) (lf 139104127639725) (lf 139104127639725)) (lf 3342697))) (node (node (node (lf 1188972292462395396) (lf 1080971124496269356) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1974441) (lf 1008916278297755678) (lf 1974441) (lf 1974441)) (node (lf 2023623) (lf 1098966279136378888) (lf 2023623) (lf 2023623)) (node (lf 8523800679) (lf 104465550524466) (lf 8523800679) (lf 8523800679))) (node (node (lf 1712269) (lf 1135039060579942512) (lf 1712269) (lf 1712269)) (node (lf 31339772715033) (lf 9297978762848117375020) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585320401457348688) (lf 846766899428884494) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555360443547838)) (node (node (lf 1946378259) (lf 7527136356769936703512) (lf 1946378259) (lf 1946378259)) (node (lf 112713432342661) (lf 9371810780636921724982) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960349040680) (lf 801732003874881574) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506497)) (node (node (lf 1384489) (lf 1008911876090232860) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 9298276011418640646208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 846770199440212004) (lf 7584211023) (lf 7584211023)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 3020251147) (lf 1135039055815114780) (lf 3020251147) (lf 3020251147)) (node (lf 14027448525) (lf 1144050658216755320) (lf 14027448525) (lf 14027448525)) (node (lf 1657386792662171728) (lf 114360215797796) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2885804043) (lf 1135007172595253302) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 7084369471799921393704) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007711) (lf 747685508469276684) (lf 1007711) (lf 1007711)) (node (lf 13872496542763149099064) (lf 1062957276816310340) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3557007381) (lf 7084261376612771282968) (lf 3557007381) (lf 3557007381)) (node (lf 138551351550124) (lf 9150404814656219037748) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990891) (lf 103364831641620) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 9298239960631389061144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769540) (lf 15034024032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 936846589766008882) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 1335324) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 7527082316872943042590) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 950349691261059092) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 127554489745446) (lf 16846315699) (lf 16846315699))) (node (node (lf 112711552835723) (lf 16644333688) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460757) (lf 8855301938875533361192) (lf 134702859460757) (lf 134702859460757)) (node (lf 1663131) (lf 90169349013516) (lf 1663131) (lf 1663131)) (node (lf 17114816755) (lf 134153170223166) (lf 17114816755) (lf 17114816755))) (node (node (lf 10268893331) (lf 6715425574329711493144) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117023) (lf 1080973873812209716) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778560549) (lf 9002812830075578630164) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 319523) (lf 1116985074618007580) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 131956428636256) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 129754989854828) (lf 1941613) (lf 1941613)) (lf 3440993))) (node (node (node (lf 4764852231) (lf 13087522846) (lf 4764852231) (lf 4764852231)) (node (lf 7449600043) (lf 131951999451166) (lf 7449600043) (lf 7449600043)) (node (lf 12618104422856315682838) (lf 76974940848136) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 139104933028021) (lf 12617859114) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805698701) (lf 1135014321366990912) (lf 10805698701) (lf 10805698701)) (node (lf 1107989974220161190) (lf 9298239969427482083368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353229) (lf 1098981672567603212) (lf 16980353229) (lf 16980353229)) (lf 1139548160517701820)) (node (node (lf 10330573028832560971784) (lf 9297978751853001097240) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575585) (lf 13423263798) (lf 12953575585) (lf 12953575585)) (node (lf 15638257863) (lf 747687708834709540) (lf 15638257863) (lf 15638257863)) (lf 3506485)) (node (node (lf 8412526040113757855906) (lf 12885426204) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886822541) (lf 1144024269400817728) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 1071984265401319528) (lf 139104127590605) (lf 139104127590605)) (lf 3285391))) (node (node (node (lf 10268778631) (lf 13087703092) (lf 10268778631) (lf 10268778631)) (node (lf 11289650596080848748562) (lf 8855355976573503766558) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1777753) (lf 7010510420318724866056) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 104466221613112) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712289) (lf 711652306021744664) (lf 1712289) (lf 1712289)) (node (lf 35737953542169) (lf 113261241024556) (lf 35737953542169) (lf 35737953542169)) (node (lf 8302034753247350751392) (lf 846770197963816974) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162371)) (node (node (lf 10671579283) (lf 9150449835259330035736) (lf 10671579283) (lf 10671579283)) (node (lf 1026930679425286276) (lf 1144024268729729078) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 936839992696242214) (lf 136905372803303) (lf 136905372803303)) (lf 3195205)) (node (node (lf 31338833174537) (lf 1144019866924613660) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967751) (lf 1008918480139583564) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 8707664933691781955620) (lf 140203907735783) (lf 140203907735783)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 10200834072) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 6641584558137745408030) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353743) (lf 9372026965513663807564) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 134151425392676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 105564391079976) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696389844770045978) (lf 103364831576076) (lf 12765696389844770045978) (lf 12765696389844770045978)) (node (lf 1121531563521933528) (lf 1071971073140834384) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 810731505810817156) (lf 9150296712871999160344) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592311) (lf 112162266251316) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1098966279941685268) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 10805829785) (lf 9372080980121890029592) (lf 10805829785) (lf 10805829785)) (node (lf 8560262142083443769480) (lf 17047289982) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 12617777208) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 107215269134364) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 9297969747952281223198) (lf 15906218149) (lf 15906218149)) (node (lf 1531287651155116100) (lf 950357388916310052) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 8389566579) (lf 8707664936990316838954) (lf 8389566579) (lf 8389566579))) (node (node (lf 918828891447050372) (lf 17046683683) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098981675319574676) (lf 927851485676027944) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794717) (lf 93467883945996) (lf 794717) (lf 794717)) (node (lf 1711436586065756268) (lf 130855843250256) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671546515) (lf 7527082313574408159256) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656606) (lf 9150503893848021368884) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241445) (lf 1098959680723943444) (lf 15638241445) (lf 15638241445)) (lf 3490079)) (node (node (lf 1368227) (lf 819754091852234780) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 136355548954736) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1062953976402378814) (lf 68727060930605) (lf 68727060930605)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (node (lf 1360147564766478350) (lf 900825489194090526) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 2023641) (lf 738678308946083848) (lf 2023641) (lf 2023641)) (node (lf 1135043461982863540) (lf 130853293113386) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14026924169) (lf 123158725681248) (lf 14026924169) (lf 14026924169)) (node (lf 9076653868811560468630) (lf 6715425585324827770924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778271) (lf 127552744914956) (lf 778271) (lf 778271)) (lf 14093884496544902529118)) (node (node (lf 720660063086346376) (lf 112160387203096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 103365100175396) (lf 16040911015) (lf 16040911015)) (lf 3506487)) (node (node (lf 3691323431) (lf 15033171996) (lf 3691323431) (lf 3691323431)) (node (lf 8707800064226900869260) (lf 9298077853035035983936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 1099008062188847212) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457393))) (node (node (node (lf 110512261111943) (lf 1080971125033140276) (lf 110512261111943) (lf 110512261111943)) (node (lf 100617462112403) (lf 9298239963929923944478) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120967257) (lf 1062952875280138248) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 134153036005432) (lf 17114783975) (lf 17114783975))) (node (node (lf 10109040946669330530323) (lf 10200776728) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 66524279119897) (lf 138550008840236) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 103363622928398) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 10478164980977407000588) (lf 1008916277895102488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302181895) (lf 9298276005921082507318) (lf 5302181895) (lf 5302181895)) (node (lf 128108608430249) (lf 11141382182) (lf 128108608430249) (lf 128108608430249)) (lf 3342661)) (node (node (lf 57728185999397) (lf 136352864600092) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 1144026468960944204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 855774093315080228) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 1117004865827602460) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412365) (lf 1080987069293920352) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 936852087592583204) (lf 1974385) (lf 1974385))) (node (node (lf 11342651529) (lf 12215148598) (lf 11342651529) (lf 11342651529)) (node (lf 1089970077883973778) (lf 900818892795314216) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101272217) (lf 846754804666581004) (lf 15101272217) (lf 15101272217)) (node (lf 66528440393833) (lf 15838576696) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 1134990677302804504) (lf 1220629) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 9371954890327439704108) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990885) (lf 12617629710) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 1302559) (lf 8265060162915189489688) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 123158187999296) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 1044928582776586282) (lf 136904835899561) (lf 136904835899561)) (lf 3490125))) (node (node (node (lf 872488965) (lf 878307490654584856) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 9297915704756752678942) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353741) (lf 9372081019704308629600) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177961) (lf 855775192826708006) (lf 16175177961) (lf 16175177961))) (node (node (lf 42334217805837) (lf 13691805772) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996995733) (lf 136350717116456) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810587) (lf 1062937482385784844) (lf 1810587) (lf 1810587)) (node (lf 8389615731) (lf 1071986466303623276) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 7084306412609045069848) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 138550545711156) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258181) (lf 9002749779680795328532) (lf 7047258181) (lf 7047258181)) (lf 3522841)) (node (node (lf 123708011454623) (lf 927828389891653660) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893214411) (lf 138552156323916) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 130852622024760) (lf 15906726059) (lf 15906726059)) (lf 3539287))) (node (node (node (lf 11074183301) (lf 131954482479132) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 9150404802561591132190) (lf 130304812884133) (lf 130304812884133)) (node (lf 974937) (lf 127557509644344) (lf 974937) (lf 974937)) (node (lf 8389566565) (lf 11408965674) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671480971) (lf 109964250579008) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 8265060171711282511912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1024093) (lf 9395699724) (lf 1024093) (lf 1024093)) (lf 139105067245757)) (node (node (lf 6715326495144419672198) (lf 9297969744653746339864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028280) (lf 8855446060660679245876) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 12617678868) (lf 16443547813) (lf 16443547813)) (lf 3326245)) (node (node (lf 88253503491431971867082756) (lf 1116991671687872540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713566560397) (lf 139654889193596) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 13154648132) (lf 139104396091627) (lf 139104396091627)) (lf 3178857))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 1974445) (lf 9150449838557864919070) (lf 1974445) (lf 1974445)) (node (lf 1827015) (lf 103364831543304) (lf 1827015) (lf 1827015)) (node (lf 8523817079) (lf 1062952878098710578) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155209) (lf 1117015865977405536) (lf 1155209) (lf 1155209)) (node (lf 35737953558569) (lf 9297969755648862617644) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 747685508603494414) (lf 1843297) (lf 1843297)) (lf 140204578889967)) (node (node (lf 972865490711117960) (lf 138548666662936) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5167947781) (lf 7527136373262611120182) (lf 5167947781) (lf 5167947781)) (node (lf 66528037642343) (lf 1098968479770247204) (lf 66528037642343) (lf 66528037642343)) (lf 3408193)) (node (node (lf 1035927981128999074) (lf 109964048203804) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 61028331806735) (lf 9371954901322555981888) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 7010510435711887654948) (lf 1957999) (lf 1957999)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 1080987063388209180) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513271052884099148) (lf 1135039060915486832) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129722695761) (lf 1098981674178215972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1138699) (lf 1008906383028650038) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 9297969753449839362088) (lf 31339638579221) (lf 31339638579221)) (node (lf 761931) (lf 9002677717688710758412) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 1062953978281427006) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1946361877) (lf 6641539518842936737816) (lf 1946361877) (lf 1946361877)) (node (lf 139100905971885) (lf 7084369478396991160372) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990887) (lf 765699907515662356) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 10551960982613777367054) (lf 9371873814539030609944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595131529) (lf 139650862661696) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 97867272749106) (lf 132506789159081) (lf 132506789159081)) (lf 3539279))) (node (node (node (lf 1409392645) (lf 107212987154460) (lf 1409392645) (lf 1409392645)) (node (lf 12684992683) (lf 98966650126366) (lf 12684992683) (lf 12684992683)) (node (lf 15101206729) (lf 122608164110348) (lf 15101206729) (lf 15101206729)) (node (lf 7852679219) (lf 1071960076548161574) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017453136196747268) (lf 15033983072) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702322573461) (lf 7527136365566029725736) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056403) (lf 6567779557548658819084) (lf 2056403) (lf 2056403)) (node (lf 17114833147) (lf 16376103028) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080563219) (lf 94568200896536) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 9150449850652492824628) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 9002776801278559600660) (lf 7315693605) (lf 7315693605)) (lf 3473693)) (node (node (lf 15101075617) (lf 11274616860) (lf 15101075617) (lf 15101075617)) (node (lf 8634004080183119200394) (lf 136353267253326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 107764757299268) (lf 16846250155) (lf 16846250155)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 10603487262) (lf 1006706695) (lf 1006706695)) (node (lf 2886000655) (lf 112160789856286) (lf 2886000655) (lf 2886000655)) (node (lf 974919) (lf 14966833214) (lf 974919) (lf 974919)) (node (lf 136905641320629) (lf 1044938479052324906) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892837519) (lf 1080971125838446656) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407757334) (lf 8855364989270316662824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 1044938477039058956) (lf 8389369885) (lf 8389369885)) (lf 1139548161054703836)) (node (node (lf 10330573011789929414664) (lf 7527091320773662916632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 21475369016) (lf 9298239976024551850036) (lf 21475369016) (lf 21475369016)) (node (lf 6912794663) (lf 129752305074196) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 125906229469349) (lf 109963377033244) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323533) (lf 1080973874617516096) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 1098992669026058320) (lf 139104396091621) (lf 139104396091621)) (lf 3244397))) (node (node (node (lf 9740061028098481635332) (lf 1116987276527599660) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1974465) (lf 1080973872335814686) (lf 1974465) (lf 1974465)) (node (lf 1630359) (lf 846766899026231304) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 9003074055346641010738) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319049) (lf 1135043458626453624) (lf 1319049) (lf 1319049)) (node (lf 66524279136297) (lf 105564659515436) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457315920) (lf 90169483231246) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555359906676926)) (node (node (lf 1946378251) (lf 7600923333064909127704) (lf 1946378251) (lf 1946378251)) (node (lf 125907571875973) (lf 918844287360794678) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004648) (lf 91270202982438) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522881)) (node (node (lf 31338833174565) (lf 1080969471201902620) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 9372062987713613070400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 93469494558756) (lf 69826438324303) (lf 69826438324303)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 107212584484888) (lf 1597575) (lf 1597575)) (node (lf 10994736873683535806474) (lf 1135043453861691420) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123709085573321) (lf 1144052857240010876) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662138960) (lf 127554355527716) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9597722763) (lf 1135014320695902262) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 900819992306958376) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007691) (lf 765699906978791436) (lf 1007691) (lf 1007691)) (node (lf 1121531563521933528) (lf 13154877508) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 83417800140907063963435012) (lf 900806797093486616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138551150149804) (lf 9371765743541136310324) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925315) (lf 936836693356052500) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 8191210140627843104910) (lf 9372026936926361485336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7969930299079227113608) (lf 16107765872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 1044932980823097394) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424597))) (node (node (node (lf 4630814725) (lf 548892) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 7600869293167915466782) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 14161510560) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758472325) (lf 16644595832) (lf 13758472325) (lf 13758472325)) (node (lf 134702322458773) (lf 9298023796645367906344) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056347) (lf 846767998806310924) (lf 2056347) (lf 2056347)) (node (lf 17114816747) (lf 114362363281476) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671562903) (lf 98966247473176) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 1135017069340753972) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 97866467393556) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 352291) (lf 11543085084) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 136354475212896) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 130854501482606) (lf 62129722712141) (lf 62129722712141)) (lf 3473761))) (node (node (node (lf 4765048839) (lf 878307491057238046) (lf 4765048839) (lf 4765048839)) (node (lf 7449436175) (lf 136350046027806) (lf 7449436175) (lf 7449436175)) (node (lf 1777875) (lf 720654014831771656) (lf 1777875) (lf 1777875)) (node (lf 136905641205941) (lf 114360618450986) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171597) (lf 1144021520621748288) (lf 1171597) (lf 1171597)) (node (lf 1107989974220161174) (lf 9372026945722454507560) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794719) (lf 12617613324) (lf 794719) (lf 794719)) (lf 9335178535360133824700)) (node (node (lf 84122774184073) (lf 9371765728147973521432) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559201) (lf 112162400469046) (lf 12953559201) (lf 12953559201)) (node (lf 15638257831) (lf 765702107344224292) (lf 15638257831) (lf 15638257831)) (lf 3522869)) (node (node (lf 8412490009117514285188) (lf 1638428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629901) (lf 7600977398250670227520) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 1099005863165591656) (lf 139104127590573) (lf 139104127590573)) (lf 3375473))) (node (node (node (lf 13490004103) (lf 878307492533633076) (lf 13490004103) (lf 13490004103)) (node (lf 11289920813158069854242) (lf 9298077834343338311710) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 794713) (lf 91268592222216) (lf 794713) (lf 794713)) (node (lf 16712130743) (lf 127555966140472) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836692953890952) (lf 756688302966538264) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 66524816023605) (lf 123156845821996) (lf 66524816023605) (lf 66524816023605)) (node (lf 1013431976714764448) (lf 93468018163726) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227907)) (node (node (lf 10671579275) (lf 9298023787849274884120) (lf 10671579275) (lf 10671579275)) (node (lf 1026932878448541828) (lf 9150503894947532996662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404841) (lf 1044926383753330726) (lf 132506789404841) (lf 132506789404841)) (lf 3227973)) (node (node (lf 57728185999399) (lf 112163608428572) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967695) (lf 1080976074177642572) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 9002812838871671652388) (lf 140203907735759) (lf 140203907735759)) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 6715371534432717832222) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101206735) (lf 9372062994310682837068) (lf 15101206735) (lf 15101206735)) (node (lf 16175194349) (lf 846770199574429734) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 13087801408) (lf 11476885643) (lf 11476885643)) (node (lf 64324987297813) (lf 13423149096) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 855771899526365196) (lf 1827037) (lf 1827037)) (node (lf 136905708339416) (lf 13960183888) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 83572884127876) (lf 9297870665461944008728) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356211743) (lf 113261777895476) (lf 35738356211743) (lf 35738356211743)) (node (lf 8929278100447367282850) (lf 10738630676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385)) (node (node (lf 106113677910169) (lf 10603446300) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262142083443753096) (lf 113263388508236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 104464342564920) (lf 7449976939) (lf 7449976939)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 13423108124) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 100066161770526) (lf 12684992653) (lf 12684992653)) (node (lf 1531274456746983444) (lf 116009483042852) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 68727597867109) (lf 9002812842170206535722) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 17046986878) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 1008916278968844328) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321741) (lf 846774595876175884) (lf 6510321741) (lf 6510321741)) (node (lf 1711436586065756252) (lf 129757942218856) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12282159251) (lf 7600869289869380583448) (lf 12282159251) (lf 12282159251)) (node (lf 139650863194270) (lf 9298077846437966217268) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443613413) (lf 9932570644) (lf 16443613413) (lf 16443613413)) (lf 3522847)) (node (node (lf 1400995) (lf 12080021532) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 138554572243056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 1071961175657136190) (lf 62129722466349) (lf 62129722466349)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 1008898686447255592) (lf 13355835527) (lf 13355835527)) (node (lf 12953428137) (lf 7527136360068471586846) (lf 12953428137) (lf 12953428137)) (node (lf 1777815) (lf 747685508200841224) (lf 1777815) (lf 1777815)) (node (lf 1117027414004498612) (lf 1062947375842525234) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1319055) (lf 138551888470140) (lf 1319055) (lf 1319055)) (node (lf 35737953558581) (lf 98967589650476) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 9003074034455920082956) (lf 1843423) (lf 1843423)) (lf 14093884496544902398014)) (node (node (lf 7969714099905612644488) (lf 113259898847256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 136351656640566) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 855774099891798052) (lf 16577781927) (lf 16577781927)) (lf 3178809)) (node (node (lf 88859811120682653817520134) (lf 16107044892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 8855365002464456196160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 15839002732) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3482023))) (node (node (node (lf 10268778629) (lf 1116999922052169780) (lf 10268778629) (lf 10268778629)) (node (lf 133602945179827) (lf 9298275992726942973982) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510288921) (lf 12617580552) (lf 6510288921) (lf 6510288921)) (node (lf 17114783927) (lf 1540152) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094675) (lf 864774695634042904) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 139649520484396) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 855761998687174670) (lf 942183) (lf 942183)) (lf 3326211)) (node (node (lf 1279072873654468628) (lf 1080973871933161496) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12027736546106338197510) (lf 9372080996614564446262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 801734202898137130) (lf 136905372803301) (lf 136905372803301)) (lf 3342663)) (node (node (lf 57727112224777) (lf 138551887888412) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 1008919579651211342) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374758) (lf 1098968476816965668) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3391869))))) (node (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 1135019264605519900) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434573) (lf 1117015866312949856) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 1044938478649671716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490135177) (lf 13087719478) (lf 13490135177) (lf 13490135177)) (node (lf 1089971177395601554) (lf 8264952085320225423400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885001) (lf 720657313635139596) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 16375513144) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496403) (lf 1143997876691763224) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115557138605) (lf 9150666019036560490540) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876163) (lf 129751902421006) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 10551960965571011592206) (lf 8855355973274968883224) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486430125394151096454) (lf 131954281152576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 1062942981286101034) (lf 128108474212521) (lf 128108474212521)) (lf 3359055))) (node (node (node (lf 1409359877) (lf 109962102767640) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 94568603549726) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206733) (lf 9298276037806919712880) (lf 15101206733) (lf 15101206733)) (node (lf 16175177937) (lf 11140530214) (lf 16175177937) (lf 16175177937))) (node (node (lf 9887652997285959254020) (lf 13825761358) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702859460787) (lf 138549740404776) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056415) (lf 1071944681640542220) (lf 2056415) (lf 2056415)) (node (lf 8389615723) (lf 1099008064067895404) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080579607) (lf 900812294651707416) (lf 2080579607) (lf 2080579607)) (node (lf 4228309023) (lf 139650057355316) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 90169885884436) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 12953329817) (lf 1134993975837704220) (lf 12953329817) (lf 12953329817)) (node (lf 15772262603) (lf 139651667968076) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 134151156957240) (lf 16846282987) (lf 16846282987)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 136352529055772) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 9297978755151535980574) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 1728700) (lf 729111) (lf 729111)) (node (lf 8389566517) (lf 855787294702420010) (lf 8389566517) (lf 8389566517))) (node (node (lf 13892706443) (lf 918841539252813888) (lf 13892706443) (lf 13892706443)) (node (lf 34638307680295) (lf 8855355982071061905448) (lf 34638307680295) (lf 34638307680295)) (node (lf 761885) (lf 855787292689154060) (lf 761885) (lf 761885)) (lf 139104664527037)) (node (node (lf 1253401) (lf 9371756720948718764056) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 9298167918430513791028) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 9002866873271107174420) (lf 15369543845) (lf 15369543845)) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 1144013269854748700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886871693) (lf 918844288031883328) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 1044949473497514064) (lf 132507057873101) (lf 132507057873101)) (lf 3211625))) (node (node (node (lf 22541666164743) (lf 13087637548) (lf 22541666164743) (lf 22541666164743)) (node (lf 1581225) (lf 9298023791147809767454) (lf 1581225) (lf 1581225)) (node (lf 2023647) (lf 1044923083607834632) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 1071960077353467954) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026907785) (lf 1135030264486920288) (lf 14026907785) (lf 14026907785)) (node (lf 35737953558553) (lf 9371756731943835041836) (lf 35737953558553) (lf 35737953558553)) (node (lf 12986944728738600517712) (lf 936836692953399310) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383)) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 8265006136212335362102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642281) (lf 11007164452) (lf 66528037642281) (lf 66528037642281)) (lf 3440961)) (node (node (lf 1035920284480454790) (lf 918839882200645660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028197556295) (lf 9150666030031676768320) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 91270471270436) (lf 69826572574799) (lf 69826572574799)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 15637749897) (lf 1144037459110920220) (lf 15637749897) (lf 15637749897)) (node (lf 114912858317001) (lf 1144046260170244208) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992464) (lf 12617809956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 1008906378532118582) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 9371756729744811786280) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007709) (lf 81373255860236) (lf 1007709) (lf 1007709)) (node (lf 113643491687329514818043960) (lf 1071961177536184382) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3556974613) (lf 6715326495137909162008) (lf 3556974613) (lf 3556974613)) (node (lf 105565801316524) (lf 900819993112264756) (lf 105565801316524) (lf 105565801316524)) (node (lf 1892547) (lf 801728704534691860) (lf 1892547) (lf 1892547)) (lf 3178765)) (node (node (lf 86441664369572064459407374) (lf 9150593950447406153752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668971721) (lf 13691846732) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835670185) (lf 103366039699506) (lf 136904835670185) (lf 136904835670185)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 107214597963804) (lf 2483134469) (lf 2483134469)) (node (lf 11611234445) (lf 7084360459103108497438) (lf 11611234445) (lf 11611234445)) (node (lf 16174948553) (lf 950363984375562252) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 12617826342) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797121271134789636) (lf 16107462768) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 103915996881045) (lf 7600923341861002149928) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728667) (lf 846766899294666764) (lf 1728667) (lf 1728667)) (node (lf 16980599027) (lf 107764890763326) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080563207) (lf 8855211858086892765208) (lf 2080563207) (lf 2080563207)) (node (lf 106115691372703) (lf 9298023803242437673012) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564549) (lf 801722101290909716) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 1008911880453079192) (lf 864783491727163420) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1679437) (lf 138552290541646) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 114361827065936) (lf 15772246187) (lf 15772246187)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 10940039198) (lf 2617319431) (lf 2617319431)) (node (lf 7449436199) (lf 113260301500446) (lf 7449436199) (lf 7449436199)) (node (lf 581655) (lf 720652915320127496) (lf 581655) (lf 581655)) (node (lf 139104664576181) (lf 1062952877561839658) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927828394254614662) (lf 1116999922857476160) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841255) (lf 9371954888128416448552) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 1062952875548573708) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703804)) (node (node (lf 10330573028832560988180) (lf 8264961083723387158552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575613) (lf 9372080995515052818484) (lf 12953575613) (lf 12953575613)) (node (lf 16040927463) (lf 130851816718356) (lf 16040927463) (lf 16040927463)) (lf 3162419)) (node (node (lf 99517413499013) (lf 1116992771199516700) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306960629957) (lf 1117002671636545600) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 13959954512) (lf 139104396091597) (lf 139104396091597)) (lf 3309933))) (node (node (node (lf 1188972293469052934) (lf 1116999921515298860) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131954281644200) (lf 1117002669354844190) (lf 131954281644200) (lf 131954281644200)) (node (lf 2023575) (lf 7231862342004387381256) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 129754318340146) (lf 16712130803) (lf 16712130803))) (node (node (lf 14027071625) (lf 1144052854756982908) (lf 14027071625) (lf 14027071625)) (node (lf 66524279136281) (lf 13423181868) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622460577) (lf 846767998940528654) (lf 123709622460577) (lf 123709622460577)) (lf 1148553160883421374)) (node (node (lf 2080595987) (lf 8265006119719660945432) (lf 2080595987) (lf 2080595987)) (node (lf 1026932878649893058) (lf 1080973873946427446) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13282196226605860044840) (lf 103365234393126) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3547567)) (node (node (lf 22542605918217) (lf 1116998268757737500) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 9372081002112122585152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 801730897383931940) (lf 8523735119) (lf 8523735119)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 810737553325326360) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 1144050653250650140) (lf 94569476931722) (lf 94569476931722)) (node (lf 132505178595529) (lf 8265069198701746569292) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792527921232) (lf 129753378816036) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 11476770955) (lf 12885426211) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 8264961092519480180776) (lf 31339638464533) (lf 31339638464533)) (node (lf 614427) (lf 801728703997820940) (lf 614427) (lf 614427)) (node (lf 136905708437736) (lf 1044949475376562256) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 99516071190675) (lf 8264852997332330070040) (lf 99516071190675) (lf 99516071190675)) (node (lf 1135012671898681516) (lf 105565196386356) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925283) (lf 1044923084413141012) (lf 1925283) (lf 1925283)) (lf 3326221)) (node (node (lf 8191210140627843072142) (lf 9298275989428408090648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560226109437932765320) (lf 16644636792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 1062947379332612146) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473749))) (node (node (node (lf 9463472261) (lf 1597468) (lf 9463472261) (lf 9463472261)) (node (lf 12684992677) (lf 8855247890182446678046) (lf 12684992677) (lf 12684992677)) (node (lf 1728659) (lf 14966816928) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 801734195918815274) (lf 2007157) (lf 2007157))) (node (node (lf 13758734477) (lf 16912769148) (lf 13758734477) (lf 13758734477)) (node (lf 846776247694688404) (lf 9371810772940340330536) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956932425629850) (lf 6567806579146423091212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 129755526299716) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 7084360455804573614104) (lf 10268893319) (lf 10268893319)) (node (lf 105565935550622) (lf 1144024268595511348) (lf 105565935550622) (lf 105565935550622)) (node (lf 16443580645) (lf 103364025581588) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 417827) (lf 918828887084204060) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 138553498501216) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722662989) (lf 134153036365940) (lf 62129722662989) (lf 62129722662989)) (lf 3490145))) (node (node (node (lf 9597689991) (lf 109962102816798) (lf 9597689991) (lf 9597689991)) (node (lf 7449403407) (lf 138549069316126) (lf 7449403407) (lf 7449403407)) (node (lf 1827033) (lf 720657313366704136) (lf 1827033) (lf 1827033)) (node (lf 139104664461493) (lf 127554758180906) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805698697) (lf 123158724870179) (lf 10805698697) (lf 10805698697)) (node (lf 1107986125593821334) (lf 9298275998224501112872) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778319) (lf 107761535320076) (lf 778319) (lf 778319)) (lf 1139544861982818492)) (node (node (lf 88520954912905) (lf 105563317338136) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624304800) (lf 113261912113206) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577847527) (lf 801730904363253796) (lf 16577847527) (lf 16577847527)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 13690830876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132676) (lf 8855355995265201438784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 15570567272) (lf 139104127393965) (lf 139104127393965)) (lf 3408241))) (node (node (node (lf 92919001325703) (lf 1008905283517022260) (lf 92919001325703) (lf 92919001325703)) (node (lf 92487031301390908245950482) (lf 9371954882630858309662) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 991321) (lf 855758700152291336) (lf 991321) (lf 991321)) (node (lf 17114783987) (lf 129754989428792) (lf 17114783987) (lf 17114783987))) (node (node (lf 1204243) (lf 810731499300290584) (lf 1204243) (lf 1204243)) (node (lf 31339638497305) (lf 131952938975276) (lf 31339638497305) (lf 31339638497305)) (node (lf 1013431976714698912) (lf 846774596010393614) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260675)) (node (node (lf 86871821664394) (lf 9371810764144247308312) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630279) (lf 9298077847537477845046) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1062940782262845478) (lf 136904835915977) (lf 136904835915977)) (lf 3260741)) (node (node (lf 57727112241161) (lf 113263120072732) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 1117004871196672076) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 97867541135396) (lf 140203773485263) (lf 140203773485263)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 92369580261406) (lf 128654337392778) (lf 128654337392778)) (node (lf 16174948559) (lf 9372081008709192351820) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 93469628776486) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624500363) (lf 1638563) (lf 13624500363) (lf 13624500363)) (node (lf 11363716797751741530132) (lf 112161460944936) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810643) (lf 882793497290637324) (lf 1810643) (lf 1810643)) (node (lf 136905574121688) (lf 1062977068025610344) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 98966248267922) (lf 9371657641756916432920) (lf 98966248267922) (lf 98966248267922)) (node (lf 69823350956087) (lf 123157382692916) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 6567779561946705330196) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 123705863954585) (lf 864777994168942620) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302231115) (lf 123158993305676) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 114359947362360) (lf 7315742763) (lf 7315742763)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 13423370268) (lf 10000375941) (lf 10000375941)) (node (lf 15906349229) (lf 7084369466302363254814) (lf 15906349229) (lf 15906349229)) (node (lf 1531287651155116052) (lf 116011094540324) (lf 1531287651155116052) (lf 1531287651155116052)) (node (lf 8389599349) (lf 97867943788586) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080497675) (lf 17046683715) (lf 2080497675) (lf 2080497675)) (node (lf 1098981675319459988) (lf 1080973873006903336) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389402717) (lf 8707664920497642422284) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065690716) (lf 134155988795496) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10671546503) (lf 8264952076524132401176) (lf 10671546503) (lf 10671546503)) (node (lf 139650796011678) (lf 9371864822732938641460) (lf 139650796011678) (lf 139650796011678)) (node (lf 15906676933) (lf 855787293226024980) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 1466531) (lf 864790088797028380) (lf 1466531) (lf 1466531)) (node (lf 100344237589254090412032012) (lf 139654083887216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 12751994942) (lf 68726792233005) (lf 68726792233005)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 1080956280485314600) (lf 11208417415) (lf 11208417415)) (node (lf 1417385) (lf 7600923336363444011038) (lf 1417385) (lf 1417385)) (node (lf 1728711) (lf 765699906710355976) (lf 1728711) (lf 1728711)) (node (lf 1135041812513980596) (lf 1098976173398360114) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14027071631) (lf 1080976073842098252) (lf 14027071631) (lf 14027071631)) (node (lf 31339772813353) (lf 7527082324569524437036) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827023) (lf 129751768203276) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102)) (node (node (lf 972865490711134356) (lf 123155503644696) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1630403) (lf 138550679928886) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 936838893184614436) (lf 15503777959) (lf 15503777959)) (lf 3211577)) (node (node (lf 100616656707719) (lf 16643981340) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854107422429315212) (lf 9150512907644345892928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 15973220462) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506545))) (node (node (node (lf 13490004101) (lf 1135014320561684532) (lf 13490004101) (lf 13490004101)) (node (lf 819754100241744018) (lf 9372080983420424912926) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120901657) (lf 114358336749576) (lf 8120901657) (lf 8120901657)) (node (lf 16577781943) (lf 12751192120) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 109961363554328) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 1008916279237279788) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 855787292823371790) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1279072873654468620) (lf 1117002668952191000) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13893181639) (lf 13423345728) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 93469226237994) (lf 132506789388489) (lf 132506789388489)) (lf 3375437)) (node (node (lf 57728185999369) (lf 139651399532572) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 1080977173689270350) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 11006312484) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p31802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f4811851ca04b042c0be501589b219b480a50238b8a1ac436650218a76074a80fc4e3065e407c02b8196a03f138c1978fcf0abe05cc010500b8d46402c7624faf89823eba7f0c7630ed620243dc87330f6e3f840c4501d822e008280dcfaf024e1eec0c4873d8ede1cf280ccd9b1b6e0a646ad5017899e109c279501586521b72809c4b50da11d663f78758a023130423e8faf029e403e3d9900d8fde1c82805c1651f6140267ae8188a00f1ffc3fe86bea00b1a8c80050038ec61dac40487b90e661edc0c4849109d1400618f8fab1f693d667ac88069fff13841998193096a1baa7e8cfd10e650fd61fa85fe9f831ad4359851c8e771cec7e083489ffb03341fd4ffb88260e941ec4ff98ec60d227fbc7b90f6d3fd62698ff38b42186411a4ff181fe09fa7f7c30f1b713fb60be8feb8e521c7a7f4c169024e3d340c44edf9dbe053a7f3c3131b713f9626886d09ee315f47b84ef58a9e14d477a4fe38bca18527f0c44709d13f7e7348e0f051639f27eec7c70ad93f6e32686550a393f5e33884e10c9619443568fd69fb304347bc4fd78dd23f562f885f30a393f4e245815e9efb13647be4fd190121eba7e7c4e3065e3f360a081929efb13a43d788090e66201c7be4fcb89163dba7d2c4d91f493dfe2668f7e9f9305d406281909f7f0bcc7df4f8388f23e0a7e3cec71f8b0d1c7e1c7b71f831ee43b54fbf88f2049c087814f0e3a1c7c40487ff0e661e4c0c48491087d3ef624385890d393eee3d78fb99012201a7dbc4d30b9e1b4a7dac4d90cda0c7c36e4fb38f5e3b1a7d8c4d90cda0cac36e4f7f864a3dfa7d7c47d09d13eb636e8fab900e20247d4c763068d3e9e2f486de9f4b12fc7a88f870ffa11143ff87b109d13e8e336831f1f0d3e8626e8f7a9f3f0dfc1cd4f9d8f161af27cdc7ff0ff93e664008795087d3e5e3d88ec69f2b1e643dc88030d793e4e3c58ec69eef122c7bb47958fde1e527c8c4c71f193e3e1898653061d3e3623a8f8b887e3e262b88ec69f0f13643518f510dba3e163fe87ff10153e0e21f814f1f031e4c3ff871e9eff13643518f510ffa1ffc39a880b1efb062422886dc9ef7120c7b34f79887e1e543f7872b02f93dde0ce813502bd3dd62a786e89ee71af4274878b8f161ff27b8c67109c215cc28e86b50be21ba27b7c13902bd3db632586510a393dae3dc873a9ed319d434c47298ffe1ca27b3c4d109e93d9623786989ec71a347b0c7b70f721fca7afc31d1da23d761a38f5b8e663d6640487629eaf04e433e82d49eab0c741748d9c9ea7138433886ea9ea31a8c35e4f4f82d23b447a6c17d0e662024393455f82ea064a0e3c035038d15762af855d08e13d2e2d585fc9e9319f43754f478a2e142c02c81e69e8b00fc05d47238fe61ee43914f438a6a164a11ac5350bb908762d28097046a08727a0c55b0bf93cfe04e84b69e7b121c23843e18ab616ac1f081e89e77169410c4f37837e3cda79cc555040a1f42277c45908b613ba79bc0ff055a3c2279ac6751e67121c2c7869a8ef3026c10d43d58f5a1de21e3c3c707aa12da798c54b0ad9170e2cf85c29e5f02440564f2d811e029a795c5370b293bd630c85948d3f011c77a46978d2e116c34f4f298b42176a388c7f90e213c9e26986d09e4b0cc42fe46f38de6000a3f1c7e30ff21f1a1bac35d07a60dd23a7c1b9008a0abc0ec43c3879e0f0c25b47258fee1d3a381c7030e491b5e25883dc8d9f1b3c25186d69e470d741ba4f2180c211c278fc54f0b293c762a785928fcb1f4c3f242438372010412181d08fa3016c0f3474783c60794007850b043d1bfe37f87d087ef1fdc3a3405d86be01741fb8559070d3c6e0a182d89e3306e42a2862f03b200241414f13840206e478c81d50a02140c7894f19800a001c0f3850b04351d462d2821a84e703e413946f98df21d423aec74f0fee1d7278bc35d0092151c1b84f1586ba01242a383728e971fdc3a54f1383ce0f86007821a87b70f8425083da9e230ea41ee4f0f8f9e1c563d687149e1b1c4c3bac7e70ee93c2e0dc80490a8e07523a0c7cd0b5f1f9c3a0409f8b5e027c10e4f098c5e0a122f1c5ab0435177e2ef85030bc53c1e40487329e0b18bc155865c9e070bb4181894a95a32b4c31f8ad09e03026c2d2821e9dff19943488efd86961fb43f7876689df137427786e909620fe22cdc4dd090210b427945998b3614042cc4efb89ba120c27a4ee789be3b9a618c5ab0bfd30be6178c3108e13be62d6821a9de73bcc2fd4ef79dae06641cec17500410e5e1ce8459072d3bd61ae854306e93bce2d485a7096d3bc624481609ddf12240b145718f6215be3ff879289f715c427d856e9ddb1e543f7872a9dd71ca43c5c7ff0f610efe1cf83be8e031c043c54ee58902137420a8ee5094213c2225c45108961b72774c4df06fe0e9420783fa9dcf0dfc1ff4ee586fe137420a83fa9dc7137421084cf09e13b8631982848c0716ac10f46018c06142c3004edf8e66202438e4edd8cfa0cf276dc48b02c53b6636e81658e761ee4408415b82ca11740ad4ed7827605cc0cc4ed58a6e16422e4c5c91da7174c28e4ed189b605a47654ecf8b96175428e4ecd88fe0bbc3464ecb863a3b12764c60b0c123a7a763c4d508ea12ec2744ec582620622658c0ff050531be0d881c698a331bc017802918a131be658802518dd) (ReplayFast.packedGroup 6 0x412a88dc4df06fe11c288cc3292069445e14d829d1bf13f262718fc8a22b0d8c2d983da9f33191c7cc442189ba133c21084f2a1371354175909aa183191c860511382d2402a888c8030f0b1ee43c24f99899a3e62887c7991005443631b8696a04f1374813510b8a761652884c13902c13e6635e81131f31441e0ed8e2ea1eb19c434c869d0c9a3dc27d7c4d51f5d1a3e82a868e818b03140648020a0df11fc266906e8e672024399903aa183133486444e989aa13a285dc1692075427e17686670d19423e16986bca1170cb476c5021833e057a579c6650d46133432087fd0d791ede3f586888e43408439087b709062bd23dbcaf309c240848838af48e431edc85d8aed0e422a02498c4db024e0622390c93115f22bdc496856708fe0d343b387ef0fda1c8481ec69108a240f2810c7b715e61ab45768a81211e3d4c18c892d05fa1354845892c8f6f2bb43db848b090a427c57a4f8f837240823dbd0bb15e643d45768a810d5a19c47a9831909c21ba47c787b715ea134487286d30ca216842ee8ee315dd1ede76387b70f721dac86090e715b9440e2b390d0a1eb2bb4579909f09c243d457a509f9502423e84782ff15f1423e26a8af9214640e2579d0bb15da2a04579909f22062bb45798a81211e2bd426e910789a213c42168aeea11f135457e892d05fa423a84fc93115f22bdc57e892d0ace427a579caf3220e121457a510795e62bd426e90f4a20b04140af4af395e6425e2448aee95e72bb485d8a81212e0bfc17282f115f2219457b8afd10ce2ba456e86750272194c34d85631d8e1edc3dc876b0fbe2bbc2c185770d622bcc1a48319064a0b5451382a521fd1ac635886af0a392bce88285e50bce2bcc26f837f08e2127c25586d507f216cc2018616a20b1854308840b0b6641fc578509795da2bf484b8ec6a207121c57750fda01e052a7c7cf8f0d3143e62e69102a1772bbc85d8aed15021624870830f15ba0bc473e50f78e421fbc3b383469ef713740d48f7a8e631dbc39850bb95da2a0487c8aef21f62bd487b8af90d5a42ec7a490fca1ef43ec57a84d5126243dc57c510189a240ca87ccaed15022bbc87c9101220a43ec57a5105a1762be2881c5c50a3942ee26a86ad20721ebc404873305fe13845138ed115d219f485d86eaa20342b457a8aed15de43e43568f49150243f457c50ff826a066c043815ca1fb135417f90390f6e1ee43b5903f15d143e654090f921f7134482350f995f22bd417f84d521ef40e43db87b90ed6425457e50f583523d9a879c2b302bd43c632786571fa9201e40484d9100e1b72877c4dd1ecd43b6172903ea1d73d8434850e98cea439e3298698a1cb122c34c4fa789b23e9a7becf7d088e111476c50e38cea1a72870c6530d2d40ce26e81a320653ff6271837f08323ff286fc2ed21bb199c3484f4989c60cd47a450db8216131c86cc6431f05435e26e843109e124c617f82fd1261435626390d3821a3e0a868c4db06961d8c3b388090fde1ccc3f6818908a21a42867c7290ec92c062b38b008fb31fb43f787d8a19b06a42cd4ff59fea1b3a7bcc4c71ef1432e0dc82b8a193044c7bc50c78ce21a62862c11302f942d615c90b505751bee00187ad0df5430e26081692037136c80d50c185e20d1a2f1c1bd0bc542fe093814ea17b3c2c1cb50bb8632420a762c4db06563b1285cc1ff18e142de082843ea16b01140ea503b89b640ea859c395216311b40ae509f88fe0c8c77f47f18d22179c84f87f08f331ee43cc47878b32375a3a8c8090f0d054e0de87508297054c223814aa15f0ca484250ad89a2417626e819f20b942ae24c848f02f942a68068766a14f111c22282cca14b11dc0898643098e10fa851c7bb21431db41a6509f8c2a1f6e3ee87da9ecb11747b2509d89a6173c366509b8256404284cc4d30d99420e26a9082a12f1edc3dc876b212b0c8c1a55093820a42460b3817ca11f0c8c845508d88f240f2844c13509c6066c0c8816302be0314844508b9f8a3eba844c11720a5421e17f834aa10b076c16650839f8a40e2840c12b059607dc0a8507f89a61b5283ec10d02f941ee09383212013136c80447fd8d1a0b4e16987fca0f33e6c3b25077899a042c8128feb029d3b6626c8ed8a0eb11fc266810d0c7e41ce21f9071a0aa1a327d6c4d91f5941be0869062a0db19047b94f6388f63b1c3218f62a0d70bd41a3503589aa12fc35190348f2713143c950698226131c3218f7885a71ffc3f542d185a211bc16950678e5e1ee440147938d46199423b863f0f253b6676c8188a0cb19f4820c4e12081418e31f843ea0c3133423f863f1fb1417e26e905d890a13d282dcf5906913f36252849d1f9941660438eeea0af13748194793887e1e4c3cc87ff0f721fac40588030d121b6c30386b8a0ab15bc3f5505380fa01cc01050518cca3e1a7b9c4d508f612fc7b9475790121d5a827c7eb0d1941367dc87e88f3b20243ce8452a09719dc33d851ca09312647d8504789ba10ac24084f08edb1dbc3b647898fba1e22822c5cf08520f72821c10d0c7e3e0a820c6ad0dd540fe18d8346a07b04340a7500b89b60cac805503b864e3b1281cc47b098213a281bc5e70c1d40d636e8fbb09d140ce21884f6a06313641968fa6a05f0334774502d8aaa1652815c41f07fd40a63518fb0a04f133c21284f0a047)) (q (ReplayFast.packedGroup 6 0xff28ffc13902c547f61bf83f8a2c31ca47cd9160a3f712541e045cd82d205f22e2c5cd0b8947e622d846f02b947de237815ea3eb12cc1ee51f38b1643828f8c54306e547be2c5869c8197032c01051ed86e614fc1ee51eb80b607a28f4c6871b45479e338869c8ad31f142b451e59eea16528f1c08502b5478635691df8ce21ba28eec08502c5476e22c846d02c147663369162a3af161428e51d5824a061a8e9c48b02c147462a38f22a39f11bc0b151cd8f121ed28e5c13502c5472622783eaa38f0e541b1843ca38b0c6437551c38632179437851c18b4217728dfc481085613e28dec4cf1df5403e8079080a37704ac177908ca3730cd40c951b7a21e1ae28dac46f032546ce2c58696a36313140878647087d46be0a0867d066a0b528d6c4b107bd46ae33e83350de146763518665233946a631b8698a34f1e2439c51a5821e3e0a8d1c6b1096d42de31b90b6a3430bec0a7919f88a21a328cec5e70db5466e25883dd23330f5c0218372a32f13442785195a14a190c83846358cf209f431a5193892a1b6a8c8c4990db941267838fb920923b12579c47f05f62bca8c7c6650db51bf61cd839706ee0d8c37e856f0875463600b811aa31714dc76a91898a1a19628c3c09b0bc51c8e8c087231d99461633286dca1bb0bbc86e518386fe0fea8c0c12b05de05428bfc665206945f629e85da812b025405d4f8d82863e328bdcf6b031945e624184f0a2ef0cb48615175824e05a40c35173897618fc7638571087545c626084e902d21ebc7838186a2df0224243858f224d1e5e3c18796a2db12ec321914ea2d710f42b787b109cd1c0638087dea2d303f40c85167827600828b2c66522c71a8c36e5161a1561af28afc47d09d94576243858f207340e41cc515b90021af28acc0a3017a03d28abc3a507f1198626884f68cb71984282865aa09f11e431f84c5087e3e0c2b78451209d455624184f8a2a70e7c1f55151897618fc8a7c4e70ae210fa081c13b0205453618c8198a2971ab437647a58df61e928a4c9311ed620448a3c5e90dc1451633e86eaa2871204278503da01a1e8423f903c9e37077c78d508b8cca1a8c84551418092151c0ec513b8bea432635686e8a15f0e7c1f45081898244ea81cc46b0d3540ae3a883e8a04b125435f502388d61a727f0cfe10155407e1d283faa02317a419486e0a007133c2784fe98d4640c27f0c6f50e253f663a18715015d3efe33a869a9f1b04f40104f3b85d64202781c57320453bde24590f49013131c86447ff8282407a3fcc4d520211fde26a90028fdf136c7f447ed898e3f623f3c4d51fc11f762718ef68fa719b485747cb89763e323e1c4db1f7d1f0626690248f7f137c81541c78a66071a3dec4cd1ea11ee626a90388f5b06ec79d4747837a1d1a3d5c1bd1e750f860de83e08edf0bfc7814273836e09ca10cc1bb0431062e26d818a89db13542764277836e09da13ac1b704e909e60db8278842b06d410a436786b20d9a1f5c4d707d513ae26a84ea8dbb136436e418f89b6063a0c3c4db030d063626d818c8dbf136436f46db89b21b6a371c4d90dc50fc626b83f087df135c1f743e989ae0fa21f6c4d707d907260d881c8838b06c40e247558ede1d5238cc7b90e311cbe3dc872e8deb1f9c37a47098fce1c223d1c7f90f451dce3fc87728e7f1fe439f47838fba1e0a3bec7ef0ef91e863f787ec8f3f1ffc3cf40fb8ffe03ea3c0c7ff0f011d8640487a08e9b20243a6437d8ec20df23d4c7610f951dee3b0877a8e171eb4385471b8fa61c6a3d3c7f70f4d1bce3fb86f289ff1f0427f47a78f7a13fa3d2c7c309fd1e8e3df84fe89371eac24d47a18f4e126a3cfc7a90935114e3d284528efb1e8422947198f46114a37ec79f08a50df63be837c81f71c6407d40038dfa000a37bc6f700051bd637a8002a27f152c0eec1b303b944f6098818989b6062289dc47d09cf13542735139802e0a1289bc13503251b8626c86e09d9b199c7664ecb89b63b2a7bac4e11ee9405e26e9016a1c7122c87150ff891243fa2afc4e30abd44d60d690569fe306fc7f84f6789c23d9a3bcc1bd0ef11f460dd87d09e0306f47804f058a8a3c12784c1bf1e113c661558f189df306f477c4ee1837e3b82301c1bd0c0507660dc81d883af06e40eb436f86ba0dba1b9c35d06e518d621a8634820710dc08141d38372074a0eac1b903a907460dc81d083d306ec0f44217837a085a27bc4dd09ed13d626e84f489e7137427944f189ba13c20f3c1bb03cd07960dd81e483c706ec0f143ad86c20eb21b8c35d06e10fee26f83fa89f3137427c438786be0e1a10fc1bd043d44ce0de8218843706f410d43fd89be0ff21fcc4df07f10ffe26f83fe8803137c20046f189c21bc2374c4e10dd11bb627086ec850b06fc1424287837e0a1a141c1bf050509fe0df827e850306fc1404cb1837e32c2898c1391db5065e27181968323138c0c8419389c6064a0cac4e303291bae27086ea8ddf1384377442189021082897c6ad1ea544b61989064843b06f410e4f3983763ce204fc1bd013d3c4e1158f129dc712047714ed789c63b5a895c6b50d6617cc7b88fdb0d2d06662718198a253102c2dc8eb8a24f0dfc20c839aa24b0e941ee5123890e44862c48694a09b4134346511f866a3f327bac67b1ee944763568f48a1b3043c86c45c58b8a) (ReplayFast.packedGroup 6 0x44b46f489df1be6134c5d180a504ce2a940f281c303b6378c65a8e5f808207426f9c733225e161a6f4d12f16451cce1aa873296271ca40bc4755910a221c7ea42a1a14a044c3cd875505411cce1338b131bd21ccc18583090d5a1bb48968df5161637cc12193051c6332ac6ee82271b1537ce54881c305f237fa697c28b1acd2c4e39993092082116c184846f225a37cc72f8e7f058a34bc5898e309cbf0b0c6d44df3a612410433d912d03ca38ec71882c51be538ee16382c31c4d37d62d591329be739fc1638e2680ef020403b80209bd31ccc1858309225a2b7457482e31b51357623d856721d613a2589c20302c51cce8978309225a1ab4376904108de1ccc5918b5d032e060c4a882671549254616f81db1ad91cce896912f06124c24820845b21de2ed452a8d5d14aa37a46ce873312a22c4c4e7828d09821fba399cd9d0e660a345914de994aa0c9c5ae4d5d88de116c0af81050e662d7265fcd9d0516357265bc20903a11cce4ef84c102d217343998726995b32dc6568225044632fa656cdf3044e32b265bce3b1bd208a465b4def802e0482697cd2f05f60bbc5854d2f926a0b8c4a44d1f9a5e37bc6fa829b1a3d37be14c82971a6534be72f8d2f053a37ba834c47720d14c2689683090c6636621e3c5a1078e05dc0cb9307819a17fa347c6430d1d4c162a081d2a60700fc09052998016003482551eb899602940c041838ab647aa0bcc1790922060a4aac6d912aa4a62980c64312c54bfe23d84e8a5fb0fb424684e6a5f712f427352f986660312940c4bd0816139a91dc50f0a2a17fa572c5030bfd0b2e098866708f60cac94081b7a47613a20d9c1b3036e0b2a56fcae50b7616e456f4ae5967a16f457252f788fe053a97ac49507d11e161cf85e707821e1436d4633850218cc31886eaa2cf12cc0cc439d8a161642062c13b018904fe8b38190818b031409d8197032a04fc1ce529380824a4a807d00f21194bce23e84e8a5e305a49278ec6a5df026c30152ed9e0e42ea975c45d08da0e62974c3d709624272917d22f22793d867668f611f5d4b9e289865ca55b022495650358cda40d209dc1730276064a972c6470f953e2e25d8f8aa437486c1b3410382e6040a169c68d05a61b0a769c5a11da54b8e26985d70da54b862b592df80d64b7638587c8a5b704ac3fc52d9880a4b5e1cf83eca5ab025c10f519588ee4652969c5d10da54b460898d429f07043c7c152cf8bce1b822c3d0410d5a19dc36885870da5459e09f9166a56b133c95a52cd96f6191c5894edf821a11e40b48edea597107427b52c98cb635428dad1b509ea4b1e22d845d1ffd483e9078690a58b1204216839aa36b12942518333236a4b0e19986eaa0e318fc83852c1885a0224240839aa57f120421684f8a57b18fc6f052bb883a17fa347c4770d1e10fa95cc10d1a39434e263812b21a54ade0b48930a56b109c27b5071a0e210ea923c10f248d4ace28985dc9f0713147c14edf82623b7c89e4f95898a18fc3a9cf95087d0a7e21f8753053d4ac62d78712a55f16fc35f52ad8b1a4aae2178396a553143432e52a7808a4a962a281d8a5474a7c950c32d14794a7e193832914b14a760938edf12614a6e0238f22a53319b44a84fbb891e13a21c7c6e11f76139a1c4c38f071211c22a9c5530aa211c294bc4bb087d25ee23a847912f5494e29b9252a52b3ab473482931c1d4a4e2a0824703b14a460668190a51f04ac0a7528d8c86130c839528ba21e3d42826c6a3209a1b72944c68d1ec2139a4aac6650cce2552943c00704354a162df8ea6a48f13149235283883613da940c491091e3b6293fc4770c7e131483947538f321d4a93ec37f082e0e6a93dc7f7068d3bae26087b91dd6173293cc08b24ef04e47775275a46e0e4a91ec10b2479466e87d84d1084a173c8cd8fb6a4e7403484652718cea3ef2937c5730d2d15c62b890a49f2f1ca47cb412389a6173c1eb411f8246002408f526d821a1fe2935d1cd07dd49a631f868ca4cf09b457b5265890e16241c952478256191c923512b8ce21bac89586eea4c7049c0b4908aa4c30cb48a4524d95da06b4926525f89063da292ecec51ed62044195866d228d496e089864305c641ca92cc10b05f61fe292bc5e91a9d49563bd800280f701ec01052538a6a1b3a30bc5630c2d49260869248a4a31a8c7cc524da49a2bb40d08a26a49b49344da524f8e661eba926c92d15ea492e08684c702d23ebc3d8872902f94926177904ea48f0b847c15245894213c2921c2fb1ec548e6184865324721b3a920c62f0cb948fe087923d85c2053a91dd0490f5d48e63128696a46f00f4791523586c212da919c0c3030d48c62fa83f8a45f3f4476351198cda4462916c5630c2948ae2a78fc0a02b1a8c80a52298dd61bbc863869d0d6a1acc2a785370a39489e7e086e8a44b01040ec45878a7a19721b4c58706d20e4a911cfb91fd1488618185670d25487e2c7869c936f16e44db521d83aa00140f3521b8ef61d1290cc5f90bee14723c6c6e90dd6179418c878d07dd3b160b48ec4a42f05a40c45215870e11c23cbc1131a890efe26183bf0f2e10ea3c2c7851021484e21d9211a0aa1a223c6c78d0e7a062a907c7190fe547268e48186a41b3c1c0c5520b8a860dba904c5cd1dd613a2903cff709d14816171868ca40704140b0520181e6))) (q (q (ReplayFast.packedGroup 6 0xcf4626535b837a086c28a8020a6b3002c05d514f8082453a9abc50303a94d5604b8216989714ec621c04103a930be8518ec688cf0c944b3446588ca310a02cc05901e91196232846708d2115c6258c2ea6a715540f253518c5a09e29a7c00f04354d2e29d934aa69b1c44055534b841a4d2601d81d4a68f1d0c3858068a68b1c2c3a153438a161772625c22918954d0616782bca5471384271929f25462d8299fc55b03c94cf602d81e2a6770cb45c653398b3a1702995c55526554cde02c81e6a66b0164999c55503cd4cc6026806aa65f0cb45545323864a0c7c51e4c4da6463132996d2b1014d4cae0f380150a394ca63518f7c8e970cac52442158e96167c0488214a64f080c02c93258ab6079a991c4e109c64c86191931f8642296298ec04f03b94c6e2a4856aa547138427192a2a63305a4260817aa62f11d42765315876a2ae23a4c7a90e914c4e2ad87d0a61f122c34e4e0d852e3832786c03106ce3c34054530b805231ba94cc06100b60fea3a0c52d24ce1d042e043f58b42156c30d83f4a4cf00bc63751a380d6441e3bd870ca13712140d49016a07317bc36f4f058bd610241f64ed3890a06ac0af42838c5e0a0a727ce4f17e92fc62058bf09d1b101c5f94bf188122fc2727c40517fd37c62d085d8997b34746b382971b5132be26991a2995b121c81c4b038a6a14f434a486b81fa0264010486982820cbc0d0819690c710242f387330db6111422684e7239a0fa2399c80f10221e247fb83e90886139a1e3c567157908ce119804101750b1e07180ef07b1073613690410cee44bc3998b03078e0b1c35686d309a613440e68663225a099c13184b9001a145400f801b0a0e02ec0ea821b050e32b4435886f10c62a04552886896072c0c26983c7058e141c28a8caf04c6177265cc10d213532be356861d0dd92c0e356873309c20f1c16383612082118425b801f00360d5c0d0817696031f6c3da463389a63c8a1e3c26310ca09b40de8733037e145c0dc801d003214240e690410cf6118423786ad0dda138465e86330da6177407483c68c67002c00c84d301750efe4fc856713610b1e1638733077e0d5a2e2ca8116022c0a163c2c70a061ccc820867b08d61ab437686330b8a14f436884a1195e32e265ecdf11c72088c65e4cb98e6618cc2a08cb91c674c2c7074ccb9c0a088c6654de9857e331e07f828699731ab41108df50dd918ce1108503039a1ccc35686ed225a1b4c36784a10cae151465c8df50c6632b265cd0410cf611ac35686ed04da32be74585fe858f073439990410d5a1bb4897904b0b4216ac36782c706ae03a41df85878b0e331c65c8225195d331e1138de88b0f333c70482231c9d0efe1a08263034e4932163cf051cd10736820912d04ce0b1c89786ad0dda410433d83bf04ce31dc0e6858710b622d430e8cc71161161e13887330d5a1bb482083bf04ce098c2d092990b0e38cc15c4e8b81aa03ac1fd4e338e6644bc35686ed208219ec1df826718ee098c2d081cd0b0e195c8258859116638cc72bc61d0bb938ce7db8cc7115d1d56003801702390efe0e686ad0e66161c13190410dda44bc89686d30d9e12e426884d30cae18dc33d86770cc611ac22d8267058e1d54715826d0b260efc2de8a9f1746331e2b38e32877f2e844ee88b1115e2eec5d98477014a48645d58405077e2e541b18399152b03c41c9475584ce2ba45408af915e22bd4176926708f6102c94442c78cf607920e6c6ad0e66161c13190410cee1bb4897912d152a0b1c0e686cf0cae1d54663867b058e099c2c98a9116ba2d6c2b3824b1cad37ee442888720950736820867b0d5a1bb489781cd04ce31da0e6c6ad0dda168454a82c70e66161c1318271208219ec33b912d1bf609a40e685dd110a221c7694dfba0822a54399912f225a3a8c1638a91110a221c5ae85c50ace2d6a63bc6191e852a5654a8c770d5a1bb439990410cf644bc30e8dfa98ef2a54131912d18ee099c54081db15d131de82086ad0dda098c39986d30b0e1b3c32b8cc709a619ec33b912f18ee37cc74680bb00323a2a746c733208219ec33b86ad0dda44bc0058e8b9faa37ee13391071d1537ce00d800d0175331e0de85ab1be6086a63bce8d1c8e089c6634a958d5a1bb413187331bf637d42c386cf0cae4104235845b225a099c63b930f1c02158c78581d5007639cc1cc82c503ea2a5263bca8103ea07dc0f88e1103aa00ec63b4dfb84c6410435686ed0b424c4c1339299150207d40f88dfaa6271ab437682630b4237d4987904104ce4a6470841cd839a195c15c531182ee12da987c7331c8e088c66380e91b554a662a0929903a9453e2a081d4a1d716ac96a4df38036412a541c475229d161e13682671be6134425c85872082198c896930f150643ac1318af6a61f161c897826315f12a0e89790410cf61ccc6f984d10972198c8968a83261e0b8c17c8a90a61f441c73a530d833a064a541cb0b16462c845418b1f154b0bb46ae45878e6644bc5528586a61733541118e52a61306ac877525b8a8a074a875d25b0ace2a0a552c4d109722a9439990410cf6198c897912d04ce09b40f290eb220e3a8c92d8b5b13ba2a8c17181c30543190c150525b8ace2a8454889ad08f6496a883d2530b2543ae5859107150537a61148dea954b44bc8968b5d04421ccc820867b225e) (ReplayFast.packedGroup 6 0x622a2cc1312799515e17f82e9152d51560618b40a8a71ab419b86eaa8a3199c169544f86fe10643f8544d8272022c778544b867636faa24c4c9255d511e32b864f0a39484e23b9212a88b159c3454f5b9eb60632a21c7a1233d510628085fea87f190c31f8b4ca87b1134857441589020dfc20a8394a4eb10541bf848124ea4f3a38dc7110e0d1bde190834b20121d9424c939e89df17d420d928309de13c20b8c67d0dd105be0878752822b1a8c5c6405380a605bc0b886f70e360452a1dc66705d21a32a1cc5350b2150de31f86bca86b0d1c80487650932401aa19c32d22c950c620c8ee6a85f101c06193d2a34f101c061818f234e4f4aa16c08907351f6634587d90c1d50ae5c28325177150a61908b84a84f141c2878592a84b143c28c868127914e26287835f0a2a0d849c454238a1214442c95421a66e058a839c47720e5507e16c82d10cf20a12a0ec5671bad474602491d0a83701140eb5419817a3b9a6f4cde90571505e07f8284a82b142428b85dca827078c0f2805f0ab950467dc9010a5671414959540f8b7a3772542c5671509503623b90628d271e84349540b8bbe3772584c5bf1611502622d845d05a9077e22e845b05ae4e8c0ef540786624512a00d4011b45501628185130cb1500e2a282391885500668c814918d14fee11d85de827b0b4416c813d050909e69fd8278a7ff1a8c5df53fd8cfa1bba9fdc5050a2617629fcc39f080a17bc39986e0a7ef19049f053f5880a4bea955c06525554fce2a081d88197031c06553db8cca0cb49ed53f18b7e1aea9f7c54503ad4fb61968bb884f314f432c406f85920b3413c854d00dd4fae35686d2a51b0bec94641df83be00829f4c7fb1f7240a29f3c65b1a750e061c08560a7cb0cc41ab53e3863207329f0c47b09d21ecc3d0900d23414816066819487570dfc1d544ff8cce48121d8cf9b0ade132423b863f08760ec427f50d985f643621d8c3b10d714b9e28192e6a7bf06e415b53dd8ac60e6a9edd3610db94f6618e8b60a6474c8c52c53d78c821af2380c5eb27a61c0430950d9a51a114486c53d58cca4d762f4832326b94f4e2f592d6a7a341e41a453cf890210547cf4eff864a4f342238efe9f530c947d485b79e0e3ee42db51fb8d7e123c8fd4fa986023ea286cc4c321b14f36332807b864a0d2c80487630932201a01ec481082a0dfc1c9839b007a01ea3d1c5b90d7516de1929185093224c22dac5b70b6a1e8a2bac5750b023f029e5c63f0c862cba9e4c35f086611c29e3c5bd0c254e967a18535268547de22d91f6a74706fc0dd82d6a70304e49d28162a1631164858502b810e4e8c9c047f187360e5437cc5391e4513fe261879e80e3179c0388615088640ac3ea40718cca1fc2037c6f909fd0006037800100e11a2e34584450d25477609c91dc80f304dc03c815ca78b10648c1528d88fe043c94653c388b213ca9e0c4d90f394db620e84f308b211741fd84b303214cae0dd932a8e8308a43a04dfb8cfa37ea0dbc4c1036d2a963338aa49f07191c7c1523d825648f2391c47f0e45488623f9220a2db11ec8b652a18b4a4db23a5c31f0e95393e5f88e4e9d1b102474650118cda4042541c4bb1505383614d8e0ca3034a8436c929ea2e711d48b950dd88fe43722e6c47f23010df626085cc86b70d6c1be4f7f82d23dfa9d4c4e127514efe18493a6a77b1a8c7da4c778a9e31da986c135261908ce04b8232996f00ec65b53bb8136085a8dcc483218d46c60a091b8838f11e48d841b18362071a3d6c2310f594ee611887aa8f2713643c9516b88ea12ec8b55309890a4c228dac1a523694a9e15a92a6a76f13448bc5043899a410a769c1391da54ed61748f5ea76711dc9d652f58bce4bd436f53b1822648227bec6a3064a3df29d7c73b031519ee33d86771f823f5437647fd8cca1ff47a853ada18212647cc53ab833604d40b18fc920a5482625d847524114ea6219835f091619c423853a78ca61b3a9d2c45b05ad21fe321863f10fd4e8e28785070b2e4e0c2c953a1810a16523a9c6470ea53e5623a8f94a73f3e6c35c4785880e1e129cec80b27373e6c7a8538d86c214541af850f083a4e329ccc35d06c2133c21383d6a72f0d741af850f0a0e12042168393072a02242c953958ce24c3a9c9c42326f14e4688786ba82ab0554238538f8d4622e29c6c5fd07f14e2e68f8d3b051634929c4c5fd08014e1e10481d4a70b12d43695383885e4de29c0c35d06be12241cc52eba5d63bba665cccb1c9548ee91d91dea6ff1b749bec45103114dee2148122a6e319f49b8412386ba0d84091537986ba0d7c0438489072948c620f836106be48c29bbc5d1061a1b3a932c35d06be49929bac20b2169312e1058c4aa6e7122c219835f0cea4dc609c8470a6df050416c536d846217729b5c113098e3d3a9b4c65325ef122c8634e799cce39e41458e0aa4870c0497b52298cca490a1d5c0c707560fea2d1cdf10bb2168c37451b7898a46dc21f51d78af2475a3f6c4790fd9169e2a785a70a391b0e241867124511aee35d848f0d854d9e2dd8612a6cb12147b3515188f64542994c16926514d8e2758fd103154d86247849920354d7e1b983d686eb010c29f8374a43b1554100853b243911a610581d488af11a422b91dca6af085c899800726ad4d761a58f590dc131361a084e109c6)) (q (ReplayFast.packedGroup 6 0x3bfe2b38efea0af119c6d482ff1726275454e91e3020a3baa584c4d120ad119e233827909a2166c8fd89588b6f3d9c22d904088cf2c248fd85b7030a50742339482a83b3b1c3d78f0711f605a4190818b017a030c4ae84191dd23b9c4ad85f512c2102c6e753db8ace1852962c10f138d484e190927a8b6f2e4c13c89d50f721ebc7838ed112b22d4c2db90c317360c6483251738d5a4272831c12728d91bf625186ea84f3530413c93db213600cc5c2827927b6484ca52816908ee18fc26280331d8e45cc3d883630e5215bc7cd94a720c604148f186bb0b660f6c21186fca4274f6c13c909b006652945c2842902d218fc2628ec722e61ec41b187291f36529c1ed85b30d751bf63418599179a5074555458d865a062a13cc0330b1a09e495f8bc684f3163401993db298a09e431f84c916a2021c2168477090a136c09886670dfa4b142b1921284f311dc31f94a927b613240198bcd0b7209e48f181052722418a13ccbcd0c7e1a0c2cc8aab0ace375413c8dd0a10b0bb42b3866721be1fa43ab9084a97327b42b389aea953163434993daa58b021c344856324ef416423692c48b1b1634a5c5213a4261fa41b1879d06ee0e522c6c0331702163434180330c7e378413c8ddd0b722e1a859c08724ed163601993db298a11ec2c6948121661ec42b784bf08f61224a54810520c542ce23d94810f661e843d8856f097e18fc8318b63020a427c8f18aaa8b1b12fc23d84db13ca272c31f842f010e122409886670dfa42cc2c682ed135d53169ed8033027241645bf508582620c9c84254c3954a2a6aa54c7b10e521ebc78384cd02d2021ca54815d23ab02f48ea53dba7b600cc4ab53dba7b653060198b8aa7b752dc9ed54bf8ea250baa5ec53f0bb54f6e01993db257e2792a5dc5bb1b65422e093908aa9671334a5954b980662e12a5bc16920c152d612f8a9aa7b700cc9ed8b84a96716fc7ae90670d7d52c613589aea03f104c80f53db80664f6c6d482ef16a14f6e01994a502d23ebc09387af1e0e061c7dc90c31b5252c49ed8b8ca9630c0c54d83190cfa1bac35a82511b1652be12f9132a95b0cb45e954ab880a030c96b54a9885e03d4a53c0a302fd529601989d2a947097c5764a9785c60be454b549f8a16176aa4ecb9108122e52859c489097e11ec93f9071241a04141b184032165526e40687a10d11510e28481b90a36510aa4ccadf1bb9518e262875282df13140b7501b897e406a934c47724d1510e32c82bca3db0d24867817e9d9700a40e44aeb9f76461254cd1ed07b12746867834880673b2c0198da905fe0ba4a21946315322744190949904be2baaa4cc16906921d94394909b1eba2ddaa35c0810232056aa21cda906020bfc765803312ca12148ff8085154d49e618e813120111f863d387e09ebb132c052817e9d9700cc5db92791d9600cca2181690f721ebc7838ed106420624092905916e13b2e190803328c63d74a31847b1f8a13a424889311d96254a93cd27928d5520e19e8dbea4f300cc6d482ff154e49e45cc546f816203d2a35d4430066526c4b2544393c200ce01986d9064a36fc1a081850679503621483da941f510c1a3403380665264507949d276b4ed45ac4a0fa93251ac019940d1b5211dc31f82ff159e283c0b494a31ef15036a35946f293200cca4e84cd293e0414a41872b0f2a5032a4fd49f05fe478c550549f82d2366ca4f831920120d1c3b387a10c7e467aa4fcf57054e527aa4ed4992939528e08291e2a943141c010549f8c7e369aa4dc321218551aea35949b293a11fc180948128eb51d43dd549d8066276aa4dd46928d751aca4cc47b29021eec3b69478a8d700cc4af5115a22a1aea6ebcde11bae1a1c6d4507b85d236a2584cda90602257a029c5b9161100ce029907b028e51bc1448033139212148ff808713a9014e029907b0d271214a354053a0f6426c0b4907b090a11dc31f8f79020a3dbc9da91e300a652642dc86bb1522200417f85670d2552669da8b5480a74ed45ad40338c7e131423b84db0cce0ba418e8131287641c493f87e906b200cc78387570f3a3b2c0c681b300a541ee95a907aa92b16ec35d507ba0f647ee1808da8a0f723ec0b4907b23f6256a39dc73b031147ee6d4830123f65252a4bc4ef0bea106c25084a307f211ac37451fba37e25623c1c72d0e621e0c40291faa92b52546d4830102d22564216859b0942525c9e280bd06424ebaa4bc5b90d06257431f84071b9209e46e654959b520c044b054858642030c9d745b788f60c9433281270b6e4d843d794851db1524e23d9480a90705a4a415491820a523e262940ca91b2fd42b38ab8a9171eec3b68348a9131f9c1a453c3899e10449e19156a90f12142795485892213a2a41c4cd02f9520625f84e8a51312fc906c47b2511428690687628feb42843fa547f824e3e0a8cfc447233d510ea219008a8fb0d04a3dc3111b7151e61908348a8ef0c840c543bd89921afc24a83bca8871d9c2239442a8eb1db4a39c321069551c61888db6a8df1a0c32d8341062251bc31f8db6a8df2c94a3389e0a8db05a41908188a8d710c427c546788ee190ca33546982d241ee180907a8def16e437b546782d22022a32c2e905ea0c04499546385d20c044a9546185fe35728a9c40522a501c61cf8070a8bf0cac5a8545d953a159c5ca545b889e) (q (ReplayFast.packedGroup 6 0x1afa464c4bb087520e62dd8ea88fe71d447838499092a47222c8cee90b211c663b987c68d170c0c6ae457b889e0fba22bc3a5081e47f21d4c49109cd09e633e83310ddd063e39c8f070f121ebc97e41238c86429482a868a818f134c8224099a49e139a03cd211087d01c6038818f1526108c38c85b680e3063c54984230b6e4e4c24480870246426c038827909b647fc94d80c700f223245b38be30262131c1d481050232115c04c8ab088af11dc33385670fe50ea62db8369810e056a03cc0c702d216dc5498087031e108c091868308f6130427487af0f623c1c3948079020a4c6405191d501e901e604384892536108c9c991e300f20574858812507360e540c3942306d602f4a378020818f16dc549808709124a6c8ff8279031e108c9c98123213601c426d89ed139627ac41c84bb0262031c0828119238e026622b905908c611b409b839b06d200842bd83a9016232bc04c80f4a38f199c23b89ed135e52e43f9c2ed25f6483c3f583770ade471a063c4771072426c4f58087091247fc4e5929b08464e4c8f18079216226bc1ca92fb06d61fcc0108ff7018e4c5c20489e88fe31c4c0554123831e16dc2148a9302461c66244808702b641642368133072a0dac09041238b6e2a4c244808725ae09e40c78429213601c426d812327ba1fc45f28b67026211dc38c826b15614f768b990f10566056a091c5b7152612240438279031e4b5c214812300e2136c4e5883908ee04c49ee89f30e3252c29eec4c30edd4b5e2db813920b22a4a903c30f21e1063e0388279031e13442cd8b7e98ef15c476347f180e21fc20c7c071170a063c5498c7700e21fc49034c77a16616da2bfc4bd27f1063e9ee80710b6e063c0438b7e831f063c0388b80831f15fc2db818f02b604140388b87081645b458b469fa97e1eba2bfc26b04f211ec35685b700e21a0c0ad84c30dd217942fa92d7091210bc82c846d07360e542bf8c770d3e011c31986cca5af12f45e480c3080a4b5c8e684e6a7bb01c45c251cf84ca2bb2261c45b239d063e2db8071031e130c5498087091247fca0c471985da1f4c3ab87190fd20ddc9ee90dea8332e143f8c47b16a206dc5c644c3831e2a4c03887f109862e1297dc56721bd4a6e099811702b9130e2db8087091247fc038847b098213a43d88729170e130ca61807116a147568ea90588fe316dc043848923fe09e40c2842f28a6122423591f902321fc2549c07116fd130e8f181051525063e2db807109b611dc0c789ed13ce27ac4f284c30816021c24492fb23fe1ebc3d887b313961d442b787a10262199c3ce837725365062a0ec5e713d14a6e244808708ee4a6aa0cc0710b6e021c24491ff1396279c86f89af28d6513ca0e529b8ac652e41cc91e306c6041421e418f80e216dc23b929b13e6279c4f589e5010e122421791ff139604c40c787e90f5e50a497d8563080a49f44f4418f865a19947838fb90dc246142f285ef093227a4a0c818ea853437ca58529b84f201c42db81852852116c23589e5010e10bc1cd839523f215fc94d5429a8a604e482c89e48b6f16dca1550f18d5a3eda3b7c6ad22e643c437445b78b6e4ad43b75159821a10fa8a4c0a302f1436e09390daa28b04341be50db85f6436a3b7c5b700e2481c5bf84230ede02248a28faf1709451608684c7024e05a43d787b11e0e1ca40c3915902f51dbe03892072872049c54d9145285116de0388957240e1dbc0388279161213442cd85b702d22f4c5e6866517a652b48a445b784f213442cd8b0902d201c42db84f70632107449887390f122f1c5e6942f179150ae03889568edf01c44ab876f240e01c45c28faf0f621ca40868a93a632097c57680a517011dbe3b7920700e211fc549810d024e05a43fc942b25391dbe13c86ad240e01c4a1c83190edd4516181926c8edf45143b75439824e05a449890c30e6e2ac4806830321191dbe3b78da8a83b50bc4f4467b8cf61baa9f0c4bb021e190c9f051c38cc6470a93cc40b178d3c8e29f8f22a42700242828284a40f01c44e94a9386062a6a492c2251b011dbe3b7892505de2a4a83fc4051b9d415e7d693b5068d3d561a487650e52131c0be4ed59eea50e476a86cc9dff043494e4eeb8b6641fa5b7c2f5060223da3e1c6430f851d6e09392128e33199438c875a957f481c3b54abb864a278a407c04503a1119e31a85c90da901c613c84671dd612149b284d10b3601c48ee818506763d545a940719dd609e42688467090a13cc20e84030b362c249b2909b00e205a440782ff21364d9458484d10b3612142798403083a01c40b4880f09a21214279859b16124d945b7480f95862aec55c8abf0cca0c942f386e1101e20443c48f6b28b642ba5b7c48516de03c48ff4b6fa0ae3bfca2c8b6ea0af05a493c8b7280e327fc4d889f9077e27d44fb82ff00e1031ea2780c71dd12bae23d87630ed63ee47fb8aea9fa306fc0dd82da9dd7119c82b8eeb21663f429dac7650e5242aa7e8d3b513b53bae23390571dd642cc7e887b9030a0cec3d78f071da22d841928dbe9fa3278c16589c89dd7119c859847b0912021c7758fd108463b1c3d8856f097641640ad846d020a471a7e8c9d71fa22d52775c4672166021ca0e810528da0ba477589c8a8db11ec25e947509d1507613c818523f2514a7e8ced11fa21ee29ecc32527b1) (ReplayFast.packedGroup 6 0x154c2ca5505826a066c7e4950520a555fe0428160875b16a41d6557d8a721a52099c1331fa555ee2358394aaf312cc252842306d602d41ec5577890e0e6a997d32f143d0ad62a282b4aaeb19c437e8efaaae706fc0dd82d0aae314941b3556f8cca1b82628c02b18a155b67558e532ad7093c7174277851e09daab4c4c50c7e4142a52c6750916438c34c8537294940c6196903102ca485aab3c08b1ddd559609981171fa543f687e84e8aac7190c17d90729f8b3f147d74617a77e1a5c2d98616a93f2c8ca1fc647178121fe53e887e947329f451c487f8c7e28ea43ec87f10f929f6321864714f94f2e190831b14794dc627093709e7b1404a4f4ecba80a45f2476d3cb17d6191c59645318a623b2a43ec87d0c8e23b25a5d43f184e191c5a54ec9827204d419b4ea5890a06a48ee4aeb95d60d22750c5ad1bea1ba274dc5950b2619d479e4e979d363b2474b86071d313a6e74d8ea10c1a3a92ab0c0cd10d1557e73e8e0f03da38ba8b4c13502c64eac06c9168aabb18848c8555b9d5a1a1c75151179a6e445c73d555984163e3aaabc3310cfa3d5c77086eaa18b4c3c29b92f6a0bf131c862405d891619c409a84e3033e417c24f84a3094a11c48ef805d03211d760cf951e84ef0c143ae8276aaab1c642b65553846e32daaa8c52d0452499aaa7c7511f7242bc22686daaa9b19d416a554b82720b52a0cc4cd283155267e5913100720482aa3c5010aaa197c34d543da87a200aaa2c11f1a89550e05285bf199d3ffe18c918480af0ccc0ce8135261a065c7ff845b00ad21ae4358196aa83122c09c867509ba497c0d58ed32a02547c98791311e6e127c1c485370aa60b5c1038594aa7f0d3c73f4fa78d463e9aa9ecfaf2a7750443d755398ba2110aa9bc66529a145fe23d917eaa6b2afc1a4553386425322a98c6a3233554be174903ea7ab0c049ea552d8cda0c7c82b552b80c2079a8c8cf710d66477a3f3c7bb0eda40fa225c76308961f9c7dc844523214fe62f48fba8aa31b4434b86990aa21ac20a7c12b05de053a8cdc2e720011b4e7548e0f044a394a212c4250b9e134436986cf233612c49fc4ff9864a3eec7fc40b98caa14d434b40b3816602e401055298ce21bbaa93cd131b6e0a6c6cd552587521bc2a91c53906e554861da8366aa3f121427c440d8c120f94206551d8442085aa8dc6251e855466304933884ef18b413b41c98a4e0722a78c2c529e1545e0f681c8aa2b36e41a78dbea9af0504a6b9513896a0662a88c3250fdd4a3e173928eaa1f068c95f550d885a450aa85c1a920bd542619981ccaa0f04d40b193ab2a0b036ca81c173032154060d5905ea6db10749b654ff826e066c06481908b8708942e14d359a6a0a5c1488e609a6b34f41458d34a9fb0a446cc4a8d855a32c2545ca8d15162a243c98a8ea5a3191c96854fb82d248baa7cc13720b14c6626093190e521ec427554f78ace1f629b1c16926c553d60d38368a9e7068c2cd54f187ee1c9498e84fd04ed441e8838366a9df067409a86711ffd21ae245805782c6057c02b803910d552860dc94a103ad53b601d94eb8a76075aa74cb1103b62a1aa73c43702412a165428b32a9cb14640068285024247dc16a541b8c5e0a0215ac2b52835538e02694e1804a01aa10fc5210a9618342b5409b8136087aa6fc73102f153760d5924c900f1a8c19281690e760d242288806a3271d447dc9192a9b71314a5e4f8385e63e0a9eec32f06ad4e9e2fa91e0a42b3ee43a885ef27ba1b6a690cd21052a37f27f2c55d24291f7e3568fe4859b19b416645ad8b5a44ca246c10b0fdd110e18693a687d31f543ef87511fee13ac276848d08860fa2a6ccd511d0e0a5c70d54d18646451a3cfc33929a10f9e1f3879ea9af19f4378519387de0fb42269192a9ab19f410f85ad0dd14db6066936d0346128425283fb29a711b40c854d1826a067c0cb54cf804a14841dd8366a99b09fc14080110a1a07a2a65c31d026253260b4873aa98f10c48aa5089a11205cc9d54f87888a3e1aa62c2f3068d530e2d28778a983130427454bf8c7e3dca0a1c14305a952f608687eea97304e433a93a2a9630b741a154ad866e44ba1d4c5830aee3f020c5c18d0316111c1d4418f8e72063c3c4844307dd4f6625f84eaa7a7101c9e95323a7b24c8a9b6c1a326d94a5e23a9296919311d446451a188fe46827bec4bf1ef952a6a5e83d88b630e9c2d854a785565296317865ea0471164811537d865a17a49be54238262508aa4ac1050f953d6e0618f5b068d520e2ad85fe900f201c3b1537d8f5e3eee7838fb90dbe1b8424c937c88970c943b1876b0fee3ee47fb8fbb089551be32394948ea712fc23a8752a8db1ebc275545b8d461afa8e3c0bd238d1f863f08648a8b3113497a52d781864b5aa22c6370f9550f67fb9480a2f740e440880c322f50fae8e683eaa8730e141fd542b85d61f4aa14c4870d353dae19685e926c21b7c4088ff71ed64bcc2488930a84719b476c54198b761afa9fcc54307ad4f7e2be86968c8b11f4a40463b8c7619143d253dd880a50f297ec32d12ed0eae20c83aaa5af0c840c6529b8642421a927c5d32431490e244911aa46b10cc91a521185fe5112907cded1c2e089c65951d5897e3d428e4c1bf27bd471e20990b1874a0ff282ac5d70da9411609392429dd30c044a44a938f16))))) (q (q (q (ReplayFast.packedGroup 6 0x1f143e483f70e1607741628d8f0552344c020c149004e01b201fcc9f1ace024c01f8db90046089c11080f719460104ad881b50e9e0abc28282430402505c08f8d751b4236541628dd5051e01941b192eb27022c3a0dac221008256c46ea84391a2d03de6dc8023044e088429d874f01ee321caac82b1087232a207bc2211895024e01f8023044e08843f28093189e312c633409384424d2c0728ca280b31c943d482c504e500fe01f8db900461f941b182270b66088402c80930082090ca0181d505120abc15185010426158c295836306b206d407280d501d60e5c0ad80f7049a094c0f3804b09fa318c6cf8d111b1a00aca9080f924a913f627e8d1b18d605240ff892689fb10e462b8d0f0c5a147a129cd0b087235e207bcce90872338a049c25307b632741a7842904dd0166113822101ee094c64e834f04de0164649854b049a320c06c8c4f005607dc32440598126320c12a8ca70ab6188c02c81e68127158c1b180d901c2313c1cb8ca101263262129c24b04a609446498ca72626320a07bc221008207542808243055e158c1b180e501aa03ac0ad83970176003c0f380f70c1a0ed45fa8ab912f209b45e382fd18c607dc6b640f79ae60934673409383fe4c5201fc023044e327c01f802b012632440728c5a81271ea41138209049a1d2201fc56d0a9613f46dc8023044e327c11087a9007e08046b68c93008256c46bc851f05120a6c1478d0b1ad603fc090403f993e008c1138db90ada1ddc2a587a9009a024c27e81eb0a5606d46488c69007e54840758d5e807f0d643b8877b0de61c3407b806d028e0524684803f02360a24159851f1ac91dde6b3854b18a915b62b687770046089c3f28c558402324c06a8ce48fcb327c6b3456d83d636e40118227193e09342b687c90e164cc43d4456d83d614ac110856d1ace1f8e1008d6d19261a1c02095b11af11ea63d48c5d0402316a3d4c2030412354a3bbc1eb0046089c64f824d0c921d241048d668e93313c06a8c548c93013c96f804f0a5615ac2de91a32ae114a61fb87c90e1a4c742b682ef00d9147e343852b005607fc28f83670b7e16f432487e309f5147e3bb83d50fca1f2432485bb09f5008e6bf85291b06147c64f8d550b6608843a480231b1236046e181d103a6011401d853b1a1a317c9758d85053607fc0a489208047088401185451b86075402095b48e9336040f585291b0614ac64f8d550b6608846e180232ab2554c1008d891b0a317c6b486870a9647a42b68439192a1f1c68680411b2d14a664f8d550442151c294938718bd14a66bf8c9f1aaa0124110854703b20a2478581eb0a52362495382ab1a1a35f4013814901f208046b4804f1e3114a664f8d5504423c2c29482011ad114a62948c9f1aaa088478581eb009e1d246868027029201b438687a9041636143438f30996f03e4a7847498a52327c6aa82211e1607ac024854703b20aa46be82c504163614343854b0e9244fa28fcc9f1aaa147c78a8d828a3f327c6aa8dd1041636141008d690a9632dc29081eb0b66147c6c04f1980da53c4382451f98be0d8c6bf82211b86008c6c48f450d0e011428f856d192a1f1c6cbc7731b2d370e15782b11b8634326e8cc9f1aaa08846e8804503a20abc6c04dd1996e327c6aa82211e16360c2d98d0d1ba256d478c925b1b123d166868c5f1afe056c0a4829b12713c661588dc29ba33c2c6c194031b8710e46c44d97805655c41d78121002e3d1265bcc9f1aaa08842d98cb7270e15142a38d891b060394ada82af2b6535de102902c9a3303e49a84c9f844a362a634cd59044a35fa011c22124b64a9c2a292a5244a07ac01180490076327c63495590402533c6c38d191b863744a008d77036a02441ac854b009e01b438283f70de64c7407c82c11e32365aa67c2271a1a360c6c28d7f1ad2533c0a4804f0ef61c340364c9f83d608846438ca5193e313caac82010a56328c6498c990a96013c0a4806d0e0e1c343b987a906ce16f42b555b5ab6a326aadbc4391b8924964928db2846b189411a55b388723432634cc69044e317a9c3c03b270d55566c582231acd376e6c082231ab5147e11092a70e9e0abc28f85411bb51d263a4856c9bb70884aac8025008a376c0e881eb040247a41138dd11aee152c02792df0ad947a66c38d851b0635a4a67854b2aa9376e110804523d2376cada854103aa082c6cd8db10d0e36da6edc74f0a7615046ed51e98442089cad98d890e9e14ec6c286871afd376e6ed91e91ba156d66d995b3844e3602ad8c2b12549377e2f58dde9db7021476d55af835201c2827c10d209d56b60b484c129113eee1928fbaab57121c33a921eab533ce434b55a7888a05428d5d1b1096a46aa76fc31d05ce3b7aad2c6750916438c7958698ab4719f416c504d88ee18fc332904cab4305a439d834908a21d8c3b28fb90e5242ac36e559f8d5e18d2957c4cd255d5676086843c8b6f06bc2db559b864a430a094c04d02520532accc63f1f15565e0d68efaa223444435f53f7899a042c9fb5595898e45628adc7950932456aac9c49902fd05ee263810d02f556462c79576ab1f120c0d284f8ab1b06948774f7d82d23df2ac5cf07242d56267678442ab0f122c844551f8352547aac2c169064a05fc3938f071f72485c2289162810302040b055838f720bfc85155818a6e) (ReplayFast.packedGroup 6 0x1ce439e878910264b3c36f844d0d464bd42018407276e238446e9017099e0b1c1ca41e9910e005428781e900361a7c067831d068222a428c801f01860a1c19b8cf919e20b1467e4fc3916222e4685c4c91a15364e3cf80e122a917ee2fd88ac9a9f49cc3b34d49899e1cce0d18efa8d3f17ec45681a3257e22822fdc8b51a921a7c45285fb0e65316e23e8d931f864a02399c8a911821ccc44e833318b654a2399d035104211f420284bd09ce1eec3b688a1090e3bcc6c988868bf722a445a8d490d3e22942fd85ef080a12f41cf873325be1b8418f9255110d17ee45486d9080a003428a801f0a1e22742f792cb271e367c43988a11fca20dc09085fb1a9d4c568c9946ca5bf101425e8445089a139c8e690ae8d3f352445292df0d3e22c2778c0871de11a7e4548405097a214c34f84eaa5bf499445a52cb897a0e7c399954f0db61ebc22284e6a45b1f6c9164d499a9222d2886c58b22194a760868836a46b179c33686da9a93499491a88211152003400f88b1081222842118837023a3522932cfe5114149567798487114148de173812b24d948d69c988a0a467030c2c64d49821a35226a7c1131a9d48ae086928ea34f04348d3522586ba0d8421384cf07b136be1948daea43f049c0b49232a3df1ec4394907ca3d306b495a507d898241f26aec3031ab9022e244835d06be0e4c1ca808b284d37f62708dfca34f179c6a74f2189a2137479051a5816e176a6fed5091bf9432e865919186664c32865cfcf219540ae24491dd205544fe31f87b6a1a7066c09a9058a19704d4a1250bf9c2e337c1118e58a16b13940d750a1866a535a3dbc6bd1f361eda83bc3351e920504a894d2187d2185268fc487243d316e28a850f04da17fa148c2911a3e0a3c1498d20989f122c33a8fcb189e316c7b441458906137433894070289413e1a094ac9b2f066c6cb5035826a4ea2215c42b24c940b624190269fcb10bc9324fbb866a44ba7d9c63723713d1617e834c9e3319d478c4f31863e40d2793c47b2b313c868da8dfd8d5a09da148cd1f27160a341488dfc9e33137424193c89dff0834a764925924a356a6cfc1a11ad2367a779c67509c605049e44ed5865a4ca2253c4ad094e11c224ec49d093e154a72bc4a527092f862f58be09bab0bec8d240f788fe0bec07b42b1846e0ac2157c045055e0742298c2990a6135762608d5d08a21fe26e8c545294d373611593869b8f01140ea46178ca6185a3bfc4d7073e1d843bf4dc5a90211148b14d9f8612367a6e1c319206936be23e90349b3f194c9df826304da02e434b87a904ce0afc86590b49b2f04d476d4d95867203126c9c2e7207d15fe33683290afd36463b3903e9b1b12148774d8988b6514a6c2c6ad1da9360e0d18fa09aff120c8744d7d823e34f26bcc10b098e558a6b9c64f2b3d354e57d8d5309a2542c4964d539aa635cc6bc89b528d2289a6bccafb19522be46bac0f3276d1f8629787e09ae7051c6b5d24d195135a618493dc9abf120c6aac67523dd354e0d18ca89a33001c0ec4d17866219f434386ea9a2b3eec7d94d0d890647ba65fccbf1b21342e20385b90d46516c674c5e72a9e1fea3bfc77f0781339e09a83390325339623b863f28a1338e82d86de998f17a46da4cb78602413a654d2bf15dd1e4e08687929947047c68e4c9f8346531a64ec431276d31ae179810f217d11ae241842b0b123ef434b846b18d5326619094da992f0cd49fe4c95899e5402649c41d2a3d32462d094412381321e36693a3288d320e18084fa98ff131c83e4c6b872655dc2a1923698d33c847f24c6785ce434a631c1690fd92a0e0898a8298c302d4a914c5f85ae3176103933498b704e462bcf3705ad2a363178a8c98ab35d40fd8d52989f04e4a104ab98ce615cc34e42b18562496a3f2cfeb029911a6095942a857f331c14382bf001211a23f1d37505711ea63578f2725651e36286867f050a0b5204cc4c102d202623bbd1a7080e113c3c64749805655c20a2c015003e05149e4468f86620b62343c671090e0ea434e4649820a53d21eec42307b91866338952924561baa2b6c67123224c3a2b4c32708dd147e270933f282612b48ef44fd8352531a27dc16908f23bfa277c47d247911be266848c882f065c0ca846f096a4b0a13bc01b003e05dc91a4273882e47f2121c6670226090a129d30524b61b3a121c4c70d1d084e850834283bb06b496541b5834246c207cc4c7297903de0b4812720ed024e0b4929c80db13bc2fa84a323bd01a629a86190bb501662d08e56807f12dc3568ef28047327c6b3803f1b8a01b40118c9f009208842a381d905463c2c0f595b10e9e089c9c3820b0402016404980eb189e32646518ca9190e325c0348c928127371c6cf8d931b9a31fc68a8d7300d30b14343814901f209da02cc2211e1608041058547270e01240ec82a3051207ac3a780591a2e36546338da11aea05240138cb7009e1c14034405984423c2c1008547270e01240ec82a3051207acad8874f044e183402c87e31a1635e46b584fb0f8a1c9468c40598c1a14840f5854b0126318c62b8c6b18c21a1c02c85688127152c027821f0f8a1f241fb87250e16077404982c51a2234646d340939b1a0104687406d807e16cc11095b51b5a366c2a38f0b270e48940f5820b040231946d88d6f0a96013c0758daf043e)) (q (ReplayFast.packedGroup 6 0x50419a919981ba066216dc2db26264ff28bdd4a90bbd45663568bb6a29f445c356914f03462eda8a7c6ad21aa445c8a7831922b20b740cd8fc512c945663568b5ea29f1ab41a0831116be0c6c74851178d5a51f286ac6ad13c115b635986b5095a138409c848b21c61a1c2b691d70aa65692723c257049e33fc04d8e46a19710441d29199224943167d591d88f2f047c3cb50b5844237d283fc55b03ce003c30150718a4e07c42a5856aa08714e41ca4edd8c3a3ae62d085fe829307bc014829702924d1ca8b440d876a103275bc2ff05d2287275ac5010a0617f266cc169275d335e66c8cd71d6a0ee475b4cd999b23ae41db8cde99b30ed41dd8cd89c1b0cdc0b8833c9a47445c7068d230532350a3c7cedd066d10367b387750f1e1032818c2cf299913b627684bf152540ae1b7920b2af9112e90c91e088930c9422543e788920f9a7f2c1a125f11dbe9bd876e99fb131467e4c8b806a322a43dc47510f5053e23f814e9f871334a2d44178666105a7d3c1392b453e6623c959c9f1719f47504f678a5654827b1c6712189170e29685c28a6307e429840698b4201a2628c06518a13c8623c959480671adc0194f19a71200fa76fd38d007d312e11c8c4a848f091c8a74e13a46200fa6fdc7d10a161de2037c44f00dd119e26984669b9344b4903407988ee01e2380c4070e01370633293c099fb11dc8384cf989a24b4a678c32528bd33863398555261d3236280850d0cbd322e299921b0361322647592b12aa123ae01783b90155238663c81ef1bfd06569dd819491bf37241dd8dc091bb322c646828f191122a6296930a914b1224041815c832b06540bac175042d228666c8eb90452384a42dc141283d1e76267842126bd1ce61918fa68d0b06a43494681891606748e5448d88ea3e62226c1690867030ca3b442f8c7e239a0f4c127206105de28a85070899059691981650d3d022e22d90c8807f022c456803f113a1a040f488372b5e20841808cb709f63b7c45c8319064a221c83288c0811700fc44e8681030a07a44548071216a20dc39c88b108121304061832126c500fe04588ad007e1a040f488a9085e069c41b88211142049c1ae92ad10b60c0c8078405114a4dec0bb442f807e022c456868103d222a44509383085e2084093843320fe2292219d38310420d74956885b06064dec41b8177a08622e2045c03f091a228201fc8a1106e07a434193970d0207a445488ad08f653043d78f07086607a44568681116200fc08288a908124c64341808b0846098c45280a510cd00fe0bb81e9007e22b423d8681106e53043d78f071152069c219d21f104105de0f4803f115a11ec34088b1106e53043d78751115210246e788a1084650bc452403f906e07a434185190a0e00fc45c86590c7e35446f0810d0356208201fc01b003e1a040c2817709ba22c445483610866143c26893091e4200fc41091a711811a063408821106e1a14456810d001a007c08e885303463472370c63f021a3542340c853026a1a1427181e90d06145428c8507115a12140cf93c90cc61b8444e86811ece37ec41b88b905d2133432c927f19ca11dc31f810520e247e482e84a5099e064445280d107763382340c1e9026a138c24293c9033e1a0c28c850f11821a043ce90ef1172237421884f291bb3f3418c95688f3b2304454879d09a2133c7e188a48f3b53cc45046e189c612140cf868321961294a80468590a6138c0f486830a32143c34286e1026a0674450848927921e7481586808f3b1b840f4819d1142122409a88a92a1222e49c188b1081244148a847898cce04ac3ce46e183d211ec41086e10f1121ee0868f8a8f134a747c546e190424a7476387b3201a07a431f88b90c8621cc184882108f6053c44386370f12404c3704789865e06847e646e183423f3a342c8530d0a227441088a903d21b8423d8301097613a43d9900d0f5e3ee431f88b9106e42348dd8451110e447444e869f11811b860f4847b060212ec27487b30f42467c86a88368d0b214c41b889d0d0a219c28a801b043622a40f486e111821ee43dd876d0f623e6c0f4952f110e066c011911d09ae22e2342c8a903d2227437088c108660d7c34282e9110e1e249b8468583d220dc3dc87b30f4204d423d84e30d0a1a3433193c90f1312244504685915207a444e86e1118220dc3dc87b30f4211ec34286910cce221c31f911d11711a1631b86850f123d8c43947898f721ecc3d0851924d222e4186878910b6072c88e8de88f13159c4588739a7062282370c8370cca1ee43d78fb90d3f17bc19186e08bf71ebc27344d78c7e1aea24dc3232ad112360d691be83d31a7c0f48852889b4e648d29224873f06b4a6342c7835a4afa0f4c1e9116a17ec454889d058e2304acb8837098e05a426b84d1099e4e3c452839f09361cc41318f5d10cd0b1e2fd88b503d2227434f8145272a06aca8091550946477c30f923a828b0514251959683d317ec45a81e9058e230426e937310423c640928675106e10ac90b83190dd6128ca8688a0885711e426387350ade3ecc8ac42c7916a17ec26e81e926e6120c19282c7089a10ac475882b276e43a4213884510f6237c265848c885710ac21893b711b911362fd88b503d222a435183251e3204948bd42c791520c942fd88b503d23c6409292d70bce120c1ae836106be) (ReplayFast.packedGroup 6 0x133435084a30c3233fca808e7b176933fe30c84cd0d4233fc73dc6410d7a39e640187992149398e4af91b5122133fe4b18bb5236a295453ec1690f831f043958795038d186625a861914fa258c0858faf0f621ecc394900d06fa13bc52a81b516b929f6350906c8c3312d4350919120da4ec452a44ff827a1a8453e8cff1cc626f447d89db097e09b44ee861913be190423d8e7b1392199c17184ff1cf248343f5860d273d39ee67f8a7d11f60b6c4ea4e7993be11ec32084bf0cce1eda30cc83710661acc35a93951ec6475c30c89ad26560cc44e481db05be389a714ce2904f139ce359833102723d5ca0b815e9cc733fc53e84a32a0223ea53eca7d19fd38e635986ad24be323432f4a7d827a26f453e9247139129f641b883314fa345c4ea4dab816e0f7a53ec9bd14fa33fc6d591b513b536ae09e89df133a0beca3f416f88f205ba67fc09b13a529f64de93e113bd1fe617d810f0c8634ea09ec6ad13c212d43fc813d232236aa09ec6ad027a026c3fc8b8b0d5a128ca808bb6827b1ab452b813d19fe1ab46d58a7d2a52360623a94c10f6215bc8528bc094fb1ab418c833114fa1ab445c88b70d0e2e6253ec16917822d7c23d913d1e0e1ebca6047f981361ab45c58a7d1cc638e409e8cff0ff211f408586ad06320cc452b809305c22d7a3fcc6ad2a523604356810b0ff2049c52b4a7d8d5a36ac5db81ad027a09e47318e3919fe1ab42518efb09ea047c32d845b08e61bbc18c8a7d05f60b845bd4a7d8216024c53e8d3a9cc7026c3568b8b1c7246d404d8cff027a45643568b8b1f5e1ecc80684ef04f22d7a71cc6ad12c904f6356813d12ca1acc3568e391c8f4bdc7b1865e9c731b9c6d586ad034e38a45af86ad19fe1b9c6d584b5261a069c52b8bc105c60c9c6ce4e299f4e555c7ab80ff1c034c9c0ad4dab81361ab45c5413d8d5a04f45db809b171646d452b88b711721b9c67f90db0d862f02372c0b722f904f604d8cff1b5604f43028e28827b380437286e70d661ad43568baf177a102484087b3201a13bc5af94830279380635684b1278a2e626d5c0bd0bca1ab425a8dab1c0242043d787b317162ebc7838751201a0fbc1f684ef089e125c5af8187036a295a700ce011c531ab4714826d171538a63568bbc9c031ab42048bae9b571ab405e847d019a295c09391709b030bec5e04cff8d5a2c9216dc1a72165026e356809b05b62c922c2d3d10d7d0b6e2c282db01361ab41a08311112a360419b8dab01361ab41a0831105b622542c28d81066e435474784b101e6037474483fd19fe0f9458e4d81833636e2499c3371d21161604d858505b622546c0809b05b622542c28b11137624cca458fae9b0326f449a8b1f05ce3f122c2c2db0d5a0d04188858528ca39f244ac31b1615161604d8b230946120c27880f31df50b6e25a82db233e46c216dcd8105b6026c1a086a1164626f4516858502d2225439a89312b5e24d26c0c09b095922562668f9b286d161659194bf163d15b60d78db885b70b6c04d84ad05b612d48d8814106324662256c32114590b6e356834106223a4488b834109461b9c19a84a7035e120c07984f08203095c717409b8d5a0d0418882db222e026c2b686710d661ad425684e10b0a06fc1408ee1003e04047488335035e38a444a84830aa614722c2c6ad06820c4404d856d023e1612646c671090646e429b869c912b19c40d78e290a6e46e22c2ce691cfa0a346a2456d8d6619c435692f7261e14dc32f44a789c252e49b9856c87e7414c0ae42db86820b6c356947a85b7161418c84b505b605048cc409b81361ab41a084a685b70c642c282db068222540d783f301361ab4253c3110cb63ab4320943e87e71ad435684a31abe120c8dc93fd09e2323495d42db912a161418c86ad06820c44251811f07e60b6c0d78d452a1a043c08988fe87e71ab4359809b0b0a19f444a86471b020c641a084a31dc200440808e01035e120c25393fd09e254341f98559070d3806770831901ba3b5a6c0c11f06820c4432d8d8085b712d40a082db033134fe1798d3685b719f416d48958b0a026c35683410622225469f865b1d5936066a18319027a348c73d82f105ea080408989b29a7f0c642c286ad294a3d5a44ac6b3063219f444a81390c6e34fc245869b02c23bfc6914d3f8c821ab4a1f48958272505c16a4893826a067c0c9458586360c641908a3d0d5a0d04188858512920bcc73e4585896a04d40cd81928af30114a75409b8af21b9c04d45798d5a453c70e8341062239f417982f505ba39cc35986b51b021b946d5857916f6265c09e8f570402505c70082971a7d15e637286b30d6a1ab4714858b040a16142bc813d0bfe224c44a92189c531a749878483035d38761908a569b033a3c7238e290402380414b828b1a7e505c731409b8d5a0d04188914f1cfa39cc35a8e1d013603746da8d81049e35bc10090311ab60a2c6c74e1d866e1ab41888e1d1a0646947288e2d04020b3c73c4e1d866e1ab418886b30d6a38748d38cef049e33cca6a9133045644e471c51a784020b3c71ccceb051633da70ec33704aa095c8d28e1d04020b3c6f5828b1c71469635a94aea1ab1b9c7484e73a29e435435683410622295c0b486ad09622a9c19082f10426366c73980bd01861b9c9008bae9c5b093412a8e2ca29f12d488b914f233f))) (q (q (ReplayFast.packedGroup 6 0x44c08788fc9ce331f470781fd1d45390666a8ea9044e394a67dce41049a33ea3dfc4bb09d1107e066841f07fa1efc25994d29cc343549814293852639846fb82991ce1386e0d391e28527386c6ff82931d0d4576002800f01754566027854b25c143061b090c0a29f0d7c1b083f9007d44f61fc9187013e0fea89cd28703a944864a18589127143061af90c1007d445e005801d023a4722888c01926b1439e329926ea1ab005c00480ba9acb0a6c6b250c1883e0fea776c00b003a04820acc113214a3bb48f5415582b2539c0aa4fff842e44cc00780170a16144c0f3828505a13e5e008800502413da62458f6902723f2c79b954c9c874fb45284e3daae6558471bc03f018934b6a0f82d901fe47da157c1d1055e3f8239ac217277602740c8436986120d541b48a2d0e6a2c7ca848b2710e621c44de8d2d126a38dc591834f10d538de09a84c125fe1ebc3d88fb90e5238dc0b384991ffe4c3271bc17d020a057c2448b189a5b0c241aa8147137a34ae08f92b88e6b26f4984811f257224d21b4c309137a05a41aa8d2d1a561cd43948f5d16364ad458f837d020a2c6483e8369126934b61848355137a34b40528b1b256a2c7c5858e3d1c6e2c8a71ecf9702d20df483e81051f9624d271bc4c702d24bfc3d8872920fa24d416d8b189a5b34b458f84d12a1a2c62696c169098e3e5c0bf4d2b82d23b1489e93e3164d00ee01d934b254a1a5a694cd291a56390c14a8e369a5334a4696828d1c7934a614d828f1a51346689982170a06346269ac6751eca0b62693c329161506d669a81b51a4d42ce1458e6e9bdf19d416c4157800e37ba08dc1570072046a847d4d9211e0a6414d8d26a11f34f414e8dfea10700ec0e84eef89163da26d0c501231135b61aa8ddc9ac3155499b8eee98ab358462a8d6c9ac3420c6d081ed1ac1420e0f881f51ab1022e04590ee89f70c0c27d4db19b3631940ff8db09ddf04e48988eef0b31050e168855b0285415633e814105b240668d59313032d363e2ae9336856b3ad478e86011d6a49d20ebc2b503ae406479b905483af075c15acd9b1b1e0a2c147828d1b6e356c15a8d12a103190435185e9231e13349ce50559b36356c14b8d128557134c82a414383ca079c33e814283af075ca938f0900120aaa0ebc045282e14140eb506d827605040cb885b0f1a1f42821d30d094a4172818c67101361baa7f0c1a700fa056a7e2d1d301c63f4a435c19d026a21ac89b4fa7943e2a444d692f115413b8624491268c630a04a0d863121c93a3e3dc87b50fb6130417f946127b6470c8414e7b8112457203bc07702b5019e0bc817d029600940b6816b00ce3f82739c4c50d460c04332863f211e49a26e2c3490ec61dac7dc8ff71b8939ae63482d69c370a2c1478e1a9cc70d3c0e64c8984523222723d3cb16a20c9c5244e39890e19c48904dab899a45826c8c2e7251e40346c84d878916439a155c2ab27dd358e30393389a4714ac018836699ff150411d9387079208ec78a8f0b04160e6a652c52703fa31ba650c04f03de01aa56ec501268529f60118ca51b0e088c6b1498f8a76082c2ca49518a76082c2c948df890e0e523a7c8df194109162a082450e9d1f062ad933f03ce018474d43c1892e126488883c08ea70ccc0d092048e6711dc23a8479131d1b86a9f86b99c220a2c73546199a46505c94a44ffa08616621d8c727088e562a0dacdff051a37da0c1c475218105160f082d8827b3e5c83e40f7800e463204dc13d01361a842518183162e06d45c4906d170a542c0c1809b028a2e1c35084ff162e06d45c4813d20da2e14251895701ee40cc52441b58136060c44e88990d0e2dfa0c1c14509fe04f425a818304da0ec45d9861914a646444b09247036a2d6a30cc6b30d5a1a848368bbb0c32391c4b0461982d215a623e90c08763051413688af1162060c27f813d094646d4a808a5312c203dc23786b91775060e0a2826d164105161d8809b028a2c5c251959709fe051458f813d01362c5c3508ec70f623e6ca0c826315b9051627f813d0136060c0a2856927622e122b4ca7d12ae128ca85414589fe060c0b4813d0762128c30c95011c7205142378949227a1cd4394905e828b04f427f83b10306128c30c95011c7215a40c281450d730c643614569903a15a4442461989fe060c30c93b11155186627f81830c324ec445646198c3213fc9d881828c330ec435c81a70c311ae627f813d030605a43e0895e8c331acc35a9395091639cc8eb935316b2254455041838306186437086b9115646d442746e1915a46d442946b983061ae41d8868717251ae630c818309fe0ec425191b52a023bec71c8e63147a042c17086b906a21b0a35cc11f1a6d18660c183b10136128c52487331709060e04d86ad03060c445248db9033604f427f809b0d4218644ab4183876212d435c83332a5206848d884171b7e4bbc0c18d8b049635ea35cc3b10d661ab4723813d09fe1a84488861982161d4a1d8c13d09fe133404d86a107622e2473d8b16876304f427f84cd096a12c435084a30c322c8c3708b1f09aa11ec67f9191145a05a4a6087b10ade3e6ca0c8add0c7e10ec1d886b906c62c6c2d98daa9d1340ec5854cff8c322c8c09e86e1163e13fc49a8faf0f6215bc83746e189fe04f435684a32a0224d4591811f0cb61b8230cc13d09fe) (ReplayFast.packedGroup 6 0x46e22e4c5130bfd0e8e2eb909886f313bc1bc83a30b9211d426384e90f761db491889488b9313bc1d1895e8a470c6c91893b50b090e8e1bc8479021a0e8c7d787b30f7640343b6928f16b612545af912f06320d2224ac4c71f5e1ec42b78f9906c6043423c87b3201a4a3c3948f9b215605e435f80a30b6616e45aa83db08462d4a1d1c10d08f236445ac43a1819a407a1bdc479021a36421bcc5c90a46256c3808961066a44bc4b2872d0222042423a84c709d21ec47cd87af0ea2206c40f8821017a03344ae84090bd63c141f7849507460e841bc837b0c761af2410c671066a050416c84e1214206642ad84af1042079c0308471090e2562410c141033220847e88f1b0fba55e44ac472d88ea131c27487b11f3615bc3948335028205f421e90ab02f2059c1b189850d7d148e2e4870112c211d426384e90f620cd4897840b0a460ef44b2452388ea131c27487b10ade1ca421e852312c91c064af85c98b921c043968b9d1f5e1eec3b68335225e39ec7a28aa69cf70cd489784c71f5e1ec42b78f9906c621ec31b8e7b17312e762638faf0f6215bc7cc83631f361ca40868335028242ac83e81790d7e059c4c2c0a30b6646c40cc87bf81be0f6a396c10d066a0504263872d02fa059c3c0d19923611cb639587290f2a1d94790834d0c6e0bf45508f3517251c0619a8ba1021a05042638b9f1f5e1ebc3d887510e5205f40b38497033202f40668f05173917260868479066a44bc26385c917663ebc3d887290ade3e645de8523076e05e22e4c10d08f20cd4897867102823f4426385c91f5e21ec20587b10f6a18dc8b587290fb60d8c29188b917323cd455382fd21fa019465685631fc654922e4c10d066a44bc0a08671098e2edc2dc85c9214206642f281670fda05f431b872d0fb61e049238b928b9302f40668701175113be27787bf0b924edc2168483200644bc18c8a4d01f225e2414c7b3201a4a3c51e45c9a09e20a44888341035e1ab4338810d1a3a047c3298d731eca1a5c9d18f75149a214c2e44829a25e0d040d7831901f2131c8c28169225e0c6435686710ca635cc7b2869727463dd4a448829130a17262e490988f7f13bc3df92170906400c4ad521789de1efc415c91123ee257a3dfc7bf1056120c5269003884e400a87bca7b275a28da415c7bf14a61efc0868a511f5e1ec43dd87291f361db452b90ab28320d3451382fd04be287a3dfd24b0f7d1dde061877689df13bc87b89111aea20aa8dbc653237120ae0b4912f06320d040d7833712be11d4a6087af0f621ed478387290fb6485c7ae81251056461608f8d1d125f044c49a482ba3c2179435686710ca635cc34b93a30ac63dd48c2882b2b1224ba8c2c40b0c2943de277912f063203e487b8d759aea3e8287bc10d225e0d040d78d1d023e0cdc8748487149541e617390f7251d16162dc85849b830c844e847818b721842277c4ef0f02244452b8a530b72370439587951e4218dc8dc8a509b83043423c90ab14a23ecc8db47818f7e25944b08321069241e43c047bf8642418ca6d842b176d1e063d186372372257a291d0ab02f20eec27643bd9f361e042dc87a308720ef2277c4750f7e1ec439491f714a6244452b840b021a16e485584ec820f4174252889280df3ebc3d9900d0f421ebc7dc87570cca11fc194812b05de3d8427790dd029e46141648dc10c5a148c08386ab00dd1e7e3cf80e10eb9409604291ca8faf076c85392fa83bf066c8ee845923c6021409c8fc928d6045c06281df00420b3c031c0c900c51f5609393cc87db184c3ea87d70ea23e6c81283eca4473ee439c46798cf20b527f0c087289d38a608c8fe08d2706ac349468fa4461fea33dc1390cfa0cc43478f5727fa38a433d8356a4ab10b42038dca960719c42d1cb030b4540567dc9014a48f158ca144259881616e412c45d3894212c4368425984b2184a2a8c30909a6194c9df85d30aa148ee8898b5aa47305a493052339f7250ca902d35519a945ce16b8c5d21c543c61598eee8fff0cbcab987fe9fab0d4c7484f038b5a477a05cc0b90bb5317e09c848b226219d47e5930f0d323cdc62f417584ca05d2700c4e329724dccac34dc989161a6c0b08c5d05b1313e90291b08f1f16c462a41758cfa37249d181748edf041403b467b854a38022d8c0872741162e871858b09162ae462744618cca1a2a1d3c67509a64dec8748d730ca611749d18f0282eb43c418691730c9e195c35684e126f6173c269876f0cf63f54230904b0f1e0e9c2d88175096d48c618d8348a44b19f419a819b226e12d4375521f85ea0d321f8c44f092a0fc290dc53b0a8a1a6a630c5cf09a610a40638c6107ad4836200803ea40f0c8c1a44f039e061a5a902c4b51e91464e2f78409232548061aa8d44a34f194c7b291a6a3f30cb43f751f7864256b276ac4c11da9472624c9418a3874bb43d751aba8221fea55fc31f05ce11f455f51a78cea43a491c8653277e1a5c16c8487017235da8d2c141065e19d416c954d1f9e05cc0cb8d691e1256a2803c32d27f12afe803834b091e2afa8cfd12b206146360cd841ea31317a47fc4ee1810e3b823ffc19f090a47fc3ff80391da545f60cf911f20b9401e7da82e71f55333674f8e07045233327d8c6a31f62401c4054c238bd217ac611415d890a067c09a815ca2c30bcc17888f49d0f)) (q (ReplayFast.packedGroup 6 0x1e9c3f8c4750f83131ca9a47a786362d72040c11901010e1e005838712c51e3e04d8f488f0331ac7f5905e870f0e1c00587810e4e3c1c8318a548f030434263817d02d229523a6c1a3189d1cce35b864727cd1b0e3d38704870f0e1c005950f172d18d633e833502821bac25a8780870f0e1c0058962870f18d4005896300161ccc263810d070e44745da84e90f621ca42b78f9b1f322f0485586bf02f20eec5ce8ba2870f002c1c38b5c8c6b002c52a924b1769172e0668e36895b131c8468f811f3110ae06691671ff90e2633e833526dd0e1e91b8bb480db344c6d684391b6d017686485cb2095004e0bc810d12c5002e02e800b002619c404d91df0c424c3a009c3410ce24c3c00981850c420e22009c0131c26213c77b401389162ae43388fbd206a3bdc009806d070e17d48c6406d826a19c4872848b09c211c40cd90f31869002e02e800b095a01b421590310632120c8dc91e70c6e075c89044ad885640b42358c9f122910ae036811f021a0d0404d91df205a120c23591e70c3e4edc58c83111a7d01b62418671095a435c25186eb063201b421592b6895b12b4036c06d007e40b4241846b104e43d2256c6350d8612b231ac06d007e120c3388d0d237243d431b8f210f361db442c90ed110912b6036803f205a120c235885721e904761728fc680170174005811d023e40c418c8341030a06bc95c86711f7a24e408981d71a2218dc17891b3124d04760059031023a0cd41a081af1a56244208ec00b00ba12b408e809b23be17d401f9031063218d440e8fd68c6b0d0418886350e9a24d46c882dd12a51d3649f82dd129d18d608f8d3702263f1c49f44ad821a19c47de897b098e047431b843f0f361c0c9478b52823b026c8ef86210d2d002e02e811d095a0614709800b0ca60d040d78341089a36e2256c341030a06bc41042bd857a253a08ec05d023a12b4709800b0c6e194c328400b801615ce34b85730afa3dc47e086348ca30ec44888f210ade294452b87b1290112b61a08337109e384c895411d80ba0474253c67102820cd47e88c97233e17d401f411d80ba047402e8653274e00fc34b800b2ab90476709826b0682047488b844d84ca0c4a08ec6711f7a25ec08e912a86f33e74a40411d863204747e3837912920bf4548437985ce0b94491411d823a2d6215ec2e5125104764af810d06f22a82005c1bf001600740dc811d05790ec623a8479122d0de694790a921d9075e0b483b080bb0de402e81d68763417c1d88808860b14342e4405d80ba0d0418243898ce21bbc8ef84a7066d0c16338848b0d3a32340d4950b2aea128c7ba85b122620cda02ec48b0ce2138409a805d0eba417424f84710712408a12dcfc123bd075e1bc848b09c20c14256878f0136075c12d91e1209e04e4a5c937321c63bbc7ba86370c9619442d8921902c2041494b87911e0e294c2268baa84b7075c23a90f727622c820ebcd9703ae44bc8f08319066a17945ad819b026a2a8c59090ed03b620a43b181670e9a064405e825a83af066c1a08311244a2d6c0eb8d9b05ca2a223c7c3790f82122c6cb819b206a42248e585090a2206ec0dc878f10bd1f0623a84c709d21eec3b6947914a5184631b8eee895b2ecc182c3790682131c308847509d21eec3b687c1060a1fc41a48e1d275a12b23f8c48b225e4784764833721c63bbc2a786370ca21f2c2d892028ebf041437acfcb01da0582182c4e126d211d426384e90f761db4565937302721ec47cd856f0e52122c3388349069a0c641908e1d1eae2134428827b060a1bd431b82ad11921e8c35d8fcb02c23f141b18a4d0b6603bc1ed46f582720b6424584c70d3637242aa810503ce10f40be90ab02f2012c0b5816d28321afc01886f50b721fc2182d4b902720b041448147098e07ac04291d31e360c14082811900421d7c21e90ab02f2023438894190d7e00c42dc80aa959711d426384e90f761db49e583488f8340d4562809b0f82489423a84c709d21eec3b68349246222546c88b5e8f83122c86386510f812b160cd8d97091642248e585090a2206ec0dc85b118aa216242ec4af03211f066cb848b0ce21a7486991e48ed312940c846118f820de41a0885d20623b2418c809b0916131c308833721c63bbc7ba86510b62058408283490eca1ca40be816914a118463e08379068221748188ec90136477c2f28319091619c42638d970336313c28f8dc102262d6416e83450ec61d943b4874d0eae15bc3ed86110c6e10fc55081db214d184634a85630c2218542d986cd213212940c880bd019a096c0ed8ac5080e2b2a6e0d4e91af51f061bc885d06820c448188ec90136477c33884e1188e370419b90e31dde529429b82d7040a1f026e0c34120623b2424593a90336407a42ec37910ba3bcc09c8dc0a03f04d48e5815f00fa048400e91689b83131c6e08fe3820a3bc45c94dc182d237040be4ef382d23bcc5ac485d94a2122c6cb819b206a422486985090a2206ec0dc885d0b2a3152782c2e51ebd3bce18e81310e7539ee6c38bb69b23044c97249858906479a361c4830ce2050419a8ef31fa21b0a414d05f219e52c2410c337279636fa380c10d08f21c02396c32101f11c067d7924b105118ee5ad812b05ce49b45d945d7976e48dc5af44efa93a2e4a1bcc4ef06f2068ca878959021a347408f8db90566) (q (ReplayFast.packedGroup 6 0x3d7449642cda13a1a847da894882d7000c4af405592ce000e2638341021a000c0338f911d8e18dc3d887290ade3e641b18055236605ac39085d12a72047c6a6817907760c8c3f68b1a82d7043476387b10e521eec3b68179014a2a7c063c2fd2129015626985cf00aa4272033c00302d6019c23c810d018e204431b8f210f3615bc38187b1164e2e9c5cd93f505e616242438bb10296019493e40c78cea194c291406782d604342638341075e0e9c063830f0442204431b8f210f361c0c39888bf11762c9c179806704d62aa2164c0a306c650320b5c16b021a2d844e88ba6836718dc974416b8b9e05ac5b04003977205b40d980030cea21420d9c6371e421e6c3b68b1f06465312063c5cf021a3edc36784b10c6e3c84063879b0146537a0b6c0030cea194c42840038006173c0b6400396b2000c5cf416d96b205ae269810d18ce04ac55c82e70c6e12b438f909d06c61ca402ac4b122920f7a001c479021a13642638c6702562ae4173866d063e12b438e871f0e06114c1ac852f06ca1d5c7dc872905920b340d9817d215618b402a854d02da05ac37180030f4a17b41ad49d182562ae417384ad201e1c7c1db8b12909b04346a243b1801603bc42687c1001603bc1d88bb712be2d6433a87e10c6e21468918b92909b0ec44b38bb910f62d8431b88118cea148e8918b9a87630b041d885d72a624ef44088ff71d8e257a1d8c52312cd03be0778d750761198ea5c937309390ec600583b10cc62efc3e0c47506461f02404c3451eb21a7a3f6c2f3021a19a682b834708a2353a331cbb30763002c26383b10cc619a426387ed08ea4c7ca9a47ed969229dc355c1690642274482f466387621fb400584c70cc619a6191838718d6044c58f4663898e2ee423a95350636230445e8b61093b04d4271848b03364eac24e817325210ec63f680ef0d6e002c26383410512194c4048ec70f5e3ee4562833d1b920c8c2f494d12022345436f86630cd619a451e8851109a1aac6d683b09b933b1c3dd876d28f229626d6c139020a3722562c8091d8e1ebc7dc87ed01de2b14a6886631b0d2b163f6800b1589348633a954a9013002c4048bb923122942404cdc10fdb1fb400584c71a4236b4404895e9b5b002c3f68ddf1a43259c5dc8ec70f761db41a682f3164d1fb6077800b0fda36b471b8d2112bd38de00580ef0fda36b46efc10d18d536b64b3865316c22ee476387bb0eda3d145548f3517351fb600587ed06f6259a3f6c2c100161fb46d64dc1915622b4ac34ac591822b1209bc13700e6058a6d6c95f12923b1c3dd876d12ce0c7c1a44d9589a63fea291c12b05ce148c936831f177134de19295a09053133c86542b7a16e0ada2aec4710aba54aa3f0c4c70fc11fb618f85228fc31fb48ad8f20892b488c3fd43b19d8e1ec42b784750f961f8421e417faa62444c1d8882881df002c24a80ef035205fc69b81391b2741645cc4d37898e34dc6c98a57154e3c145af4d938352478c0828a571e9e2d7a69bc3411a6d34fe09a848b23963f4c03e8eed1b292a8e0d484dd154534de0d48d9295474db424e417f892a03bc551817f035234dc09c9059100e292a69bc8212476294a551c00b092a03bc0d48aa302722e8682c8b9a9547002c24a817f16c2532c52c472d85ca400224ec135091619d47008fcb2a92434c21b80ff1cd503be24a80ef093a05fc5de8bb714ae18462f48d14893b03bc24a817f093a444c7bf8f7d0aa718dc7778b58893b294476387af0f623ee47cd93bd0f7a184451e417f8916066c09a8db928fa3f4c15991cb21ca1a5c33985b10a0e1424ac340ef80162f1400584950916131c5dc88c1117a2efc6c88ec7164e1ebc3d88c4d2b0e3c1c3948f9b14b23b440b4837d16c205fc082813921c63bbc0518fcb1de2474cabf863701de569403e87a3093a154c5d384ab1531125639684951546259408684950e5a2a8c0058483098e2e84a888a5697432ef49b681a30bd22ebc80b8601173249545d24aa380162a8c35183bd12c12a8e2638479021a2e7431b95112a6220845ad8a5326da068c5d586010bde36945ca82fd1e6a2a8a396c00b177e125400589670e5a29649b681a30c02377c5d84495892a2e845db8d219d8e1eec3b692068baf175c4b24ba18d4620845d98ec70f623e6c7e189610b663b1c3d8856f0e521ebc7dc84c7021a3e640bc836301460eec5d083db064640e42098baa892b002c24a89671a422ee45548ec705fa428a690d5ab173526562f58d208c771a64795869c892b18ec24a8bc48c7718ec4ca4495977212544b34d0d898e191c7c3925098d70c8c1de93b506911e060b484790f012e76945843e959714d46bb49178226245a55cc47924552a2618f8523123924a62f48b5a922f0b74a96485f99c24cda404c47510112166695890c9053245c48f891d1e62243a410c5e906461a8c6714809864654d2291c10d08f241e21dec5e90646338a1c3c4752a69002e1c383bd0a46002c09c81a920b22e5a3bbc6eb06321dda3d3c1390cfa4e8c19a83890336065c80c80cd007e077a291c5230f4e002c8fb8bb48f4f002c52a4523870e48941dec809077a0e1c0d49364877b002c5ae83bd001620821dec3871012002c342936d17760e1c84d800b1782002c3d383490eca131c5d18bad0a46101c1de4821a9962952404c00b176a) (ReplayFast.packedGroup 6 0x21844b341238d56000c17a88eb0ca211dc26381130c860a8414f8123232a07041388567121e24540d4848509a2199c9b290cd158647745b949158512047c0da490f80061ea417a8477098e044c321829f04e20a84144865b03820d04188929491d7000c17a86652329194632885d711d51da63b4905c91d71ea4328890f0512196c1a088eb033e51c2487c2890d0a2d2a475c6510006131c85290690f2a126440093d70d0a29ea328c65109a2000c17a88eb1213543452548eb82260a2408f81a31a21194600187a90226190c144811f0682196c1888d428ba3194451c40b181621742474c19b204922562908d6291270cd482a440d80561032441c08f19111c0611487009103560c001421f83ee087a43fc3311ead21de0148ca490e70eec6914861996e000a428c4c71f3120460158f668fdb1ee400147a98d06000a2fac5f30be217d401f851c8f4b47842f885f3274e00fc7b642bf857e0a023cec01f29c91e2628695468f0713243c14781884e1e723afc4c519c91cb633895248e3b066ca83470388fe1e2226bc4d700051c0604788ea8deb0c8c5dc46e38f521b3a328c68310fd18b67108cf704ae399a2f6c5671581175e268950a8ba310a4788457d899602948f643f3826a066c7e483f28aa70d7c1b0920c8a9b416c9de4523826a066c0af44eb89861a6a24ec48321ae128c8ef84830c42479a235c13909161bd2065c0cb28610ec619b952886df0dfc46f42e5880a0b9496c435b85ce40447ac903e86b32efc2f58bb085cb4734275416b849a394a077c24d1c5d004e1fd803e80173ee48b140038006004c0b581a9090a43bc0b581a928f9000e009800b01de05ac242800303520d64584826b05ca0d6c7b781051a6d0d6e4038b7a86b305ac0d480ef064a05a424294cb1a6e1cec1a4810508a21d8c7b78fb929a22d6a172cf5f22260b9456b400b8026000c52a816b035212140058341026a0d6421884f3094a224c0c8833901b247fa1acc16b26da00fc24281a901de000c1ac8b5d1ede42240828c6b11d10d6607782c1063e0d620aec1a9026a3f249b6803f02b90d660b584850352409409a936d007e03bc00183490eca1ca41ac910521550d661ac892919c50d6680082e510c24222009c0ef0006004c19280f912c5004e001896306b2000c52a816b0862000c9b69101178203bc00186a30646004c40590391759004e00184c70e5215bc7cd80131f32516c05183630b660eec1ed8ba286b3000c4b180031776043463580ee82bb414c010811902b90ade24f924283af1294809417f856e0ae20b5c0ef0f8205aa0b6c30d04dd05ae0018bb481df002c0018bc280cf0c84a9a400381de019c27e816b02da019c00180ef001605fc0b4832503ae48bc9d88b0b0cea3ef458c41d782fe0c9458f936b0aa6075a0bfc17f0cea3ef4777863706b23e440898a3086b305fc33a8fbd14d50b365168d9114ad05fe991817f14a23f1c17882e5145505fe1358a1d122e286a0b5c06701de13f4033816d02d619d46c3817f064a1fc433a88071cf505fe001816d14ae0c8c6e28a5082d705b400180ef00160d0419d932302d60b341ac865321c216242be817f06de3acc75784392b410d669918b5f02d248bc5db42cd82da3df415ed11316b105ae001800b26460d0419d80ef02d6295c51e91f3143e0b9473f416b82da000c077826b1f4e05ac51e417f8b9e42642588c6082db019c07784fd0016000c033816d02fe2ee424581391d8e1ec4394875f06f905fe9918bb902d248bc5b0416d8016000c52c406781de000c005817f00ce05b433a8fbd12b105b61ac816d064a019c1a08c9d035e0cec1668d9d0a4647cc15e416d92ce019e1ac8c9d0f02019cacd816d163d019e64e806686b324441a08c9d035e34ac8f98da905fa287a0bfc35906b612740bf86750762120c34c86371efe25920bfc0ef00060d641ad849d00160d0419d817f205a11ac218854d24164f7c1b7454d898e2604192958522263abc75883b7129905fe2eb8f7d02fe253a24ec4c7021a54421adc35900160d6c4b343658aba0b621adcc9917890d6600580ef00060d6452c867506b6120c816846b235212721adc6510c6e448c525435981de000c00584c714ae29641ac890f06b644347d143598006295c0058a5901de0d6438095310c6e2d6402a91b306c9148e49f936b129d127648a8f210f2a20043de8a7086cb29041adca89200a54c417289088007002c001835b06ca0d040cd81350916057c8e58eed00fa048400f849d1a7d0e9e1148c9a86cb122c87481350682066c8e5833901b2065a1adc0ef193e000c00583a706b60d945e28b25117222dc48b849d16bd0d9623a8d9129021ebc7dc8365277a148a1b2cd911102220c6cb849d112a0d92291cb0b10e221cc24e435b976e2ee41918d0d10f221dc24e835a874f000c00585231c023b1c3d88729098e0d041d345239b82000a256c8b72111114e2578198874f0ce40cd83a687bf0c6c5b043a7826a44dc8498fd286b7365c686835a86cb2d24547811d16290d6e5438b4716220b94862400381de327c001435998ce3c843ca88010f7a2d7a0b5c6a30e590156816846a800703bc00583b1000601540b5835b059a19d48918958859b3b1c3d887290f5e3ee41ac82cd06b718dc329892f0f950d664a4895b122e3ed449a84992a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293c356825f0812119c51393c7149904462ad85e514a6287c2ae933705fe159c9ed845f09fe3112084c7f1000102fe13580be818315d42c085f50de102fe00080c91102287a016c0010fda1eec3b69479000600043f687bb0eda487c0648a2c800300040ef802d064a05a40018665024605942be8ba9173e3fe49d785e5238d00b60918af504be000c0918807025e00040ef8003064a1994091807b20ae04947f14001805a0f7c0ef818902da04bc0b483211eaa0414a2682131ae604e433e808502ea476c9d181691eaa1aac263812f010a1ab427080c906924ebc8f68765018202fc05187290002134c13b841e8003044408481eb0246235c46c8bf30df61bcc7ae87430e0a2bfc0e28001061a072c636421382461aac58f417582d2048ca428ba882db05a409781390246000c0ba8477098e1aac1098321100e048c00187a906820d0c3b2872902fa04147788599078e05b2109cb45150e0c841a241758cfa1ab409781390682384c89d81710be617c40ba81230642000c355880702d204e4091834104260d0c3b2872928aa4e8ca2393770e423d740618c16831304bc1ef81df0312048c0b4832106921d9439484c702fa0414a268c088313048c567800305fe048c0b4832104260d0c061876318423c1c0c4844721a2158c7708c08883f134c2099125249e455a0b6c16d1ce90f7e0ef81231de500b6016812f0272048c0ef8bb702460c840b4812f099a0d243b287291fc605f2096c12314a100b6091800303be05a419094cb1116223c5bc84cd19b253248f68349017e0304223812d0eca1ca42b78f9b02fa00b437987710c7e135c439843a83bf048c52880c987be1f041ef86d9025e032432883230336000c09188ab083e0bd417f8b1f03be2a82064c6d9026a0d04191833903363f24328813b032e032406680030cca048c34f87a30cd11a7e332869f28d6008444688e305d2202234fc66528ae2024471802117fa046445246699012000c09187a3232a2d02328c03f019a430478c441f8cca4d747d586652ade1a7c5d985e5083e2ea21efc12f000619a4328958307be1fd43ec83df903e04d4110819b0e6a008c3f687bb0eda000cac187a907be206c41591e32ace1f5c36582e916a5207e0cd80032b060d0440f88610feb1e9c3fa486180061fb43dd876d2b0609ac415d52f15210f7e1a0833907be36fa40fc2211fdd1f663c7881e878f0f1c60246cb9b36368c15986cb1b0a375a3ebc3411fcd19a632887d9025e48943f687bb0eda000c334825f2a5e2ba2334c81b10561ab43f687b30f42000c23d83410e420c343eb866915222d6c9088e8f0c6e102c1558b548faf4ddc31b943b15220bfc3eb482b8006066c41591e3020a36a479382e916bd20ae3f687bb0eda000ca9788811521206e3f687bb0eda1ec42b780032a5e429458547d98ca2000c09787d91036207e3f687b10ade000c8528b269037066c6d482ff0feb22f446081df15511f661a0833907be066c6df44ff880613fc78e4651825e1f643fa87a70ca1201e17f8aa08feb1f643c786508fb3048c5ac812f00060ba43ebc19b1b511e8e17a82e9162119460918bb8825f04bc328468d8d465062097c003025e048c1918aeb12bd04be097863512cd19a63f687bb0eda54bc0014651824620aa2dbc1850b6d04be091800312be1ee43dd876d2a5e2522091c003025e51a40018341025e048c26895af2a1a2562256d50d12710d1617f9102825f04bc1a28123215a000c25693d502461344a798958895b12b409184d129e62e52256d101024504be09184d12a1604bc1a2c12309a22422097c123068a1ab47a48003034604bc6d4434582461344a798b9a8543511c87c86cc825f0ba4774412380060d040978123100e0c94ad7865082bb11dc31f8b9c82470a840d4815d257e29c4242812326da00fc2568b2485430574150815d14ae04bc19180030cca4db45d7869f102609ac3b69087154d0a8609783230006199414f899329a23d64903429f80060434180866882bb000c24d812f80060a8409783412b5d04be1508485025e048c0d4868d02ba45f48ff808714e1057609782a1000611dc342815d14f64f2c52382e9053e0d120aec2a1025e048c3d190cd21fe1294a7f88b7164a045c0ae47a3825e2e62346c48514fe23bc4789089169d0a8609782a1064219464b28c8300050a861508651025e1d3452b4651825e295c0d1812f000619448fd89528ca341ec00142a1825e2f1214fc66703521d8c3b387570f421f5c3488a250ac629c40429276838310b41c9412f800607041a095af03820a7c190800308ee05a431f8f790212044443084c7103e206c4b09533025e0d249d78765017e15bc7cd86f30876135c3d187710a560d9a14fc0030c7e05a44308321141e0bfc13589228383070414f82a122fa06a409c905914950a860e0829f10c21d34488429f800618fc23b829f213606a4342868d27960a84328468d8352426c2428003098e4db43468b5b0fb20bfc8e5808515211f66001863f16ae2d542f584070b7223a43ec856715211a36242863f0cce0ba483981050a450a7e4308003053e2522328c0030c7e290c5ad87a3100620043cc87a1291e484408291e314390a7e31f8477053d07060e08a59090a048c9b6803f164e22f484442a185d23bf4a1d429f8cce0ba43fa868c8383) (ReplayFast.packedGroup 6 0x6ac8aa8403237a4c241638c1502262fec05291eb0b7e1e0a1efc6f1261205a408983df0d26135c0ac91eb18521cc440293f089af135c84d8c1e89af426c60e8c1b214a443ca37446f8f2e0f061aa8fa0868b2c9c0a28bb90442084c237811307824c241a283150c6239f46a28e69051e0a2c75692a71c1d0f06241891f078256344cd446f8426259c984865b26120f7c11083151d590f06266891f034a563c8de840313160af605285bf0f060ab61e091ea828b0514156846f09ae0af457086410aea2b8a320c1691aa6402c3d18ada8aeb0af40b48ae12116354a15ecaf5057a354a26bcb0515ce135c6a9446f8c820514156857508de1d9433f8b248ecb1334390c10d23f119063b28145055a15d42378721028e19045db479d9e9a45d23b2c145055a0af4237472182161c840a382bd18c6436c31b87650c82497c5af47658c6a0c2ca1f446f964e15d40a282ad028e1d943208c25028a0ab42ba876527da11ba3b2c7650f3a1e8e92f863718c51e76631867f07bd1d96085814702d2135c23c905f0e56403491e8b7d061655122bac145055a15d43b0c32d01f11cf6196812702d200043f792b7091e1cf476c88130cca1b7c2f48be68aeb0ab40008be50aea2fbc268950d17a515d600084d716610af6196846e855b0ab457a87610aea0af43b281a718bd1d96156895e857b1d84156814512be2ee415e8e7d0c6239a458f828d0e422d6215ec145055a15d45dc830b057a2eda3b0c2ad028a2ed4a338b1e8e4305a439090490e4e42aa2bac165055b0ab435b8d530aea0c2c984879712691c8619594228deb1344000950d12d11b2ead78b2c8cd300045c14575825a36340d4812c855b051433486cb0aea1bd40d584850d560ab41d9c2c717310ab60d58efb097246f41d9839f058e0ab44059029161d0ab635181ab1df612e434182ac87671a8c0b484db0226191c3de87fb10063ee43b0872f0f3240a40c0844107662d5237ac1450dea3b4c08287210f3a1d941638b348f3b0b1c60847658cca465417c8ea5154d1c86263815d0e3f0b1c5cb46f583561bd238ecbc10213199408482c716e11bee351866502ba11dc31f81050f6e386c54246f58cb61bd46f08b2502d241a482f92cd20921c9a37ac169083e444c58545758cd225942ba81ad257e24e20e2c1c5128a250c31f832d024507160e289648de30b1c59b46cb828a1a7c33446ab827219d48ff94a522e51a7e1638b9a8cd30d34109837b0aeb05a420fc64720be419c3de416d865a05b20a2c145083e15d434f8b1f028a107c2ba869f0cd22bd234fc6b71aa619fe1858635828e18d2334c1470c830c2c3cb4575869a051420f857502c917d62f485ef17b915d60008a490aea360c17d833e8aeb042c0a38d7c883f051420f8575163e051420f8575176e051420f857502de2ee22bac1470aea17d40d688588c6b047c42645f58aea17d40d692bf14e117d62ba8a5902df1a8c0b7458b899a04340ae45819f7248d22bac1a5028e34aa20fc41f02ca15d414f457da01a48f22bac2130aea18149b681a30622180466345758002327c5c344ffa47a2d4226bc4792759107e0a2834d067e107c579837a883f00045988bef17da19040858dab0fd61c7c8d04145828a107c26b826315e9135e0a28165083f1adc6a9841f261200048568a48883f2444096830b000505160a28af5028a0004576841f035632a220fc00115da242c0d28ca887bf191c3218c28878f191c3de437b80022e2a14fc0011491072e7c29234828b05140e5895f02ca29440ce832f04ba41b20e5c1cb053e0d341a18a2c869b000458b429f853e0d0c52c8a57068a29542668ed3020a05721a2c1ab0b1655021a1c1ab02720cbc3ce87fe853f0004524800117162a8c109829f067f00045c4429f833e05b418c8fcd20b9084e0008b8c839724d40968911034a3f3c252896712ca069477d81c592c613343208e791ea106263008eaa828b05145ac8bb9176e2c7c2668329042505960008b84828b05140b281ab03120cfc52c9181038a072c5228a2b0c620d5c11b86e08397062452c9181145a0a7c52b41c5a302077c51d816d14ad062634981c5039606245ad8b5f161613343518b5d1eee041482194630632191c222939d228d06260e581c50d2606245928d270356133435191d910160ab67cd86bf16422c8c2dc91bd163506262428329053e22e45e088b703110a7e2668213a3b2202c323939a8397071434981cb16162d6c8408b5e8397072c6938b2503bf18fc09141cb8cca04220e2cb61164e05d42428bc3117a23040c4c71d2b1d05d6333810882cb0514488896702ca258cac7842d12b105960b2894882db19040914165926a1a0c98089650652048a0a2c001025a1e7c524412f80022e1a096c00112ad048e266905082130b8c8ca40bf835636e2001c1a51b71000605f80030682048c00081470b6d02fe05f812d017e0422088c67f02890426084863502462d641bd80008213000409186f5053e2ee2064c63710f502fe3f687bb0eda0004001802d86020d32000c02d23ee0002040c265150100b60168c4d00021fb43da87db0f761db43d8856f0f5e3ee400180c9025e1ea405f8853109e294ca9b952f14b228f409c867d02120c643778f5705b2179413d855b149612240888f1b289a02040108105055a0a94a4783ab1c3a)) (q (ReplayFast.packedGroup 6 0x1a1437a84ad086245e42518483276e384c0b885f30be2274c47d883313c2049c8638f831fb626f237ac4ad0d0a525c4e989df11f6276409386f186020c847ad46cb84aa394a355c0dd1a091a4e12a8d04817f02fc4ed867f93aa18d6268950c8ba34c9c71745a39c8e24ca05fc5a30ba202fc4ed45a3933a17444ed81a9257e27e40d492bf00e212b44eb85a313bd179e6858a0a895b274c55d84ac8ba3179c31a85d08b47168c75485b913f918d64ed89e113ba275c47d85b91d52168c31a89df04ba39f418189ac8c6b177c20a8ea88bcf26746dc89d30ba206bc4eb88fb13ba049c2f3830113c216e426483212869179e4f085b91d52277c2d1c6710906168a2e8c46f13a612b455d899c8aeb1324a2d44eb94ba16e453344d7840a38ba256c33d1d2111be4ed8441835a36e220ac4151372280c2df8a12882b10546a985bd140d10562dd89b6878f39f4707955f03f24c9c63e43a78cca1a8c89f4345971201c452443438002132c2668bda862f28841768a3e8303131ca47879b0f2a1cc44008181093250da16fc4072a9d0ab624282ac855f2e2431f8b8a855b04d481041c59b660e9c6ad416d998637e41148e76800700ec31a8002828b0434689403d8d4605b201dc145044200ec01e8369061d05b68d594188077000c0a3810b00760d54651403d89ae051201dc3df0289000e0018b1f007600f40d381c518be071401d803d055a05b40a242ad8076099c001803d038a00ec0d381450442317c455863109160abc55081b5038637fc16f8891069e45a47218e10838b00ec01e81c505b6000c5c941cba1060744022815a838b00ec0018345176a099c3328a97232905b60d38267091608840b6925b21063e3c275416d9fbe39f47078299052e3ab45468d4482bb3384ad241098b761a8c08486be82b33f546dc4109a02a1fea01ec00312bd00ee0b28003868a05140b680030076134498484ad261213440b4803d23d254344bc815912fd00f6984846e8077000c01d8485035600f48de86ab02120b1c34982210bbe52645994109835646f411082c70d26324c2ef81090c0230346118ec1024716f45fc4109822605a41e387fb10063ee4397902923d62db203cc0a50b7a337a01ec169007a426c26382c70d262cd435186fb29662cea01ec1692136131c1638693007a048c6088693058e044c33281090c86056403c8ea52919048e089946f02ba200c39791eb17ed00f60e58c1902b2309a01dc169038a00f44a286a3082a00ea01ec1c5044210541cf811f0bbe048c0898d4c807752cc49d400380764c2401e890d06d2000a01ec03b261200f408f879702260d54330841d0c0a180492b403da612134401e9135123100f6984910112c100ee110803d090a06ac263909b055a0c5c56f83430d5600ec5158a3b146619b435180a50f0a324c51a4343862e196c11086050bbe2b7c18a8ea7164a18fc5914317862e00ec1cf8a36807706ac8aa82210076189c2ef431784420c543498b4d0cb6088434985df16964a1459c42ada136088408982ad0c0a177c18b8343007629d405285bd19be39846a6403b83563bec2528221026a3ddc3408191062a398401d93bb0b0d0d0e18b82210c0a177c089865b0686174453a80a50b7a352c7308cdc86870d0c38e4317844218142ef81130356121432385bb062e1aac6a68ec31d0a4a9c54690b31c2d0c5e110865b062a3a9a156c2ad062e11041cf8a7a8883327c5de43178442196c18a8bc10c863ab2156c1132136131c0d586a324a20f1c0ae84450ff6200c7dc872f0dba0c6418b91552086100c1cf8a73014a16fc15643178356410c53c91bf14dd072e08984c702ba302a01ec221007a10541cf85df035a3774091c5e7132616fc4c3403d898e047c110865b039615d42208317128a205c4a18819121a24ec4a08adf0d46199431f8477024602943db8785063224e42b18567127a04ec1d5803d12410c5e11085df098e044c20f83171a96179e2dd85bd1311110632d811f237e110449c45758396108449c865b023e11060898d51083f191c3218996862f264c0ae899083970694486891d2766246a0b6c345028a072c0b683171ef61bd220ac48320050c5e0b684d102d20004a85897320d224da0b6c1690442000418b816d082a107c2ef8641088206a42ba8b2f1652444c0528b0d199e4354aa4457584420c5c00085e70aea2f6c08980a51a8239846674575898e05a435186bf1f62200c39785748bcf06a475291311f96552473b908301fe38241458e648aeb00045b2811323d511060008937023e3a1c6a0441f800213f449b841f12e910560b68001205a426c4ba897107e71a8ca0c90070ff505b61108317000205b4ad7909b0d962fac5ec80a511da196c6698e6125a105b60008973126e05b44ba41cb868a05142ba812d1ef600040e58a2f14ce133435192510c8e0f1c08984450ff6200c52d8fb90f321b6c220836309fa298c2f38a5f010e10520e5c221062e120c0008aa3213613f476f936d0bbe19040e580a507e6333a0e5c00117b62ca45eb8bd516ca1a8c0e583c68c8319042dd85bd17b519065f485bf17ad15d60a2812d0bae0884000831711da196c2ba8db687e7444486a8e6107e515d6000819f145e29949d98a6687bf08841874345828a0d141ef8bb889af088418a43df82d2084c4b383df0de2) (ReplayFast.packedGroup 6 0x43ac729859f044a083463e93270407080c717420d8a420ebc43b87430e8a0f5437f87490b823a5430683cb1d3902fe05780a70c42153c05f8e2f040608d4120898f0f7a0832120c235078e02ba11ac0a7015e02fc717820319aa153c3108ea9046a383c29d820b131e10e47298241041b31f4106838d07b5090605383af009e0094120871306cd10e611585ab22710d9e04882270159090638494e0846b029c05780bf1c5e080c66a8ea9075e08a40178fd92aa1080e87581019ca61da43c240bf815e153c31080a7188e3124102933f03ce018402f8e9b0a0617fc1d28413253102be75580bf015e38bc12b8d051e0255b2057c1011d4602fc057823b014e0ebc10082471e16335474a87830f8102be05f8eab014e383c05781011d46080c71782351a0a3c04729822319aa0f3401a8e9d07aa182c3e49070846b080c39740358a4e0ebc1e98e95006a0d9a101ceab1c1e02bc1018e530446085666a82550469080e3d680be83df029c1d78c7d1ce20e2a080c0bf020255b405f81011c5e3aac780839082033aac79c8d050f5a1b2a057ce0f017e029c1d781011d46149c0f78e53015e38bc0f8820319aa1a4c958926684070ebc1e98438815f02fc0fa8c7d015e080c3eb8a8083eb029c1d788770e861c541ea86930e9207d20f7ce0f020202bc0f780be83eb3a541e98cd483df383c7518527014e0ebc10e815319aa023401780ad0e2616bc3eb8c6e82030404729956d0a7e3aaa080c0bf1d563c0468281ef18ba04020f7c0bf1c1e02bc7808d051d5631f40fa81ef0f5a38ba0faca8104ae135a057c0bf1d56029c1d78221048208c466a8e530d261c4c2d782552ada341479c80ae817f3aac75481f5017e14bc7298227042914be110852f270e3c4c2818e2f0ef20e42297cea91c1e08a410ac0e519a902fe0fa82211d563aa405383af18fa14bc10a8e53044e33546258ea30a4216743ec80be8b3b3c2c100956a842b3c4c10a452f9d5207d470782251ca608a41109204817f31f405f8e9483eb3aac754852f1d4616743878c7d0e8238bcab68209045607d454047419e26394c12a871981b23412387c59d1d56029c1d788950f9e1c543e687750e923a543878e2f04ae55b4682822b27751c3e05383af04023c4c7858e530472335404880250159167675580a7075e22543e787151c1e167472982551a0a1a4c06a8cd48d2700bc797459d814e0ebc44a87cd0b5e383c43b8c7d0c0e16743498e2f03e2554412b80d119a91a4e707887718fa029c1d782031e8e4b5466a87d70e8114be755852f0a76082c3498c7d1b9a394c99a956a8d273aac349820b1e2608ac71787bd150114be7558ea90a5e31f462e8e2f01b20e42297ce0f1d5614bc66a87190e1e38ba38cc2570fe11c3e70780291e72341479687130b5e1fbcaa8452f9d5614bc349ce532ada14fe79c86928a5f08bc29782159c5e095c10a452f845e08143f78a808873322c74a439184ae3412068c0d11a0908361c8820c8717009404794e30e3602a210ad3bb1a0902fe3a487190ad5029e3d480a6815f3a8c29387d724cd029e05780a7017e33543cb8e9d042a14bc1c54233841655644a881d51e16194c0228e951d5a10e46a240bf8a8208ec02c8233048e394c06a82011c5a3412053c0af1c1e1e5c74e80bf19aa1e0c0538e950a661fb205fc797015e090406a8d050e1e02fc1cb80430a7e02ec02c80970ffd02fe6828e9d015e02fc3128ff31d563b9c1f28a0108162822387c0af0f2e3a7405f89f5081627e4312826b1ce226c2206c029265a21da1c5d1d11d29085678b8e95076e27d2057c7a91d52103466a87971d3a0ee4404838b015e3a8c1cb860d140609ac1328f0a815f31f4404838b0f2e3a742068cd51d5200941dc820b102e3a547858221045602bc72982150e1d205e29587ed011e1fc2404cea9081a33543cb8e9d077227d2403ce2f03eb07d473e47d983fe39f21c5c40d19aa3aa41c587d91d29083630f820c881b3aa407580d501ca3a74682840d046608e46258e53049a38bc1008f0b1d2a0e5c1da89f4881b31f470785490442089472980970bc602ec7558043081a3a5230dc61b23811ffe3658eaa8faf07ec73e45a58c1a3a722b5c607263515267078c7d0fde31f401488a90e861c2c63e806b009a08d606a8d04814f335463e853f014e383c63e8221044601647298eab0b4a3c0495082351a0a18147518e710a4e1524a7192dd0ad5029e66a87831c1e009405387130b5e1c2443b8ea30fae341479c8ca11c5d1f5e7078cd50fde538a1c5ce0f045231f401287d71d3a0e2c75188770e861c5479680e11a091f5e70782290a5a31f401283b90fae02bc75587130b5e0f1c63747f58a8208ec9c3452f84761e0c1b18e9d072e1fb4312820b2ab214bc9fd93a50ca63ab23f8c7691a091fbe0fc8e7c8fdb0edc78647d99c1e31f401883bb10e608a4645877b1ce207bc38b8e2f1e5a3ce4682420d8a9e083488547d7815e3c3ca8c47c18a4a3c323dec1f31cf91e0e048808f0f06394a3dbc7971d391ea60768db88f470954755479781e636e23c2c24d1a091e0e7808d048ed303746dc40bf817e276c0d18db88ecb50744f9472f9c5e095c75546f58dea274a38ec9d30df70c8c4f146f5863627222d1c4d127d512b609a876888df3a345fe40bf817e11bc4ce89db0b46))) (q (q (ReplayFast.packedGroup 6 0x413581891d56181c0158001045e027c06a80eb1a0a3a741fe83e517b9003e012805f20fe009402f8e0f1d523aac007824b02b2079c751860704da2b542f78acd040633541148252840708bc6fd809f01d60ff20f3c02500be3124623935304da08d4131820880c308a466a400f9d56009402f8e0f00560004754815900c2181c2f48ea3156e4ccc9a9800f29a90186754802b00022acc030862b239e08a40758cd480c33aac01580011e724ccc3148d0500c23a741ff83e5155d017e0f3805f0c0a3aa46248c47004a08041fb822b1d45079e101826703cd085601580012945080e7298ea91c1e08940f3820304a5056670781590049079e7298ea91c1e089402f802b00020094576824903ce3aac99385488407080c1e38eaa8407394c754805f004a079e303853f1d45017e0f3826700bd079e1c5805f1ca63aa46248c47004a09b410a855b03ce0fdc75183d50442089c66a820322b90856012805f071609b410a83d584a6098c1ea43f78a760fd611a935287ab39f490e8ea303fe31f49c383d50a8a556c58342159d563aa4729822704290e2e7298e0f00be3aa4112802502b2094e1318a8082b339f40fc81fb02b1017e012805f0402017c7548e5300560004707822529450566751933518f9017e12980250716156c99381e703ca018402f8e7d18fa00ac0008c49188e0fdc559815907e90fde63e802b000218843118ea303fe2aac13290bc87170e2c72943f583fe3a8a1c5ceab1b7209543554253805600047298ea91c1e089457682491cfa00ac0008265156607e40728c7c849741fc13c8746846b15549998061071508262808503269e079a0acc53b1d3502be110821a808338bc1258158804b0104133802480833aa40158001004a08d466a8041041202ba020c23519aa38bc1298ea31d52009402083f4845718343db40419cfa31f4015800103d60fdc729822b15da029402087b687ef00ac000822729450fd611a8cd5005600047548025015f02bc70742538056000475480250416383c11a818999aa02be11494a281031ab49714025846a00ac7548e2f19aa12b4057808107ee383c012826315023c2c1298227014a394c1fa85250b762b2456c83db0bd2104c0c4452599aa00ac1318a81014a2b1c3cb83da804b3aa41fb8e0f005600045598525044208ac7298091049a341406c80e118fa3a74012840f07724d34383452595da094c2dd8ab4881f013c03540af895a00ac000823519aa38bc75480810a4a103c559852718fa02bc07885a51d45103e66a8ea904c6103c5404527804a00ac0008ab31562135c38387110ee621cc74a8f0b044208ac7298091049a02ac682840b01c23a72292c4ad046a33547178ea91c1e0fdeaa887430e160fdc26bc04f29c10206256802b000208d466a8ea90102383c132826d15da3c2c052940d155902061148080895b38bc3de83f78f5231f2057c53b015e0fda207c22726ae394a1fbcdcd2ad90fd633883e184c63a821ead3872696151434b4241813e18047a5918704810f2e25186d6875f128c8d64391894a47d2129c6cf0ca6094a1c6cbe30002283211ac23521d638bc75580d5072108d606a82351c5d0e2e02f8e9a86cf153c30085fd1d6a16a48c18f1e848315641fd4233a046564210fccfb1c4507be0f78e9e836306c474c420f83ca078c280800503a908366808c85045233aa0fac5ad0dd907be70382251c9906c672582251c09040635792530b4d03462a785570d3902fe1109132815f14ec78e40a99f160f82053c54f0a76165a046cf8d05ad012e22c845b0ac2489a01ac19f095900ae057808d0c3a168401a87f50476150463e85db017e3a8c01581eb03ee07547178005264900ae057808d0c3a00d411d85410b42176c05f8ea30fea31f405383af005633543c18025009638bc02780a90e3601aa05fc54f046500ae3fa8c7d075e0f4c62582471d2a3a8c100852500561d247178e7d0ee20f543bd804f0a9614a201ac0af078e383c04680af014e0ebc01a8c7d017e394c0688cd5005e088c34987130b5e31bc0d885271d2a3a8c107838d1de902fe9dc808c806b019401a8e2f0202023405780a7188e31240de82311e0208740a9809f1a0a335400d809d03de14d42a78caf00d100d6707802900ca02bc04680a70ab63b741d280bf2532079c1028ea31cfa1eb472981f50446335401a83d50e860724298829705163ab46a28f371cd102fe04680af0ab63b7430e80a7079a0fd42078cd51a0a2b2c0f7408d815e02fc751808d043e083211ac16b1a09087e04680bf0fb23a8a056ce5304a23a42046c08d014e02bc75480bf1d46080c0568c7d264e38bc07883db0a8e373472981f1849a1c62056c0a7015e3aa405f8ea3040633542908025015a38bc0f88e9d0c1a45620f8c0ad1c5e02bc04680e11a0a0934729822b1be902b605380af1d5202fc751820319aa02341d7820126260e2c682408d817e3a8c0578e0f011a39c40f885d0811b029c0578ea9017e3a8c1018cd5005e08a41d795510e861c5434980ad1ca60234301420384061f64106cc7d264e201a101d0eb1ca6080c63e80d1a64e38bc12680d0840708347078239075e012c1014041809e152c10f87c50f8e1f241fb87730e164c743a48041058a3a546a28e6905524502025c55b0402079c785804b1d2a1d2401591a2841b) (ReplayFast.packedGroup 6 0x8544f682df0366149a10ac05513c9041e129810700a60ab40d48214855b542c24f81a9257e1a1424184dd21c63bbc09c8ea52b01041ea8f81a900a6041c01a80db22620ce2129c2cf04a6125415642cf91f6094c02982cf00f6466c4e442cf8906435c25c86751abe49c434c863711f627f47a888050eda167c192834705fa26b2156ca132312269a129c0532a1e327c12989fd08de27e2129c053193e06cc24a8a0684a30fdc4f9422f85ce0bcc4dd42158646512a03dc6a313c1014e03d82c700a62e5a03dc07b067e014e272807b0006014c18481c989a2543406ac00116fd02b60008b8080a7139403d8003036602b406a8307035a2f145d381c90d0a014ca0540e781ce337a0e4c96715fa03be2df853081ab02b4109807a815b01ec05682c7098e11dc06a83a704da099ca2e40d5876602b603d80ad0d4600040e4810d025a06a415692bf04a102b603d800111a2234c05681a92a3e4afc128950501a902b6000897504a6543c5e8407b836602b403d80ef09a254344fd40ef940a03bc16389fa81df285450b822f0ab101ee23f80ad03660b3c07784d12a16543403d8ba7138e4364483407b8cca01ec4f389bf251a23f203dc6650b8226841928fad00f612640938a0f0c8623da077c0ad059e03bc32d8549042a18fc4d495af0d5515262a486c0842b085495f80710b3908560d482150b5103be30380ee859f02b40d983112a1e42b488089ff13a61994167838b27aa4a344e1422f8d0a324c2f38202815b277c056822f0612278416389e30c7e13147a887fb1f7250cc4d0422f815a08bca8f95af085a167a117c5d70d6e02b411786c191fa094c4f945d7815a1b042eb8607ab5e181a360c0ad0cfe03be07789f0815b02b423fc2c713a902b6360847f045e02b223fc47f06122782360c75d006a036c06a447faa1e067c4e9409388fe042c17d80928d5f3474adb8de08d57047c48392c51aa11a4e0d989d68c1706cc5c0422f845e278a2e0c00116dd06ce267950b0365164609c82d683674ad40d681b30b8116166318a4883671614801845b256a068c0d6860b000206cc8208319053f03e452441b3821a131c00092b5035a400c24181a3084e133c14f816902fa1cac2c887950365182e77189d4842b02a4262863f042a049c6ea89c71ce626fa10ac99f042a26a22c2d00309064ad40d181ad0c161a4c000858514c91a4e29289ee8c174ad40d6860b0d2602a44e946939dc6067a315c1a3133918a650a800117d5182e7718b988c0f299c00089a68c0717a41ac45f589321b022e8c00116a1170609688fa8b4b05a409385a48367173c4288f2106c606ca056c0ad13dd16be00089e081df03bc48245a9800223dc17a802a815b27cc35180ad0ff63ee438e9164855b02b44018799291e041415645a78c2a158c7df45318c7e14c216fc99f1a920b7a2d2c47918fe04343f2459f94b6167600089a08b2f12148ff45598ab228522c8c10d0e7a2e322c2c2af18c515d619380f88ac3244c03889728ab705a45244559938a240c0b78a16873b140c1ce45578bea2f82294ccf10a51149e29389e68a97271450a8903021e1cca2a4d5af133d151e4ba852f14cd14fe4bb852f14d114c69c8906e8a5f049c0b484c7021a3fb484645298e9628fa293c68f07c90b7e4cf89e713e64db42dc85750d4627a43b282df0ff512b600084c911f6000425689d68a4b00044ef44c980022672152c2a505a912b6093849b89920c842c284990e7512561fb882104d111be24a83e487ef00044f143e58b7215d21eac0010df50f1e00089bc871700044eb42cf800223fa134c00113b9067e00089d481ab067c06a425384a61a8c0e480ad021a1fec919899e84a727c43b08a6684a301c452d424ba7a25122118c647167508be739816a842b000473988f2842300044e441c988ee18fc2628b9c82d7000447d40ef8602000450c87d5134d035624291ca819f0b5c1518210815b1314a1b40a98c7e1f8202dc00113fe27ec24d89fc8057131431f84770ff900a623b83a6801f1da4014804104de31f40158ea31a0a0134014800f044208ec7078e7110ee4d140b5402b80520104137800f0a6a34146248c470462394c1fa80ee80531da4020802b000234140678e2f040a3a8c0148eab0f2e3a7430583e5179a3b9c5ee4029819e38bc1028ea30402383c63e80291cfa341402681eb001e08bc02d8e5300d61c1c39f81c90a62094414b828b1d5a3a446a28e69059e2a3202dc231015101061368041001e099c9dc8e53015a3ce402d8e0f1ce203541318cd504462a02056c00f2772394c68287a304ce010400785a120fe08540564247824e11f48b8416b801e53840358cd50052091c707404182d6003c78080411ca505ae71780cf9a0a003c9dc816a80b314d402c854f0b223b7202dc2010fa2142c2a0823b00b609b42ed405b840208ec982820f0fa215040ea8007048e3c2c02d826d15ba03746ca8d69019d08d66b990f8845f16847a0422b9c1633ac12a8dea842b156c792933e841333cc1118cea84072f9c0008a1083cf393c60241898ce250a20accbf108dd004e1af83610025017e32586e280bb376c64d40258baa0172007c02500be3c4c707805f004a003c0ac855b0312097413480a91e950626754805f02b243ac66a8229042905661338025040a3a8c754805f0056)) (q (ReplayFast.packedGroup 6 0x354c075807881cf00eca8f8307003a06b431f85b91d8632a415980a501ce056a029c5df058e46d40298107181a18fc4b08c6314a5041e0d6940e81ab06cc5d1803b058e00640d98bf503662e9401d8307036618fc06a85bb15e1035606a8019036600ec18385df058e06b476182b32316478ca468ebc81ab00ec00e82c7006a46d40d98ba50c7e09a44bc403b8076072400e403b8622007400080d5020e2e2418680350d5a13440d9803a820f035400c801d006a041c0d4950b053e128c0b8898523be46e46468f1f0566478a0b8c001179d041e00e810702d206cc06a8019000200d40b88985035625ac4b4882312e2209433884832a1a160c2bb83a9093e096c103896d223648643268f64840f19c43bb41ab9f66318a0b8c169000225cc07c85a518fe0c645e780650e561204a86842d0f2a128c42886eb06c655ea083c0d5003a00040b881ab020e296a0d5c01d0002543c524417194ca543c5e741078346094a06ac1072b5e0352083c01d01aa000401a810709a254344b4852f01f20bbc18c9065059d041e00e80d5000200d4083863f18c6255a083c185000225d42a380f905de081c18c8b692a1a19f437e40d5803a0004524950f01aa007200cc26d0031014e0008d6a8033007400091cf04da0f7c01a801902e2041c4c28053046216240d58826820f05c4083868512c505c60838019003a00d41288c630c6e46e40b88b9684a3006401a91b504a22614118858910ad09460838019006a46d40b88a6e820f006400e8309020e00d40b882510d0a2562128c4cb292e0434128816920c2036c0618c0084a346d4265810d14e216fc31f906f0f361e5439888010bea47aa0b8c355237d0066110803503660c4c8808018820f041c01a9497007e06cc5d188a302e1041e1288107036609dc342895a84ef00d48da801d036618fc134cc631499094608386b704420c4a118c035292e00fc0b8c48321e9041e08381b306122e92083c2510039015631f8230803b007401a81b3013601540d6810709a20c2c136808b1f42077464886cd25ce17fc08cc5012551041e02a81ad003a00d404d81b3020e120c338839f23be455420e8c8d23721a7432f8f750b91041e163809b280e041ca808685097227044fa89fd13f627344fc864708ee0b8c33385b905a5041e32d82c70136501c08f89c111fe1fe42a582e1139d015633f8311003b007402a40cf84da1132029c0351df626148aa84a30c3e477a00ec11909a20c24a8689e5006a04640838309003a03cc0c28d89232d00760798119006a041c0c286ad02e219f426884dd04ee465c22e801d0bee17e46438119232e1174184830d036600d4083818503520064356817120ca0c6433e84d12a1a46dc6c286c723821504076826f019e4d0408289fb06921d9c806904511fd007608c80350d5a05c418684d12a1a06cc0838185061200643498c910d9a482c0748cd68033137426886ad04ee525c86b805308aa116c00c801d21920eb49884119835206b408c89d313c2041c0c281b3095a09a20a1c14304f107d66fa81f4823306b4226408382720464041816084a7455420e92bf006a26143388efb09461ba430f8f75236a0c4c2ff850304be1652083c62b00ab4afc4ea40538d5a134486b845b2192514c2f985f11ae60a8201dc98523c2194c7f986cc806b015434f84e504a600ec16f8253020e0af40298055060e0ab401a816922aa100c2658ca9014a10745cc86a30b7e1dfc5c84035820e00d452542df820e06cc5c742bd80aa0f040294253820e014c0d98253055a45547d089f5080627f44fc841d0d460f9467489f6855b06b402a425380a60e7c02a4107858e015206dc1690f3900d602a869f00aa014c27282c701b6041c01a803b11fd041e02a80db00a6120cac682c709ca00ec08389fc81b74db40298c9f00aa069477d8601058e12e4ac78403090656340d9830704a6256401ad58f0d02036c01a4253971e08bc0868b99057a32a2117c5df082a27e42f48ec0820f05bc4de4055820e00045c6810709ca00ec029805509a2542c129822f020e00040d98d7f061a14a457682ad14b605a47ae87271e0e3b14498894a855b0004156896a84a718d402a422f80a6360c02ac10700020154029822f04a62f4c14fc42d2a3d094e0008a69090625dc29f8c630c6e2f4c34c86970cea163c5b582eb156d08be083800100aa543c5e94055820e139402a803a840f00045e840558366041c0008053040e01543cf84fd03524afc5e38a5b00022f44167829f1799015610381070002014c0d9822f00aa094c4ba8913129625ac4b8829fa7d20f92129c107040e08bc0008529053d0156000805512d20b3c129859e859f00045b142ad80022d9452e8253865603e2117c207020e06cc117936d2a1e094c0008bd10d460ab41f287fb16c616045e442ad80022f32129c001178d0946000860a845f327c029420780a6120c33a869d0d320a9c159822f0272442416b820710bd08be029867509061a6431b81b3020e0d0c000822f04a2094c4ba897112261a3c7a8425380a6041c117867509061a6431b81b30686000423c8c63021a2e745334251800249c44b484830cea49c434c863718c6167a117c0530cea120c34c82a709ba050416b936d2a1e068c634849f09e9085611788f705ba23e2083c0531aea0944083805313e2) (q (ReplayFast.packedGroup 6 0x12ec2dd8a931d8d0bae338801905d60d3c37542f98ce20064a9491df1e060d4435084b100460be420182eb23fa0fe422c83850c750be623a84ec85db0064550895f16b2276c15e8a5085d700fc2778687115e102445342ad897611d427387b10e520ba415689e1228a295a174c9dd228a294a171c92d15ea26d45748cb915010b4e13d802703420b4a16fce8b14f90b4e19995290ce24b0c35a84b5258e1a742a787530bfd09ee00c827b17090b3e25f8378854319f42b98f65274509ee4ab82a1005a2e24121827b066a05041c491af112655cc4e9889d054e3ebc3d887290ade31fc428816706c606645bf931301ae1cb465642a180320a845c242bd85d614ba156d31716024d9a150c9570486274c134cb5119722a6a128c4091329090e00c82430cfa094401383312ae61bac35986b504ee475c13488ac84ef0cc433e86970d3a0a9ca044269848619f41288331004e1bac35a86b32ae6475c13b863704d222e213bc2051a690946121825304a209dc00c8a6112de27ac63186371e6a2f2a13dc9d32496292213bc243066a05048d78111054e325c7a490770d6a094c8d9930684a700b45c442438032090c13b8027176e0064129863704f6276c4af8c6314a109ee1298637098a19c468f801912f64b0c35086bd10061e6421f89db021a257a129c019218e094c4ed895f16b215d4528427780322e14121c251004e090c31b827b04ee0a84152c8fb12224bc44a442a1897619c443d92f30f623e6c35e899d0d4247149b0427b84a2009c12186370ce24b0c134827793c221ec4b242698d4212ec23a83788487094401386711a3e090c86391b304a609a44ac84bb25e61ebc783827716be278485d8a5684ef12ec97987b11f361ca413b914513a909de4ce8a53239241f2134c47515f652043d78f0715d226d485d8a2684a70d5496342518626090e18389d3005a0c1c118cb8912ae19c443d86371e662dfa103c00102e300644ed402d82e20064016800113b505c6341801d005a015e00c8b84805b015c01685ae81530ba47e340578d0600740168b8a80a33fb40a7402d805a015c341805129261eec3b68001136a00044ce929b00f3097c4d6402da9261eec3b68057000254bc01687a7139100b6a4987bb0eda015c000802d11f5015e341801d13a6524c3d8872900ae1a0c00e8a4906fa0414054807916a202de09c8ef116fd02a63418019035e0d1203cd4930f5e3c1c03bd0bb1491015e341801d13a61a0c00e80570152255a01ac667097e11ec176909f0ebe33f494487eb08060ed42b78f9b170202dc01a40578d06007402b87a716a1015ea4987b30f421a0c00e847b03360abc3e5909f020a478c54d405184420074189403588ee18fc88a843a803b0c1c013801d15f626d4183803500a221bc4368057145101461368035060e006457a84cd060e01443dc87b110ce21945138af715d21ca41999191033a04d42af813b154a059c540876f02f90146183833110fe19f409c9573054a09ec4338051144d00d61838af904da0c1c0d3803b006a11ec0d587b929ea478c3d98a810b8a1e8486f8ae8803b01e45e08079003a2782028c139066206742af807702e10076136801d098201e40138e29034e01445de88b9116e2d7c7f28a5703562a948f18aa6839353d48f185ed0f0d05c60ce8892803b007403cc079004e22cc45a8e29034e3f9452a803b02e22d720d5c105241105c6193951480f309b403c802713ba16ec31f86bb10061e64a47864913a9039e0828f9480f309b403c8027003238a40d3817103560ccc09a819721a6033401f84ef018a039c8a841ab80f2009c52985bb0c7e1aec4018a4b0f325244a7a417194a222b445592f881cf04140df944280f309b40c280270032069c03c87b90f621ecc39487a106fa0414a7a91e30cf63e9c5ca847b25f62d4a03cc02700322ecc2dd805116b2006431f875f0d760bb44018aa10f32524470d4051804e00ee0d3867a804f00ec01383071369009e01d89e1007623ec1368051007626744ee85bb13be00644ed84bf09aa20c441a949300f21ebc3d887b30d4a1a9c7cd87a1201a1aec31e80270342313c4e44051807623ec01d89e1007600644ed89df29261ec47cd805113920bbc193953e80a300644ed84bf066219f437586a1286d009e55290dd0b9a053c3818565004e0144361806a80770c1c01d892d060e00ec57c830701522bea01ac307006900ee01d896504da00ec00c835501ce257c2668961122216ec20b80bd019a25742f5840907d9039e1aa84cd007600644af896112c616ec03c95150d420c6407341078b7601e2073c3270dd619f44a440799526524a01dc03b04da2f0403c834f060e07d413380d51e7a3b2c7a18dd681ab008c6ee40798342295c925801c807700ec13680a9099a2eec2dd80559f5e1ec43948f9b0d7e014e24c907c807709b400c8bb3176a16ec298403580322bd200ecbb70033006401d8035035a0d3caba4019807600d4731803b0e3e006401d82c700f2303403c801900760b1c01a82670b3206cc00e805300aa17b413180190366177c6a985bd1d7901e6029865b007606b495e4055858e2fdc04d94070cb60b1c1338599291a01545648b3d16ee0be4121405580aa3afa029c03b058e2e5c01d82c700322e5400c803b036600d400e830701aa014ca8f85df01ce) (ReplayFast.packedGroup 6 0xb6016800b061229240b484c1006a3b1c3d787b11e0e1ca40be8105016e01dc5a840b780160c2405b4035805a002c1848a49098200d44ab402d805a002c18490d316fd01be1018b7e805b002c184802d12ae3ebc3d9900d03122e240378b8d223a050e8dd8b5080df002c184802d12ae002c1848189171219947d787b10e521ebc44b889b09820c34576806f16a205041218b81014a3d740a1816709320c6490a815f0331090e0058faf0f6215bc39485cf020d0626005830923e609a4005830924e22dfa016c00b0612255c7d787b3005a2e340c4900d00161ab41848b8923763d245a8402d8312002c18489571f5e1ebc3d88fb90e522e1c0168b888313002c329830916fe090c5c38957171a080c7d791e103121ed42f2922c8487121c005865306122e1c4ab8faf0bd21ebc3da8fb90fb6080c2d381c8840710242058b83205e2e020e4d01116a1057e0668b8280f30c9403c403d833a00f20a1c7af0f623ee439495930db9042642180011195033e4d4800114d1002e067800a820f043442882c902f1039e10b8a7c803b32ec1148dec801700640058bb70016007400c8bb90016041c005801917660c1c073800b0032276c57a83f314a1041e00c816502e1039e073800b020e00644f588210719041e00c800b02ca039e00580191766002c00c89db00320c1c57a868d0ff63ee48088b5910d255845d480e7233a2ed2073c32f028219d4aa682d9054e56a203cc76308923c1c7dc8491091e4dfa029d37d1d8d00ae5f780011431002e015800b06f6002c4f0402b80162ef403c80530056002c4f08bc114ae06ac0d381c880f3002c00e8bc50056039c029800b08ea278452b81b716bd014e015800b026a06746c9402b80162ef400e802b00162f145e0896513c21ee43d887290f5e3ee4016c5e900a6463a015c00b0056278452b924b12c900ae005801d178a002c01589e116be54f44b2402b8cea050419782d505b20a9c0d095a9032d002e005802d005604240838079040645fc1918b86820f0424005802d0d4600ac07394bf1775039e08380e68213002c084812f825e2772084c00b005a00ac25f830713ba258457b8faf0f623e6ca2d810922ee294a084c141065e06840cb93bb004501e67778637054e3e9418c8d20804f3f243289052801700b4351802b00f2009c7778637054e475400582ce820f0d4477782a71a41009e015802d0d46009c08383bd13a5041e015802d004e02e600086a3097e255c7d7810d0f621ca42b78f9b20fa05e4428945b07ca125c05183630b662e0443183db08262e0a013c6a3097e0d0418380b9020e23ec4da847d004d041e35184bf020e04247d787b11f361a3401a8a2682130c2c49641079f9e059c1858ec723de24b2005cd210ff6111418c800a81cf43c47e540b9860e0c2c9264079805a208401686a300f20c1ca5f830b15f101e65c4802d0d460abc7b9403d865e38a471e402d805a00745df402d803a0fdc00e802d007a02e402ac05500f102e600e8b8c807b00b45e18afd0c7e090a016c307171900ae015802d0002272418f854c805b00741fb802b803a00ac016803d00f202e45298b5b2226277205cc307097e02e44e489b5133a16ec7d840b98d460c1c23a80b906162ba205cc6a30cda06dc513868d0ff6200c7dc8ff7246a1b6c9408a4f0bca292c22b8a4c80f312fc4f18a59006a259c0d594f5173500f61838055007a22bc5ad88b11b5e561c4b0403d860e12fc01e89c9021226d201ec307007a2ba444388850d1a200c7fb95871f5e252201ec30700f211d401e886710ca370c4354079807a36bc4964055897e22f446089e3177e2bf42dd958700aa259a016c01d005900d60b492f30f621ca463f402d971a2d4423a9118805712fc00e8035005a0c1c03c86a3020e00ac05c8b5a8057007403c810708f600ac52981b713b900ae00e8079020e00ac16586a31222039ca7a8a4a820f277c5ae911314a901e625f8b611786278c5df8a590056259c55281ab1c362aa201ac01d005a00d45dd93ff297d00d618384bf005600d43518079020e1a8c4968135033a039c84b815e80f3277c57c803d16b900d64b38135033a2e82015c307097e00d43518079005602e60838ae880570bbc015407993be2be47d7878b0d1900d65b08bc32492278a016cb8716a2007425f8b8d005a0424576402d9712097c15780351535009e2dd943d28b5007600e800102e20074000802713c212fc2648321070d009e013802d0ce202e4129402d803a0d04189801d0002278447d84bf08fa13a43dd876d1e8a01e2013c01d000200b44ef401d82860074013867104ee3ef4709889f1ded09de0138143003a4bdc1598f63272a386ca7a8f1f069e54a2129c48b0a45050e1298027028619f405c846a848716ec7c986ba8287050c19b814304ee0c4c013824300323e9c99f82371c8e2dfc043827903b62d4213cce251bca07e4639427784a6050c1d8424384be0c4a0a1c02704a640d444c958681730acc872402784f609b4121827b060e009c05c83312ae60a94a0386b5096209e413b854f00d23e2c0a185ff054e0a8c863845906aa0b7a152c8671a2e2bba05cc27b004e0c1c121801905a60b8c17682a501722a9c4f08b5f057a295a05cc30700323e9c17c85e5055a0bac2fb832b0b7602e46b6432b93ba2d6c15e8a528617))))) (q (q (q (ReplayFast.packedGroup 6 0xccc083817900ee40c409d950904fe047c32d8113083e34ec6a38d3305862522083c0770f1e01be037810700ee00041a6812d021711f47d787b30afa2d42037c13f020e01bc0008213029604f4085414b820e050e03b834c827f00044ab810784da01be09f847d020e01dc7d787b3201a01bc0a18001165648f45ad414380de04fc08380771f5e1ecc806847d000213fc0a1406f820e00045c3810700022e3403b8107027e00040378b16821748a45c4406f8bd20004037810b02823ebc3d887290f5e3ee43a884c102962e0c066815e82cf10641b7415f82fa42ac0b3914d0dbd052e2f4814109824c5405e814b063242440cc414ba8b2451a09fc00112ae041e03b8107027e11f47d787b3201a052c5ad923d1641052e09f8077020e06840a1810b194504fe4b08967020e13040af814b019a19440d0881d12b21064243916f1ffa0eaca1883671f3e12cc03f813e8297041c30085e912ba2524204857f1d76256c2118958820f041c0d0807710d255848d280bd0296064c5df8faf0f5e3ee43a88b2117762eac33292590bde0fc436d41938c023ebc3d78751032607241ac8bc317624964204857a83932d0c2f584090486372c59f8423166d064e7d787af232617a45d68b1d05f636920a5c10712c221a405e81a1234a558403b84c1029613044a3898d1332102423d857109cd052e4b1895d0812464c23d85fa820f041c0a58192838f3ebc3d9900d08fa48f45ae93f716bd050e7d787af1f72050c585419392ce05e44b286a3091905e603b8934820f01dc083414b9f5e1ecc806847d00ee052c91e8b211f5e1ecc806847d247a1ebc7dc8142829701dc7d787b10ade2c2c0e38b5e82874044593411184a60792083c1a1065e0326133906c8173000454d4077820e01dc00080b90192255c5a88b8908fa3ebc33382ef1ec21ebc3d992db0c6e1d5c3d0900d020a437415d82711e7652d2064c17900ee050c000895701722e240a0810701923ebc3d9800116fe09ac54d83030296158c81e40c980022e245c686651f5e1ebc7dc8899113a35cc00584c1170e03248a384610d9e0c6454d81111d9d05e688e814381720bb47d787b10ade01dc0008b8b20de2e2205cc10700ee02e40a182ed00022d44a9c8b871f5e1ebc7dc8653001640445c686ad0556110c2d98faf0f6a1f6c329800123c217948638697090e158c5e692790c1d050e05c81072a7201dc00081410cea3eec9d18b8712ae2e347d787b50fb617a444e865316fe121c7df85630b0615dc30a86b104f20c2205cc10700ee0bb405c814300020984134414385da02e403b813d800219d443d863722462dfa05cc2ed00ee000405c8b8700ee04f40008683046209a209ec00116a23ebc3d78fb920222e3205cc07700022e2c0a082ed00ee02e419a8faf0f6215bc260810d08fa10f41b1872921563e6c000813d02f2059c35f80a30776064c0cc85b30f7e2e0205cc07700022e1c05c8b8c820f0bb47d787b10ade041c0a1800100ee078488e885106c6072413441e180ee0bb40f08001055e21ea0f0c0770286041c0968e1303c2000443d910d04d1078619a82d52255041e176814300ee041c7d787b10ade0004428836303934ab45bf410785da3ebc3d987a1020e11f40a1800100ee2e345c48a9b0cca0c0c3488b7f0ac6052e18187b3201a1ec42b7810d10a2052c1b192aa820f0bb40a1800100ee002c7d787af0eae041c8f986530d9e2a6c44e8899171a11a45a890e70469041e03b800115da0bb40a18faf0f623e6c2b78729098200045c68b8b022a4abca2d8b810b66041a0a1c00100ee2e1c17c807705da07247d787b3201a00040a18b8883930c1c17680c91f5e1ed43ed81c90d5a0b94000807715da050433e8c9707124e8c2f281e1113a002c13c82eb0613102c5c041c9800201dc5c3807700022bb40968faf0f621ca43d78fb905f20c1c172889d11322e245c68665039217a48a38141231e0c6424c86a1022221ec0bd8637014a09e45c042f985ca01dc00582ed05f20c1c329830900023ebc3d78fb9170e07245c643098d5a47843688ff50d2d0c1e000807715da0bb41838b8685f301dc17c43079f5e1ec47cd872900020434855941917150be600095ab16fd0bb603b812c85d74f1c3098eeb17010b9603b826e84fb09f433c42e39d6e0c5a16fc6050aad08560058de883cf000410a415982b2079a16cc5210ad50b56005911685a7006421242c9803233e215dc00b05750ae600582b8857b002c18a42b380160c3a156c00b06210a9e0059552854b00643ef42a38016312213dc00b0fc509e6005846682ff002c0bf41558072055213bcd6126a5094e3398788848712f4172414999fe4742027c04f0291080e1018bc284670afc3f1420396c22a94554415f92aa17a44b1894908f60ca41c78409081625744ad902f12b102de2c7823280ef06840058db8805b4f74005c019005a276c00c802d00160c240b2402d805a0004005830902be01dc9b489df08ea12ec05b86f50152272205bc001223a019c4ce40838912020a03bc00b061200b400080770dea02da03bc07702be00b4101852508f6000447d899d06021d6a101c00b005a44bc874831908e612eca9a407780ee057a0c4c301185d057e01680010df602de1a4876b1fee3b1a016c00b061200b44e94077a23a002a01ac0231b75) (ReplayFast.packedGroup 6 0x8a4655415f8d460b3a0aec1391a5a0b420a6c0210299056633a813902ba315c777414f93ba102c4eb414d829a12fc4f0414d91f6267423e84e90f5e278c80389dc8197032c01f8419229d03ee2cd84a101f5052e7138c7503f2379a0a1c02113c104f60f68c70826f3e5c0b041299c2a3a040fc8c80822f00641ab4029898e00a2080c6650c7e526c8b240fb885a0ad48fe408fa82635c203bc40b23864f62039cd57051a356202fc00b27c901561989030804309b4010805500e601dc02f8169011e03ec0e68319245e2c2c63b8b5c81f7023c02a8073004201dc02f8ec70f5e3c1c0b4810103063a22047c07300aa008403b805f02d244b408082db03062c6202fc005145a29540ba805f147901de0028077225a073418c808f145a24449f08a5480ef03ec0b48077020336045924077830601dc49a40fb800a0b32039c02100aa026c8189407063201cc97b8f63272a3dd431b81a70b6252540ad4073823e01cc047c169218648bc4a44055801613946dc80ed008100c614c8d08804301540108031011e014c5e18c77164d023e5dd8c77164100c6010805509820a24080808f177e22ec45f8b9b0062259c16d8267040500c676387b3201a1ec42b787290f5e3c1c0b48475021a21ec093917502f621440a78d5d0061023e0108475036e045c5ad8b9505b645dc4b040318c720534094808f29c600c438287250de609d407d411780a60082080cec70f5e2f0c8038bba804301540028a5514b219940108a2d02ea35e451e891100bf0b6c5254021800a2954429884f14a611d42608101034e38a452594f505b653e408b8a3d004254ec02f41018cca001426089110d16099c50f405580aa040409b813d27622c9a09ec475036e069c62f93b1161504de0808055000a28b408981a718be18c43e58da9051e3662080c055023e01cc0808ec70f621ca48a289668203001476387af22ee04f2039c005122204349008d1c80ab015400581a7020243843298d8704c6317c92980730cde08ca080c1a72aca38a4002810114b205a476387af1e0e04dc81d8b60826f001452c81a703563f2a080c48b034e04dc23a81011d8e1ebc8038ed51779040600284c114a6213c52b88530042017c3d88f9b0d1a098c513405f89ce102452583ab149d0156005800505aa0154870865324a6040452c896721860c648d3826304f6017c15f4101800a3b1c3da87db0f5e002c32985d3277e16cc870856305aa04f40a58a5310a6050c0ac855109a6104c22c86d102020fe20acca4d0816185a0a5c00521860c648d391808287294c5278409206d04f64b0900712210156002805514ae25948bb8bc480ab098c02a80051d8e1ec47cd87290f5e3ee409e8af71fd2289a09ec0050d1a0ba44b0406f8a1e14542fe914e800b0014869806e800b00040028b7e8217122c3d290c680e706fc0dc82b880c7066c09a8edb0ce2122c869869d1eea18ea01ec19b19cd00e62718662800b09b40378005066653bca84803d00e6018c0ba8871033a04d40cb80cd00722c9458e8b210812454408290ff163101ce037819d026a00141998197019a53bca8488b317762eb401c84091646527c541403d80de067409a80050666065c06694ef007a2d6c5ae888516ae00e42048b0b022645b2031c10b0073067409a81971c52172a013cd2f1b3100161368004802336a46cc82c51af50016133826300de018c0398039033a04d400280d9032e06441a7817303ae395c013853d0a361972002c06f033a018c0ad880f0072434c2cc803d153a0014090801102790016002813d83c63152031c06f033a04d400580731c52434c131806301b203c40728191094a12cc0b98e5715325054013406380de067413182671c52194401e813d0372083c031413d80de06740ad81051c52194409e8063037e511415c413d80de06740ad8117026a058c22c826721a611d401e84c1267e078c99e81e529fe14342598287080205fc2b787b1293a139a083c4e3267a2174a094073820e00e401e806f033a04d409e8073010a078c13182bd0e6a394c0f88e2e827b01bc01e819d21a6056c13181430022196c7f8810504ce203c09e41438cb63fc40828121000a011409ec293027904fe13182bc827b099c2cc81e318aa2a2a083c06f007a00e4083411198a633140ff8cda820f067409a810b04ce19447148263020e018c06c9503004d018e8448459026a3f240ad80632039042e0df85090372146c32c82b8820f083c0f2850d1b42085201cc06f0072367c09f403980de00f42608039020e04f201cc03d00de3ddc1448ff10d0200e4245819d026a3b6c7e481370222042c0cb819102e6009ca508511037a145c2fe834f0c5a08ac145821e8217042c037413f826a3ddc3408039033a03640c88173024104f6340819d026a042c0c8817310e2009a085c0d90d01041e23a819d026a55947bb86810072139486980271b3e06fc28485110372145c28d837302fe08542fe856f0f624c5c20180d90322129425983fd02b20f6437283d6807b00f403740c9865e065c09d802d06ae1e3442d82bd04ba1f4201ec19d065e00f406440779f5e1ec42b7813e80df041c03b806f0002042c037812c80ef050c037c07700de0ccc818813d020e052ca8481c6829701dc037813d2a122c941998faf0f6215bc818813fa0de2c8a09ec1a100de)) (q (ReplayFast.packedGroup 6 0x7ac1df89fa833b178c0ba419394ba00044d1419194fa050a018c03103220a5c6b241919b4e0a746ac4073832253f403941919a1e34441458d08806300c468d4183827e0ab20c0ccb1052505fe245869a82fb0d541318099028505ee11c8f0a829708e41008c42827b052c47081f30279018618c951480370d3c131801b0285017670780611d51008e0e293b900b9007e1318d188013007c131800b1a320d541318143004600220bcc17902f6397414a8e8282f705e414d828d1cd900261aa80091bb905e66a58d31051e34e200fc01f02e3098c0a183690579055ea0d908e81bf3c24847401f81be007c005826321aa3c24730908e824b08141fa40df8012004a04ec26302fe050a00fc00904c6050c00f817f0016098c73081b4803f055c131834f003e050c6fa86ed06aa070c0ca8267265e32fa00fc34f01be098c04f80090016050c15e86c90d8a007c13382171ffe001c04e8171024a12da0b8d4e7187a30cc1468c3a82af098c2d64125a546119206fc29104c6002c0ab82168013098c2ef814306d21b1c959800b01be0a14a0b800927e6423a06fc12501be098c0a185df06d21b1c0b880a50526002c949824502262372092c2630bbe002c092824522820d5436386ae824b002c13192b3005a0a040a185df06d20426363829281bf275c00c8021173d034e06a81428133362c6b38223195501de03b8095800220ca03bc89900ee0254131814306d206f40dc81bf013200b414986c7069e1b840698df71c7e089473740d3837638ec442409980ee00644554095827e01de43881b9037e3f7a037c50115c900fe13187aa803f098c9aa401b86a6017200ad0d313a9004e131814306aa05ca006c0df002a006c46982630286007c00c803f001a1454283841d03ba06b4009914f099e02548c385e12b69006e00f801b003201dc31f8441119d006e00f80190a3201dc28380150035007e0378077002a007c28c85070cb2034c06f883b013231dc43a800b1d59037e000883681a701dc4238001119d026600f801500ee0004469863f119d01be084801f803e098c0a1806f04da02642dd88448133098c28a8507002a09b42ed851900ee141c00a86591d8621f40058ea880df007c00a8848803f098c0a180150042239c03b88e5085e14642838659001a007c037800b024221e40ec90a502261e546928181100208a435d406f802a008403b88e5085e1464283801b8cb23ab200ac07700360264000801511ca008446740158132000400d8015024a01bc084885511aa1ee40b487af1e0e401c2c688cd017a4302037c09900360494010826d00de00fc20c88da8133006c00a812500ee212c423882d1086026401682cb105d026603b8847107601c468a85e5229e037c2a9401b824a3b7c2688015024a01dc01f841b21f6465c2428099068200040c1884b108e3ea44164015802a20dc00288ac802b034c1318143007e003428a801f0036141c00a84d1034a4a0c27b935b0822177406a40d381a620da0bbc3190dd619f47234125906e034c6fe802109a222b2069c0011139026689a88c480ef064403b8263013237cc93285150a0e1774006826703aa05f40bc912e813301dc1319265007e0d7428a850f0a0e104c009914f0bfa02642ed83db01a605ea04cc4d31bf901de932803f00ee104c04c93b702ed026601f80770826004c05e835f074202640d093791189026601f80770826004c1af835d0002036446f883e80ef01dc0c9810924ca049446688c71076102c002931710aa1ebc7838099200e235204cc00510aa11d401f84df225e0c6404c92b711124dcc412412586c20d7c01f8e8b24ca0d7400088451082102c98b87b50fb6064433890c90bca184c2d9812519ad0646932806f24ca038478c40778322064c03b810911aa20ec46980051daa21520c8c19324ca141c28a85d9021200fc0008845108221248948125883220fa03bd265032600fc26f819126e64ea481a8125033a042446688c71076234c42a8077111106769328001108a2104424849b1059064628392650a2a17640c98109007e0d741b0835f033a064400980bd019a0684000884510823a2c205874e834306840844191807e10640c841a190aa2094123883a83230644462419d832600fc0d780cd01e6004a0c9c03f083a004c06e91548323000441f4183904a000440a417f86aa29f20bcc263069e05e20bec5150a0e0af42f0817882f7098c0a18015003e006c006935b004614542838e130bb637720bcc5150036086c0bac2490b0e050a0acc15906424cea0acca59064629220a7c12b247d01e603c832520d5053603c8325068d050e4da814300022bb40108af4828726d40008ca929ba2bb2080c1391de102e605c89ac819314945c4405f800200145c24003800a000a01dc2f105ea26ca018c0311a2100b6133803b03420cbc016906c807700ec896802104da017c16d802113a9017e4ee89e3133a3dac47d40559b7e359c0e1932e8077050c064826d0202008401d80551d8e277c3d9863f0f4223ec4ee922104ce26b202ac6b704c60af4198802100aa3d4c02f84a309621ad407480f322f63a741e5814e807700ec080c26d0d6e053413686b704c60af416d81a708ea00840ac83570632099c4fd83bf0202278a0acc1a705b604e476d81591fa503260a086b7034203220b9cd671bba) (ReplayFast.packedGroup 6 0x794a0d81d5066e391c73f86b902e1079601881d5055a192c0f890e3027219d4245800b01da07940b041f1a1c619d40058fcb03cb505c7cb93330b2104ce1418a8d0265056e743800100f22672013c0271b51042e0da81708077000401d407983e207942458079040e0004005807703e6042c8f390c713ba158c29b864b04a2056c4ec41e5840e00040b889df05ea0c847e3414d8d6e0ab203cc20703e20794000817100f227244ef89e30916053417889ad1aaa46244ee4079840e00040b8807913c507c6190800103e107ce1a082ac83e3081c47d817108fa049c179927a83cb05c416e831d000200647e389da82e305c400581e083c7079c7e3415f88f6057a0f0c34d137907760f388fd137e0b844e541d986362e120b2c16513b5075e133817c80430d8c7c488c8803f27740978021003d0676110819c82870884794400d801a050a0eac2630285074e11081f480b3088402c41d1844209020e7c221188502060408142839b088430d4025804a050a0e5c3a302850726110913c838f08849aa41538442054a0e2c221298506fe11091c080d3088403441bb844255620dbc2211f1506ae11085ac834f0b240a1419584421eaa0c8c221243905f6110935682f308842f1415d84423c2a04fc221013d04ee1108ef8805300a40a141138476050a088c1cf028503de11f814281cf08dc0a140df847a050a069c22d028502ee110826e816b09940a140b38442177a039c221017501b62ea8142808b08842ed403584420aca018c25f028500b6097801f802a2eca00bc263002e15149a480130082004c220401784c6005c2a081d51e160114009806d06a6073400a8263002e15049a480130081005e3678013802e007c01a826302860da40098292802f007c1aa826302860da400580170c5e00b47f88030805b005c31785130a1a007c01a834f06aa098c0058019005a02cc0ae8f69043201cca8d8dd7176902ce00b862f0a26007c01a835504c6050c1b4800b006203dc10d817c802f007c01a835504c6050c1b4800b050a505c00b80310d8e039a00fc0350016098c0e981d12426007a039c263032100d6731834f01660d541318143001600649aa8073016a1b1ca0d802d1c8600d205ac0b500e603fc131800b1cbe0d540a1803106d101ce00880730016047a039c2630016397c1aa814300e60da205ac263021202d40058e5f06aa050c1b4812100e6002c08480b50242098c72f814301be0da2062c26301a502ce1aa80b3001601dc084834f016a0312084c26d001102ce1aa8263069e06541aa800b069e02cc1318143003e0da4084835500160d3c0598263028629f400fc35504c6050c1b4800b0562007c9828f8f2106203c0e58d2902f2089c46e8113021e044447a40b3827641b413f401d8b560072006c00d0165069600682a080970034025408d801a02320d0c00d04b5030600680c0804b0034012415b801a112a09fc00d2ab904f600691d6825300349d540c5801a0312091c00d243103ee0068fda81df00347b640a5801a412a02ac00d0fb900a60068ece803b003428e401ba17e483c112801c802b09b400d82c7002a2ffc1368015058e303c2f7826d0036180400c81ad1b690056163826d0036180400a8267035a00a433091e901d601547d0859904c6050c6e98ca7014a52345fb40558bd217ac601402984da06b41318029256a177a014c2c704da006c3008267003201542cc8029084e3a5a014c2c704da006c30081ad0032098c014814280ab0b1c136801b0c0206b400c8263028646f4014d4bb1846048c6ec401b84da099c0d6841d22aa006c21080fa803706b420e866122aa0054136801104c6050c02a801b1826260c5fd80ef1829006e13681ad083a19848aa826726da0054008801b0052304413181430022099c00a81ad083a4554330826d00aa4db42ef80191072006a014c02915821e4c49340298ace00a44c08665060641d491c8a708037006c0948a6d12fa0cb427d4129898e26443908a7880372b444958c63144500561368267035a098c163801b23d2005420e91550cc216640d084150bbe3af200ac01b058e09b413381ad003200547d0859903423a8a00ac26d0c0247a4163801504c608ba02ad3c31d6a3ca4414401b84ce006a00ac2c713fd00461338055002a00449848aa080ab008402a40138d8e004a02ac0111359006e16389b0802b09b400882630036177c84d80551f4e00540108aa080ab00440168aa08037098c15e801b01d60394a8f80408037099c008801b00820b1c4d8909b04da099c0088263028601545699543158d0156163826700222b0413188390285006e078808704ce00444d880212a3e2af2008c263003600440d3848b02b607ac261805504da01f202ad21b1b8d004609e8e290036015413681eb034e098c03e81d50a763a8c0d3826303d609b409e801b00fa3c2c71481d50a764bac0ad82a9028606840948597192a547c10780eb02220294a46801116e904f600d826d03d6069c13181cb00f904a60d08021180a159c603401b81ca01540f581a704c6050c00d81c52b6a098c9ab401b8fea069c02a835701ca098c3d5801a80ab069c136826303d6002c0e5805500fb07ac09e8277025201f40fd81fd18f101f685c8dfe80ab003413181a703d6002c0e58077069e050c03e80c5027e0da40e680548343))) (q (q (ReplayFast.packedGroup 6 0x14b444183b90e021c5c37f95191cb64c9c70f81ed1c8900be07880ed005e0ee46e7402f81220a9c02d80a30b66036404e802f0e2e1bfc031814d0b85018e6768255049a38649938de6805f0a9c02d80a30b66006c07680ab005e359a02dc0d3006b00d40f881828007025c02d80110016047c0318057000605c469e81dd05e656ac47f409780b6018c00580570006004408f817122c234f202dc0630016015c008811f02e2006404b80a700b60bdc69e40a78016015c00180190022025c0b889eb1d8e1ecc80680db139656ac4f2406382e2043c00880190016015c00189011d8e1eec3b68011120e05c49038e8680af00440b8800b003206bc08f815b1a3900560a481128013002400a4039899e13da009c42d084e0dc2008c183014e004c0628011016e002c01c819b026500f60028056802300f400880b7001601dc04d8183018a1e94031403d8022122c005807701a2031401e812901fa040a068c0a70916002c33a90e302720b5c2aa9337026e4cca062c0b7006a079205bc0a71dde122c005817121ca1a5c7b2866f016e15e40c040b782e2002c0b08eff05020a42053c011006a00c2052d1d108423c5204bc8fd000a25ba046c08d0a6e002c04b865c807705c400c803b00b5023604681710526002c04b94168143156c4e940978a1a141405a80310b2502360b8908f021614dc0059240811707cc4f782fb11f901ce2d080a4805335cc014406f890e1a541c080fa80b707ec558404b8f921c2c26b4045812e01ca004c04508b619f433b81d5003a00640d68267200643bc27c800901d603c4025805b02fa56d202dc019042a04340a2404ba80a196405f854502e9011602281ad256a0024281805b018901160228011014d0116136804509a200649f591e9001101160ea804500de133c045808d0dde02841a9814b1896012c27a408d816e1b9c04640b780de1bac1a992b481433b8c3748f15075d022e1f081d5008a00640458174808b01140a186b50dd1022e03784cf07c2075400c808d06a613dc1e686d280df01bc045408d835a045a037c3e100de075413381ce80df00240ea8019035a56d2027c0190b4500762419003093a00746ba8b02803b00642d191b902f612743388483003213840dc915509e206b407680dd01d2068c24f84a1094612947a991df009e4f14182806f0cbe1a7405b83f5003a02ec05081751ba204440468336809f19c40dc8483200640ac27884a323be455407480ed035a547c8dc817b093a0064646869d01a23c7c6bb898f006205d40db817902da16ac3aa80fb03ce19047158d4118f638247498533009d06e624e86710906006407580f3085a107477d84a323be0c14037869d01a200744c7817482f712742418019037206f403b817b1dc646dc581817501d24afa0bdc483093a05ec4618001107905ee288867104ce18ea09fc13f23cd052610580ba8213071c08491d10956117c24f8455029205ec1ee41c782124744105845f08aa108ca1641bba58206ba0a9c001140d042608481bb08aa117c1ca800b02a506ee084800b01da30d2084c45f08aa04241cc83950376039c0a9c0f31869042622f84551dfe2a52030c1d500821fd47194017800e054a004c03f04da075400480b300c238cc133801680c30424074806106ad06ae1048c84811709b40ea8019035a00540df80b30356022a0dfc05d038e1b4a0d5c0b3037e14f41528eb4815f001c057409f813e06ac79f951c828b05140b88d9b1b6231940dd81f91ab505160e98171124226ac08f814483a7054400880ba82a30f1c1368b1681df478486380d10bee03ba016c34105fa0d2c3b187670ed63ee48068ff702a2111c22886dd091e13a40b282fd06961dac7fb87631f721d9c8068151088e114436e848f09d21b6402891470059054603282fd08f205420a7c127064a0d2c80487630ece12647dc900d2b4e1b72086c2890c3100f6008803c813b02740ba40db88f2053a060c0112b5d00760de801c814f0b5403b405b817e075202cc61d00b101460288431276e00044f080510d46327c36c9321000200ac4eb824b0169014636c8051014e1324a87805a814f0d0488090fb0b3d01462928fa9064a0004342805121f623fa028c001120a1b641a080a68057133c89a82d303fe2e2c267913503fe274c01580510182498c06d40c1899e44d40ff82d3171600ac02884cf226a07fc06d80c129e62922060c58b13c9014681684cf226a0322015c1ff00a2133c816802b018244d45f6402b80a2133c16991350055030606d81ff00a2133c89a89f3018252dc06740dba13647a40b584cf2066014481682d3213625dc4ba897311fa077c84d891300a24bf2060c4cf2065029e00089e3019223ec180904c80d3075419f4051899e44d40ff89d305a6133c823902708b6121489a9033003202d40ff902d01b6080c4ba8a6721b62cbc0b4810d11a2131c22e8c6301f214bc02886370632556c5b486ef03a609f40608069014e1b4a101c9570c7e161206dd02d204e12140ff84cf206644d4a4b82d30c5227bc5ef897314ca133408680c301b507fe2679047033d072605a81ff0836027c0e4845901ba13e20ffc0b5013e106c85a83fc83fb0ffc1fe8459248907ee00289ae803b153c00e417f8cea05fa0facb67000a272a0f9c00105ea0bcc48141f184ce004a0f2c0e70016) (ReplayFast.packedGroup 6 0x2c05981c8802f001c00581c90c4600f4009806303be0234048805d01ee012c16c400b8016004c29d820b0872017407b825703ba0102009cf130026009c00381910391004e10080070176064431381c8800f005c003801904d605740098043008a006a009c00704d6057400b8010800f005c0978007008603ac074800f014a004c29c86f9078a1e02009c03d026e43ac0a6860d02ad001e00b8013006e005c01e812f0b7a16ec0a9800f0092109c06a803d11421834304814900f214e42a7814b1862001c1d583728027005c0088017007a04bc2dd85bd0026054c024c00f1dc63c52009c5430026012431981e123e1004e00b8013009e003a057c0f302e5004e00b80d50a8604bc0078d750026180420e81d08027035401e80e3002622843048078802710b4009839d015d038e09b80b3885a034a03cc0fd0452038a00bc0d3002e01e41e481e480f3005c05983cf00f102ce00b80b303c601e68a1800e802f0dd400c801723a201e20f2c0b303c607820dcd50d01a5054e0a981b883c7134400741e1aa1a003a0efc08d00c607dc02e4017802e3c8a0eec0dd006907261cb80d282f754342168ee3090200ac0bd41b1824e11f417e927a83430dfc0694175a7aa0322045c48101a501ce0d88001134901be3a88405018652ac8a987f307cd01a60828ef080b7162471c8671090e147c0ba865500de142c0d0402f809e0a9429e904100e6452a015c1c9005600bc06a808b016900ae069802b00b64744250841b06fe1204139862107250026004806883b30024334401580120052050c009014106ee00481ba832700240c9412f801204ba02fc00900bd075e00481e082ef00240bb415980120562056c0090159075600485d0825b002409640cf8012033a0e9c0090b6d073e0048560838f002417141c380120b7a0dfc00909d506f6004871c8373002432041b78012391a0dac0091c1904560048114835f00240d741b18012297a0d6c00912ed06ae004889a834b002444b419f80122c5a0cec00916a105460048b80828700244ab413b80122262099c009126d04260048a4881a3002448940bf80120cea058c0091719027e0048b8a80b7411c069402f8c4a00bc9e780d2805f106c30e80d903f900660b8805b003212a425784a5005d016e1e985c70c3a02fc02d815d0402050a02dc0bf00f100661358018805f027c0054019885200bc0ae801900c2016c151801101a20f0a02dc1510386016a017c15d003201e400c8195079500661e883d3005e02c4135815d01d204ec00c402f87a604cc01781091e2904ce1e283d1026612da0c7c08701a503ee07d8fbe831b002433489d8831719f40a0911a82f705ec772403f883a121401f8fe083070c8406184090bd6063c0c684330316113c24b83ea830305a4260818f030e111c227926b09cd05ee01f80d7289d00fe240837f00fe0e54024804306d60db489383ab094213448fe8f1d1be200fa038c00900e105e600489d282bf00c403040c98012032209fc1a50005034e0cf800916fd02e60ed805c80ef18fc0af4061801202e2001c077027e007406981510006122c03082f312bd000e24580d30006026c7a48f530632078a001c48b003a002400140d382a2122c004811f1d0e034a0bace390be617c407d40bb801202ea099c0e9026505c6074803482cb00240b2416d80120cf201fc14b00610026004803e8007000c2b64161800606aa0adc0030419055e00181ee829b000c0d8414b80060672011c0030045020600180808293000c666414580064faa0a1c0032ad904de0018e968267000c61b41298006332a08dc0031969045e0018de28227000c6204111800630b2086c0031855042e0018cc88207000c72440ff80061b5207ec00319a103de0018eaa81e3000c68140e7800630fa071c0031c15037e0018dea81b7000c70140d5800605d2069c0031a8903460018c46818b000c64d40b7800633ba055c0031add029e0018cea8147000c642409d8006394204bc00319e502460018cd4811b000c7514061800639f2020c0031a0900fe01f80610006075400580e50081018603081d703a90186001803f037e075201fc03f000601040728060811703a400c407d874a50e2007c003001d01e60018e3280d31bd4000800503b207d2031c00318f901760018e2e80b7000c7074057876e441ca71403d80063aa201dc26b01ca312c0ae8396806f000c3674035800636e2017c003037d006e00186d28033000c492401180060172005ce41000700d40738011020a006401a81d502e2002c00d80030f1e055c0da4011803200d40ea800b005e006c00880030f1e07746be401b805e00f401b8019033600d40ea801b01ce02d4018807d007500f6017803503aa05c40458037806a006c02d8c791c8a037c0738cc5011a37fc048840d1d0100be01a81d5000200f400cc03503aa015c00c899d006a075400c807913a5006601a81d5003205940178c7702e100be01a8068804f03cc06a401b803600bc07182a7006e05c4005812101fe009a017c2a7003605c40718cbc80370a9c00d8cc502e2002c65982970516323c66080ff023632aa00dc02f054e006c11180ed1acd006e017801b01ee036468382551d824c9c1268e34805f006c15380a300b6396407b80ed0131006e15380a300b616cc00d80d901e200bc6f68cf51caa)) (q (ReplayFast.packedGroup 6 0x15c03082ff002500260c78007002a00c4002817900ce059425f8003006a063c23a8033019244c40cd8008806700140bc806100ce000c01a816505fe01dc03480290066224c015406b83ae015c030800502f20bc40338003006a04e40c7801380d2004c0b14069800a05e4033816503363b1ca3a802a80cf02cca8f4043800a05e2001c16508ea12ec001800980ce00aa001c069003e0b040b280090006010c01b81350916066c76d810701720182004c069001205940148abf006e04d40cd8edb023a0182034c00902ca02a4064400985820022021c2e7008600543f38644808704bc1ad8c5b0052010c01d4003894e000a004c009036d004600881ca80c70e6c069405f8726034a02ec39501a5016621180d280a71064069404d80fe034a024c08901a5011e03a80d280830e0c069403d890e034a01dc38b02a100de0b58142806b08440ce402b89920422014c3f7016100960d280011061007e04a813a803306ac0008834802f00440128144800b00040028035021100160028165002e1b640058053003d005e0698059009a005c00c8139091219f488d843706fe00a426f8037020200ac0908155008e059a01bc015002e04e406480691e4d00ae00c80170106016433e8139274604040828017003204e424480590cfa013488d8435086e1f2c31b817f0b06048c065402980b200640268017005252e401e4029809a005c33e913b025e00640648c7703ae1ee43d887af002e19f46b990c9006e00ea00cc0050032074c0644019800a059400c8035000205640144019800a005c0008019027e18dc0b2887b0285006600c800502c900660008019002a44bc18c8029a186050a00cc0170cea013426f8169000204b47d790c3048e15a43d787b5063202f40cf812f1e0e1f6c09d8019074a104c03e90b107f617dc22c846d08be03ec1b2827d0279001601a8005002e000402e8011005600743569065009e0324084818d027606d40bb85f90052075c060802680570004058800500ba012400f8041002e00ac6bf80c90cca48e400080c1028500ae00080b100820174002818d0056007c000841d276e0324803866501821e4491c90a50265017601a80010212013402e801d019201c40bd80d280bb005c01a804d00ba00ac09780150002050c058811503d1017620e84dd027212140d48ea50b2e521c24f80c11b1e03246f7801d02d9010601a804080b7062c069404d800a076201ac00503b24db402f40238282034c19a842a800b008c0028001001604bc01a81088097163c069402382ca012c026800b07c6007c0118601080e02cc75d404d802e1d34069804d002a000414f950d0082128c0bb94db0285016600080b0809706cc056404980560632022c011034d000e06980030ce2347a00bc017007f002c0974017800207540228049009603243338477009a0054924863f007e03440e784db026242ec842873700c21e843be868906ee005c069403f8096032430280450092013400a863f000206a4060909b037e064c069859b010e00fc0038073006217ac2038061038e53da026c63501a5012e025804d00af02140038030809b012c02281a903aa012400e80bf253e1814000804d290e10740e186011b7901360ea8049008a007494f80bf090601840ed804b0352137424f808e8097011400e804903aa000402580d1019e11e409584d90cda404440687590efa11a41bb806101a6202c2b7885106c6120c2c781c0809707540248045003a4a7c07c801d000249740d64049808a543c069404580be0754020832729f60592021c011010101060008108807b122c0774035881217ac01a403b8002004435681cb02a23c1c00280a1021204ec26390bb00de06740c68139024601b407f82b701a500de2f28001000a042409d86570c9e048c0c68409006b030c0c0402782f2024c0a140238c06007a00dc46308a5006609381850142054480d8259030d005e2b181ba802b2784000809e8027122406940038006016c069400f816a034c00791be8023001c0768034801702d4005800f81da001a005c0b500160394003400b8016003c04c80b480170044313800f016a071410e800a802302d4007817102e5003e05a800f01d600ec069400f816a003c06c8006801f003c31387f501e9003e13580b502fa38c2005c0f501ca008c05a400782e2002c00a8019014e006c06f8007049a045a003c00b000e00640098011039214d40738113001e0492009c00b0036005c00940198032006e0ca80108033003c00c801300c6005400581610446001c081853318a2015c094801781e6555200ac0111e02004c00580dd2aa9004e00980a301ba0312009c013000e004400781c901a614d405e810d022202ec092858f0236016412b80fc8023003c03180070016314401e8011002a072445088110ef61c3400b801b02b6013400c806a80373ce405d811b03d6103a00bc03d10221dec3868229002e056c79c80bb022e07ac26b40178a56006402b4015801602ba009c0f301890046085822901b5003e0058011000e004a005c0070016003c009c6270c4a0722007c0130016003c00a80070392150406980e1084602dc95081cd012e093c078400f801615040098007001e005c0e480f301a6108c0e680ab04ae093404e4017802a002a007c1950017005c005800e803307ac05d400b800e) (q (ReplayFast.packedGroup 5 0x63420485eb00220fa430a867d066a158c0038017007a06240644007801604bc00281650002063420485eb00860fa430985b30012457c3d78751002a00ac001803500220cd40a08013003e0ddc02090af07de00ec05e800f03323b5c003800d0721005e271847100c6006c06b8c388003010c00a802b0002005c0de80050086000c0118034802f068400a802b0026002c0978043000a05940048017003200f406483011f8d00660028043000600d40a084e3001211c402d867502ea00a200bc4ab019a0fea00ac013001604bc0218005000600d4004816508fa049c0c18321031a1fdc1a581b103420c0403080c9007a012c7df805f0c6e0082009c00b025e010c0028165002600ac0c180148027100c00880050086000c01a8013017a0072008c00502ca00248af87b50fb61eec3b687af1f72002c097804300020064012802907aa17a436f807b27aa005c1a586a1019200ec17980110ca6075a00ec141066a03cc0cb40178bd20c8c36f80c70d524f54a6886150c2619ac29085b51fb9004e009801580a60632009c00502ca0024201915f0f5e1d44005812f27a6016401d400f800a010c00180350282007c0048049001e018418c8335005a00a2007c04d008e0152002c00f000a00a40098015001202cc024806100860bf40a7802b03464552009c0150012051c00981d7023e043c62c4015800a00a40048065001e004c0eb8d7502de0052007c043000a00a4064800f27aa0022007c00f025d001600281a3002e04bc218808b09f1005e00281a30012007406480b30cc2005404584f30c7e005c88f82ef0069005e004801d016600140d180c9098a00e401d85b9011613cc88f80351d9a00bc3f58493273d0016004801d0056049c0648027002e0054262863f000a05e418081b9099e00ec37b803e805f18fc3338ecd0e4633f43f4806506c61c0c1bb805c802f0024093801d0192007c26882a5002e195c3278123000a06343788178804f00240a3801d0192007c0eb809b023e190c08792c909a200bc1528017008a0c6408c803100561f0c0134031809e13440d184f7083a3ae2004c009006d004e0218007001200dc0188165003a00a4028812f006600d46bf80150e72204c3b6801280674044173812b101a1d643e9815e8063139400480371d8e1eec3b68003006a001c0198013005200c4030889305fa51cc015403389ca000c01a8009035e050401b8ec70f761db433a80070546004c0148335071200f401880dd00361572009c0c702bd00260c7806702ca00140bc8003006a01ac00480132262002c9b4819b025e00a4308802a80270324002818f00ce05e400180350272) (ReplayFast.packedGroup 0 0x1604bc0028043000600d40b280090026005401581410002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31802 : (runProg 6 (evenMask 217) (s31802,get4 s31802 0) p31802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h36 h42 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s31802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1016 88),(R Z5165 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2048,(R Z5800 u36 36),Z2048,Z2048⟩,⟨(R Z2837 u87 87),(R Z7453 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z181,Z4466,Z181,Z181⟩,⟨(R Z1302 u93 93),(R (R Z5316 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2273 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3047,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z446 65),(R Z4916 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1432,(R Z5477 u36 36),Z1432,Z1432⟩,⟨(R u113 Z2506 113),(R Z7141 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨(R Z696 u30 30),(R Z5027 u36 36),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1818 107),(R (R Z5709 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2667,(R (R Z7323 u16 16) u30 30),Z2667,Z2667⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4080 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5198,Z1095,Z1095⟩,⟨Z2086,Z5846,Z2086,Z2086⟩,⟨(R u88 Z2873 88),(R Z7513 u30 30),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z244,(R (R (R Z4520 u29 29) u36 36) u93 93),Z244,Z244⟩,⟨(R Z1333 u30 30),(R (R Z5368 u29 29) u93 93),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2315 109),(R Z6926 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,(R Z7788 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4939,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u23 Z1580 23),(R (R Z5604 u29 29) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2523 49),(R Z7192 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3434⟩,⟨⟨(R u72 Z811 72),(R (R Z5064 u36 36) u78 78),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u45 Z1904 45),(R (R Z5728 u29 29) u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4160 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1137 88),(R Z5249 u36 36),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u42 (R Z2180 u41 41) 42),(R Z6316 u30 30),(R u42 (R Z2180 u41 41) 42),(R u42 (R Z2180 u41 41) 42)⟩,⟨Z2959,(R (R Z7588 u30 30) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4552 u29 29) u93 93),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1360,(R Z5388 u36 36),Z1360,Z1360⟩,⟨(R u45 Z2333 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3183 u30 30),(R (R Z7850 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u107 Z557 107),Z4987,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1625,Z5633,Z1625,Z1625⟩,⟨(R u113 Z2555 113),(R Z7261 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩,⟨⟨Z883,(R (R Z5118 u36 36) u78 78),Z883,Z883⟩,⟨Z1967,(R (R Z5750 u29 29) u93 93),Z1967,Z1967⟩,⟨Z2757,(R Z7377 u16 16),Z2757,Z2757⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4302,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1240 88),Z5272,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u107 Z2233 107),(R Z6768 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2998 u106 106),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4644,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1416,Z5438,Z1416,Z1416⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z615 u92 92),(R (R Z5008 u29 29) u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5662 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,(R Z7302 u16 16),Z2626,Z2626⟩,Z3613⟩,⟨⟨Z971,(R (R (R Z5146 u29 29) u78 78) u93 93),Z971,Z971⟩,⟨Z1995,Z5773,Z1995,Z1995⟩,⟨Z2785,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2785,Z2785⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1027 88),(R Z5174 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2057,(R Z5810 u36 36),Z2057,Z2057⟩,⟨Z2843,(R Z7457 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z186 72),Z4476,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1307,Z5348,Z1307,Z1307⟩,⟨(R u107 Z2277 107),Z6906,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3073 u64 64),(R Z7770 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u42 Z466 42),Z4921,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1558,Z5505,Z1558,Z1558⟩,⟨(R u113 Z2510 113),(R Z7173 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3353⟩,⟨⟨(R Z747 u16 16),Z5034,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1869,(R (R Z5714 u29 29) u93 93),Z1869,Z1869⟩,⟨Z2671,(R Z7330 u16 16),Z2671,Z2671⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5219,Z1114,Z1114⟩,⟨(R u72 Z2091 72),Z5872,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R u88 Z2885 88),(R Z7531 u30 30),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4528 u29 29) u93 93),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1341,(R (R Z5372 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u109 Z2321 109),(R Z6930 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u43 Z521 43),Z4947,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u23 Z1590 23),Z5609,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2527 49),Z7216,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3452⟩,⟨⟨(R u72 Z821 72),(R Z5072 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u109 Z1925 109),(R (R Z5733 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4184 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R (R Z5258 u29 29) u93 93),Z1146,Z1146⟩,⟨(R u43 Z2219 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2968,(R Z7598 u30 30),Z2968,Z2968⟩⟩,⟨⟨(R u72 Z331 72),Z4570,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1383,Z5395,Z1383,Z1383⟩,⟨(R u45 Z2337 45),(R Z7002 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3203⟩,⟨⟨Z579,(R (R Z4991 u29 29) u93 93),Z579,Z579⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5646,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3506⟩,⟨⟨Z907,(R (R (R Z5127 u29 29) u78 78) u93 93),Z907,Z907⟩,⟨Z1981,(R Z5754 u36 36),Z1981,Z1981⟩,⟨Z2768,(R Z7384 u16 16),Z2768,Z2768⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4352,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1245 88),Z5276,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u107 Z2237 107),(R Z6775 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3011 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4710,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1420,(R (R Z5443 u29 29) u93 93),Z1420,Z1420⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7066 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z622 45),(R Z5012 u36 36),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1769,Z5670,Z1769,Z1769⟩,⟨Z2650,(R Z7307 u16 16),Z2650,Z2650⟩,Z3617⟩,⟨⟨(R Z988 u87 87),(R Z5150 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2017,Z5784,Z2017,Z2017⟩,⟨(R u23 Z2796 23),Z7412,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u92 92),(R Z5187 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2077,(R Z5814 u36 36),Z2077,Z2077⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z4496,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,(R (R Z5352 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u45 Z2301 45),(R Z6917 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u42 Z477 42),(R (R Z4926 u29 29) u93 93),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5593,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2514 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3373⟩,⟨⟨Z772,Z5051,Z772,Z772⟩,⟨Z1882,(R (R (R Z5718 u29 29) u36 36) u93 93),Z1882,Z1882⟩,⟨Z2675,(R Z7345 u16 16),Z2675,Z2675⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),(R Z5238 u36 36),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u72 Z2095 72),Z6072,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u113 Z2934 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4540 u29 29) u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1351,Z5377,Z1351,Z1351⟩,⟨(R u109 Z2325 109),Z6939,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3139 109),(R (R Z7807 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u43 Z531 43),Z4963,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1605,Z5616,Z1605,Z1605⟩,⟨(R u49 Z2531 49),Z7244,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5079 u36 36) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1949,(R (R Z5737 u29 29) u93 93),Z1949,Z1949⟩,⟨Z2731,(R (R Z7365 u16 16) u30 30),Z2731,Z2731⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4211 u29 29) u93 93),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1162 23),(R (R Z5263 u29 29) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2224 43),Z6724,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2983,(R Z7602 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z380 72),Z4582,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1407 u92 92),Z5412,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2358 109),(R Z7006 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z590 u16 16),Z4999,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1654,(R (R Z5653 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u113 Z2603 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3559⟩,⟨⟨Z930,(R Z5136 u78 78),Z930,Z930⟩,⟨Z1987,(R Z5759 u36 36),Z1987,Z1987⟩,⟨Z2775,(R Z7388 u16 16),Z2775,Z2775⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4426 u29 29) u93 93),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1254,(R Z5283 u36 36),Z1254,Z1254⟩,⟨(R u107 Z2241 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),(R (R Z7732 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4732,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1424,(R (R Z5456 u29 29) u93 93),Z1424,Z1424⟩,⟨(R Z2482 u128 128),Z7087,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3263⟩,⟨⟨(R u45 Z633 45),Z5017,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1780,(R Z5678 u36 36),Z1780,Z1780⟩,⟨(R Z2654 u36 36),(R Z7312 u16 16),(R Z2654 u36 36),(R Z2654 u36 36)⟩,Z3632⟩,⟨⟨Z993,(R Z5155 u78 78),Z993,Z993⟩,⟨Z2022,(R Z5789 u36 36),Z2022,Z2022⟩,⟨Z2815,(R Z7435 u30 30),Z2815,Z2815⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5192 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u72 Z2082 72),Z5833,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2867,(R (R Z7487 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4514 u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1322,Z5361,Z1322,Z1322⟩,⟨(R u45 Z2311 45),(R (R Z6922 u16 16) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7783 u30 30),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z499,Z4933,Z499,Z499⟩,⟨Z1572,(R (R (R Z5599 u29 29) u36 36) u93 93),Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z7184 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3403⟩,⟨⟨Z776,Z5055,Z776,Z776⟩,⟨Z1887,(R (R (R Z5723 u29 29) u36 36) u93 93),Z1887,Z1887⟩,⟨Z2679,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2679,Z2679⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1133 88),Z5244,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u42 Z2175 42),(R Z6270 u16 16),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R u42 Z2949 42),(R Z7579 u30 30),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨Z292,(R (R Z4548 u29 29) u93 93),Z292,Z292⟩,⟨(R Z1355 u92 92),(R Z5382 u36 36),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2329,(R Z6962 u30 30),Z2329,Z2329⟩,⟨(R Z3179 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4982 u36 36),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5628,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),(R Z7253 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5098 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1959,(R (R Z5746 u29 29) u93 93),Z1959,Z1959⟩,⟨Z2748,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2748,Z2748⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4270 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1168 23),(R (R Z5267 u29 29) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2228 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2993 u106 106),(R (R Z7629 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4603 u36 36),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1411 u92 92),Z5417,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3211⟩,⟨⟨Z606,(R (R (R Z5003 u29 29) u36 36) u93 93),Z606,Z606⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5658 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩,⟨⟨Z934,(R (R (R Z5141 u29 29) u78 78) u93 93),Z934,Z934⟩,⟨Z1991,Z5765,Z1991,Z1991⟩,⟨Z2781,(R Z7392 u16 16),Z2781,Z2781⟩,Z3828⟩⟩,⟨⟨⟨Z176,Z4452,Z176,Z176⟩,⟨(R Z1279 u29 29),Z5307,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 (R u42 Z2246 42) 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨(R u107 Z3041 107),(R (R Z7738 u30 30) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4909 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1428,(R (R Z5461 u29 29) u93 93),Z1428,Z1428⟩,⟨(R Z2486 u128 128),Z7120,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3324⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5021 u36 36),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),Z5700,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2663,(R Z7318 u16 16),Z2663,Z2663⟩,Z3639⟩,⟨⟨Z1003,(R (R Z5161 u36 36) u78 78),Z1003,Z1003⟩,⟨Z2043,(R Z5794 u36 36),Z2043,Z2043⟩,⟨Z2830,(R (R Z7444 u30 30) u92 92),Z2830,Z2830⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1021 88),(R Z5168 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2049,(R Z5801 u36 36),Z2049,Z2049⟩,⟨(R Z2838 u87 87),(R Z7454 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z182,Z4468,Z182,Z182⟩,⟨Z1304,(R (R Z5341 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u107 Z2274 107),(R Z6885 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3052,(R Z7764 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z455,(R Z4918 u78 78),Z455,Z455⟩,⟨Z1433,(R Z5478 u36 36),Z1433,Z1433⟩,⟨(R u113 Z2507 113),(R Z7142 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5028 u36 36),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),(R (R Z5710 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2668,(R Z7325 u16 16),Z2668,Z2668⟩,Z3675⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,⟨Z1101,Z5204,Z1101,Z1101⟩,⟨(R u72 Z2088 72),Z5852,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u88 Z2876 88),(R (R Z7522 u30 30) u92 92),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z247,(R (R Z4522 u29 29) u93 93),Z247,Z247⟩,⟨Z1338,(R (R Z5369 u29 29) u93 93),Z1338,Z1338⟩,⟨(R u109 Z2316 109),(R Z6927 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4941 u29 29) u93 93),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u23 Z1581 23),(R (R Z5605 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2524 49),(R Z7193 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨(R u72 Z812 72),(R Z5065 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u45 Z1905 45),(R (R Z5729 u29 29) u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5250,Z1138,Z1138⟩,⟨(R u43 Z2212 43),Z6320,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u42 Z2962 42),(R Z7595 u92 92),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4554 u36 36),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1361,(R Z5389 u36 36),Z1361,Z1361⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z6992 u30 30) u92 92),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7851 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4988,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5637,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2556 113),(R Z7263 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3495⟩,⟨⟨Z894,(R Z5123 u78 78),Z894,Z894⟩,⟨Z1975,(R (R Z5751 u29 29) u93 93),Z1975,Z1975⟩,⟨Z2759,(R Z7379 u16 16),Z2759,Z2759⟩,Z3773⟩⟩,⟨⟨⟨Z139,Z4324,Z139,Z139⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5273,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u107 Z2234 107),(R (R Z6769 u16 16) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R Z7697 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z390 72),Z4654,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1417,Z5440,Z1417,Z1417⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7037 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237⟩,⟨⟨(R Z616 u92 92),(R (R Z5009 u29 29) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1731,(R Z5663 u36 36),Z1731,Z1731⟩,⟨Z2628,(R Z7303 u16 16),Z2628,Z2628⟩,Z3614⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5147 u29 29) u78 78) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1996,Z5779,Z1996,Z1996⟩,⟨Z2786,(R Z7402 u30 30),Z2786,Z2786⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1028 88),(R Z5175 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2063,(R Z5811 u36 36),Z2063,Z2063⟩,⟨Z2846,(R Z7458 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z187,Z4493,Z187,Z187⟩,⟨Z1309,Z5349,Z1309,Z1309⟩,⟨(R u107 Z2278 107),(R Z6907 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3074 u64 64),(R Z7771 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z471,Z4922,Z471,Z471⟩,⟨Z1560,(R (R Z5587 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u113 Z2511 113),(R Z7174 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩,⟨⟨(R Z748 u16 16),Z5035,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1875,(R (R Z5715 u29 29) u93 93),Z1875,Z1875⟩,⟨Z2672,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2672,Z2672⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1122 88),Z5235,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2092,(R Z6066 u30 30),Z2092,Z2092⟩,⟨(R Z2887 u128 128),(R Z7535 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4534 u29 29) u93 93),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1342,(R Z5373 u36 36),Z1342,Z1342⟩,⟨(R u109 Z2322 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3119 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u43 Z522 43),Z4948,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1591,Z5613,Z1591,Z1591⟩,⟨(R u49 Z2528 49),(R Z7217 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3454⟩,⟨⟨Z822,(R Z5075 u78 78),Z822,Z822⟩,⟨(R u109 Z1931 109),(R (R Z5734 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3741⟩⟩,⟨⟨⟨Z88,(R Z4188 u78 78),Z88,Z88⟩,⟨(R u23 Z1159 23),(R (R (R Z5259 u29 29) u36 36) u93 93),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2221 43),Z6616,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2973,(R Z7599 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z333 72),Z4572,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1384,Z5398,Z1384,Z1384⟩,⟨(R u45 Z2338 45),(R Z7003 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3204⟩,⟨⟨(R Z586 u16 16),Z4992,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5647,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),Z7288,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3517⟩,⟨⟨Z920,(R Z5128 u78 78),Z920,Z920⟩,⟨Z1982,(R Z5756 u36 36),Z1982,Z1982⟩,⟨Z2769,(R Z7385 u16 16),Z2769,Z2769⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4356,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5280 u36 36),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u107 Z2238 107),(R Z6777 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3016 43),(R (R Z7711 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4716,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1421,Z5452,Z1421,Z1421⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7073 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u45 Z625 45),Z5013,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨(R Z2651 u36 36),(R Z7309 u16 16),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3618⟩,⟨⟨Z989,(R Z5152 u78 78),Z989,Z989⟩,⟨Z2018,Z5786,Z2018,Z2018⟩,⟨(R u23 Z2797 23),(R Z7414 u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1045 23),(R Z5188 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u72 Z2079 72),(R Z5815 u36 36),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7478 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z4506,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,Z5353,Z1316,Z1316⟩,⟨(R u45 Z2304 45),(R Z6918 u16 16),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3078 u64 64),(R Z7778 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u42 Z478 42),Z4927,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5595,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2515 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩,⟨⟨Z773,Z5052,Z773,Z773⟩,⟨Z1884,(R (R (R Z5720 u29 29) u36 36) u93 93),Z1884,Z1884⟩,⟨Z2676,(R Z7347 u16 16),Z2676,Z2676⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z5239,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6174,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z283,(R (R Z4542 u29 29) u93 93),Z283,Z283⟩,⟨Z1352,Z5378,Z1352,Z1352⟩,⟨(R u109 Z2326 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3143 109),(R (R Z7817 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4979,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1608,(R Z5621 u36 36),Z1608,Z1608⟩,⟨(R u49 Z2532 49),Z7246,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5085 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1950,(R (R Z5743 u29 29) u93 93),Z1950,Z1950⟩,⟨Z2734,(R (R Z7366 u16 16) u30 30),Z2734,Z2734⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4212 u29 29) u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1163 23),(R (R Z5264 u29 29) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 (R Z2225 u41 41) 43),(R (R Z6730 u64 64) u128 128),(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨Z2985,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u72 Z381 72),Z4584,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1408 u92 92),Z5413,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2363 109),(R Z7007 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z591 u16 16),Z5000,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u88 Z1659 88),(R (R (R Z5654 u29 29) u36 36) u93 93),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2604 113),(R Z7293 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3569⟩,⟨⟨Z931,(R (R (R Z5138 u29 29) u78 78) u93 93),Z931,Z931⟩,⟨Z1988,(R Z5760 u36 36),Z1988,Z1988⟩,⟨Z2777,(R Z7389 u16 16),Z2777,Z2777⟩,Z3823⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4428 u29 29) u93 93),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1275 u29 29),Z5288,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2242,Z6798,Z2242,Z2242⟩,⟨(R u107 Z3033 107),(R (R Z7733 u30 30) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R Z4904 u78 78),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1425,(R (R Z5457 u29 29) u93 93),Z1425,Z1425⟩,⟨Z2483,(R Z7098 u30 30),Z2483,Z2483⟩,Z3317⟩,⟨⟨(R u109 Z657 109),Z5018,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1781 u106 106),(R Z5679 u36 36),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2659,(R Z7314 u16 16),Z2659,Z2659⟩,Z3633⟩,⟨⟨Z997,(R Z5156 u78 78),Z997,Z997⟩,⟨Z2028,(R Z5791 u36 36),Z2028,Z2028⟩,⟨Z2818,Z7440,Z2818,Z2818⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4077 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),Z5195,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨Z2869,(R (R Z7488 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4515 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,(R (R Z5363 u29 29) u93 93),Z1323,Z1323⟩,⟨(R u45 (R Z2312 u41 41) 45),(R (R Z6923 u16 16) u30 30),(R u45 (R Z2312 u41 41) 45),(R u45 (R Z2312 u41 41) 45)⟩,⟨(R Z3102 u92 92),(R Z7784 u30 30),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z506 u78 78),Z4934,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u23 Z1577 23),(R (R Z5600 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2519 113),(R Z7186 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3417⟩,⟨⟨(R u72 Z808 72),Z5056,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1888,(R (R (R Z5724 u29 29) u36 36) u93 93),Z1888,Z1888⟩,⟨Z2680,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2680,Z2680⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1134 88),Z5245,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u42 (R Z2176 u41 41) 42),Z6306,(R u42 (R Z2176 u41 41) 42),(R u42 (R Z2176 u41 41) 42)⟩,⟨(R u42 Z2952 42),Z7584,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4549 u29 29) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1356 u92 92),(R Z5383 u36 36),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R Z6970 u64 64) u128 128),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7841 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4983,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1621 u93 93),Z5629,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2552 113),(R Z7255 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5115 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,(R (R Z5747 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2749,(R Z7373 u16 16),Z2749,Z2749⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4272 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5268 u36 36),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u107 Z2229 107),(R Z6764 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2995 u106 106),(R (R Z7631 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4604 u36 36),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1412,Z5431,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z612 u92 92),(R (R Z5004 u29 29) u93 93),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5659 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3578⟩,⟨⟨(R u23 Z941 23),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1992,Z5766,Z1992,Z1992⟩,⟨Z2782,(R Z7393 u16 16),Z2782,Z2782⟩,Z3829⟩⟩,⟨⟨⟨Z177,Z4456,Z177,Z177⟩,⟨Z1283,Z5308,Z1283,Z1283⟩,⟨(R u43 Z2248 43),(R Z6852 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),(R (R Z7739 u30 30) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z429 u41 41),(R (R (R Z4910 u29 29) u78 78) u93 93),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1429,(R (R Z5462 u29 29) u93 93),Z1429,Z1429⟩,⟨(R u49 Z2490 49),(R (R Z7128 u30 30) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨(R Z693 u16 16),(R Z5024 u36 36),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1802 43),Z5705,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2664,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2664,Z2664⟩,Z3641⟩,⟨⟨Z1004,(R (R Z5162 u36 36) u78 78),Z1004,Z1004⟩,⟨Z2044,(R Z5795 u36 36),Z2044,Z2044⟩,⟨Z2834,(R Z7445 u92 92),Z2834,Z2834⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1022 88),(R Z5169 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2051,(R Z5807 u36 36),Z2051,Z2051⟩,⟨Z2840,(R Z7455 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z4470 u29 29) u93 93),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1305 u93 93),(R Z5343 u36 36),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2275 107),(R Z6892 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3054,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z459,(R Z4919 u78 78),Z459,Z459⟩,⟨Z1437,Z5502,Z1437,Z1437⟩,⟨(R u113 Z2508 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩,⟨⟨Z724,Z5031,Z724,Z724⟩,⟨(R u107 Z1827 107),(R (R Z5712 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,(R Z7327 u16 16),Z2669,Z2669⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z5206,Z1102,Z1102⟩,⟨Z2089,Z5868,Z2089,Z2089⟩,⟨(R u88 Z2879 88),(R Z7523 u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z267,(R (R Z4524 u29 29) u93 93),Z267,Z267⟩,⟨Z1339,(R (R Z5370 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u109 Z2317 109),(R Z6928 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3111 45),(R Z7791 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z512,Z4942,Z512,Z512⟩,⟨Z1582,(R (R Z5606 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u49 Z2525 49),Z7200,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3439⟩,⟨⟨Z813,(R Z5066 u78 78),Z813,Z813⟩,⟨(R u109 Z1918 109),(R (R Z5730 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R (R Z7359 u16 16) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4176 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,Z5255,Z1139,Z1139⟩,⟨(R u43 Z2213 43),(R Z6550 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u42 Z2963 42),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4556 u36 36),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1362,Z5392,Z1362,Z1362⟩,⟨(R u45 (R u42 Z2335 42) 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3191⟩,⟨⟨Z559,Z4989,Z559,Z559⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5643,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3496⟩,⟨⟨Z904,(R Z5124 u78 78),Z904,Z904⟩,⟨Z1976,(R (R Z5752 u29 29) u93 93),Z1976,Z1976⟩,⟨Z2762,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2762,Z2762⟩,Z3793⟩⟩,⟨⟨⟨Z141,(R (R Z4326 u29 29) u93 93),Z141,Z141⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5274,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u107 Z2235 107),(R (R Z6770 u16 16) u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3005 43),(R Z7701 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4700,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1418,Z5441,Z1418,Z1418⟩,⟨Z2435,(R Z7054 u16 16),Z2435,Z2435⟩,Z3248⟩,⟨⟨(R Z617 u92 92),(R (R Z5010 u29 29) u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u42 Z1749 42),Z5664,(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨Z2633,(R Z7305 u16 16),Z2633,Z2633⟩,Z3615⟩,⟨⟨(R Z984 u87 87),(R (R Z5148 u36 36) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2006,Z5782,Z2006,Z2006⟩,⟨Z2787,Z7403,Z2787,Z2787⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,(R Z5183 u78 78),Z1031,Z1031⟩,⟨(R (R Z2072 u8 8) u36 36),(R Z5812 u36 36),(R (R Z2072 u8 8) u36 36),(R (R Z2072 u8 8) u36 36)⟩,⟨Z2852,(R Z7459 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z194,Z4494,Z194,Z194⟩,⟨Z1310,Z5350,Z1310,Z1310⟩,⟨(R u45 Z2299 45),Z6915,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),(R Z7772 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u42 Z472 42),Z4924,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1563,Z5588,Z1563,Z1563⟩,⟨(R u113 Z2512 113),(R Z7175 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩,⟨⟨(R Z749 u16 16),Z5041,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1879,(R (R Z5716 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2673,(R (R Z7343 u16 16) u92 92),Z2673,Z2673⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4124 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1123 88),(R (R Z5236 u29 29) u93 93),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u72 Z2093 72),(R Z6068 u30 30),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u49 Z2902 49),(R Z7536 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z272,(R (R Z4536 u29 29) u93 93),Z272,Z272⟩,⟨Z1343,Z5374,Z1343,Z1343⟩,⟨(R u109 Z2323 109),Z6935,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4955 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u23 Z1592 23),Z5614,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2529 49),Z7225,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3455⟩,⟨⟨(R u72 Z823 72),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1939,(R (R Z5735 u29 29) u93 93),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4209 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1160 23),(R (R Z5260 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2222 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2976,(R Z7600 u30 30),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z335 72),Z4576,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1385,Z5399,Z1385,Z1385⟩,⟨(R u45 Z2339 45),(R Z7004 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z587 u16 16),Z4994,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5648,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3536⟩,⟨⟨Z924,(R (R Z5129 u36 36) u78 78),Z924,Z924⟩,⟨Z1985,(R Z5757 u36 36),Z1985,Z1985⟩,⟨Z2771,(R Z7386 u16 16),Z2771,Z2771⟩,Z3813⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4358,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5281 u36 36),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u107 Z2239 107),(R Z6784 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),Z7728,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4724,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1422,(R (R Z5454 u29 29) u93 93),Z1422,Z1422⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 Z627 45),Z5014,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1773,(R Z5672 u36 36),Z1773,Z1773⟩,⟨(R Z2652 u36 36),(R (R Z7310 u16 16) u92 92),(R Z2652 u36 36),(R Z2652 u36 36)⟩,Z3619⟩,⟨⟨Z991,(R Z5153 u78 78),Z991,Z991⟩,⟨Z2020,Z5787,Z2020,Z2020⟩,⟨Z2801,(R (R Z7422 u64 64) u128 128),Z2801,Z2801⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4052 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1067 u29 29),(R Z5190 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2080,(R Z5816 u36 36),Z2080,Z2080⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4508,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,(R Z5354 u36 36),Z1317,Z1317⟩,⟨(R u45 Z2309 45),(R Z6919 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z480,(R Z4928 u36 36),Z480,Z480⟩,⟨(R (R Z1570 u78 78) u93 93),Z5597,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2516 113),(R Z7182 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3378⟩,⟨⟨Z774,Z5053,Z774,Z774⟩,⟨Z1885,(R (R (R Z5721 u29 29) u36 36) u93 93),Z1885,Z1885⟩,⟨Z2677,(R Z7348 u16 16),Z2677,Z2677⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z5240,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6258 u16 16) u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R (R Z7563 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4544 u29 29) u93 93),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1353,Z5380,Z1353,Z1353⟩,⟨(R u109 Z2327 109),(R Z6950 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3145 109),(R (R Z7822 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4980 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1617,(R Z5623 u36 36),Z1617,Z1617⟩,⟨(R u113 Z2549 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1955,(R (R Z5744 u29 29) u93 93),Z1955,Z1955⟩,⟨Z2737,(R (R Z7367 u16 16) u30 30),Z2737,Z2737⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4216,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1164 23),(R (R Z5265 u29 29) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2226 107),(R Z6732 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2987,(R (R Z7622 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4588,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1409 u92 92),Z5414,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3209⟩,⟨⟨Z593,Z5001,Z593,Z593⟩,⟨(R u88 Z1665 88),(R (R Z5655 u29 29) u93 93),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2605 113),(R Z7294 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3570⟩,⟨⟨Z932,(R (R (R (R Z5139 u29 29) u36 36) u78 78) u93 93),Z932,Z932⟩,⟨Z1989,Z5761,Z1989,Z1989⟩,⟨Z2778,(R Z7390 u16 16),Z2778,Z2778⟩,Z3826⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4432,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1276 u29 29),Z5290,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R Z6805 u64 64) u128 128),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨(R u107 Z3035 107),(R (R Z7736 u30 30) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u72 Z401 72),(R Z4905 u78 78),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1426,(R (R Z5459 u29 29) u93 93),Z1426,Z1426⟩,⟨(R Z2484 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3321⟩,⟨⟨(R u109 Z659 109),Z5019,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1782 u106 106),Z5684,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2661,(R Z7315 u16 16),Z2661,Z2661⟩,Z3635⟩,⟨⟨Z998,(R (R Z5157 u36 36) u78 78),Z998,Z998⟩,⟨Z2032,(R Z5792 u36 36),Z2032,Z2032⟩,⟨Z2821,Z7442,Z2821,Z2821⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4078 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1093 u93 93),Z5196,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u72 Z2084 72),Z5836,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u88 Z2870 88),(R Z7492 u30 30),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4516 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1327,(R (R (R Z5364 u29 29) u36 36) u93 93),Z1327,Z1327⟩,⟨(R u109 Z2313 109),(R Z6924 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4935,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1578,(R (R Z5601 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u113 Z2521 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3432⟩,⟨⟨Z809,(R (R (R Z5062 u29 29) u78 78) u93 93),Z809,Z809⟩,⟨Z1889,(R (R Z5725 u29 29) u93 93),Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4154 u36 36) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1135 88),(R (R Z5247 u29 29) u93 93),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u42 (R Z2177 u41 41) 42),(R Z6310 u92 92),(R u42 (R Z2177 u41 41) 42),(R u42 (R Z2177 u41 41) 42)⟩,⟨Z2957,Z7586,Z2957,Z2957⟩⟩,⟨⟨Z300,(R (R Z4550 u29 29) u93 93),Z300,Z300⟩,⟨(R Z1357 u92 92),(R Z5385 u36 36),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6983 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7845 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4984,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5630,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1964,(R (R Z5748 u29 29) u93 93),Z1964,Z1964⟩,⟨Z2750,(R Z7374 u16 16),Z2750,Z2750⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4294,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1238 88),Z5269,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u107 Z2230 107),(R Z6765 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2996 u106 106),(R Z7693 u92 92),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z4616 u36 36),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1414,(R (R Z5432 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7032,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z613,(R (R Z5005 u29 29) u93 93),Z613,Z613⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5660 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7299 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3581⟩,⟨⟨Z960,(R (R (R Z5144 u29 29) u78 78) u93 93),Z960,Z960⟩,⟨Z1993,Z5770,Z1993,Z1993⟩,⟨Z2783,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2783,Z2783⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4460,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1284,Z5310,Z1284,Z1284⟩,⟨(R u43 Z2249 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3044 107),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4911 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1430,(R (R Z5463 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u49 Z2496 49),(R Z7129 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3327⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5025 u36 36),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1807 u36 36),Z5707,(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨Z2665,(R Z7321 u16 16),Z2665,Z2665⟩,Z3651⟩,⟨⟨Z1005,(R (R Z5163 u36 36) u78 78),Z1005,Z1005⟩,⟨Z2046,(R Z5797 u36 36),Z2046,Z2046⟩,⟨(R Z2835 u87 87),(R Z7451 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5170 u78 78),Z1025,Z1025⟩,⟨Z2052,(R Z5808 u36 36),Z2052,Z2052⟩,⟨Z2841,(R Z7456 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4472 u29 29) u93 93),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1306 u93 93),Z5347,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2276 107),(R Z6901 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3067,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z460,(R Z4920 u78 78),Z460,Z460⟩,⟨Z1556,Z5503,Z1556,Z1556⟩,⟨(R u113 Z2509 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩,⟨⟨(R Z746 u16 16),Z5032,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,(R (R Z5713 u29 29) u93 93),Z1833,Z1833⟩,⟨Z2670,(R Z7328 u16 16),Z2670,Z2670⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z5211 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u72 Z2090 72),Z5869,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u88 Z2882 88),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4526 u29 29) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1340,(R (R Z5371 u29 29) u93 93),Z1340,Z1340⟩,⟨(R u109 Z2320 109),(R Z6929 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3113 45),(R Z7792 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4943 u36 36),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1589 23),(R (R Z5607 u29 29) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2526 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3451⟩,⟨⟨(R u72 Z820 72),(R Z5071 u78 78),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u109 Z1924 109),(R (R Z5731 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4180 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z5256,Z1140,Z1140⟩,⟨(R u43 Z2214 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u42 Z2965 42),(R Z7597 u30 30),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u72 Z330 72),Z4560,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1371,Z5393,Z1371,Z1371⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z7001 u30 30),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3202⟩,⟨⟨Z565,Z4990,Z565,Z565⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5645,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),Z7270,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩,⟨⟨Z906,(R Z5126 u78 78),Z906,Z906⟩,⟨Z1979,(R Z5753 u36 36),Z1979,Z1979⟩,⟨Z2763,(R Z7383 u16 16),Z2763,Z2763⟩,Z3794⟩⟩,⟨⟨⟨Z149,(R (R Z4328 u29 29) u93 93),Z149,Z149⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5275,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u107 Z2236 107),(R Z6774 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z7702 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u72 Z392 72),Z4704,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1419,Z5442,Z1419,Z1419⟩,⟨(R Z2457 u16 16),(R Z7062 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3252⟩,⟨⟨Z618,(R (R Z5011 u29 29) u93 93),Z618,Z618⟩,⟨(R Z1754 u36 36),Z5667,(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨Z2646,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3616⟩,⟨⟨(R Z985 u87 87),(R Z5149 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2008,Z5783,Z2008,Z2008⟩,⟨Z2795,(R (R Z7410 u64 64) u128 128),Z2795,Z2795⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1034 88),(R Z5186 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2076,(R Z5813 u36 36),Z2076,Z2076⟩,⟨(R Z2861 u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4495,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,Z5351,Z1311,Z1311⟩,⟨(R u45 Z2300 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3076,(R Z7773 u30 30),Z3076,Z3076⟩⟩,⟨⟨(R u42 Z475 42),Z4925,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5589 u36 36),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2513 113),(R Z7177 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3372⟩,⟨⟨Z750,Z5048,Z750,Z750⟩,⟨Z1880,(R (R (R Z5717 u29 29) u36 36) u93 93),Z1880,Z1880⟩,⟨Z2674,(R (R Z7344 u16 16) u30 30),Z2674,Z2674⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1124 88),Z5237,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u72 Z2094 72),Z6070,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u113 Z2928 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4538 u29 29) u93 93),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1350,Z5375,Z1350,Z1350⟩,⟨(R u109 Z2324 109),(R Z6937 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3137 109),(R (R Z7802 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u43 Z530 43),Z4962,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1604,Z5615,Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R Z7238 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3456⟩,⟨⟨(R Z826 u78 78),(R Z5078 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1943,(R (R Z5736 u29 29) u93 93),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4210 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1161 23),(R (R Z5261 u29 29) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2223 43),(R Z6715 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2979,(R Z7601 u30 30),Z2979,Z2979⟩⟩,⟨⟨(R Z352 u87 87),Z4580,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1397,Z5411,Z1397,Z1397⟩,⟨(R u109 Z2357 109),(R Z7005 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z588 u16 16),Z4997,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u88 Z1653 88),Z5652,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2602 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3553⟩,⟨⟨Z926,(R Z5135 u78 78),Z926,Z926⟩,⟨Z1986,(R Z5758 u36 36),Z1986,Z1986⟩,⟨Z2774,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2774,Z2774⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4360,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z5282 u36 36),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u107 Z2240 107),Z6786,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),(R (R Z7729 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z397 72),Z4730,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1423,(R (R (R Z5455 u29 29) u36 36) u93 93),Z1423,Z1423⟩,⟨Z2479,(R Z7086 u30 30),Z2479,Z2479⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z631 45),Z5016,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1778 u106 106),(R Z5676 u36 36),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R Z2653 u36 36),(R (R Z7311 u16 16) u30 30),(R Z2653 u36 36),(R Z2653 u36 36)⟩,Z3620⟩,⟨⟨Z992,(R Z5154 u78 78),Z992,Z992⟩,⟨Z2021,Z5788,Z2021,Z2021⟩,⟨(R u23 Z2807 23),(R Z7434 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5191 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2081,Z5818,Z2081,Z2081⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7485 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4513 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z5358,Z1321,Z1321⟩,⟨(R u45 Z2310 45),(R Z6921 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7782 u30 30),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z488,Z4932,Z488,Z488⟩,⟨(R Z1571 u78 78),(R (R Z5598 u29 29) u93 93),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2517 113),(R Z7183 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3380⟩,⟨⟨Z775,Z5054,Z775,Z775⟩,⟨Z1886,(R (R (R Z5722 u29 29) u36 36) u93 93),Z1886,Z1886⟩,⟨Z2678,(R Z7349 u16 16),Z2678,Z2678⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1132 88),Z5243,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6260 u16 16) u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z7578 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4546 u29 29) u93 93),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1354 u92 92),Z5381,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2328 109),Z6960,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(R (R Z7829 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u107 Z547 107),Z4981,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5624 u36 36),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1956,(R (R Z5745 u29 29) u93 93),Z1956,Z1956⟩,⟨Z2746,(R (R Z7368 u16 16) u30 30),Z2746,Z2746⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4218 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1167 23),(R (R Z5266 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2227 107),(R Z6748 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2990,(R (R Z7626 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z384 72),(R Z4601 u36 36),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1410 u92 92),Z5415,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3210 u128 128)⟩,⟨⟨Z602,(R (R Z5002 u29 29) u93 93),Z602,Z602⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5656 u29 29) u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2612 113),(R Z7296 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩,⟨⟨Z933,(R (R (R Z5140 u29 29) u78 78) u93 93),Z933,Z933⟩,⟨Z1990,Z5764,Z1990,Z1990⟩,⟨Z2780,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2780,Z2780⟩,Z3827⟩⟩,⟨⟨⟨Z175,Z4450,Z175,Z175⟩,⟨Z1278,Z5306,Z1278,Z1278⟩,⟨(R u43 (R u42 Z2245 42) 43),(R Z6840 u92 92),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨(R u107 Z3037 107),(R (R Z7737 u30 30) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z406,(R Z4908 u78 78),Z406,Z406⟩,⟨Z1427,(R (R Z5460 u29 29) u93 93),Z1427,Z1427⟩,⟨(R Z2485 u128 128),(R Z7119 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3323⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5020,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1784,Z5685,Z1784,Z1784⟩,⟨Z2662,(R Z7316 u16 16),Z2662,Z2662⟩,Z3637⟩,⟨⟨Z999,(R (R Z5158 u36 36) u78 78),Z999,Z999⟩,⟨Z2041,(R Z5793 u36 36),Z2041,Z2041⟩,⟨Z2827,(R (R Z7443 u64 64) u128 128),Z2827,Z2827⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4079 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5197 u29 29) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u72 Z2085 72),Z5837,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2872,(R (R Z7500 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4518 u29 29) u36 36) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1330 u30 30),(R (R Z5365 u29 29) u93 93),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2314 109),(R Z6925 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7787 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4936,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1579,(R (R Z5603 u29 29) u93 93),Z1579,Z1579⟩,⟨Z2522,Z7191,Z2522,Z2522⟩,Z3433⟩,⟨⟨Z810,(R Z5063 u78 78),Z810,Z810⟩,⟨(R u45 Z1892 45),(R (R Z5727 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4156 u36 36) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1136 88),Z5248,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u42 (R Z2178 u41 41) 42),(R Z6314 u30 30),(R u42 (R Z2178 u41 41) 42),(R u42 (R Z2178 u41 41) 42)⟩,⟨(R u42 Z2958 42),(R (R Z7587 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4551 u29 29) u93 93),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1359 u92 92),(R Z5386 u36 36),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2332 45),Z6988,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7848 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4986,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5631,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),(R Z7257 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1965,(R (R Z5749 u29 29) u93 93),Z1965,Z1965⟩,⟨Z2754,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2754,Z2754⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4298,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5270,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u107 Z2232 107),(R Z6766 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2997 u106 106),(R Z7695 u92 92),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z388 72),Z4636,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1415,Z5435,Z1415,Z1415⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7033 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z614 u92 92),(R (R Z5007 u29 29) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5661 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7301 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3582⟩,⟨⟨Z970,(R (R (R Z5145 u29 29) u78 78) u93 93),Z970,Z970⟩,⟨Z1994,Z5771,Z1994,Z1994⟩,⟨Z2784,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2784,Z2784⟩,Z3831⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4464,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1301 u93 93),Z5312,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2252 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4912 u36 36) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,(R Z5476 u36 36),Z1431,Z1431⟩,⟨(R u49 Z2505 49),(R Z7137 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5026 u36 36),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),(R (R (R Z5708 u29 29) u36 36) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,(R (R Z7322 u16 16) u92 92),Z2666,Z2666⟩,Z3671⟩,⟨⟨Z1009,(R (R Z5164 u36 36) u78 78),Z1009,Z1009⟩,⟨Z2047,(R Z5798 u36 36),Z2047,Z2047⟩,⟨(R Z2836 u87 87),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31802 ok31802)
