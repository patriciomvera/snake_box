import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 1279038238836817932) (lf 7600869285471334072336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8560262138234951729288) (lf 7600959370658021179432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 720654015100207116) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 113259898847256) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395977) (lf 9371846808334429126708) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 801730904363253796) (lf 7852679219) (lf 7852679219))) (node (node (lf 9961593089371192508422) (lf 11544059948) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11289920815357093109794) (lf 927840484519739420) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 9076798002143725928598) (lf 9298086856935755857978) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1711436586065690716) (lf 1098979475557613610) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 83418980840614172431630340) (lf 138551552344128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738356244511) (lf 9371756724247253647390) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 127557510103144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473689))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843104910) (lf 9371783738148436525072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928820162573) (lf 7379535393577343860780) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 8707601870102859120652) (lf 1925227) (lf 1925227))) (node (node (lf 6198790635083801870468) (lf 1144021517400522768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380184383522) (lf 954846689523925016) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 123709085556937) (lf 13690830912) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300565) (lf 936842191719497770) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7600770206283894702214) (lf 1135014320561684532) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1387172460461588500) (lf 918836583665713180) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272217) (lf 1008922871206674496) (lf 15101272217) (lf 15101272217)) (node (lf 14093884494345342271550) (lf 1099008063799459948) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1237015) (lf 123158389522528) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 9371783745845017919518) (lf 614467) (lf 614467)) (node (lf 876611) (lf 1098994318964588586) (lf 876611) (lf 876611)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 10200776728) (lf 417827) (lf 417827)) (node (lf 8707854109071898132676) (lf 927836089292013612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 8707800028486463782924) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 107212987154460) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 810734797835190300) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632900) (lf 123158993305676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147507) (lf 1044939577892864062) (lf 8121147507) (lf 8121147507))) (node (node (lf 114909770817679) (lf 14228414548) (lf 114909770817679) (lf 114909770817679)) (node (lf 16443154581) (lf 1135017065582231580) (lf 16443154581) (lf 16443154581)) (node (lf 2056403) (lf 950352988990685192) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 1261056275853246472) (lf 810727101253779472) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8412670172896167502018) (lf 927828392710619166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1099008065611399276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436549) (lf 92369177608216) (lf 125906229436549) (lf 125906229436549)) (node (lf 8781650092566125297862) (lf 123157382692916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 1044923084413141012) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 138549404860444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564843) (lf 918826688060915740) (lf 1564843) (lf 1564843)) (node (lf 778263) (lf 17046683768) (lf 778263) (lf 778263)) (node (lf 8389615675) (lf 936849888569327652) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 107214866481210) (lf 12013756563) (lf 12013756563)) (node (lf 12550824091) (lf 139646433427484) (lf 12550824091) (lf 12550824091)) (node (lf 15101305045) (lf 116009215361044) (lf 15101305045) (lf 15101305045)) (lf 3293453)) (node (node (lf 7969822190145161576596) (lf 7600770206279531741200) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729796874249) (lf 123156577386536) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 7674584199774221926408) (lf 15906676933) (lf 15906676933)) (lf 3195205)))) (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 109960827043856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302231115) (lf 810742498980167724) (lf 5302231115) (lf 5302231115)) (node (lf 8121032777) (lf 8707529812508821061644) (lf 8121032777) (lf 8121032777))) (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 138548666662936) (lf 11342766217) (lf 11342766217)) (node (lf 5436448785) (lf 927840487338524724) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 936838893184614436) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 954870334929666092) (lf 9731956871) (lf 9731956871)) (node (lf 102816485367955) (lf 12482723868) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120901717) (lf 954873077803057216) (lf 8120901717) (lf 8120901717)) (node (lf 16980599029) (lf 936849889508851762) (lf 16980599029) (lf 16980599029))) (node (node (lf 117108257235091) (lf 954873085252239432) (lf 117108257235091) (lf 117108257235091)) (node (lf 1432213954964701214) (lf 112160789856286) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101305041) (lf 950352990869733412) (lf 15101305041) (lf 15101305041)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 79172890787856) (lf 123705863954585) (lf 123705863954585)) (node (lf 100344827885064449117683724) (lf 837764096744439852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 8781415867995595816972) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454317793767399558) (lf 13087473688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550774955) (lf 7527172385566955733016) (lf 12550774955) (lf 12550774955)) (node (lf 1008921229322191048) (lf 983104) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 112434676543674628493180980) (lf 1098971778305130538) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44531361898505) (lf 13087752250) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 1144016568389681180) (lf 134702591025331) (lf 134702591025331)) (node (lf 761883) (lf 123153356161088) (lf 761883) (lf 761883)) (node (lf 17114783935) (lf 9003074065242245660740) (lf 17114783935) (lf 17114783935))) (node (node (lf 2080563219) (lf 5829855753602429288464) (lf 2080563219) (lf 2080563219)) (node (lf 1613893) (lf 954849988058808350) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1062965522482430002) (lf 1990885) (lf 1990885)) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 918817891967795224) (lf 1466531) (lf 1466531)) (node (lf 8707854107422429315212) (lf 954857687056285740) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 765699907113009166) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 286748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 900806791724777500) (lf 11611234445) (lf 11611234445)) (node (lf 134704470204565) (lf 116562057658446) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 1062957274937262148) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805715085) (lf 15033172035) (lf 10805715085) (lf 10805715085)) (node (lf 12416614568) (lf 112158239719452) (lf 12416614568) (lf 12416614568)) (node (lf 2056347) (lf 1071972718918615048) (lf 2056347) (lf 2056347)) (lf 3326211)) (node (node (lf 88520954929289) (lf 900799095143366672) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172895966150788) (lf 1144001175227400222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 720654014831771656) (lf 7047258181) (lf 7047258181)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 6862963498122637312024) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781650092016033906830) (lf 7379535397975390371892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 828752501322055700) (lf 17114718439) (lf 17114718439))) (node (node (lf 112709673787525) (lf 810737553727979550) (lf 112709673787525) (lf 112709673787525)) (node (lf 1368207) (lf 11543085084) (lf 1368207) (lf 1368207)) (node (lf 103367511432038938879508502) (lf 927843783054721082) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114833147) (lf 1098979475154960420) (lf 17114833147) (lf 17114833147))) (node (node (lf 29139004465171) (lf 918841538850160698) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227823600260169882) (lf 7379454321087469649950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 950367283447365652) (lf 16980353237) (lf 16980353237)) (lf 3375377)) (node (node (lf 1269787) (lf 7600815242275805528080) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877768) (lf 837761893963087912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 7674647250169005228040) (lf 15369543845) (lf 15369543845)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 123154966773776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15772262603) (lf 109962706092076) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 801728703997820940) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 92918464454789) (lf 10939924496) (lf 92918464454789) (lf 92918464454789)) (node (lf 15637749925) (lf 7527109335172172431384) (lf 15637749925) (lf 15637749925)) (node (lf 6510223377) (lf 112162668904506) (lf 6510223377) (lf 6510223377)) (node (lf 66528306159669) (lf 1098968479770247204) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892722831) (lf 13087703092) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376486105250) (lf 13825064988) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 6510288921) (lf 927853678659469376) (lf 6510288921) (lf 6510288921)) (node (lf 2072813) (lf 936856486981271620) (lf 2072813) (lf 2072813))) (node (node (lf 117110136316053) (lf 1144024269602144328) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325151) (lf 10604183582) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 950352991003951142) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 123156108132504) (lf 7822320286348798918672) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912724082885) (lf 7822320301741961707564) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 936849886958714892) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 107212584779800) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 9371846792941266337816) (lf 1417261) (lf 1417261)) (node (lf 1008921229187940496) (lf 113263120072776) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664330421) (lf 1098976176351641650) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1225023080250851340) (lf 13423108168) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702322573461) (lf 116553870213148) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007643) (lf 8265060189303468556360) (lf 1007643) (lf 1007643)) (node (lf 2081020) (lf 9003074071839315427408) (lf 2081020) (lf 2081020))) (node (node (lf 10268893319) (lf 7379382255796850196496) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 1144001175226941470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 129757338861676) (lf 1990887) (lf 1990887)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 1134990677302804504) (lf 55528894308389) (lf 55528894308389)) (node (lf 100948774286038799349235726) (lf 1135001672419835948) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 1071944681774759950) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 24740957888523) (lf 13086752796) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906218149) (lf 86869471903772) (lf 15906218149) (lf 15906218149)) (node (lf 9002984002601856041108) (lf 123159530176596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264583272) (lf 1062977066146562152) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14027071633) (lf 983107) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 1008919572671741980) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 950357387305697292) (lf 8389402717) (lf 8389402717)) (lf 3178761)) (node (node (lf 101715094446217) (lf 1134986279256293392) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503794375) (lf 810740296198815784) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 8707529810309797806088) (lf 7852564549) (lf 7852564549)) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 3391869) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 98966247473176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465229) (lf 918833285130879028) (lf 5436465229) (lf 5436465229)) (node (lf 7449976913) (lf 936849887495585812) (lf 7449976913) (lf 7449976913))) (node (node (lf 7527046280383705464964) (lf 107212987432990) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1958031) (lf 954857684640038940) (lf 1958031) (lf 1958031)) (node (lf 1777815) (lf 7527172404258653405242) (lf 1777815) (lf 1777815)) (node (lf 17114816699) (lf 828755801064947750) (lf 17114816699) (lf 17114816699))) (node (node (lf 29139004497941) (lf 109955995140131) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980025517) (lf 9297933719155262193694) (lf 16980025517) (lf 16980025517)) (node (lf 1040479) (lf 116009618112550) (lf 1040479) (lf 1040479)) (lf 3490065)) (node (node (lf 3959676955) (lf 6862963493724590800912) (lf 3959676955) (lf 3959676955)) (node (lf 114912455614601) (lf 918826688061112360) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 1098979473275912200) (lf 7047274535) (lf 7047274535)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 837748699823554576) (lf 88521357615247) (lf 88521357615247)) (node (lf 1679437) (lf 123156845821996) (lf 1679437) (lf 1679437)) (node (lf 128108541542568) (lf 1044923083876270092) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 92919001391241) (lf 107212047908880) (lf 92919001391241) (lf 92919001391241)) (node (lf 15637749897) (lf 9371783742546483036184) (lf 15637749897) (lf 15637749897)) (node (lf 114912858316945) (lf 12483231802) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727597867061) (lf 1062940782262845478) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671480967) (lf 900827139937992756) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 16912449564) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272277) (lf 1144026463994478656) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 1062963873617641552) (lf 2089087) (lf 2089087))) (node (node (lf 954862087250813074) (lf 1008922877850550356) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 21475369022) (lf 7379535385880762466334) (lf 21475369022) (lf 21475369022)) (node (lf 827459) (lf 950373881993625642) (lf 827459) (lf 827459)) (lf 3473695))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 1008885489422041104) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 7822338316140471222316) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 1098979473544347660) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403029131) (lf 107212585238552) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 9371873814539030609944) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 138551887888456) (lf 1990867) (lf 1990867)) (node (lf 1135041812513849524) (lf 127555698163816) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88520417992841) (lf 13691805772) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716973625493) (lf 918844280247222300) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 8265069198701746569292) (lf 2056413) (lf 2056413)) (lf 2064608)) (node (node (lf 1261021641035644936) (lf 9371630615761105649680) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 125908377215173) (lf 900806794946347038) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 1062965523690389572) (lf 1925315) (lf 1925315)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 711652308303462424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967751) (lf 109963242962996) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930401964) (lf 738678309751390228) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 42333143965709) (lf 116561319460892) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 11274616860) (lf 11611185293) (lf 11611185293)) (node (lf 729111) (lf 15033368672) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 828753601907441700) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 116556286296092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820701) (lf 1062926485121818636) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 119307817394313) (lf 86871082516496) (lf 119307817394313) (lf 119307817394313)) (node (lf 1646665) (lf 11274813480) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 936836692550746120) (lf 16443580645) (lf 16443580645)) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 102264782405656) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523123217) (lf 1135006070465888308) (lf 44535523123217) (lf 44535523123217)) (node (lf 202317522370640) (lf 8560226080294565445652) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1171471) (lf 954849988058832926) (lf 1171471) (lf 1171471)) (node (lf 1384593) (lf 12080021532) (lf 1384593) (lf 1384593)) (node (lf 1826967) (lf 7600977394952135344186) (lf 1826967) (lf 1826967)) (node (lf 68727732084845) (lf 882806693443436586) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29139004465157) (lf 112161125400640) (lf 29139004465157) (lf 29139004465157)) (node (lf 16912957612) (lf 810734798640676894) (lf 16912957612) (lf 16912957612)) (node (lf 2089183) (lf 14966784160) (lf 2089183) (lf 2089183)) (lf 3293461)) (node (node (lf 12550627475) (lf 98965710602256) (lf 12550627475) (lf 12550627475)) (node (lf 128106595131529) (lf 92367030321192) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 8707800026287440527368) (lf 15638257863) (lf 15638257863)) (lf 3375437))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 9371756716550672252944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262142083443769480) (lf 7822320299542938452008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032807) (lf 828740406157099020) (lf 8121032807) (lf 8121032807))) (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 116558433779736) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448841) (lf 918833288083767348) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 101166076919844) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365067) (lf 13087637548) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920812058490978322) (lf 954862082686615580) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777753) (lf 9371873833230728282170) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037532) (lf 8707800044979138199594) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 83418980840616371454885892) (lf 139648916504640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 69823350956091) (lf 102265185058846) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348696) (lf 129756533358700) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490073))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843072142) (lf 900799095143661584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551661581) (lf 7527109346167288709164) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8781388846397831544844) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379382255801213173892) (lf 107212584484888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736873683535806474) (lf 83570937298968) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724066449) (lf 13825065024) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 1044928582776586282) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 1144021519816441908) (lf 1187857) (lf 1187857)) (node (lf 12416622771) (lf 927843783054671900) (lf 12416622771) (lf 12416622771)) (node (lf 14564270233) (lf 116556286296128) (lf 14564270233) (lf 14564270233)) (node (lf 115457101795695841518534718) (lf 8560226106682844512324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1677910035) (lf 1144037463741677664) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 900806791725056030) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 116010826219570) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 837753097467166744) (lf 1351843) (lf 1351843)) (node (lf 8117504253868195217548) (lf 9298086849239174463532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 8781713105571002810380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 92369915805724) (lf 13624270987) (lf 13624270987)) (node (lf 15906218155) (lf 10603446300) (lf 15906218155) (lf 15906218155)) (node (lf 102762089264516544363790356) (lf 13691191372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 1098982773421408318) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940559) (lf 14227767363) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 1144024264971190300) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 116010825875464) (lf 1728667) (lf 1728667)) (lf 3252619)) (node (node (lf 88520954929301) (lf 9663905808) (lf 88520954929301) (lf 88520954929301)) (node (lf 7822338331541218279556) (lf 954849990474891294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 720652915320127496) (lf 1876069) (lf 1876069)) (lf 3195187))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 756688304577249304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8191291231262545068174) (lf 12080578612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 1062937482922655764) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 138551552344092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400975) (lf 927833887449874460) (lf 1400975) (lf 1400975)) (node (lf 974919) (lf 139654889193596) (lf 974919) (lf 974919)) (node (lf 8523833459) (lf 1044936279626416164) (lf 8523833459) (lf 8523833459))) (node (node (lf 7748434236364146507923) (lf 900822190994817082) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845856947) (lf 92369580261406) (lf 16845856947) (lf 16845856947)) (node (lf 15101305037) (lf 950349691261059092) (lf 15101305037) (lf 15101305037)) (lf 3326221)) (node (node (lf 7969822186296669536392) (lf 92368640737296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99135754527527676485877828) (lf 11275272232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 7674593206973476683784) (lf 15906676901) (lf 15906676901)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 112159850332176) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7181295691) (lf 9371756731943835041836) (lf 7181295691) (lf 7181295691)) (node (lf 8121032745) (lf 738678309214519308) (lf 8121032745) (lf 8121032745))) (node (node (lf 110511187370119) (lf 1335363) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637749927) (lf 139648178307096) (lf 15637749927) (lf 15637749927)) (node (lf 6510223433) (lf 9371873829932193398836) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 1044925284241702948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113809185431687) (lf 94566053412899) (lf 113809185431687) (lf 113809185431687)) (node (lf 133603213615283) (lf 524316) (lf 133603213615283) (lf 133603213615283)) (node (lf 5973385241) (lf 109959216431168) (lf 5973385241) (lf 5973385241)) (node (lf 16980599021) (lf 1062950679075455026) (lf 16980599021) (lf 16980599021))) (node (node (lf 117110136283283) (lf 1008916280780783688) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325087) (lf 113260301500446) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 116010826104868) (lf 15101304993) (lf 15101304993)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 123705863954577) (lf 1134986279256588304) (lf 123705863954577) (lf 123705863954577)) (node (lf 100344827939109294114947084) (lf 9371783753541599313964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 828760197366693900) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399556) (lf 83567178965016) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 7600959361861928157208) (lf 102815948431499) (lf 102815948431499)) (node (lf 941365585509941392) (lf 16912449600) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664576213) (lf 101167016443954) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361882121) (lf 1335360) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170917) (lf 109955995140124) (lf 12148170917) (lf 12148170917)) (node (lf 1007699) (lf 138546787582016) (lf 1007699) (lf 1007699)) (node (lf 17114718399) (lf 8707908152260916215888) (lf 17114718399) (lf 17114718399))) (node (node (lf 2080563207) (lf 83572547584016) (lf 2080563207) (lf 2080563207)) (node (lf 46734412161093) (lf 1008893184392560670) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 116011631575108) (lf 1876163) (lf 1876163)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 927825091356753944) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 9371900847131911159852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 101165808336910) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 1335324) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 918821190502694940) (lf 15906218155) (lf 15906218155)) (node (lf 9003002018649834406084) (lf 123159127523406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 1044949473497514064) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940557) (lf 15033983072) (lf 14026940557) (lf 14026940557)) (node (lf 12416614552) (lf 1135019264605519900) (lf 12416614552) (lf 12416614552)) (node (lf 9224371956932425629850) (lf 950340894631034892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935)) (node (node (lf 101715631349911) (lf 927820693310242832) (lf 101715631349911) (lf 101715631349911)) (node (lf 1630279) (lf 94569274638376) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 7674485120582419595272) (lf 7047258149) (lf 7047258149)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 8264916047727113371672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 7600896326860307644468) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 828755799856988180) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552868493) (lf 10940039198) (lf 112711552868493) (lf 112711552868493)) (node (lf 1958055) (lf 837764092583575580) (lf 1958055) (lf 1958055)) (node (lf 1777875) (lf 102262634971194) (lf 1777875) (lf 1777875)) (node (lf 16980598971) (lf 8560226089090658467876) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190509587) (lf 927843788759089210) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550840493) (lf 756691606870229022) (lf 12550840493) (lf 12550840493)) (node (lf 16980353229) (lf 1062965520469164052) (lf 16980353229) (lf 16980353229)) (lf 3408145)) (node (node (lf 2080612379) (lf 7822176171160722800656) (lf 2080612379) (lf 2080612379)) (node (lf 99135754527527676485861384) (lf 7379535391378320605224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 8707664918298619166728) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375433)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 9664659472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13758980235) (lf 112161729380396) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 101165808320524) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110510650499205) (lf 9664225296) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 7600896311467144855576) (lf 128104447385737) (lf 128104447385737)) (node (lf 101553310987325458780586000) (lf 113262180548666) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68727329415253) (lf 765703206855852070) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671480971) (lf 98960341893155) (lf 10671480971) (lf 10671480971)) (node (lf 1089970077883973778) (lf 14227767324) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120901705) (lf 1008918473160097856) (lf 8120901705) (lf 8120901705)) (node (lf 2072797) (lf 1062957276547874884) (lf 2072797) (lf 2072797))) (node (node (lf 117110136283269) (lf 1135019269370642508) (lf 117110136283269) (lf 117110136283269)) (node (lf 21475369022) (lf 138549069316126) (lf 21475369022) (lf 21475369022)) (node (lf 843877) (lf 950357389318963242) (lf 843877) (lf 843877)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 123156108132496) (lf 8265042144118633463824) (lf 123156108132496) (lf 123156108132496)) (node (lf 112713566560397) (lf 8265042159511796252716) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1044936278015803404) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 900827138058944536) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 7600977376260437671960) (lf 24741897609229) (lf 24741897609229)) (node (lf 696403) (lf 116561655005256) (lf 696403) (lf 696403)) (node (lf 134705544077493) (lf 104465953980478) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1225023080250851336) (lf 13422362691) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12416622757) (lf 8053587996) (lf 12416622757) (lf 12416622757)) (node (lf 104576584825608356753915930) (lf 7822347338732888768584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17047716064)) (node (node (lf 10671546515) (lf 7526956208386795044880) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 7527172388865490616350) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 134154580066420) (lf 1892547) (lf 1892547)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 55528088969221) (lf 1143997876691763224) (lf 55528088969221) (lf 55528088969221)) (node (lf 100949364644900102929465358) (lf 1144008871808794668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 828755799454334990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42333143932939) (lf 109964249595932) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417357) (lf 1134993975837704220) (lf 1417357) (lf 1417357)) (node (lf 9003002017000365523092) (lf 14228062292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583256) (lf 1071984265401319528) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7674566190327676371080) (lf 1597560) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638576115755) (lf 113257751363612) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 116010825908236) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 119307280490633) (lf 1143993478645252112) (lf 119307280490633) (lf 119307280490633)) (node (lf 13490512007) (lf 7527082322370501181480) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 738678308946083848) (lf 7852564517) (lf 7852564517)) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 810731500105793560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523155985) (lf 927840484519837748) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315726417) (lf 1062950677062189076) (lf 7315726417) (lf 7315726417))) (node (node (lf 918828891648401546) (lf 900809546275553310) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583311) (lf 94566053412892) (lf 16040583311) (lf 16040583311)) (node (lf 1728711) (lf 7600959380553625829434) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 936849888703545382) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 109962102112320) (lf 46731190542357) (lf 46731190542357)) (node (lf 12483723436) (lf 9371720695450234617886) (lf 12483723436) (lf 12483723436)) (node (lf 778271) (lf 116009886548010) (lf 778271) (lf 778271)) (lf 3522833)) (node (node (lf 10671579283) (lf 774698308798349328) (lf 10671579283) (lf 10671579283)) (node (lf 128106595147913) (lf 927833887450071080) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 7674701293364533772296) (lf 7449927719) (lf 7449927719)) (lf 3490121)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 7379535378184181071888) (lf 105014166282395) (lf 105014166282395)) (node (lf 59928551710733) (lf 11543707692) (lf 59928551710733) (lf 59928551710733)) (node (lf 1049465172316979368) (lf 1062937482385784844) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110511187435657) (lf 900827137522073616) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 900803493190172696) (lf 128105521160329) (lf 128105521160329)) (node (lf 123709085573321) (lf 138550948364346) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306045013) (lf 801734202898137130) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 113810124955783) (lf 954870335466537012) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 17046683676) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 113257751363648) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 1098992670636671056) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7822230218758660702340) (lf 116561319755860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 21475369022) (lf 7527109338470707314718) (lf 21475369022) (lf 21475369022)) (node (lf 876647) (lf 1044951123436044330) (lf 876647) (lf 876647)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 1143993478646005776) (lf 303139) (lf 303139)) (node (lf 121509793800333) (lf 918828890037256236) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 7674728317161321299980) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 1135014318682636312) (lf 11476770955) (lf 11476770955)) (node (lf 1351139264859242508) (lf 1134990677303558168) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1728659) (lf 139651399532616) (lf 1728659) (lf 1728659)) (node (lf 1103514964915290292) (lf 129754721419372) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9731956873) (lf 13825761358) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025301) (lf 927851479636181020) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 9371900864724097204300) (lf 1810587) (lf 1810587)) (lf 3162371)) (node (node (lf 10330573011789929414664) (lf 711647907975233552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111478853765) (lf 9371846796239801221150) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1098994320709419076) (lf 1925283) (lf 1925283)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 7379409281792660979736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405666967695) (lf 112162266251316) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413527748780) (lf 765699907515662356) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 42334217707533) (lf 123158389325852) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 837761893560287260) (lf 130303739076749) (lf 130303739076749)) (node (lf 680007) (lf 138553498501216) (lf 680007) (lf 680007)) (node (lf 8523849851) (lf 828755800930730020) (lf 8523849851) (lf 8523849851))) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (node (lf 12819325107) (lf 1135023662652096540) (lf 12819325107) (lf 12819325107)) (node (lf 8389369933) (lf 1062965519932293132) (lf 8389369933) (lf 8389369933)) (lf 3178765)) (node (node (lf 119309428072601) (lf 6862900443329807499280) (lf 119309428072601) (lf 119309428072601)) (node (lf 57729796874309) (lf 112161460944936) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1044923083607834632) (lf 15638241477) (lf 15638241477)) (lf 3522881))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 10201071640) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 1144013269854847028) (lf 6510223439) (lf 6510223439)) (node (lf 202317522337872) (lf 8707800032884510294036) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 43432789811215) (lf 954870333990141982) (lf 43432789811215) (lf 43432789811215)) (node (lf 11611218065) (lf 837768490630152220) (lf 11611218065) (lf 11611218065)) (node (lf 2023623) (lf 918836586618650682) (lf 2023623) (lf 2023623)) (node (lf 14020088513050675347548) (lf 936849888971980842) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46731190509573) (lf 113260637044800) (lf 46731190509573) (lf 46731190509573)) (node (lf 138550948823212) (lf 7379508364282998194206) (lf 138550948823212) (lf 138550948823212)) (node (lf 1826975) (lf 116011631378500) (lf 1826975) (lf 1826975)) (lf 3375385)) (node (node (lf 12550627467) (lf 6862999522521609830416) (lf 12550627467) (lf 12550627467)) (node (lf 8560262142083443769540) (lf 1134999473396121640) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 8781587002582412951560) (lf 15638257831) (lf 15638257831)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 1279072873654468628) (lf 102264245534736) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8560262142083443753096) (lf 9371846801737359360040) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032805) (lf 720657313635139596) (lf 8121032805) (lf 8121032805))) (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766245) (lf 123155503644696) (lf 11342766245) (lf 11342766245)) (node (lf 6510223437) (lf 9371864822732938641460) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 855774099891798052) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 927836086473162787) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 98964099989532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288981) (lf 918844280247222336) (lf 6510288981) (lf 6510288981)) (node (lf 16980599029) (lf 8781713122063677227050) (lf 16980599029) (lf 16980599029))) (node (node (lf 83418980840616371656237060) (lf 139651063988288) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823350956063) (lf 10603724830) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 129757338665068) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522841))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 8191210140077751713934) (lf 918813493921579024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100344827939109294114947140) (lf 7822257251347178405932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 828753600296828940) (lf 7315742795) (lf 7315742795))) (node (node (lf 7379454313395251101828) (lf 878296495538143256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90068884532266470469812234) (lf 1134990677303099416) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123709085556881) (lf 14227767360) (lf 123709085556881) (lf 123709085556881)) (node (lf 64328208916533) (lf 1062942981286101034) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 9346855575561) (lf 12482723875) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 954865381221548060) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 1135023662652096576) (lf 761931) (lf 761931)) (node (lf 17114816759) (lf 8707800059272789360708) (lf 17114816759) (lf 17114816759))) (node (node (lf 2080579607) (lf 138551552344184) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 918821190502973470) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 122607895986226) (lf 1892581) (lf 1892581)) (lf 3260709))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 83567178907672) (lf 1368227) (lf 1368227)) (node (lf 8707800064226900869260) (lf 9371873825534146887724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824868412175078228012) (lf 9003074034455920082956) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476885643) (lf 107213926793244) (lf 11476885643) (lf 11476885643)) (node (lf 11611234469) (lf 837756396002066460) (lf 11611234469) (lf 11611234469)) (node (lf 102762974726248130400632852) (lf 138552156323916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 936856485370658884) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 14228676692) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 927853678659469340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 950373879711924232) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 84122774184073) (lf 837748699420655632) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412634141899923931268) (lf 9298113863140357341214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 828739306377019400) (lf 7315726437) (lf 7315726437)) (lf 3227955))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 7822176175558769311768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8781650092566125297806) (lf 138550545711156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 1071944682177413140) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017453136196747268) (lf 139648916504604) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1958059) (lf 954855485616750620) (lf 1958059) (lf 1958059)) (node (lf 581655) (lf 900822184887844922) (lf 581655) (lf 581655)) (node (lf 8523833451) (lf 1062950678135930916) (lf 8523833451) (lf 8523833451))) (node (node (lf 1220629) (lf 900827140340645946) (lf 1220629) (lf 1220629)) (node (lf 12550758555) (lf 6862945487022662680606) (lf 12550758555) (lf 12550758555)) (node (lf 16980386013) (lf 950352989795991572) (lf 16980386013) (lf 16980386013)) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 6862945479326081286160) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 99135164195684672269221896) (lf 138549740404776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 828755799051681800) (lf 16443547845) (lf 16443547845)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 113259361976336) (lf 1302559) (lf 1302559)) (node (lf 99740291179273090748661770) (lf 102266124582956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047028777) (lf 747685508469276684) (lf 7047028777) (lf 7047028777))) (node (node (lf 110512261111943) (lf 107212047613968) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524453) (lf 837753097870065688) (lf 12416524453) (lf 12416524453)) (node (lf 53331750363153) (lf 12482773050) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 1062939682751217700) (lf 2007157) (lf 2007157))) (node (node (lf 10671497359) (lf 1144008874291871788) (lf 10671497359) (lf 10671497359)) (node (lf 133603213598867) (lf 13422362652) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288969) (lf 1135017065582231616) (lf 6510288969) (lf 6510288969)) (node (lf 16980549869) (lf 1098979476094484530) (lf 16980549869) (lf 16980549869))) (node (node (lf 99516071190661) (lf 109964249989192) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325179) (lf 116558836432926) (lf 17114325179) (lf 17114325179)) (node (lf 15101272225) (lf 122607895871524) (lf 15101272225) (lf 15101272225)) (lf 3473693))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 1143993478645547024) (lf 123705863905425) (lf 123705863905425)) (node (lf 100344827939107644646129676) (lf 7527172396562072010796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 8707664920497642422284) (lf 16846282987) (lf 16846282987))) (node (node (lf 1138699) (lf 89620398735384) (lf 1138699) (lf 1138699)) (node (lf 15772115115) (lf 7822320290746845429784) (lf 15772115115) (lf 15772115115)) (node (lf 1008921229322190992) (lf 17046683712) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 134706483601589) (lf 1044932980823097394) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1224988445433233416) (lf 1597504) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170901) (lf 112155286831132) (lf 12148170901) (lf 12148170901)) (node (lf 1007691) (lf 7600977402648716738632) (lf 1007691) (lf 1007691)) (node (lf 9408965512754617893054) (lf 8781695128555888640080) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268893331) (lf 6862873421732043227152) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 86869472182302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 127557510299752) (lf 1876131) (lf 1876131)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 29140078370853) (lf 954846689523630104) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 1008900882584829996) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 936836692953399310) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15944059559947) (lf 1597468) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417381) (lf 927828389891653660) (lf 1417381) (lf 1417381)) (node (lf 8117540287063797563540) (lf 13825409102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654554599654) (lf 1062963872007028816) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10805715081) (lf 983075) (lf 10805715081) (lf 10805715081)) (node (lf 12416516248) (lf 1144026463994478620) (lf 12416516248) (lf 12416516248)) (node (lf 6510321749) (lf 116009215295500) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 88520954912905) (lf 1008885487810871312) (lf 88520954912905) (lf 88520954912905)) (node (lf 5302198343) (lf 774711502937882664) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 828743704423596040) (lf 7315693637) (lf 7315693637)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 774702706844860440) (lf 1368103) (lf 1368103)) (node (lf 44535523156041) (lf 837768494790950964) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 828760197903564820) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 774698310208405636) (lf 13087522846) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564815) (lf 918828887084204060) (lf 1564815) (lf 1564815)) (node (lf 1777863) (lf 1135009369000771642) (lf 1777863) (lf 1777863)) (node (lf 17114816755) (lf 8707800041680603316260) (lf 17114816755) (lf 17114816755))) (node (node (lf 46732801122323) (lf 1008913531397734458) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980074677) (lf 94568603549726) (lf 16980074677) (lf 16980074677)) (node (lf 794719) (lf 116009483894820) (lf 794719) (lf 794719)) (lf 3440913)) (node (node (lf 1946378259) (lf 8264898028930557345808) (lf 1946378259) (lf 1946378259)) (node (lf 114912455614661) (lf 7600896320263237877800) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 936849886690279432) (lf 1892455) (lf 1892455)) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777367054) (lf 138548129792016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893197963) (lf 113261241024556) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 882793497290637324) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92919001325701) (lf 13087408144) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524425) (lf 7822257240352062128152) (lf 12416524425) (lf 12416524425)) (node (lf 114912858317001) (lf 116560715481146) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727597867109) (lf 801732003874881574) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 113810124955787) (lf 98966985769012) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061900174174208146) (lf 15033171996) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973286937) (lf 112158239719488) (lf 5973286937) (lf 5973286937)) (node (lf 16980549869) (lf 1098986073566904388) (lf 16980549869) (lf 16980549869))) (node (node (lf 810731505810817156) (lf 1144026468625399884) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 21475369022) (lf 139648580960286) (lf 21475369022) (lf 21475369022)) (node (lf 876645) (lf 116010826154026) (lf 876645) (lf 876645)) (lf 3408159))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 9371846788543219826704) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 130305886871693) (lf 900814491527741484) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 1062950676525318156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 954870333587488792) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 9298077831044803428376) (lf 59926403964965) (lf 59926403964965)) (node (lf 1745107) (lf 123158724870216) (lf 1745107) (lf 1745107)) (node (lf 1135041812513980628) (lf 107764488863812) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1225023080250834952) (lf 13423370312) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12416622741) (lf 138546787123228) (lf 12416622741) (lf 12416622741)) (node (lf 1810643) (lf 8265069196502723313736) (lf 1810643) (lf 1810643)) (lf 17047716064)) (node (node (lf 10671546503) (lf 7600743184681767469072) (lf 10671546503) (lf 10671546503)) (node (lf 125907840344261) (lf 7600959365160463040542) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 134155385372788) (lf 1892515) (lf 1892515)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 6641539518842936737816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929432590) (lf 102266661453876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598604) (lf 8560226076996030562318) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 15944059559941) (lf 113260637044764) (lf 15944059559941) (lf 15944059559941)) (node (lf 1941677) (lf 1144001175226662940) (lf 1941677) (lf 1941677)) (node (lf 729159) (lf 138552693194836) (lf 729159) (lf 729159)) (node (lf 1693419988264484952) (lf 1099005863165591656) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 1144027563506122780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 950367282910494732) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 119309428007061) (lf 6346391609265000529936) (lf 119309428007061) (lf 119309428007061)) (node (lf 13893165191) (lf 7822230227550390878248) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 765699906710355976) (lf 6778560549) (lf 6778560549)) (lf 3440961))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 1324114368157466630) (lf 810731503863889944) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 53331750412361) (lf 954862082686713908) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385143260479568) (lf 1098979474081218580) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 918828891447050372) (lf 918823944785068062) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417385) (lf 1135001672419213340) (lf 1417385) (lf 1417385)) (node (lf 2023635) (lf 9298059835337991585850) (lf 2023635) (lf 2023635)) (node (lf 16846250171) (lf 1062950678270148646) (lf 16846250171) (lf 16846250171))) (node (node (lf 46730922074117) (lf 109955995164736) (lf 46730922074117) (lf 46730922074117)) (node (lf 138550948823212) (lf 98966650126366) (lf 138550948823212) (lf 138550948823212)) (node (lf 1843423) (lf 122606956314666) (lf 1843423) (lf 1843423)) (lf 3178773)) (node (node (lf 10671579275) (lf 9297933711458680799248) (lf 10671579275) (lf 10671579275)) (node (lf 128107132035269) (lf 954855485616947240) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 7674728314962298044424) (lf 16040927463) (lf 16040927463)) (lf 3539273)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 8191075032088930599054) (lf 7527109330774125920272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 59928820162629) (lf 138550008840236) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541313192) (lf 1098966279404814348) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 110512261177481) (lf 1135014318145765392) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 918817891968090136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858284177) (lf 139650460008506) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306044981) (lf 101166479573034) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892706439) (lf 1008913530995081268) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 102258876825628) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368537) (lf 1135020364117164096) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902398014) (lf 1062977067757174888) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954862087049461892) (lf 1135023667417153620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2621505) (lf 7600896314765679738910) (lf 2621505) (lf 2621505)) (node (lf 942183) (lf 1062965521945559082) (lf 942183) (lf 942183)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 711652306021744664) (lf 319523) (lf 319523)) (node (lf 130305886822541) (lf 9298077842039919706156) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 8707745985290935238668) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 1144003925751349272) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 756691601501437980) (lf 11611234469) (lf 11611234469)) (node (lf 1744981) (lf 113263388508236) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 134152767930484) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 114908697059465) (lf 13826023502) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148056213) (lf 954873077803057180) (lf 12148056213) (lf 12148056213)) (node (lf 1827027) (lf 1144027563506466894) (lf 1827027) (lf 1827027)) (lf 3187075)) (node (node (lf 1261056275853262868) (lf 756683904920027152) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125908377247941) (lf 8265060166213724373022) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1062965524495695952) (lf 1990851) (lf 1990851)) (lf 3260715))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 711652312061558808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405532717199) (lf 113261777895476) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 801728704534691860) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888517) (lf 10939727900) (lf 24740957888517) (lf 24740957888517)) (node (lf 15906218125) (lf 92363272028188) (lf 15906218125) (lf 15906218125)) (node (lf 974931) (lf 139653010145376) (lf 974931) (lf 974931)) (node (lf 8389615731) (lf 8781415881189735350308) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 12819325099) (lf 1144030862041055260) (lf 12819325099) (lf 12819325099)) (node (lf 6241755165) (lf 1098994316951322636) (lf 6241755165) (lf 6241755165)) (lf 3195149)) (node (node (lf 6789122479188201341064) (lf 711647910256951312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 44535120437257) (lf 113260972589096) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1062937482117349384) (lf 15638241445) (lf 15638241445)) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412305) (lf 7527172400960118521908) (lf 53331750412305) (lf 53331750412305)) (node (lf 202317388120144) (lf 747687708834709540) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 43432789794827) (lf 1144021518340046878) (lf 43432789794827) (lf 43432789794827)) (node (lf 11544101008) (lf 98960341893148) (lf 11544101008) (lf 11544101008)) (node (lf 1630359) (lf 9298077849736501100602) (lf 1630359) (lf 1630359)) (node (lf 1711436586065756268) (lf 1044936280029069354) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 46732801187861) (lf 123158389325888) (lf 46732801187861) (lf 46732801187861)) (node (lf 16912908460) (lf 7600869293167915466782) (lf 16912908460) (lf 16912908460)) (node (lf 1843297) (lf 116012436684880) (lf 1843297) (lf 1843297)) (lf 3408153)) (node (node (lf 837756402512576650) (lf 810727102059282448) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7969930299079227113608) (lf 1144006672785080360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 9002947931467330224136) (lf 16040911047) (lf 16040911047)) (lf 3440973))))) (node (node (node (node (node (lf 548869) (lf 3440975) (lf 548869) (lf 548869)) (node (lf 1279072873654468620) (lf 9664200720) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663051) (lf 98967589650476) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 828743704692031500) (lf 7047258185) (lf 7047258185))) (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416524455) (lf 10201530392) (lf 12416524455) (lf 12416524455)) (node (lf 53331750395921) (lf 8265069185507607035956) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 882795697656070180) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365063) (lf 927836086473351212) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920815357025861650) (lf 1144013269854748700) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973385289) (lf 927851479636181056) (lf 5973385289) (lf 5973385289)) (node (lf 2072827) (lf 882806693980307506) (lf 2072827) (lf 2072827))) (node (node (lf 99516071190675) (lf 918844288233209928) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823216705567) (lf 109961766567966) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457315920) (lf 130856044986478) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 88521357598865) (lf 927820693310537744) (lf 88521357598865) (lf 88521357598865)) (node (lf 100344237589254090412032012) (lf 8264979109117012951084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 828755799320117260) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793297612932) (lf 10939990040) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736881380117200906) (lf 1143997876692058136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085524113) (lf 15033172032) (lf 123709085524113) (lf 123709085524113)) (node (lf 112434676557187077582389300) (lf 1071950180540858410) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44531361898509) (lf 12483584058) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740181) (lf 102262634922012) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007709) (lf 1144030862041055296) (lf 1007709) (lf 1007709)) (node (lf 17114783983) (lf 8707908145663846449220) (lf 17114783983) (lf 17114783983))) (node (node (lf 1677910023) (lf 684626310076760080) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 927828389891932190) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 950367285460631602) (lf 1925349) (lf 1925349)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 900803493189877784) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132620) (lf 8265096202707324796972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 738678309348737038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 98959536447516) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 86865713807388) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 139651667968076) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 1044942876427747396) (lf 8523800679) (lf 8523800679))) (node (node (lf 114908697043081) (lf 15033172003) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973658265) (lf 1008918473160097820) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 1004417075240370184) (lf 1663131) (lf 1663131)) (lf 3318163)) (node (node (lf 101715094462613) (lf 79169132396560) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412670170696942895236) (lf 1134993975838441502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 7674476113383164837896) (lf 7852597349) (lf 7852597349)) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 94568200896536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092566125265038) (lf 139650057355316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 1098966279941685268) (lf 17114718443) (lf 17114718443))) (node (node (lf 112709673787531) (lf 139651063988252) (lf 112709673787531) (lf 112709673787531)) (node (lf 1564839) (lf 1144006672784883740) (lf 1564839) (lf 1564839)) (node (lf 974871) (lf 918836583665762362) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 1071957877390688292) (lf 8523833403) (lf 8523833403))) (node (node (lf 15944596496403) (lf 918836589504331834) (lf 15944596496403) (lf 15944596496403)) (node (lf 16845856939) (lf 756691603112132638) (lf 16845856939) (lf 16845856939)) (node (lf 14832804045) (lf 116010825973780) (lf 14832804045) (lf 14832804045)) (lf 3326223)) (node (node (lf 7969822190145161560200) (lf 756683906530738192) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 99135754527523827993837576) (lf 139649252048936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 7674611221371986198536) (lf 16443547813) (lf 16443547813)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 116557896908816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893214411) (lf 11543248940) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 765699906978791436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 84122371432581) (lf 756694357259911184) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342749833) (lf 7379535382582227583000) (lf 11342749833) (lf 11342749833)) (node (lf 5436416017) (lf 109963645616186) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867123) (lf 1071946882005975076) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113810124972175) (lf 1144021519279570988) (lf 113810124972175) (lf 113810124972175)) (node (lf 837768498751226002) (lf 13690830876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120967257) (lf 1144024264971190336) (lf 8120967257) (lf 8120967257)) (node (lf 2072821) (lf 8707746006181656166450) (lf 2072821) (lf 2072821))) (node (node (lf 117108257235077) (lf 1135017070347386952) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551866527) (lf 123155906297886) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101206689) (lf 1071972720797663268) (lf 15101206689) (lf 15101206689)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 88521290481808) (lf 7527172381168909221904) (lf 88521290481808) (lf 88521290481808)) (node (lf 100344827939109294114897932) (lf 7600959372857044434988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 882806691430170636) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 83567380529176) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 9298059816646293913624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1008921229322158224) (lf 112163608428616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104664461525) (lf 1062947379332612146) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035389073414974177288) (lf 13422362659) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443154611) (lf 113254932676636) (lf 16443154611) (lf 16443154611)) (node (lf 614427) (lf 7822338331533634011208) (lf 614427) (lf 614427)) (node (lf 17114833121) (lf 9003056057440805912656) (lf 17114833121) (lf 17114833121))) (node (node (lf 10671562903) (lf 684626312492679184) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 1134993975837982750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 129756533555308) (lf 1925351) (lf 1925351)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 55528357437477) (lf 83570937004056) (lf 55528357437477) (lf 55528357437477)) (node (lf 100949364644900102929465414) (lf 9371954890327439704108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 1044923084010487822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42332338626571) (lf 10939269148) (lf 42332338626571) (lf 42332338626571)) (node (lf 11611185293) (lf 954849988058529820) (lf 11611185293) (lf 11611185293)) (node (lf 9003002018649834406036) (lf 138552290541646) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 1098992669026058320) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14026940553) (lf 1335416) (lf 14026940553) (lf 14026940553)) (node (lf 101716906541208) (lf 954876376337989660) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321741) (lf 950352989259120652) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 101715631349909) (lf 79172890492944) (lf 101715631349909) (lf 101715631349909)) (node (lf 13893181639) (lf 98967321215016) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 7674512142180183867400) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 1324080283297005574) (lf 9371720692151699734552) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 53331750412365) (lf 900818886352961588) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976937) (lf 882806691967041556) (lf 7449976937) (lf 7449976937))) (node (node (lf 918813498284261508) (lf 89620801388574) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1958079) (lf 927836086473162780) (lf 1958079) (lf 1958079)) (node (lf 2023641) (lf 1144016568389730362) (lf 2023641) (lf 2023641)) (node (lf 17114816747) (lf 8781713118765142343716) (lf 17114816747) (lf 17114816747))) (node (node (lf 15944596496389) (lf 102262634922019) (lf 15944596496389) (lf 15944596496389)) (node (lf 16980074669) (lf 774706005379743774) (lf 16980074669) (lf 16980074669)) (node (lf 778319) (lf 122606553661476) (lf 778319) (lf 778319)) (lf 3457297)) (node (node (lf 3959660571) (lf 94567664025616) (lf 3959660571) (lf 3959660571)) (node (lf 110514274869385) (lf 900812289283194920) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1062950676256882696) (lf 7449944167) (lf 7449944167)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 88521357615255) (lf 139647641436176) (lf 88521357615255) (lf 88521357615255)) (node (lf 8634004080183119200394) (lf 116559775957036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 936836692819181580) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 110511187370117) (lf 89619861864464) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637881001) (lf 837753101628162072) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573325) (lf 123157785346106) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727597867093) (lf 101166211137574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 107214463828020) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 983068) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 1135019264605519936) (lf 8120901657) (lf 8120901657)) (node (lf 16980484317) (lf 1044949475108126800) (lf 16980484317) (lf 16980484317))) (node (node (lf 954846693886673028) (lf 1008919579315667022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 21475369022) (lf 837756396404949022) (lf 21475369022) (lf 21475369022)) (node (lf 942181) (lf 950367284923760682) (lf 942181) (lf 942181)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 123156108083344) (lf 9371864802941729341456) (lf 123156108083344) (lf 123156108083344)) (node (lf 130306155323589) (lf 9371846803936382615596) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1071957875780075532) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 1008913529116033048) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 9298086838244058185752) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728707) (lf 13422755912) (lf 1728707) (lf 1728707)) (node (lf 1135041812513980596) (lf 114361558630480) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956877) (lf 13691543628) (lf 9731956877) (lf 9731956877)) (node (lf 16443187381) (lf 139646432968732) (lf 16443187381) (lf 16443187381)) (node (lf 1810635) (lf 9371900862525073948744) (lf 1810635) (lf 1810635)) (lf 2080992)) (node (node (lf 1253401) (lf 7822104113566684741648) (lf 1253401) (lf 1253401)) (node (lf 112713432342661) (lf 7822320294045380313118) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 950373883738456132) (lf 1990891) (lf 1990891)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 86871619387416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100949364644899552838074382) (lf 12080119860) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 9002947934765865107470) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740957921293) (lf 116559171977244) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218125) (lf 810740295393411100) (lf 15906218125) (lf 15906218125)) (node (lf 974937) (lf 139652204838996) (lf 974937) (lf 974937)) (node (lf 1693419988130267224) (lf 1099008062188847212) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957843482) (lf 1008922871206674460) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369941) (lf 950373879980359692) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 101715631349897) (lf 6641539514444890226704) (lf 101715631349897) (lf 101715631349897)) (node (lf 8486430125394151096454) (lf 102265856147496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 101165808287752) (lf 15906709733) (lf 15906709733)) (lf 3473729))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766215) (lf 9371756720948718764056) (lf 11342766215) (lf 11342766215)) (node (lf 5436465225) (lf 98964100087860) (lf 5436465225) (lf 5436465225)) (node (lf 202317522370664) (lf 8707745989688981749780) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 918828891648401540) (lf 954849988058570782) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417361) (lf 1144008871808172060) (lf 1417361) (lf 1417361)) (node (lf 1728663) (lf 9371846811632964010042) (lf 1728663) (lf 1728663)) (node (lf 2072701) (lf 828760199379959850) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 109964249595968) (lf 46732801155093) (lf 46732801155093)) (node (lf 16912957620) (lf 6862999530218191224862) (lf 16912957620) (lf 16912957620)) (node (lf 1827023) (lf 14161477792) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 12550660251) (lf 9371720687753653223440) (lf 12550660251) (lf 12550660251)) (node (lf 114912455598217) (lf 1008898681950699560) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843104918) (lf 7600896307069098344464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388872717) (lf 139649520484396) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108407095464) (lf 828752500785184780) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 110512261243017) (lf 1144003925214478352) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994520700901422022666) (lf 927825091357048856) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085573265) (lf 13422362688) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528305913909) (lf 882798996190953514) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892837519) (lf 107214464286772) (lf 13892837519) (lf 13892837519)) (node (lf 64324987297813) (lf 900822184887795740) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 1144027563506122816) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544365527102) (lf 1099005864776204392) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 954862087250813060) (lf 1144030866671910996) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 565315) (lf 837756400163045406) (lf 565315) (lf 565315)) (node (lf 942187) (lf 1071972721200316458) (lf 942187) (lf 942187)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 810731499300290584) (lf 352291) (lf 352291)) (node (lf 130306960629901) (lf 9371864818334892130348) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 8560226075896518934540) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 1144021517937393688) (lf 10403045515) (lf 10403045515)) (node (lf 1417387) (lf 774706000279355420) (lf 1417387) (lf 1417387)) (node (lf 64327135043605) (lf 116561923440716) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 936853186835775550) (lf 2023543) (lf 2023543))) (node (node (lf 10805715087) (lf 14227767331) (lf 10805715087) (lf 10805715087)) (node (lf 16443154597) (lf 109959216431132) (lf 16443154597) (lf 16443154597)) (node (lf 1728715) (lf 116009215262728) (lf 1728715) (lf 1728715)) (lf 3195139)) (node (node (lf 1261056275853262856) (lf 774698303697944592) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 117111747289221) (lf 918821193455861790) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1098994321514725456) (lf 1990819) (lf 1990819)) (lf 3457325))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 9371657641756916432920) (lf 99517413531813) (lf 99517413531813)) (node (lf 131405532684431) (lf 116560312827956) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735147) (lf 101165808386068) (lf 8523735147) (lf 8523735147))) (node (node (lf 42334217805837) (lf 13087211548) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400999) (lf 900812289282998300) (lf 1400999) (lf 1400999)) (node (lf 679959) (lf 16912449656) (lf 679959) (lf 679959)) (node (lf 8389615723) (lf 828760198977306660) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 102265520652346) (lf 12013723795) (lf 12013723795)) (node (lf 12550824107) (lf 138546787581980) (lf 12550824107) (lf 12550824107)) (node (lf 8389369885) (lf 950352989393338382) (lf 8389369885) (lf 8389369885)) (lf 3244301)) (node (node (lf 7969714099905612644488) (lf 7379409277394614468624) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259970569) (lf 116559507521576) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 828752500516749320) (lf 16443613413) (lf 16443613413)) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 7822320306140008218676) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 765702107344224292) (lf 1990771) (lf 1990771))) (node (node (lf 43432789794823) (lf 918826693899681832) (lf 43432789794823) (lf 43432789794823)) (node (lf 11289668610479358230546) (lf 900818886352863260) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 2023575) (lf 927843785873408058) (lf 2023575) (lf 2023575)) (node (lf 1711436586065756252) (lf 1062950678538584106) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 83417800140907063963435012) (lf 138549404860480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 810734802398773278) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 127554087092307) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424537)) (node (node (lf 15944730714125) (lf 7379508356586416799760) (lf 15944730714125) (lf 15944730714125)) (node (lf 8560226109437932765320) (lf 7527172394363048755240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 9003074032256896827400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p31474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc6f6400384c237842e98dfd0b9e37e42ea8df50002094c2cc823b00a21324317843d1b8e02c417382ed1bc6372c02f8ded00160cec0aa819c800303dc1308de104760b846f382571bf2173c31382b5000221743dd82a30006002412c843f04dd000611d87a30f5e0964000826e84af0b846f382611bc208ec12b835105da0bbc6e58dfb016a18a42f98fa7054d095e0ea8de904c237843f38257062e0c6c6fe871506ed095e1708de704c2378412b82710f3e372c43582f31f511f9e1708de703aa37a41308de104760ac417682ef1b9637ec31485f31eea1eac3d6886b10da1e7c41b87e710b237f42e9868104b6001e00385a290b31c541bc47e783aa37a41308de1062e0c6c1ba87151bf90b2e165871506e9095e1308de10476095412b802b007e00ec01b85cf0ba637d46e78dc71bf237f421e862e8d1303142a543c985de3e941308de104760bb41e440f785ce378a079c0f3001e03da2c9c70f06f90f261e48dca886b179435b41d583aa37b2138c05f047610d413885930b36095c42183c8886b08ec3d587ad10d621b43cf87b904ae16541e4c0b505450ca62b084ce8543166c13a41d5879209846f087e71bf2075415a8f9083ab1f9c6fc82611bc210d41948dfd0ba60f241a8823b03aa371c01b832306be379c31380b1054a0a843dd831f10ba373c3d1825904f63e4a0eac2d3086a0f2412482611bc235146a381d5005600fc01d8df51b9e0c9c79a8689064e0d841be819d0ad21ede2a580bd1f79075621a83291bfa09241308de11a8a351c42c87b7062e0c7c1898dcf0d1201240ce819506fa07542b4854b017a132c7dec43301e91ede1308de1086a0ca46fe85d3079208ec12e8f910f3e21ac3db87e71bf209846f083c906a208ec7c7485986c20f22421c7e30f3d0ca612483290d0a0c4a3f3c32305aa1c441be45c3904a1f9a21fcf9b0f3d10d61e482611bc235146a3801f002205842e182b106be0d8c6f382b3056a371c6fc80f5086a10fc2a545c384c237840ae8dcf00760f2418483510476170c1af8de705420c7c6fe88431bf23e3c3dd885d0f46096413d834890870b54322c71506f90a861308de1047609743cf886b0f6e0a8414f8629016a37ec1788dca879309241308de104760c8c7de8311061e16a42de867f0d0a00440ae8dfd1b9e174c01d831f04ba1e8c3d2885d108e210c42c837306ee0afc16a86f71bce37e43548627097a12fc32283c91be93f0e0ae8fc1809206527dfc4330a953ef61918fbb85620dca7dcc6270c890f2620c83c885830b041574fb787a600a2072c0b101c93ed61cf84bf075d3ece1248f348b870c8c1308de10ba637f434282611bc2170c2e78df90e2a1ada7d1c5df04c23784015803f007600dc6fa8dcf1b8e0e8c2648fa29f5337ec2f986291f513ec628d85009f5f09ec30c4fad80a218ba7d5c1fb03f200a27d4c23f0f561edc138800905451d76436875c9f4f1eec3a18f749f4b18a46fd473b8e76002a38bc73f00151c2e38b870b01793e8e21e83c89f430e7c2e884bf07611f0628d84ce8eeb1dd43c2c86b0f811d3e0df874f0f093e7e354818310b71d1c42d4f939f260d3a7cec3a30791211642388588e7b09043ef873d0f820c0a16cc24300960b64131474b8e9621127cdc86b0f553e6612180530bd209a27cbc5f50c311d0e3a187ae9f2b168c3a5883c9f27073c6ec445f874a01a422f85fd07ad3e461af8de69f1f189c1504f8d8e1e1ada130c2cd04c237b27c5c7ad10da1ee27c4c15705fd3e1e38a86569f0b1f8c3ad4f838746014c2f483c48ef30e8c02985e9078d1d1e3a387788fc721ac3db444b8f5a21b43e14445889614dc2224761904a1d821bdc75f10ba1f8a130c28d04863e046fa8f8304c20ccc1324261809e373c0258dc7005600441cf82430b52170c2ee85e30bce09846fb8df91bfa108c25f83b10fbe1f8c39e87430f6e20d44218f851bce08fc31380b1056e0a9432283510dee0dea7c2c2e505be37ec6f186230bde08f42d18681062637a27c1c28d04860ccc1314f818486014c2f482669eff21743d14f7d8b9e00ec12e4f7b8c66031c1574f798e8620e42d14f778ac214642c846598cb2169c32d4f75847e017c1384f7390fe1e4a7b8c5db0c2d101602d8404979b2f343068c349edf1b0c36a8b698736218c43287d48c3f187c5b4860b17713db64338f6b90a21fc27b4c5750a3e129c2c84b6b96f618245bf461f8c1a18245b5461d8c3e169430e4f678aea12d428c85009ecb15d424b840f08c53d8e05d82c101d91bce37a86f30b813d8679e82251ebf07d401444058be209ca1ffc40509da0ffa317c3a3099217941e4462d8c5e18b42a54f5d8a46078a7adc52303c93d664148f5790e620427aac5590986080c7a9c81310ca1e2a7a8c7891e9f21cc4144f4d8812109a20ac41508d13d2e1468e869e930a34705480b8af21404392854a8e9b1d344054f458e563d12270c4e709c21c727a3c577079e103c24a84629e8b15d424d83cf08cd3d0e1e785750936118a7a0c79310fe1dea0f3c71d0f3620c444341dd83ce13c40ee4f3f86ca03141574f3d836607cc112464d8bb2185a323c6470c9a1702327c48901b204c2324c6490c9e170279dc1f7043d3ce60ef81e101320d2279bc56d0a0a15342c140bd817202f42a54f3582ba0c4a799c23b04b1) (ReplayFast.packedGroup 6 0xfa280ec1ef1fa5406e06c8202a033103c2a543078a1e3cdc34f8306a02f1e4c43e82110a621c7280ac17d0ab21a7c2f6501390e62182808c78f106221e2807c6990dfd3f567ea86ce83cf079c108500d8a3a0782805c4b320131a5c26244cf896a1ac426750078abe145c34b8dc6a00b1b0c1c187c6a00720a443987890aa640060b282049fff21cc3c482049ffb026c7ad4ffb9eae2182041c08f010600a23cdc6e10f353fe634f86d28b3b15b428785510b393fde43086d29feb204442f4ff38d921b2c2e04ff18a3a133a7f7c6091d713fb63ee87da9fd72214404c85110113fa629782069fcf01d40df4fe582e606f27f1c0d91c353f3e25a86b11f9d3f8628785530b053cee2bd838f1e753f7e0c884ce9fbb144c7edc6090da915fe286848b0afd3f6625c854a9faf02f40144fd589c60fa27e9c17104093f462ee8264853f0a7c43e4fcf8ad2133a7e6c5530fcd3f2e08682369bc31f443ec887f10621e4c4178de104210ca625a83289f931f9c0d2883304221e763ee879c9f8f158c25285909f8b154c28887e7037a20ac7dec8650efd3eee3e887d910fe20c43c9882f042214a42c14faf859608426fec3831bf93ea62bd838b1e7537f62b885531bf93e9e2bd8d4587160a2a376cd450f251a2e25c86ed0d153e962bc86f1071e1cb27d1c10f08c53e4e25a8567099d3e4625a84ce9f1f0ecc2654f87880e11227bbc4cf02ca06f27a7c4b509953d06418882e9e6b05741874dfd8a2237ee41c85829bf307bc1024df5840a37ce19d877c858307ac0d282c10421379e7a081bc9bc706943d540ab86fe0e62054c0a9001a02aa6f0c4d90b05373e3ee88329b97199c33485c09b8f05cc2f6c4b30bd9351e37086fe8c4315c43104d4590fe209a310c583104e21fc3c9887d0c4121660fa8103043918be28584b30c5d20f679b8839872e20de41788310fb1204e413881190fe21f232dc17d0cb51f9e28885828f8f1c743e1c87d0f7b21fc3dcc7d1072d1ec61e784028f5f21cc43847ab8ae60e040f882108f4721d438584c48f37205c41888790dfd1d0e06c863d1c351cfe408871590e61fb2385c8651025196e2ac8645896614142628f591e6d18be26281bd102221cc3be46218422139c38e45ed898a204c43285a18f1608122cec6ff0b063d3c438459b81f604ca225c5310dfd10f634686fe879320c43cd433b90e61e22183c6d305e720bc418886885970e5c161c79310fe1f42160c20505431e4c14fc87f0f0d0a2e0d78f3a84e315d47bb426f83ea087a12cc03f04b109862b383b30999095e28b81be84a701fc3d5886b0ea105862db85bb02c20c52128c04901e9093e43480f790621e0a056c2a906f900263c2879e800b1bdc1bb4003848e02ec1604001800237cc0ea8de904c2378411d80091bfa0c6c2e9868100060d441a98de705c60b7c1728dcb1bc637ec02f85f304ea1eac3d6886b10da1e7c3e18303000a055c12e8dcf1bda0cd47dd400383aa37a40048dfd0d0209846f0831b047602b46f380031bc60ba407b8dcb016a0a9c3dd885d0f8a0c02001c0ad1bce07546f480091bfa1a041308de1063608ec18087c7108e1ec43de824f1b960bc46fd86290be6000a127c0b500be0a8415340ad83aa37a40048dfd0d0209846f0831b04760b8c16f82e51b96378c6fd805f0be60c042258274801300240008df303aa37a41308de1047618842cd80f71bc602b46fd82e505e2093c6f38dcb1bf20d4c02f80b50bbe09d43d6886d0f720a7c1588f86815b07546f480f71bc6166c2d0862104c2378411d86290c46379c6fc824705c60b0c7d18dcb00be09d43d6886d0e7e09441a882af015a002c0ab8dcf06820b2a128c2611bc208ec07b8de30b3607546f486291bce0b8c6e5805f04ea1eb443687c30c4637e4161859f06020c5c32240f785be0bac7d28de6801300242f680011be607546f482611bc208ec07b8dfb05ca0bac1788de71bc6372c1a985f100be02d46fb82a70bb21eec42e87af1f5e09ba07bc59d000237cc0ea8de904c2378411d85f30bde378c6fb82df05d20a2c6f38dcb06a602d415387bb10ba1f14183830102ae0c5c6e78f931bd900260048df9049e03dc6fd424f800237cc0ea8de904c2378411d82e505d60bc46f38de31b96093c02f87bb0e8609d2127c23b06a60ad47c740f781ee37dc6f685d9052e18642d883371f1903de004866f1bf100262ef82d50e2a195c2db8ded066e1ada003c13701d9000e13a8009054d00061308de10476000413d82e11bce000c15882b50566093c6fc8dc705ce0bb41778de31b9637ec13f80b50c5217cc6f68df701ee0a9c3dd885d1072094c0ea8de904c2378411d8dfd000e1a042d140f784c237841708de700060ad46fc800105ce378c13f8df705de37ec2f9862905da372c02f82b31b8e093c15881d51bd208ec1a880f71bfa1a0400385a3107a1f3c3da8274800f175c6a28d47073e37d421e804d0cb61c2c07a4003800621743dd83c88007000413d81d51bd209846f0823b0f4620e400182e705de378c6fd86290be637b40038dfd04a20d246fc83171f460972003c23b06361a04003825c84a309846f0823b06920c5c19d8f7d1b9d000e3e28741000207546f482611bc208ec2cb85cf0ba609446fc8dfd0006373c0ab830506a203da129c337069103de38a82d506ea)) (q (ReplayFast.packedGroup 6 0x6fc3c0878310a220c43f8886907ce1b5c1d4868d099530be0818107005130ae28b855f2011309e28b80790c1e429a610c3ff07fa17642fc86189817157c83c4c09835e3cea2c1c56d0b051676370859c96df12d428b860f14d61b54272886710d2214441887f10f060f9c0dc83a902ca1332535c51700f2183c0df824f0da921c611481e08fb7158c24b84408f8f151c31a428b8aea08a414547938d861b6c2af86990da621843c4c87310e21bfa281c8610d9d0e4e3ed87930726303c6178bcb0f8e2dbc2818a6b1812182c1ce87d30faa21cc432878910c61dfc53486d509ce1cbc12b8c4700f2146c6194c09989a147c28c8fce96df303c5e58c2f07261e4c3ed87c7073a1f4c3ea887310ca1e24431877f14d629a43978c4d188e182c28b84b50ad21b5436b84e70d1a3dda535c72f14d529be2b981a5042129a62ac81731bf11f6e3c98c0f0ada41041ce8a6d0fb6373c7e64793981e1e4c2818521183215b42a990390b051f761218fd08f27303c61783930f261cbc60c47c78e5e309a3c9c5530ada1f1c820903f073a27cc3e887d30fb221fc43988310f261e244178df90afe160c0b28c3509b242943d58b6e8f8f15b481d8c288727303c3e38bcb185e0e4c3ee8a691bfa147c61b4a69984e147c61047dd8a064264820851b215630a21c9cc0b0fba37f42b2839318a629bc3058517073a1f5443288630efe1b5436b84e70d1a3f940de8c4b099f05947c843938aca1b9c1c1900514da0e4c81187d509ce135c43290910efe30247f281bd1892059426747dd985229a428b906318551f1e6078c2f17961f743e385210a46428a3e3cc0f1bf607bc3ee90890f8e313c2b2907d05f921f61c08faf09b2422a3e3c5710dce0e0c80287c70aea15941ce90230fa2139c43f8faf10fa2dbc38f82290cca164424d8c40a1132f2c8508565183e15d430e86e70706401481184e71f5e2dbc11485912112127c17e47c78ae2313436187c69bf730bc60647dd981e30bc6068c1f0ada1b9c1c18dfb0732135c3ed871d0fba2222615cc2b0c161b0c36a47ef90ca1fba261c4b302e637e47a984c29bfb37f462750ab8ada154c6fd8c5314de312c7f08173215320cc6fc87918fba1e4261bc519186e40145368fcf986a3f3c6244c3794de30dc6258fcf80f230962ac8173037237cc6fc4c21a132140c6148c2b14d2308461386c300f2183c28c86d5184a21a40b988310f0606e26fed0051899302e6068dfd0aa615b47f09005105229bc43987891bf240740b2817318163f3c62550a3a14630ca850d0a11865426684c90a91bfb29b46fe8c52a15315b42878fe11bf620bc4158a6f186e20c443280790c1e21a43bf90a7a10e06fa84cd099184142960d782270136077a802c5712009428e8508c26a00b1b9c80250a1989a313c3078513213f1b0c3738383213b1b5442f909b90fe15c443e871c9bf7154c2b683831bf51f1642e87c4a13314342b68c2918563f8430786c3212f0bcc36a46218aa61b9c0f783870c42425626c909389ae079a70bc0d91c2d417633a844f0c6e3e1a3b6c0770ed93e8e2bd83cf093a3e8a7efc51d1fbd41160748028a08712cc2614c2f985e4114607904303d62f2c397905d183d42460b8908fa0aa0e72846c1bf20c341843bf505d870a3ebc26c81a520ba29b2617d0430e5e30bc60f508b8ae60e6c3e887d510fe21943c988630422421e27386d4a02f0cec3e94c2fa0864114607856505fa0e1429085750ae62f2c116907d0b221874235849f21121b0c84384d90a26405c617887f0cca182c424867aa11331045e686651d820bbc7695087870a41723b6d04d02661fbc432876ca10b15648195083879a0fa2840c8030ed1406e2ae901aa0ff19f44318865109941f61168f688bdb15642f6507b82fa081283cc17d0bd9410e8218c188f7b0e143618573034a1ef480b4745801620943a25043a086306a7e4c55303d615cc7e44fdf8d623f7a821d045181e1bac5e590430e6d41de0d281bc9fe312d42b48ff0a08715e42b98fe1105e20c442988690a1e182c81a86d506fe1afc396865d0cd6410a83ac073037d41ce4f780d9182541c641488730f12081a837c34903b941b60658202a0d713f40ef506986761daa833c3e920cb3dac3c0506390c641864329046a0b704447a15045a08a416c5b650498daa19948248866902f20c440b47738fba1dca82fc76f10a21f5c1ce480390fe200a82dc38b20b608ac17e505d8c163dba82dc1f70aea088408682fca0b3010407641c18eda04ca0dcc1c109b206e26a2c5750452351282bc5310a4e081282ac1bd20a73ef43ea5051896614240be869f0ab213127c7c4b51f1d413e06c84730261098625a8260a09b183c2898077079a11e41f4504b9fda0e72824c67b109f214442750358ada40d2822d04518310ee61dc84caa08f1f541ce5045981e410460d50438cf611ec60a50418ada40ea3e0c4b50ad21ac43e0503f873a1f64418882f0922161281ec50b1fc93f7e25a85691fbd40ee7f09039905e20c43ec839ca06f15ec1718220a06b20e47f0503382e608127d7c5731f5d40c625a8fdea05f1b4c809d01310e140b61c081a5072e0b0c3d5502b8f5e1f4a814c55f02e23f4c6f981bca04f0e1c0f3c57103cd40967fd86d2a04715c43e35009896605cc80450218326062c014501f8c12) (ReplayFast.packedGroup 6 0x6c40ef513d86761ebc855513b8ace3e4c266868d07523f3a89cc52d085544de40687ef1f9d440e31e9103084944d620487f6a26713bc27f81dea26301341e1512f89fe0782896c547088d44ae1e68fbaa16b15342828481075642d2894c3c70bc2111a893c225224b044c08c80288c4b18943fb512384ee01aa890c09903b9447e27684fd03c5430e3f7880d218544762f48f9ca23706bc0f2511989ca114288bc46f1f754456332845508a61394889c52f041d444632e872ca21f0ea43468f4ea21b13ec23450e581b24392885c809110a1c82812d025098944263358736a20f113c7f5871aa20b0f3407d87970fde0fa2881c52d0df544062ab81770d46131287fc3a902ca1332867d0cf07c943f60658448a1f710ac87cc7ff0f1943de03080a2a1d71b0c875486581f6219287ac0a321e700640ca50f188b61cb2877c1bd21db139c36950eb8cca1c6a874c04700821112872c55d06761fec87250e783d2080a872c20321c714bc21350e1809203b2323c6470822110286fc44f21bb14b438d50db8a621c72078c0bd01e11e4e28b8792a1b31b0c38d50d79eae130286ac1f70449434e00f8194a1a3176432685b10d691cfe1f5873f09811e5e3cb880710c9433e27281bea19b12fc36750cb8dce18b6361871c899f1a34267445d8c5a117420b50c98826110a863c3cd08a1431602383c2a1871a5c7eac6091fa9430627186cea17f04442324c499ef60ecc62450bd834a07ac10742a18542083a85dc8130b0542e61d59043084a42de3ff8814a0cf153434f9066a16b410c7ab88290b011e0e2aa83ab0f06410a859c44f0cea1d363a688528e2b0f8c38a8424a14f429c396501f879a407a858c1b3005142be36d871ca15b151c23450aba0ae1bfa853c65d08a942960648028a14721d437f50a18d62134a84cc5e5078942267fd84c08d7b103c23046b98d7a16a435c4ff78a161a5c2ab84c50c5e3d5c2738ff6a10f182478b50798a5e1142833c5811eb2131282ec1b302c540fe83381be8e8b1d1440e503b8bb60f12813c66f089d40267de880d0a2e421c81e4fe58abe351a7e8c35106f13f3e7e886ce9f8b20347e28fcf07521a342694fe180a617a41354fd385e6161a7e8c4e307c53f3e30486d69f8b1fbc406860907c6138c36a4fbb8812113a7d0c5531f413e26401844e9efb3d3c7c8819307893d86212852d0e013d5602883c48e831d040714de1881e118a6e3c637088d314e332844e988f176c1e0487f882600a23a0c7410ebd21ce0218047099921b603385008ff3200c3fc486b8ade4172432c56f18a5218e28e8c468edb11e43b6485d8ab241e22b6c56d1f8921462b68fba858315cc16048478ab2371a41dc56d1bc120d62bd8f60906312cc7aa46458a9a1912412c55f1fa509662ea8258904715b47f0482184823e22202c2810809207e11d8f7c842715cc10945878ada161a181c24106050c061208300860b090418242ff84820bfa13ac23d04e90a8e11f82a2854b08fc15242a7847e0a9a1d6c39f07590ebe1cf83ae87630e7c1d8425d84760972228c56f08a1131625984c4898312cc26045858ada161238ec5710e39083e2b9820e842b15cc10a471f8ae21c7a38dc5710e351c8e2b8872288af15bc22b44558ade1152227c56f089d114e2b7845284b708ec12d42558476095240dc83110351dc641887708f1f20c43c747f390621fca3a0c85d0e811d5642e87548e2f21b438b47e190da1f823d0c86d0f411ffe42887fe8f7f21443df476f90a21dba274c86509d1203643288628f9321943e4474990e61d223fdc8730ff51fde43f87f68f9721fc3e547cf8f9e20323f4c7cf0fd11d5e41287568eef211c3bb45a390d6168a39dc86b0e75168e41a85a2903b20ec2d14533904614ca40dc8210a651fde40e85328e93207c29944e9903613a2206c7f70819002e3a4800a8e831d040054fcd8d863f1e37381f1204d09ce11e82728aff15b42bf4f8d8bb23e32108c57304213e8628885818ada16027c7c01f06293dee28d85671f1d1c862b88720877315a41dc4f778aea3f1a79fc523214909be2bd826e9e6b092479a4f3d807a3e8220ac577082909ae121826a84d3090c13443c187460f021e3c3a3078d37a61238f3e82c712ec0b1426584860992133c24304cd098e121826284f3091413c45918aea1642269c4b509a5133625a84cc89a312d42684417874e105a1e1c3a307850f161d183c488c715dc23143d7874a0f5a157c247055d11962bb846488c315dc23044678aee119a234c57708d11cb62bc872c83ab07546f4431584920c52189c24906250c3e124830e8623092418842238af6088a10ec57b0439087e2bd821e844315ec1104c358a3e30d2345c6c90d1537f61238f7a9bf715ec79e4dcf835a077a112c57b0449314e107852f08a112761e7849d0805313e2078446989701040504c498e1a1112357c5b10c310ee625a86af0771132e30784ca988f07840f28189010521662bd8858986f18dc22247a38d461e8a61ac5750ac612842c84c338abe1fc2613c55f1bf1302e3518c0a96df21e4400c83110011e8e259855f0f4520be40b88788e2b1c543fd47f183d608123f3c6db0abe1bfa3d1c6ff02fa1e8a3c1c73f07c51dfe2b687e7105e20ac418886510d21dfc61347818ada3f32265c4b500f2145c5b784e709c6))) (q (q (ReplayFast.packedGroup 6 0x146c1dc52838dce0e0c316430b86161a2a940c5090f4549fe33291ed0e3d45f60be917ca4fb0b2c109527b8afe122c4169279909e19f27d8c4b51f6111767b985730dc21eac0f884df0fed030e2a580c308b949de03383ef07ad1e8e60585310f4549d60fb857b0dd615ac2a55271844e06bc0f288590105499e204922a92430e8c1d285b30b56146c933491ba4e2246c34b8920a4e716cc2d58618a4e31a7c34c899ca2ab11c48aa47db87460e9c3ed526f8a3215847a7526d874e0e9424f811108c549ae1d183a70ac61294220526987460e942d985ab0a3e129c933c3fb07fa027430c5175894645d2932c3a30b7a16ac28e84cd1e9e064435b5263905e1bf20e2c1c50a01498645c86091165497e1d183a50a46100292ec38724b71c7492cc4e704214956375854aa2eb0e8c1d2809b0a460ff2838c54d20e245d280ec29124a93e867d08f512039397672e831b1cb126564ca89910756267a813c3cd0aba14541d5817320861e0c4078803204d211e2b084cc8e07142c42346fd8dfa149c3814405847a1012004c0090609312e0a28c4aa4af091c15785b90051178e02585e2a4ab1774929c04b04cd49460f88a6e85271774149804504cd493e17c8bcaa49b07bc803524b970a32b4924c3871919491e0328278a48b189c15152438fde420a920c009104148fe092805900f534262868d08a47b0e141c18b8284e7016c139523b8af215d439b52398c520a8a139c5f304e5192e32585c0a46f07ac2a98202a2eb14148ba5235a0e21612421c5750af608ca1bdc8430545038601c83ad06f60382919c0311e6548c601b8f32a45f01fc3f48758a45b14841168f76a4570f3423a8450a45339c477083191e11489e77283191e1534b62428d2ca44b11c423b8d309a5b11ec2458d2c8c5718ac32a43f987f2176c02383c6817f056c05f8028a44714342c346ed89aa13942c086ed042148862898609226d487e28e808f031e077a90ec5531072160a90dc60911a548662b4856b1f392b7e3058ade979b2f2c3058bcc9d2b3a0474a827f1d59308e09b814b08c52bae49389291fe527c64f88aeb01b2308a4c5c9a10c12262a90bc01b003a3fca2f1c5e304cd265e4cb848b090a261a4cbc98b08ee265a839d07315d148563058ad8a4271dcc419521181b204d2907c5e704c948369048b08a417182c5eb520981be035c50552078096098a902c0bd21c118c66fe86311bd2152a901c2b51cc5425e287860b212e160a8c0d1812039480614782629e1b007c0ce4edf817a06d40764e6d9e1a39b418f8edea3ff178c13251fd80920672105c55d01be0822100c2010a52082a8fdc50f0b0547e60b28260a3ef153c2c051f58a9e12142c051f38d1a3dea8f8c04f09a5474e30091d2a0cb013c02984cc9fa7143c2458fd31fb50fae28b860900ea06fc83283eaa3df0f3407d8796837b145c0de51ed8a5a113a8f5cc3518b147a64068fdca3cf22144048c52a2ab1024332842b22aa1c6a8f2c5190ac2477c3428fb323c1478e2ef86b6a3bb3d3c8ee8f90a3c31adc2f284cca3bf3e447a7815d23bb01440ca4f5f88ce119427e8c2f8a8e0892130c51b04c106d6024804d099904268e78c2f020b473c1118221036a3d7a048c105021200a2042c091010a00a28edc6590c7e3b5a8ecc5110b05475e2a28440a3ab07dc11051d389e213f4200410b87aa042c23151d1887e09ca8e7c1f30366087a8e6c7a9075941760f9905ca3971b4c8098702a393194c224400b81aa002a8e3c04101dd471620484529fd33fa421551c38a12405285cc6650e4142c60da90b098a7120c20483cd18a5409e2418409204e42e28e0c0d91c0946fe66f86a318c546f62848513155946ee0d28ac2a3731b0c58d51b7821a088a8dac51f094e100a8d9c609190146c60f58a6ea35b18f48d651af81b2157410351ad8dc21c028d5c1771ccd46a640d88788ddf1bbc39651a78c861c028d2c04f2347179c1354de7834a379c53745f98a4e160a2fbc5f90bee140285bc555085642dc26251a18756410a8cfc6c319ad467636982f30b01466e3618a8aa333145c4068fbd0daa139c0de5197834a2e428cacc630d2e31928c9c1ef0abe081a8c8c4910b091fc62a987f09eb337d40dd419f9eb241420ccc19f002206628c7c1730ad9463634b86d2a2fb15648be8f36a3171a5c37f5189801e028a8c3c507217146160b8856c8017036406683ad0fd2002a7bcc04b01d910367bc840ca3073e54037800a88b7116c25751819ea21e028bfc1730ab21e048bec82906761fc2625c065189545ee1d3854aa2f301dc099517789820ea422151758a9a16028b9c4ff044945c6025826aa2df1b0c369516d8c2618542e0516b8c56170240ec81d0b860eb28b4d16710d203dc0df51678c161b5a889c0fb2226114a8b2c0fb041d458e31e8aec8f531fa43d451618052457e0fa81150439457630485130d8610241e68665089e4544403515b81f20dfc111515983d608428abc3d70a011bee43786faa18f03ec86347f98ff210aa8aac801110d3fee7fd86cea2a71b843fb50df900e220c86f5151901a1b528a7c3a9089145363c38f731006446688c820ea2970f5408e8f64a1af083c1d490d70f2919362ec864d229316c435b51478fe23d442c15145816e03b28a1c80d0da54506378872c88c30f3c230513f8112) (ReplayFast.packedGroup 6 0x453607d8409229a081a9cac2f506914e4e3d792d2a05307ac0d2851720514b763ea84d925b94e4634e919519b609c428c856108d62c640f5855d271e2854253849f1972333c289860925ae0f34945d28b0f1640029c7c55d01b2081c9c6d01707394b5e3048513101a4d242718fdc81a7034c26c92d6a28705940ef469d8afa1ce2069c55d03d61b0c1c2914325ae0e5c81186910d3a06a40d587d10fa61f543728811067620343908205040e1b542f7817901a54e2e30e8adf1da9034e0698744a70b142434f9384a1f7036487d91aea71337d40de5195a32a317c9a0919519a94e1e0b292b2a32b465434b86b906fa18f416a8ed6a32b4654632850916324e160f5885ca32b1a7c8ca538387020e5a9c0c38118a94d9631e860926c9135620484d497df182c3048bee93cb2794204937f8c1613529bec3ab26f14dee32e838d0e594de6284855509814dde0d89306a6eb139410843c18bc20f027e7c5131f9d450e1c286c325aa0e5c26c91430fa9469e2ad91a6a6e7182483f537183e20e049b884d91f5d4dc61c081f1072e3ebc96e87d4a6c74d8c5504fcf898220547ab8f6b10c23f3a9b7c60b0da14db61c0936ba5b6351a9b4c633082d3d362398f4ca67707c41c08d4710de3dcc22e84072676084a96ec80d21d946861c092dc909719f48d0884aa6cf182431e855b26cb4d748d653638756311a9b0c3cd0e294d7e32e9140885b4cdc216535d890649e29adc2f514c54d6635c8ebca6af146419453558a3e0f3c24d83fca5bf4b7c1ce4fb7874a3eda8d0c7af0df91e0e2aa860923421e0c7ab84e310c23f729a9c165108d4d4628c81b526154d3e32e8fbaa69b180403687b0a6970a5c1a7475d8eba1d4a9a4c80d0fde1b5c88783e2a68f182433e53458ede04ca9a1c6010f610d6628b86c3070a0d6297cc3cf25f14d0679292d29d8b122406d86410855311e7628c471d95136e26d8748a67f127c085533d8f6231ba99dc0f91e854ce61f581bf266f0ea499ac68d24dd06fe28b80750c1206fc12786d0a667127c13853318bae185a997c60b10f94cb620492b0a65740b464b4253880a016c12953298eae01fa993c381192d4c963469166a6474b7c1cb53218b5a16fc35b51498b4a452298fc5b30b7a1b3495e531d8b5a16d430b531b8b5616cc30b53198bee185a98bc48307563c8a812c5ad0b6a1862532c509204926de5328077136d4c563049312a23b014c88e53138d861b9c1c3909ca623190433e43598da6217c7b9881121b629ba120c23f04820d62987c15d06294c3630e8eb8a07740ec326926ea61714641949099108d4c2632092cc878b0fdc43983c4a60f0f4c7d8442f9bfa152a214c4290a4a10ba7facff51fb949e693c8876a0770fd481d432782ba0c9c18953058a12402a981c80d0dad4c0624f8416a5ff169c2db86b6a3c74bfc8f152538bce0b3c92946fb8dc2454c37d52ff8b5216dc32a52fd89123b328a9c57322a547de23791f6a5f70f5423452e18d864b8297cc41508ce047401452f7997201d450a52f58d7239d2979c6970d32317a978c38721951bbe32180db085518ae31586ef0ca94bbe32186fca5db190c76b52eb8c02100a974c60107fd47662a791d8a5cf21cc0ef52e5a0261b42971c697255d4b860d28fc6a2a318248a8523d87023272912d23d244a2e8296fd02b0df94b762ad91ad25b740ac1cc47b18a3e126c3d8507f870a4b5c26c8f6e90fb07c443e4f31a0fe1b52792d02b073939ee7988e7b097e3c9296cd1390e014b369668ebaa273149c89c52d78d864b561c2839b1f5e1f44298909aa5a71a64968c63d0df94b3e3e19282a59b163c78c52cb9ee6204410985310c594b2628b86d4a58f07c4962c38124f9214e24480db0c8210bc33e880110a54b0e20483cd25494b063618cac98eb4b0434c869718e94b0663c869f1a494afe15785a704d54af61d284b70a0119e632086789b9f14740c48dcea113142484452bb85d60b9c39641638612058a95cc4ef09fe3ce20b1c1ad02c544be277912ea56f06c4035512387a6448a835c4ed20d5497e04d927324bd48961c09224a56b100c1fe85db1f394ace29181df03c2027c1a44ff98a123fe2958c4b30aaa1d2246bc8d711b200a27c4c8cd119600a256fc60915bd135633290490cf613547c48848a0931b0c82446d18da2135c36b52af8aaa142430483ab2113422436b515383e2454a8e9c3a923a523b61a39120882b045c20a48eb91d623b401452ad8ae628145068a15235a1b840f8840923514aae1c08a04a55306c404581dea54f0e2c8ea52a58d861b9c3329106a53b11c4204863d0c124a72951c6c906254a8631e8609090610241e690b2a53f147c24d8590a53b144c2ad8697075644dc3fe8424a5370f3420484b30aaa0eac1f187eb10061fdc22786d922214a66111822109e214ec2c8529787062c6a94ac55b0d2e0eac6a39293905e1302948c49f251a4a3e2768590a51b04443358466a5173e44423868d07523db636b8f6d07c54a2633284710cf14a1e24f859109da13c4231854704394a162aa91a0a44b0e0c5ca520d875249ba4f8d20d13e148062ad91aca0eb145c83a51678a2e459a833c50f20cd1e0e2838782989711ec91242898512312a8dec0452401469628b91bca203142c880425984760962423c519108d0d0e1a191a48773)) (q (ReplayFast.packedGroup 6 0xf7476546f9904207ac37c9061205a401c64a50618df220845418a791d9f1a5c1c092db1fc91be60f58821186a3b3c0d290070df232cc507807520c2095a37cc1eb034a3ebc1bf90070ac630d437c8f7709de450432e8cb30c124a448ca8cc89d9f208461a8ecf21a22a0c4d58a7d0d2e123c3048ecaa1a3157c61a91a508d6125c54189ab14fa2a0434b8609079a03ec20d874d20570e3435f935ea043035c1034ecf904230d42529021150629f454086970c1211dc765cecf21a23b2a810c563252120864109021034a09c4252846b186a270c99c8b0ca043208428b8271092e12942358519186a157c982816506521a340f581a527564ce49da8cb0904329041388497094a30d40f5855f104226ac5408a79114f03ec9624821892e129423586f11152229c4d58a7d1502144c30480fb079a1d341c6865d22821afc20d868d24de4ee4218843727523fca20dc6cf10be218440187af08a214b437f43eb83f63eac81083bf10e640aa0c1c73103060fac5874183883640b41f58b09083640b41f5863d05860dac32c8ebb06460c5c32c8eaf1d760cdc19983351d1a398c76b803b02ae208434b8775030544ae0da80ee87770eec43981b52057419402a441b94820fae0f583eb083640ac8038cbea057106c53f4cbd8c7a157c06c8489040e2ace3c687910ffe21ec96c441b87d6106c0f5900715664e3c5074ab383d6401c81682c30c7a1be464a881f903e129c7b488550a6e11c454ad05b1991207e40f849f10aa120c6594855a4823b3240fc81f090611c4699481fa68e32ca37cd04b10a918ae236912a88370fac2af863d083618ac54a869725bd18ae9c1902b2359106e31e83eb0abe07ac54185090d2e4c8c37e91cb06fe21bc43c86bf09c6200c3c78817228219ac10393790cba2a0420f8fba87d7106c31585610a32145c982816504e206940f583290abe1be41f5929f0d1a282c9da8cbc87d7158428c84cd075212ac23593b107d632ba37cc46b093e129c9d1462b84e211ac2b085190abe07ac31589b3073a1f4c3ea833b25ae30cc5548165253e0ca4559868d276918ae235849f094e4e8220dc27108d614642af82c308360dfc37c8517260a0594194868d0d66207c315863d066e4b3237cc6f903d64e3c4d5524186d6196237cc271094e11ac28c855f0586106c1bf83812516145c982816506521a3437c881f8d7e18f48e546f98ac214640b284cd1f060ca4359935104e211ac18b862b0df2384c74192cd065e037c40f92411d554f0e3c28820a60b41dc6f98c328df3146419b83288837157c0f585731f5e0e5c26f87d10fa61f5419d87af2722203410388650df2106a945c1eb0abe09c4235849f094e2a049458a7ca51f155c98242c385861cc28f5c6970da2155c289886110ce3d5c7b593052106059403681dea2ef205c2039176a32b11dc33d501389e6152a761c3b307fd31766578c130c1218fc36890130df92da65b486d08e57155c6a345518c1618245ff42c38586319416191eb0e564e0462a81f118c2154441d93828e5747ac16191952702316c9e186b925e63b0c395928f18aa07c48168c5d14e248b49e089f8a78709c4252849718aa07c44fc93c118b94a3e2b18497251e1af29e0c0fb24f94efe24b8590a77b129c13851eb8e721bc41618579232a47ac3468c5b25e630d42b184b504e214649378f9318b211ac24b83a908620594289860918ba152c1e681e907c62be43f6855f1ffd4eee2188fab0a954ee61de926ea3d747ac289860920c61b5a8f5c2c3232a47ac62d53b581f60e743e887d51ee62034432820ea76710449d4c2ad0c694e9683186d285870b0c39c519d8a1e4672963c0fb258d0b0e16193a90a424e9461a85630b2211ac9d993b4a76f1f5440686d0a76b32e4304839d0faa203466a869f0da14ece9d38cb88e9b19ec3a68454a7530b0c9d293a90d720d2c75e869f19a94ebe14b861ca75330d4138846b094a32e450a8a89034a4ce29d2c2c3232a33129cac609191d4e2e831936ea1db05dc7fb42c38d32465416190ed0d720df45878c3505ea4e2a9c3d38708fe123c5555387936211dc4da5301894a4c02876c2c3232a43b4138846b0ac214649d38b0ca1db30d4587486589b243b2161d19505861ae4432837ca5bb4b747d748658d324e5475e42c383d6157c9d2827127524ebc16184a1093632f407d839d0fa21f4c7b9833b041e08140d09386858707ac2af93a5275e09c423585610a320b0c24b93a7195d0b0e0f5886509b2144c65880fb073a0b0c10748658d320e743e887d51ee6200c40692d70da632c427384e310c94ebe138855f27624ebc2508a0aa763125c50553af84e24eb623593ab94124a2c50653a9a05209c423585610a3229fc61a8a7d274f0e7496b87d4a74b09c42358561094a3da424f93a3995e4a2c65e53a195524a2c559441b8ab61fdc20d8700a73f0e0464d4435899a10d47c8539b8faa0e5a9a0c64301b644e48d35195a32a4d0457c53918ff61ebc7b093370df946569a09391232a1ce40f5855b04e21464235939b0d1a0ca49378165075208143c687910ffe21ec31e8f618ab63d829cdc27103d6156c9cd89f90c7a036437e939da022081a9cdc4a718b24d7631e860926ba1bf2945c3cd0c124a2a9ccc57d0e654a2e28985610a324d2494553978fa60e729a0d3412721) (ReplayFast.packedGroup 6 0x142434b900a903f41ac40f83fca48305fc64f500b82ca498c8054329865205fc652523b8bb6186281dc0df1c812fc69b7939310c12d6e7b590828ffb20bc828432982fe32840bf8bf10e724904138846b094e127c91d87fd193e18f43048329031e40ec92843298a320ca432692508ffb09c4253846b0322211c1d48c9f24421ff443a8b5aa4a33b548f18ed0a48309c423584a7093e48ec9ae8a9aa477156c28c868d0d320ca493783a924820644637923b18e549062ad8a9b153e48ee31e85130c1210249b051ad9b9e00a22efc5e10bbe3d3a8d2c1650fe144e65f891ac8b4340242d050f98092065a5f8c17f17e232aa803c06d21052fc60bf9139234a2fc40f590071eee14646524bf1a34a07ac803817f194a469481481eb227205fc87c8271094e11ac2b0851917e2327c304884da5ae213433e4bf18c7a341426582fb17e143e6138846b0ac21464607865921f218fc75d8c71066a0cdc7c8521d85ee303a5f4c2fb17d147be6f99076a3d718dc22051398d3a05fc65350f981be190c8f588a721f244e28f5c55f0c86229c8dad0110e01378624c8de0a35b05fc53d51a582fe2c2a8d0c1a5231e32928c6c0df05f6303a898cfe5191944a654e877f17e134ce245847b1a65440e1df84428b3b1a5c2ce50d187524a4a3c1c4830f052f36284918c96b7156c881487d8c12291a410c399202e081a165c03104b50b0e5ad8b4107562d2a0b1c1f902c505fe410873902fe0b0c165852110fa0d1c1c081f107321f443e98f7306761eac0d081e1163205940c882050ab2335243ec82102fe21f43058be4859720841c0817f05962f32830d12908853b2e2928206996302540c681dc90431ce44108cb11d9605fc16190d120c144be21c9130a1a307ac290839d0fa61f5c19d876f114e331461a8563245a32e42c88a15091e125c06b813101f6333a844c68d0c021b42765ccb103d605fc1618a89034a3b2c830c36b18393b2e1ce87d30faa0cec7de88a7207a095c6628cd5186a09c425292f6996305fc64d4c93a02e229a42bc4a504e1168e2d18856914f15744534c5d82fe336a619c83b07312f361c092511511229e06f8206904305fc58c477581ce054a3b6c3812439106e2ab86971a8d0fae96e839685ff0bfc520417f82fe1ce217fd02d1611060e0b2919882ff106c0bf818316121a5c2ab936c8307106c0bf81830a420b0c17f83eb0ac6164424b876d03e20e0458893c113850fae20d83eb0586060c20d876d03e20e0458985210ac206444238f910bca0f140ef81a11f5d1db60bf841b16110bfe17f83eb84e22c4a17fc4a7245a0bfc1f5855b197d106e0bf855f03061484161876d0ac648b42c8849708361a5c9b6869703d628149da8c92883714842b18591092e48b40f5877503223e4c346841a8eeb283c64a88a71991106e29085630b22125c235922d186a157c9b68a05192a323c64988470a2618241e680fb0752106c91084e70f2d1db62af81eb03060b0c3b684b30a121a5c2f6816510421dd465e92ad140a4cec94a8a08904323b4410863d23421bf45eb88750c164c0a410c55f0eeb4db4648476d83d6060c161876d186e32fc65e8a0e8edb157c1f58271192a468465f43eb894e0bfc64a8cbf26ca32ca17fc5210ac206449858f9110e620820bfc18307d61db4290817f186a158c91685910e6211ac24b86f116222c344e1860923d60f3407d84ff26f61d320bfc3eb0eda060c0db869706a20b0c9208317161e18f476b8341065e0cfc7318eaf1d1a00ec0ab82ff0eea05fa3b6c3eb0d2e14240c182c303d617b40b2876d0a42158c2c8849708d648b461a836b152a07840ee81a100da1a5c2848bcd0c7e1bf443788751ee6430c1078a0901f632c25e6c50913de304460a90c323dd2a561a382fc8edb0b0c0c183eb03d61db240fc3a921111db634b92410a1217b40b2881f152a49043b681dd01360dac34b8c5d0c7a3aea3b6c8ed0d2e155c290876d013641ac1fe91b510ab0ea43009088903f1a5c92085090bda059440f81dd10aa2a561b580f3152a482431f8e1a952b27bc65e8c1290ab129c24f88ed028e18741b58855152a154431f8ed0952b190c06f8e1a90ab3044609929d1829207e1a3876d094e0cdc1b580f31c3a4824839476d8c3a0cdc76a836b0aa219649768bcc87d70fac58983eb03061484161881f186a158c916859108d6125c39886f11966283c66485130c120f3407d874d0eda0e3432e8bdf0e5a0d1c27f912f03ca05940368c3321063dac3c643eb8586060c290923b096a09c42b081911d961cc493288470de20efc218854b07d607e40fd81911f220cdc0f081b11f110fae0fd82710322211c21c85210ac23e442508497094a08342af8855066e07840d883eb024224c498e893b0c1203ec727485583d209c42508497094a4eb240fcecb0e6207ac0c18521058632fc31e8cbd141e207c2c888550a6e120c2388a951965207e1618cbf03d632f4507863d08d6129c24f8cb31992144c3048409079a42cc32e838d22821afc8a8884d103d3b2e0c182c3186f064413885610a42211c7c885e5078a208619b81dc8b2f0c142cb825c8df31c6439846d7840e1bf40658c368307060c39886f9186a20848d28a410dae2c4c34b89c3034a06fc58646d7834a30d42528b130aae1a5c586860921121b5c43480f704ae)))) (q (q (q (ReplayFast.packedGroup 6 0x940ca420381a60ca42b685651ed2080c54e8a9b090618243978aa7049e2a7c24f827126c5093e304848308120f3433292c321662a34320836f181d080e0698ca101a634ec194856d0aca3da44188203193e145c0d285730906182412786c309d2328c24f8c4707563292127c4831a4e0eac8138c47093e347a101cd3b0ada20c40d2832901a63ffc1018d190d863f34673824f06da31c2127c51702e2093c83b42039ffe15b4418832917fa0db42b980d30652069428b8271093e146469d856509962fcc63d820318e531ee2b980d30652069428b8271093e146469d856509962fcc81f900318f540fe28b820297fb09c424f88310a2e0694069857317fa4b042748cac97fb347c7e68ce897e72ff45f990038d8613a27ffc56d065215947b48bf581a6327a418c72f0651191e0698a7a8adb034c2b68a7a8b4302f407a456d8b42145c69d81eb01a6191c2b68bf51a2634840b983ab231a20c25fac0d323412f460698ca68adb034c65383290f0220ac0d2856d02ca2f72323c5a11a76034c5e88ca71a76034c3c088290676191c91b82fb181e037c6504bd181a62f44653420382e241dc2ae81eb0efa0cec8c6820297a3034c1948c9f034a15b40b292908eff4684653464782e63292309c68d22dd16860d28d3b03d6034c19485a10c8e154c309877f22522fd40b990b48c8f182428b86468c2715a428b878109162f447e2882a8b4334ec0f580d3065216840d281eb194e1e04415880d17a246143094bd1a0061e02323cbf71a2629ac03c848309c640fa2d0d1a117ee344c690860b0aba05cc2d04613993e146c2b487c11f224c945e8452b8ad6128c04e8f7b07661aac1ff86130c8e45b2274c48318a6199420483cd100e441c29584e89f3b3e44269851b1f053b0624584851a0917862f08f9c9a77034c5854caf8a3a44fc26683bf005131668118c05a4a20e5a5f3c69f1625034e17c80d297bb122c28985691f8924ce2458586849f093c7ee44d589da118a134d02d1651034e26a893301a609a419487370aca48b4290859108d6127c5ee8be722ba2f6a499c93309aa0ca43978be0980305946fc4933a08224ca5ffc4cd21323e42499cad909ab034c289860f126607ac84584d506522ffc1b6923c97ff0e1419484d501a6183c49983d90c3a1cdc2b282690a421644235922d0296386497b80df073a32143ea938525ae34ea499c0d309aa183c83f8b1a925f1b0c84e466787020e1459444d58652135406983d90c3a183c75c83490dd21cbc1b685130c1e07ac845837f0cce4c9a3b6c04f04c5135619480d309aa183c1ec861d0e5e1ba43b6837f162a199e7e986670d7e44423b6c38d1d81199e24591d9244513569978b0884d3034c0f3c3d90c3a0d347f740d38652199c1348565245a1cbc7b4876d03ce32ec6578933125e034c62c41e78652199c13485210e5e15947b484d501321db40f5834711da07940b281a119761b0c1c2821103ce1e542938ffe8edb09a419485651ed22c3226ac2690652199c916872f0aca3da4290859108d6127c26a81eb17fe15947b4872f0ed92ffe6028c0117fe1b0c1c286650e422214443880907924dd47dd476da58a32ea26acb4315be2ce426a8b3a84d309a439b4163830e058a134c2f90cce4b64975876d26064a4c194826919a24e1463042698dd60ee41348be0a6072c54975d2eb0e6d4bde17b8392a28706848a152eba0824bac58992ed873a20dc79b52eb8cce4b64194876d0dd63f7c1dc826905f22b6296fc523031e0eea134c09b04f60d246eb8ffd03ba13fc0c782691d0609f495d8e96a5b34b6465a52dda0023e4296cd04116194ab62b484b50dd61c3c1b08fbf1e9d1db633392ad0eda325c04d8b15070207c42918faf072e06843e987d503be0cec40681651bf221942ac855d0d1a33447bd8cc0a4a31f4c81ac33b20ad1db6956866706524b640f883810eda4b749b89383206a1a3434f883b1626153c92852dda5b6154c57c52db870207c4619476d8a1e3f7c3b6838103e22c4c2a68c32a5b34104584523d870a48f2962c60b20fd47668ec882ca55b32d42878c8f0eda2c3241cc8390b0d47664278fc88ccf476433383290aca3da453e51d9834a199c19485651ed24764586929d83d63eba94ac6b126ad476619485651ed20e1489cc72f1975235634693568ccf199c542866711aa145c0d28c6121222c5246ad2930cce23525b4c60b16d123569958a848ccf476446a91390cce4a5481a8a408ccf0ca41c686eb2072143c4118f370b06161c526854f0ccd4a561c28a8aa5270db419451d991aa29e4287876d14813f26305867a91ab44e47e488d50e6d2486583817716b92356194850f0dd60e3481c91d910463cdc2c38b130ccf11ac490847b0cce1cb45878b1109f61af2333c3b90cd6199c3348b4511aa17043558f7aa52315a428d928b8e1e3e42928cf7b161d3f268169251034a3f248c28b089f932bec9c08fc8a4a340b4194925123b2208c79b8b21164a1ac47bd52518a1e20ac7de907702ca0ca43e081a51612463c64a5139996a29f492881a522722c32928ca7d06520db4920d02d191d44e68c28c58865305fc6558329227248b439c500b86d618fc607481f90520cec3f8432982fe328439c913906521a5c40f92af2481207e34b85210ab6129c04d863d201641ac975881ea017) (ReplayFast.packedGroup 6 0x4a4609e81f304390ede4018f7303d60eda22bc49f08ad432604d85230ace0ecc13084a325be0ff40c48fb701ce43227dcc1dd078a09c242dc2b51f7106060ab84bf0d02060442d86a88eef06043bb83b086630cc47d952878c820eb25fec47117f94a160ad81fca4ff49a44a55271867620a42c24bf18d322fc292ec22b1ed1484e9098130887b10f49ab4eb38d86319a367ceb31d3a0d4c75542f38a1e18242bf82f30d9d02fe0f281e100c2010c05f5259897612d40ce52518a3a063c973523780b200b4092807ea44b172420283ad0fc21eb2911c29503ae028290ed05102fa20643c88200a3d7136427283e8a063147481843bb8a360eea8f0c87b0dfd214636d838503d63ebc1cc84e710a147662878586a3a7200c4088452a1bb145c36950818abe0cec3d78c2711aa351a827c78710de309c7f288d582ca23527f5c51d0ace47847c94e6986560b141af91a5062a007c95f47b39cd20c74774432990063dcc19444878a9e121c2c24455a102413a229c45508a6138c86e472390663fb41c1839888af043c8ae822b0a6e14ec23184fd0439085610a821309ca139c297853108ae3fac391420f81f607ac10787990ede413a38bc1af0452088a067c39f0f5a1ecc3f087170eae0eb4067807ea34b0044007835f058a0abc2db8314a3430f7c1d6519183e649c28c6d039232145ee0798fe2a24705cc16050df823a437a84ac1f10dce42542c34d039a060e1c1c08d1e9a0733a41c28d0297eb200c7b98bf4811b02348915175a47a48928aec22b250d45462839284a277144c89d514788e245727e2c5131f893b7e25a8edea187141c86150ef8a2e43ba89bc513226d1cfe283873ea253104431a511983e220447b986e724b9445e1c28cd6a13719ac601448d891a488a601c38d22811e2629887890fa5214684d87d08bf33dcc408871f0e4214c492c44998cba1262270c3850fa21f6442888111e8217e427049eb93d601d46015115874e0e8c22451138db61c02888c4bb09720c4a353c66b0931168e2d186a6a2171c84271927ea1bf103c97d4c7b891631ea83cc8031ee603ec10a821309ca41e27fdc3471ff519d632e8674a16b12dc8bd50b38922161a84ec48b0922288a33ac6090ce941ae2248445081e12ba24cc111093240fe20784648217042c0145027834a06f280cd2f319aa1a7c63247e5a442327a3bbc7770fc9404e207901308d1400e3708fff8c7e1c0213bc277256d3fee04f8f5c9fb715dc80c4fd990063dcc298852d22313f5e1df84cc9f9b03ec88a41838a1e1824499848b1056060c7e24dc7a45e0eb269dc66b19912fd607d8bf499630ea48f54c218d1e1a543a24bf5a226139422a4a6b8196371a33ec63f0cf920c634b86ce903f19ac207849508c11bce2e086f31fb10ede204832981f64462101c20301a6079c9168ca7065220c40698c571616067c652432981a62c2c06983b70a260ca453581650916154c40f858094d7122c5358553161529ae289858117ba20aa418c1e7040648b40698ca703ce0ca47ef83b70a26034c69d81eb0aa6160c414882b067620343f790010a260f64476861d0c121b5436884e3194a122c53583e28eeb182493d44819ff613121dbc1e7040648b40698ca7076e080c5fa84a303ce1204069850f161630842a9858310520cec8d2852301364484835829708050ede10181e7245a034c6538d3b03d6079c5fa809b0406128c069850f0aa6160c41388291ee60cec1db8165246e032c0a980f9041e068427388311ff90ede04d85230efe128c8ba88ed2552077c83581a108060ff41079025076e03e43ba802898f711ec6834c218a46026c1a4906f1ffa13f40d683fd076e06725e8c347196112060f3820301a60ca428e8bf5013645d42518f7b07663084495852a8407079c06983290902080c2898bd11a261594290872f0b223464235849f0d8634441e6866522a2437a5e8c1e717a2148410183290e5e15942c8846b093e034c63d8cac988f1a7c957420381a60ca41018565188d349e27b81b11fad31ee8ae8ca297a312045e84c479ed2327a323c20b181d067e0cf8f368903034c650857d0406143c06984810a9e1604415880d0c8e4b047ed46478a1e153c2be82030902160406983291056203441388031ee61ba458581eb0c12191c36a4bfd8cca442c7dd42038e6e034c65381e701a6080c04d8c9e8407034c1018ca097e7154c8a342038a1e080c069854f17fa311c64f8bf30b0620a419d8d2702ca31ea5f9c20301a61214693816517e62cc2693c50f0a9e12142c081e701a64acc415880d10523d5c62b8ca50d3e4de48e986d0988f034c5fe854f0a1e311c0b28d3b0b0620a419d8c7ba31a48da623c1e7065215a428e854f0a1e1ba40698f910d1a2c2c0f58583104e20ac7b98803101a191c3694bfd83ce080c1a481dd02ca153c28780d3228e2c2a5f9d06715f929ae25f8e6090630d1c84b8bd8840734ec0698203194d1dfe0d6818703bd080e0f3850f0aa6160c414833b0406034c6508bd9090a034c2878583105a213c30593112439191e35f84e709c60844650837f0e5a197433591171945080e8d288ec83cf191c0f3820306521cbc2b58f69034a034c64f92c114d60be45ec456d82e61312274c0cb0401079e27482f903cd13a60698d3b0efe080c0698329193e1c3c7bd424f8026)) (q (ReplayFast.packedGroup 6 0x14c74f8433016e39fc31b82b10666179c1468ea90666098c16c8265001a004402780451c1e16942d485dd1cb637542118ea3097e1e14354828104f23a4a354cbd31ef62f5221dc03d1f69014e74e80b71cfe014c15885e9066609aa219c0b71cfe4f7405b8e7f056210ec75184330fb910ee05b8e7f056210ec2c9c04f067a098a21dc43b1baa02dc73f82b11f023a7c1ef8e5b0d52383c2118593002210cc90782651d5216a425f87090f0b0c741898e9a8e1331fc63e856723e11aa602585938866098a21dc0b71cfe0ac48de843386663a721bac14506c74b0c07640b785620ad415c8e0f016e37540a293db06030a5417e40b784964fb415a8637049602dc76482b91c1e0ac4180829705fa0d8c0a583dd1d410d8e01885cf05fa052c1b18ea104fa3a4c17586711d4d0c0631b830127cd0d8e0918137029639247508059245e4bea180c637049602dc76483df056a00c415c8e0f056219043398ea102960bf414392251d2502de1588637056a0d8c05b81b70602480c74e830327d64adc3cf8f9b069a0a5c14393e7080a3a4a181c3370b250c06158863727d20ad415c8e0f06c602dc02680311aea173c219825b0f3e1e9442283011d520d041ba43018f0a06dc21d832d1d360c0425e819702aa0c0a180c6810d521bdc7e88300887706dc0ca815502ba0c0c74d436384f60a0c13e8ea31d26176c97940b7856a0ae4707804d0062173c31b82b106c6396c9f7843304b61e9c3ab80b700f510ce0268d7527d20ac418b837527d60c6c74d815d06fa0dcc0ce85690dd6131c05e92ad01e90dd60268fad099210ec219819d02b6152c384837c86c70ad415c8e0f1aea173c31b93e905624fc418b8319063e3a6c75485e506c601341be837324320d843db43638e120d8c1ba53f1809a00c4158825b0f4e1d5c05b807b27df048c02680f3228a10e472481291d4102de02c8e49000f02dc0034ec99d923a1a9f6ce8327b70ad474e45e78562483c2f3917127da0a349ed53ed851a384a943c7e1250d4fae75482b51dad4fa66b982b51b053b2676482b51d3d480e9018e5aa7cf3a8c15a8ed0a7cb1c4432c53e39f3610129f0d3e101b6037c4d353e19366035c52453df851a3aea9eec28d1d394f6e75d82b71d3927464e0869913a14f6615880f2a7af0cfc8d14f9f897e00f40ab8681063a3e7a765c0fb03d6035c09887690ed60ca419d8ecaa7ab08b410153d38faa1fbc7de91eba3d63f9a9e3d12510692f465e88028a2c306bc5e8834726ba07940f084ab0112061c8b0523582e63fda444d0810fa517e61c285f88f3b154c0f7879981ae48d2229c79d11121e6440480fb0cca114a8c1d03f0cba1c823d4c5d5075e1ea412c407180e2460a274c16509d145469e39150a3e3014c8f853d1846e08cc0d790d48f730e1488c87b88ddf102437753cf83d63ebc1cc84e70fa21f4c408833b20ae1c729e6c55301ae484a9e5c1732085079e11881e6a793154c6fc53c7901e200c31540c39e760e3c37884ff018608825b7cb6f0e0110b63c687910ffe21ec38086fd0a5a10b28d3c8a70a62469a2b6c5590ad94f1679286fea1471c2c29890a2a76b05c49da93bfa71a08029dac12b20a70e7482981b8a16f14bc85b43bb83260eea9d8c0cd0e761f7c1d853ad82ca08027a6c55d01b23d329d5c5690a954ea63c3833b102220a438e84d70b054e8e2be8736a74306bc1c590d4a15f07ac1c282070f0e3dcc408915909ce42ba9c9d00104c14a460d7822710b24a440415381a07216129bdc36f0e71484e9098584a6f303e40558224a6eb19ac81f514d83d60364239914ca6db035c09a53658d1a1bf29b1c10d254d18d631b86348ee31dc43ec51c98ad6472205fc1af017d46862e491a08c370a5c30d44558812115422853618d861c829afc567076611022a2c391023e1cb42a2854908d213f4112535d868e027c7ad53518d3e299299dc16526ad4ce606d8428a6070e0464c437b8c4e4c0c058837aa65715e4378854b071a1bc427a911122820b941b453238492091c1b44f3189720c52691c5131e6131d630e8297053207725e2d32313e52f0e0bf89d893372f0c5bf491b9236266a5e1cbc5178e1a8c5e14bc58d321a7c5e240e187be0382436c1b110d9269663a8d2b1a461a8c63b42cb8ba60b2a4cdc99b123e1a8c4d24d27835a349a992c6c31ff14c8e0bf89d4905f1a5c7f2882f251d1f7614887dca0f7156483d4bf588fe2fd298ec2271811072e0ed81cb0a014bde14692f6a60b0b348de53038b9e0ae491851139f7a3f9a7f4c55f01b2444c43c878f10023fa28b9c563277d3ffe2af8ffea1b7145c49750bb823e40fe24b903e8187030c39640bf8452148438b80bf043d20ee28790bb250513863e884e11076204426b90daa12b06c40458f5a9073425488c88268a23144441c4fcba2e61cb2556c3850bf21ee2518c87317fd27ae2b088732615207610f8fcb0449167e1cf881c801316542cf800904b926de4db89eb00f201cc51849b7936e2ab297dc41d07ba0eb23ddc319063a3a422cbc7bb1efe1f142cb52f7859a0ccc13252f38bf61862975c62705494b9e0a582fca5b303b405c821ca587005c00780a4a57f005c00780a086071a0418152b78ba60c7c01d825aa553172c12d4f5f872219ac08f8f5e9fcf14547f352938a463edc014808b07f9) (ReplayFast.packedGroup 6 0x306a487c385183d24360b89052920f0f3423b866523da4362482c0750c12123c7ee886710d23dac07b91ea908b05c42ac93508d231b0c83190dd0d224b242e381710a2e0e7430190910fa21f4c3ea81a310220cec7de820120ae06e406690d90cca197c483890500e11d0e3618c588b4715b49e585d10b45189e37389f289371b0c7fa9360890f189c243445581b2121c7a88200879f06bc1138fa8872711fc63e420f9022200c332847f2215034e60887430a42303c069820f07260f3c22a8565253e164423589ef18fa305222acc350a4211542af9073215d115661a80f313ea115494f8591188611ac63e4455986a162422a43cf8726083c607907d0aca214460e4393841e30d4576839320fa129c29b856515ea196431e8bd2872726fc61a8aed181e0e14244821515de126c94f8ebf0a6e0bbc230420f95d21be41c9809f041e0d1c1e78b6c841f083c7ad445593ea2f5461e420f835e2db2069cc110e86083c069907d0aca11545b6420f8e8630440698c350a42083c2b2872f0b222bdc487890d16e60e4c8b083cf9f4e0dca107cc110e86034c1e789d5041e27da1e7cc3501a6304c07983cf16e611567d38378879f30d432c83cf157e0de21e7c0d91c3618f45b8820f98120de2069cc0f186a034c61f872f02fe30ea069c20d181e311429b8565041e2f1460780d3094e30d432c8c510c7a3b34238905b18fd083e6078c450aca14dc61a820f09360f3c23182f108c1083e32c820f15de2114621420f88e61134091820f08aa2bda622c521253e41f42c8846b08aa2bdc4fb820f18891156106872f18fe2f14107817f15e5083e07d820f09ca115263fc17f188131f61c28214957f3e9c55f44dba3524802229d2a509b6220205fc37f017d0856332845301f60852605c63d09123fa23a1cc110e86299a4f9c7c30e3d1d0e61a89f31ed203cc605865918fa30744f78743182531f632c80f315da2bd431e8e1b05fa09ec5798ebb052e0a3414382951da23a3474c8ddd0c0a48c421fc43f0809302e0798c1315d20e4c4f780d91c263d2414b8c0b0b963862605c27b1e920a5c14382951c3238346e18405087e48ca4f9c56513e630725eac4891c2d27ce5ea8c350aca19642b08c0b01e6304c31e8fe3141e48d44f94c0b986a304c2c48c350aca196429b863d1d9a11c482d8c1497ab30d42b286590a6e2bd4576863d0b124bf44df8bd39d9a11c482d8aee908b18f436747b781b238c23d2c0d91c0111e623c91048eef41948d146cf824645ea321c1eb0e05189e7a891ae898b155c26243318d0a0cc230dc33f241d06ee6f981ba8bd3010c87a45e794d237cc81e45a580664682262c5070989066e021819a87b701441e143758046009c0fe90b486c707ac6054353a41e47c413142938ab2448a133c55d229905560f58de6816f0fd430d4053809a1eda003c007016e4fb2003c0b7000e3ad405b805305620adc1338eb702aa384a133c2b11f020a443398eb882ab052c14940b7800e014c15b80b7056205541338e151e923e02133c33322e20b642f48f4a82ab05547058e8704ce19cc7448293887203ca133c14b0ce63a220aac3531c163a2c74382970bb64b9c74486711f2e3a3a078c04d1f7e03c2003c053056e02dc158800702aa099c149835386660a343ee82d91c310a4e01985cd0c4e382c745829725ce3a2497d87df0fc60bf409b8e47016a19c41538e8f06a20bbc74283531d020c8c1b94267a7da001c1338eb8830312fc2e6818084cf014c15b8e13056240720c0c1570302190c3bb4155800e014c15b80b70562055413382931b8640746ed429385620a4c75c4267816e374c05b80071d160ac402982b71c160a64219415586c6382c6e982950865001e02982b7016e0ac400383d907be0f6c133815506c70ccc14682d904c601146e141559c16374c0aa829500820d8a13cc51d1e9d099e9f6800707be0f6402982b70562375c709828f008a0dd20aac14502963762003c00700a608fc158815504f2012c16c925304ce0cf419583330b4a179c3848e4b016a491c74b805f1d7a17341cf8e5f007a10ec3ef873b02ae3aaa2f3c155000e09e416c83331bae0554003827905b20ccc2f386a91d2d179e003815504f20b6419e83331cbe001c0aa827924a60b6419982e71d7a0554003827905b20ccc19583170b9a10ec3678eab27861f7a13cc053000e05542e682b70c6e0ac43d285e704c64c141328e1d001a013c6e185a51c0a10ec3ef8f9b080a09e470647a58666384a3c2c2811d2d055605b81551cfa0bac3378e8e84db1bdc3984155816e05543548dd282ab1e142f880b700a60adc70580070c02173431382b1028a010474187091c8e03cc0768419257e05540e88e5882ab017c05a826d073e08fc2cf83ad0cfe1f7c7cd873b1eea05540ab8e9506460c4a3c2c0b700a60adc7058007056200ac019803d1ba639640a280ed257e07449f64007816e001c01987851ba60a549f64785851a0a3c6eb4007800e17c43d280b7000e17c42f78844800f1e1400387a5016e1e140038e4705d239f23c2c27b0f0a014c05b8f750cde1e94422ce7d05d63a3a3d2c28d050a3a5a3c2c5cd250e1eb2003c6a900a60adc05b82b1000e0a3c7058e470e1301040a29144800f0ac46e98dc31b92012c00346a987be00cc32092248867051417e40539d3a))) (q (q (ReplayFast.packedGroup 6 0x159492a421588fe085246dc0db1c81235e04d8f5c91a74f4495348c18d1a059485548bb86ea24a245cc60d210522de1d183a7094a158c22148a38de20e3c0fb85bd004e0dac154831306d122762a990328e7b148c1d183a507f60ff404f92728caf1b9c87544cd81d6195a1d8c5690746005401383b109991346065873c86eb254c1ba892d002a009c011801d09a222747c4850f002a009c011801d03de208c2a9882710523dcc19d820502ca228c80a8a691152244492f8f3f1ff623ac0d087aa9147154c0f7882310520cec10281650f5e0e8c4a2851b04c2133449c85692402256244ec37524fe13423bac227035e22ea35bc227035e3ff2268c95306ea24b449e84d10d6e22544a58c3f002a16e401185ab0f3a21a444e89390eea256244ec51f200a15d4454872f1be62302434d38d14d11ade35b89448f3b147c1d183a509420fec1fe829924e51dd62af86f703de106406c863d09b603bc32a8d588d6f1dd439c83a30b7a16ac423926f06821ada3bac3750a360e8c2b4870f1e9d1676397894a8a9b268c63f8cc689a3254c1ba893d0746153461f88230aa620a419d8df902ca13442ce851b1bb1167626886f703de154c41188290676081c3ba8a0e89a3154c4118829067637e40b287af128a07bc1d1851b04c213443468fe5113a46bc4c9454d92a624f400a8027004600747c4854d03de208c2ce88290676081c44a8775819611f43ce80d90e7b0e8c1d3895912724724481472b8dce0e0c33289f287632afc7a74375927a0e8c1d8873d06ea15a439589a1131a11ec2868869117224cc414833b11be154c7d08df90eea247a434c50d0746147446f84cd0aa6059485489328e571cf41ba856907461cac28e8f4f0d1a228c43486d10c1224d2434c015004e008c00e88691e82208c7c448a38762252a395c92d07621cf41ba856907461cac4c588a30e1e134a451c8b702ca20e68cc90468e5724f4287847b0b0e24f423d882906761cac0b288392792228a41cc56903064f24469472b905615a41d184d30d1a1ac441c8fc510563ef4406856921de1cac469483997ba22ca395c1710e551dd60b290a086eb0ec41ba89970952254c98d8935074618247918939075625121bac3b10e6e24b41d8873d12a615ac3ba89991a660dd42bd89890c120e8c00a83a7004e008c00e86e9216a235c0f488230aa620a419d8207123643f21bac99906a223ec1c08839133e15e41ba4775926a0ec439e89530eea236c2a689190ad60e8c1d38609123611240a58440923718dc93d49198ad60e8c00a83a7004612bc5b848db8762236a47ec0fb1ca91dd639e83b10ee922ee1c891b68eeb252c2ac81ef0ad6254c49e847520e2032c88a86370ee922d611391b68e7b0ec439c472b923a060c48c43b1a63624b449e83a3002a009c47e89950762211c937834103290ec63978953263600542de80270b56065c35a872b076222cc93088b5117611dc34b88d887630ec4304898f246a26221d8c3b1133a29a4804878a876340b42de85ab0d6a0e8c91a898911f611dc46c86950d1e1a6448d83b10456283c482839d09ce444c3ea43b18abe07bc75c8e611d8e35fc191816f02ce136c756873d07612366797858f1da91cae90d88e311b21a5c972872a9bab0e8c00a8027108e49bc55fc6b1032926562de85ab0e5e2dcc35a899512a5136e370856f0812136a4cac9350e5e11dc2898609157e26544a24abf8e5e25624cac5210aea00540138023003a1b8434b85571e5e140c2c786bf02fe4af40d788ea91fb23f44a949238aea375247ec92d127a248c80288c1918223f41c0902d278222fc9ea88a0924724b439890050aea0e9c2b284b70e0e152c0f489910c12144c49e847711ce159437b931b074600541d380230e221c3c937899f1c024054491837101da126c2248abf0956265471d4e01874608ac93589951d8d37ce0d7931e9bbb3b4c727866501f622821bac6e906e937662b484cc9bab06bc6e4c521263d370e11588569aeb211c1a1926e8a071bfc3d7850298ff0e8c00a83a70046158c250873116e3110c220865301d91ece5b88e6d06361eca460c1f103de23023d2c0fb0f4931f6370855f2326309c38080350162038c7c2924498a31e343ff8f4c988b00540138023003a23aa621c6e70cca1c7a61fc015004e008c00e8f88987b1a348774c3b83d6307e6fa907697ab1bac5e24bd3846205fa5e2c57b03ee42d25b9c56124c92dc67368e7506323ba257bce1f1c4e0ad471a4af5a3de0802577c2cd0c352bb62b48f4e957f037c06b8a3693ef171c1ef843a93eb12443ce49d58f0e46ba418c5070c1220c2409c191201917ce373862d102647ea11ec23d0be63e524dfd2271ce524be10e85471f45243e11593628d231824497449b921e307460d8c0f137e126c11589ef0452299c5749005181a1a441b68c068d230e2c28b86912122047c0d090d4937f1cbc60f449b9836034c4df89ef08ae30543978c1f0cca4d8c6068383093526fe60d80d30e5e307c361890514ce3e9c8028c0c921f2db460e89bf181e306c57481eb073a1f443e9833b235e304c3978c1f121e0e4c55692cb182a197407c903e937f27544df89ef045a299a4eacc1d16da303c5748c1b0a2e275460b872f183e243c1ac88d502a92756149872f121d26fe60e8c0f0e5e034c5b68c1f26e6) (ReplayFast.packedGroup 6 0x13d495d87368513016c2028d9b0c3a0bf41ec812300fd032603287391b2a0a545e580870866353a043c2b90e223672032c06504f6150c2a0853f096e12ec27a861d204a1cdc17e92bb1b2209f46a080870276051404990a480cb1ce43888d9d0606365429f84b50a6a366c13f82831b2235040cd8d6500ca01040238d4f1b2e112415c84bf084630e2032cd9500ca1d42050c4b70976091403280290a8614fc14480a1027603220cdc4b509760cd40e8819a8ea320ec6b943039b420c0c6ca46bb897212d435d473b829208da2ccc317063e01246b242cb862e0c6c466423b897212dc2eb916a82af05446b9414784761d443a987a104b60b2c2cc8da10e760cbc1a08d9302ae3592053c04109e613ac05380a1028e0fea47dc3d907be0f846cb912f1b3123ae1748d908093012492c43c38a7e12d429a83c291b304941768d5e878741841e148c5918a35ca466d1111b25231625a84bb039a065a45fc4231b6d22ee2108db8916f25243a248b586b61eca459c8b30912121451948b3945e124469846bb8bb21aea454c4970465229631482731f160a8a451c02d025601fa44dc69726f90ebe1ef83ae89c30e142704259807e09622d9c02d247d0b1616285b28b57156c2d545d18ba23e7a44ac08904ed1ea601f87a8911b142c9e5485b8a3227aa41dc14d2445208e2e7885a8fcf0b549f2456d8a1615b221dc5d108750cae19591a482ff1bdc0bf47dba4da03ba2f1c10f22b90b6e16d85e2818f031c9b447a58fb603ba3cec513269111b6236929a873f159c657400b873e002a3c1c47f1f99120628484808e8314243c145778aee404a391c489262115562aa91868ddf143449946b5870a4922357c55d0d5e14bc29691b5235d1abe2ae80d9085643ec3ff853110ee1c0233cc165087919b60f590208c5701048a242598baa473412c4339809e0ce413145bd849a377c77182811db116e62b38fd68b670ccc2d940c1848e473c0609257003a046408240c1848e003c01180c1020916ce13282630b4e003c15745ab88e61bba2c2c3191d5513462d486ae891b3cec27f8fa488fb154c0f785b3084e16ac507855309a2335c2468cc908fa1c8c2c2448d8aa6134466b86e707064ea408f84270b56283c0f791af197e3d1c65987230919134621385ab141e2a0c26883c91991151633585448b572a0c0f785530b5616ce5c68381186516ae2d5877519ad16ae2a9883b19a516769008c7c8a9b0e44335811f0a8a1c947e544d188fa154c9c044cd8dee11be17b8378884f40e43c043c98cd606bc1c8811f0a8a089427d90ac842308ac2529298827302bc07f874081df04e4077869c827303bc4ac8953187e084409c88a9246a251209cc953027230fc2af80ef04220f240f583a3108e49bc0b2868d040a1e2c4068fbd21de22a21e4c20d17a625f2108c94b127a254c09c80ef187e4f5444a89590abe453449c89590b7a16ac5b986b508fe1e7498d8945126a1a5c10843758b7216ac26642118c122362077c0ef027208341088953040600740118121127a225407d847f1c9a12b420c847f01f61bdc00a8027004600744a58f890aa63b2c268921281df08442dc85b30e5e19b40778139041a254c49e8023003a261433282030242226407d8e5081df04e44a9893d01de239c1018393111903be09c85b90b6619b42be820d12a624f400a8023003a080c090837518fe03bc1e488a10f4a15321e4c39311290dd6101931b1bba18244c88393113508461ba859d0b7216cc336892d06ea22ec09c8953127a084433289a30b1e24f44a9813911760dd449685b90b6619b410886651346239c1068015004e11bc98d899108ee18241e493d51baa22fc0cb899f02e639e21e4c139041a24f4011801d024223f44504211841a08444d1858f084e11bc4c842118d860e141c990b9110e0f24361820d0e6e163c475842703d2084453784e517fa11bc459889b245a261a237d2690e7a08ba213c3d908ee182498d8f2c86eb24b400a8027004600747c4904112a50a2e06b813082730dd4494813912a631140fb88eb08de0a2c213446f92a63114145846f0c5613fc0fb838f22820bc4110462b83ee23ac21386f10c55109e454895912ba145c1d18015004e008c00e8f89246a109c99a894488df311423786f11e7618ae2c58bc488df31142bd931f0b1a3ea4622428b988a15ec0d7828b1b9204e609c894a851731142378139071e0a2c4a5446f988a06bc09c857b06ea16e42d5896d0a424af45758922874f201c4418906827304e46224141835e22d209cc8bb0afa04e40a087330ad22f520a0c13927320e9c25b9275028224e4278893d08de07dc2be8015004e008c00e8f8907160dbc7d48225103a240c11380f9279a22520a0c13912a623344a2882310563ef42bd931f034206bc0a088a8827304e434e43a58d2e1bf209cc3a7096e49d449c86f1178a15a41c781f712a6143c49e846f23ee20ac4168fbd109e04e486a8fcb034206bc32e88a3074a18ac0a08679118918ae33c8908874b19e4452414182e606f209cc93d12a6143c8fb8827100611bc1d384b724ea15f407c9267238a19747d284ef09fe3cec49a83a3074a18ac0a0813907f918ae256873d046d109e361902f0fcd07fe31588050ff61574204856f0756454495881ff084d133693584cd116d23ae2ba83a7096e)) (q (ReplayFast.packedGroup 6 0x4ec25a911d0056004c00283c11a7e35f46b684211b060b8c02f802f05d208ec0588d711b0e09f445243c1896a447412e4005827e140408884b5223a001412ecd6d05660b8c017400585c60012015c4b5256a0f0a002c123027604fc25a911d005e050c01580b11a7e35b46c1802d0b9e038c3af875b0ec63dfc3f1874b04ba4bac411831706a20012015c0b1096a44742f083c100be004c01583d905d208ec071875f0eb61d543f18d71247235246c7805b04fa01fa088c13f028614040888d7c84a70a0412941118a0210fc09b81430a7e14d4221813b07fa04fc2c88d3f1af60f7420f8d31022234b221fc137027e353221dc56b088d094e01682528867001c70d8ea505663a32215c565253d0fe62a9927104010fd6297853116de10aa19cc1ef19790c963598f908607127c85f42efa3ba0662173c1ef0abe4e747f242db8c160a9216bc51923b90a26144861c8597003487942a5a5ca3f9214dc00f21a50a0e2af91af0c7a036455942738cba4a8212cc5db0bb23d3a12ac553230108d634b8b02843f020c0ef40f78d32403c43c887501ee2034877419b8a3210d20c2c45907ad060628e843482af06bc114821e8253157c36c853906761ebc10284cf0dfd03263e98398816f1bc43748376815312ec79840a78c7a49e4900403f807e22fc6de40a187221cda043c3f7218902066b58dc1097e36e2032c037006a358a02fc4b509e613ac2f083c1008e100a01fc41f117500260048597054900ee25a84bb032d00c625a84bb09ee13ac0ce81e2805f00c46c482cd00623624017861b006200fc6c4402f806236246d0802f007600fe1468d94807700c46c483391b2900be0188d891b2a00bc6cd85dd25ed00be6b280311b1236541468f811b2e12fc01d8d41005e12d427984f709d618041ef8401186200fc0db81df00be353c02582db04c6367418b83250302364a02fc4b5186214fc29a80cb00be34bc221815105f9017e06f8b3c807f13cc275803b0c0210046a08d9707be14fc25a8535136e35cc0a481511a9e3664221841f1a5d00ee6ca80311b1200ec19991bc807700c41668d88806300c40408d64806335cc0328d5f007600fc6cd80311b2209fc2f8805f23a20952018c031029a36540eb8295015200fc27984eb0142011c1fd854309ee0b9c112858f046901960438d731b2a00c40eb8d9700ca04ec030803f1b360ac42a084b9096e13cc27a829510760bb405480a700260f646a782f105d217fc3968d9104fe09642118d9d0c921cc2043cd95006201840238750807f00c403282b11b2a12d414d83f91b2e00fc2ea819b010235940438da1097e283c18f825d0f4e170c3a38f3d087610641ec80a9258606dc0c280d9238e353a043c3370d7502060188043118900c6141819b010236646a080b71abe04a402c84f30a7e118c6ca80c9052e021c018825513d227b43d38475265102de6a082e91b2209f4018827281033504018808105d2364413e8272810335046af805901923654043803100ca0ac42a1853f09e613dc0ab82831ae609543d38757016e365c04083d9096212bc23482ef044a22a2040c0310a8614fc27984f7010209640db8419046a12b411282ef08d102de29f84f307ea176c05b84af0bea11a2141cd4104fa364404384328193021c6a080311b360a0c12a87a70eae0b2c09182d707b20f8406480751b32353c2d988d91abe150427a873721e212ba16bcd9b0596350404380650a8213d41818d9f0cde367416b87371a9e236439643039b360b2c0918d4100620a0c12a87a70eae021c2a184f70606357c02c80811ae606dc11a82ef04490c0e6cd8d4100620a0c139c2550f3e3e6c13942cb9a8200c414182550f4e1d5c3b0808700ca0ac421f8d990606367c1658d4107b203246a785990832038c0578d5f0286116a2ccc3d902ae12c2181cd4100620a0c12a87a70eae10fc6cc879f1f361664181866f1b39166603f805904e6357a21fc3e1059701fc02c805b11d6357a043cd41006201946ca808704f60a5c14382551b3636443d3805b0eae0b2c6cc83e10ce6228c6ce82d71a9d0c0e25a83d907be365c21b83c0810f066c165808684ab01941588254810f350401880650562021c18182559e6609542e985cb062e368435d8d9a8607366429f84f30f3e1e9c7cd875704e6357c2318059025227a423b807e84e70bc41748d9f04e6364211dc5f504750b2e2c78d7283370bdc03240879a8213cc275828304fa366c6c8861d0bf60b2a032c4f309d60194043827b03363504141827d1b36364430e85fb05fa129c165d23b07f9066e043827b00ca0bf429a84eb029a051e0a78590810f36540438031007635040cd8d64810f01946ca80870606366c0a382fd052a0a1c6a08d91080a1eb43d092a9062e0df20a3d24f00ca0b2c6a78d95010e0c0c6cd84eb0572367432c8f77094a053409f837d1b3235046af831707c248dc0578059028d0c0e29a82970c3a0bf483e834c8513176c1fe408780ca365437b849b010e353c16582fd052a350414b82891b350b2e29a84eb029605242c842898606174c6ca82fd050e0b2c21f8d90819312d447d40659b2a0a241438d91052e366c0648d410606174c0188065059610fe21f825a85131ce40328bcb010e353c0648d4100620c0c2e9859904b61e7c3d38f9b0eae0a246c884338a82) (q (ReplayFast.packedGroup 6 0x1bf22cec6e103de0e643e887d30f960cec3d78357200616723bdcd0119ea454467e4763821e3782181c4070cd60c0a139d15f023600a207bc55f02e203da01dc03b19a5029e30580a6807700ec4008ca50ec609cc6a28b8d27aa283c5ef92c50c16335c3bd81eb00e20e7465f87d10faa3dcc40688eb0d7e139c60191651a7523ae7ee86d51966136440f9165199109ce01d88010ec632941398d45171909ce9ea8a0f11d6335c88b8393199207ac556839924fa19743e980f904e523ae9ea8a0f073a1f4c19d87af05ea305c12b877b8e5e33523b1c801194a00ec3bd8a0f192a1d8c8028b8d19ae0e44397839d045214840ab853b0b2211ac38b80f90fa61f5c19d876f026601b43158165184e33523bdc763192a08b45c681af0eea04340a0919f043a0dfc29d907d072a1f443ea8811101a4a0c7ee8d368ec707ac9ea8a0f192a0e0480293c124fa0e6466b8cc901f21f4c3358273867640fc139410783d60e04410406b820e01aa374c6e90e71181e1c788d284e746bc65f403b9506334c652803b0c0e1bdc1398763121e0dbc507849b073a035c3e9833b040205c41b68c5e8ec73294303803b171a1cbc3de8cd68da7324c1ce4273994a181c139803a8d2b047c6178f4284e71cbc1394607950632942138cd089bb07bc9c744538ef61df4408833b0617415c875425d8dce15c4229403b8076334a07ec22b1e7613c47bb403b80762a0a038c39d202e097201dc03b19a9019628f84a109b900ee652873901fa283c07f839d0fa60cec12e803b00ca01c212bc55f0c0d01961ce87d30676097465f855f0e620e3c378839d0faa3ef440687f517be07dc3eb876f0fde1f4c19d87d110061534664847f0e9e32cc28f84a106161afc27384e300ca3e9412b81250cba081c297844e861725144a085170da64b2434690190c020c2c17a84dd182e01b49b6407181fa283c64a8943127e01c207ec0fd0e6109ce64a900519ad03f6139868f01fa3322347c38d093e19ac94684fb228103f6139890f171a07ac49f894301fa1d8a139cc95205a2e34115845707220434664821104464a641108cbf09fe129c2a4872d04e632ca23ecc9508fa334226ec40307fe13ec1da8dcb180500ee65f8a0f045e23dc47c8c35176e123c01d40ff841a08bc0bf40fd834a0f040b781670ae6157c305839d0fa21f4c3ea8f730f5e203485e9167259203f407f86950d1e137436283c30e891fd6305907509ce4b223a7c51700ea407a36cc55f1e4a400a03cc6d900f21d3c3fa48d995660822466c33b11512316320849a918744644ea48bf8c8238d21fcc0df07f122ee31e84890d5d22e63d7833b234d22a60f788a6914b157c34c850285130a2420148a3a4860e9a108c10d0421223e100883ba0d204d241bc55f1ffe208e808902090031d8466847a7a39e449411147a181ae20823cfc1ef204111f623e8ca48ec31d845894799906e4762137c1af04de2f423b0c76119491d8e17c8bde8ec34104669475d89221e623a8c40f0cd6443460140e781ce4112380c4fd21a9181e81085311ffd181606b820080e30e743ea8fbd101a1f4c3d7833b0abe1b849e2868f1bf2464c380816f02ce033431c86050d2a4b2427386c500e2095a302c6050c061d1403881a704ad00ee1ce87d70ede1f547de80750ea23f9c0dc81350076181c0d181a702de4ec23a9d1e9074d1d4603a93d307391d2e2b085190c9a09640284747870e310a36cc51500f222e235dc0c70a9519a62d6932100a119262b886e70aba114e32b840908a5177e28c91e30bbe0142315c521045206bc0ef46258ac63f6a2ffc2b71bdd038e0718eff15ee0acc772401f803e47f22fdc51d03a228c22d0c4b5036a16822face45063a38b2129c3df04a517861d492e88ba71a7c5ae40f58ade4cb200fc01f002203d22e7c4b52755172e00980250339074e0be90511ea6082a0e2c1d324b20712006c019001a06722e1c0d71c2516ce89281048b33120c1d5842889a7001c7524041808218ac96c432b8ad23f843bb8aec855f15a4269426b855e0cac1354597870e0a4a2a0c01f002203b229cd1190f0d003e0078f0c832b07340218194855f169c2d48f8f055d01160228262899f031494244b781ae487223ac1710a2e2bd222dc0631ecd116633486cb180509fe74b8eb904fe3a0a21fce631cca19bc730442f83220772210c8c3111e036447f441f8ca615ac83543e1a4024b5c43a43dd891218f41fa43c38dbe189438043c18abe4e221d6c6f106d109f606c878f1002438c8d7425d8abe122406c863d07ea46ba11dd3031721050e2a990a91e6d04ee66c8f3719a504466f4842e81c72bdc15b82b91db5024605e825080cb1afc27190a680bf157c89e4051a4de3d549ab403b8a2a1fbc7de90ce8073173401c83ac805703ec5d140058a0210fc088813f0a02050c09b813b257a001401580510786100c01d81e509760a5c8128090805712d40a1813b026e14fc29a844700560b443bc8f810522100a015c2e9027e04ec69f8065027e14d409b81430a7e111c171802f01621064091802b01c60f0c1ec8d7100b604fc0a181231afa35b412e827d00bd038e03282e3005e02c420c8013047635c402d8d7d1ada09746c0827d07c2017e071875d114500ae20c825d00ca02c4071875b0fc648e46c34005822204fc2808143026e) (ReplayFast.packedGroup 6 0xf7465e43558706479c62142938a7607a496e4249980a408c1cb84e709ae4152120c8b9272d01be1d4885c80bb1c6c037860500ba090438d806f0726322438d806f070a07ac120805d0d5e15647d78399104249f427387d101b203e44089183190501be38d86af04920d5c149856500de148411485910fce090402e871b0d5e156463681ef0706189c410866501b2322424b8c8280df017438d83550f862a5c4b7806e86ab090437b835514e90d5e120871b16fe1f0c5cf42938ca20926357829304910a7e247813484930a7c1b7824104921abc02e829f0dee4e3420f429f99be1abc1498241049212f40cc834b1239090612085cb053e1c6a120c5a304822e441ab86af0452148402e871b0ab21a9464c8cdf03de1b9c2b289f30b22208433280d9199a125c66142418b46017438d824119311a961c18c988b471abc1498357950e0c5c2e583570dee0d56285871b0ab232644a8894d06a90d5e2e5865086ab07bc373838314d21c0c3c3878b0f962044385835706aa1c7438f86290d021b1c2d1465180ba1c6c64c824119bd172e1b6890c88a30e743328451212115b63328aac84db06bc11685210ada172c79c424982fa246202ec24900ba09b4509429f8f723262136c6af245a1c6c1c281eb0ab2330c41080df05ee306a0ffc3470132446a02ec249053e284c02e86af045a48b4290871b04da2e7c5df8bc70dce159483e8591177211ac24f81ff178109b6357871b08ae05041bf8c990cc2333202ec05d04d90a7e3578249052735145c8424984921c6c1c28293150d0926509871b0d4a0a7c3b58a5d0ca2092214fc6af08ae2a1c38d8c99199a0e0c534829f1885243602e87308d4b1abc4878b908adb14840d782f9021a0d248c8821c80df142c0be8559073a243484887d300ea01bc0d1833b1eae08042b6888d0d4a002a485c56f22692176203844090674a442c847e799321f0e1c1817d0ab219446fc4773870a2e423b5c383070a2e7a3b4c1eb03de2e7a38dc05d19c11b6e06f90728d7b13c409846a18ef21112349c7c32171197e8ba83990cbe1f4a33ec1eb070a131232fc33b0cbd15de23f867c822f1bac2b590df1f5600a408b85768cfb0a2c33291d30ed1198633286268cbf32740f7907b18cd196e1c18a0483ff19940ff465186760322322c385279d103611491728483302c36d85710ab212cc0f783830c4e4dac41083990cbe198433286930d4203343e887cb0fee09041d0840c8c0b0e140be93ce898b1e8424d4495892e1af222ac4f31ec9114627387d10fa6204419d90570e350ce62ac8338883f181424d43398e06428c2b641ed823e4e8209dcf251ffd04c60fb838b1039017602e872f027604c41bb413b80ba1cbc32d8131027607ac83d879110f60ce409d865b03d641ec3c5870b0f0e3dcc0be81ed026246fc5098cdf10ba131426c8cb7103e4594666413b8276017436c8b9083db196c09d805d0e5e48b436c813103da07ac83d879110f60ce666f91bf25a2330a0f6c4bd026204ec02e822d0e5e1ae4916899b178e2efc31e87e71dad017632d8cd900ba45f45c8405d8cb605f409d81af06721564328867d19b2141479b864508aa209c41488330d4a200c19d8f571fda1dcc83d8df90402410c0f4852f03da032c06b83a926f21dac67d896f1852194c20f844507b2124424a800b026633fc02e84508ed706bc9bc80d707920dbc620890b092204cc915845100ba002a33ec65125da28e232dc13118c519463ba813a867304c48df8c630cb63362098c6af0e5e04c466f8c990dc207bc357813b0ab212cc328823b17221dac5098339278249f41cc8cc3199a03e43e8867d0cd6125c232476b82461672328c94f0eea284c0abc2290a420e440ab853b0b2211ac38b80f912060634315839d00da4d143eb413186d604c2325c6510c951b661148c0882631abc09d85591836337c36c8b9103d604c411d8c990f421672098c6d9172207ac48f8a13204220dc12b878d0a5a1dac3ff8ec5198604c43a8c48f08fe32dc40f8ccc8263035c0988ecb01f21d44666491f8c7e1b645c881eb245a1a3c6618ccd01be229c2388ab28db3351436c8c988d5f336428285592072160a351c47f1d9509260b9855914d208140f58b9e827709243578a7502fa0d2c25e819902761a8c3978aba8d4712f437b86a325e91abe25e824903320d2c09d86af02e6247625e86f70d7246fc73a424984922a1a12bc33b0f5e095a124c2491722246e0f581730a16156460f4249849221a464c46af8e5e337a33ec407081e1fdc2b78ccc8493092409d448d892e313a124c72f03ee243c2a6836b02e6156466f8a13199a306c23f80d70c7e1abc4478201198601b403a878b0f1a32dc385884f094222342f0867c827704ec5438cd922fe2e4209dc13b12360d2c246873903ee0e3c378836f103a0b9417881a1036623e430391d5049223f418982f90292038c2d4826492370db439c491982e629d2488cdfb0625134617c84d0827712f464c8a87027629a2246c48d11f6242609f823692070e4447f91cf01de16ca47fc3910a8a047c27f822291fb1c4439c48fb91f63e92374c6e90e5904ee19d8829027523ee1c784ff21a923e61c781f706d10926626918f14d9065e00c81ad22ad00961248013004a090c0cb834491ef19ac0778dca91d704e47ec4801a022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e464d4071819204e4038839d0fa642046488079073a1f542b686090fa6420409c832f191d032633c80c9045626aa064c67901922a22181c07927064dc43e9868d067630049ab40c9845e19e4064855f0e3a07bc370904f14ae29fc213845d06062a0238ec13914f119e633c822b142a04e433c822b0612281233cc1390cf208bc09c830900f21a94357c2f917ad1a9630585a28193032411589ab019208ac50a8139019208ac1978a0900f218242b6878b0d4a0a9446a8c268d4b08ac50240c981922a2409c8679993640b45c940c9827219e453c80c914ad19e6197866124822e1a330c0790c6b18242d1c56d208d0cbe1308f7b02ca1a34197456d901a466446a86d087f319e46fc413982721cc211dd2d7074d04e609c8123047504e609c8730878308e41d342419fc235d209cc139047708bc0ef823a827308ac3b5813904822e4c66281eb0da60bdc60e42418de20e3434780c703d2090453f863d0e3a0bdc5334241871a1bc434780c70a8e07a4077855f00f2158428c8517048206941e0816526ae0c9434686ad07f2168c369893687f311643788dcb0ca2170435f82ad0c6a472a120c22b1712090417b8b6c8473158428c847725ad04e61ba80790ac2146434785150ada04e466783f9197104e628a868f00f2158428c8139150229f4304847706d6299c31f884c8273157c0f58355083201e428b81a5078205949ab868d0d5a178c11c888b127604e41ce45e388b21bc46e586510b821afc9d98637239515b603c85610a322e2c5c383f98c1211dc1e6879d208d0f567d580ac86d301e434c832f80be4e5a141c60b107104a61308f7b06761ebc46040f78d3203dc0b8853100be0f04430886480f301e41fc4117878a211a063c561096a15d42a580c7065a0da203cc32f022e0f5403c8cc319c232642ae80d90d4a07bc4104117822e04a428c83d5050615b46708c990d4a1b9c4f987b90cca2e442068ccc8adb01e409483d50506045c0918ce119321a94373866113e6197433290bb19990f5603c83d51986045c2b0851904f90f5608b81290a320cbc3758079096a0f5432d8d4519c2253c4a98b910e060e4c66643d58252045c28c832f0dd61bdc03c81230ac212d42ba8a8719c20f540fb836f1fb6126c76f8ccd01ae15dc23f80f9254e0db41a5816e87ab2e448cb877325390cbe09482838e5e045a094ccdf00f204a42af8282847735140fb8561096a15d4378854d0476152c06388f9065b0cb4197935686ab1acc9dc41df871607dc2b086f1178a4c8c0ef412999be04a464c8117061342049cb4129822e04a44a789530e62077e1c58d4503ee158428c84b50aea1bc411d854b0ed2104c858912703160c22094c1df00f22e4466f855f02520a0e1ab8cc2825301e466f885119c2253c08b8b730ac2146425a85750cb61d440648c990de21c0c66680fb0abe07ac1ce87d10fa60ca47ec833b02524f14346829283bf045c03c8123045e09c423585191722337c54381eb07aa326414186af1986318c1b5917318363b2c66640799426077c08b80790e5e158492e85e31b86243c6618ccd196e33841aa8c98884b1dd439840c383ee030a0efc07903be284a184c30920b908ee8f280ac83bf045c487846e80f3045c0ef80791722284c380872f19c215b4666407983be01e46618b9103d61b4c5438c1b205a0dbc64c41df80f2109450981170ac21cc483e822d0a322e440f5876b2062064435986ad261628c489981df00260684328823b1f5d109603c8a130e62337c3e581170d1e33342af8117198611c42048425272d01e608b87e700f2045c3978ce1073a1dcc3e88f73172246c45434079822e01e43f3d22d142501e603c8a128f97337c543811717220f5464c40798ed61cc428a86a7199a32dc23b80788a2b09841a08f7a80f32a1c39886a7199a14548cb807905f22f8a056c38d015a0eb23b5c2f706f91da60c985b882cf12840b344e98ac212d42ba83b325be128462480bd252505be2c78e3082cf09842748c488273157c0f587d10fa63dcc19d87af00be42f410386fd02de059c31f81388cc3045c28c8769045e45cc33083810f721f2c51d466197922f043b586608f974f0469e427d81b212242ae839d0fa61f6419d827d21fe08023e1c36f0936037c9df47ab82ca4a5238ec55f01be10b445340c9870203221ead0810f2a378a0fcc62507aa3eaa073c4a50ac212d42078625267e07e407391031f5510f62af833b0f5e4eb421e471b98a246ba213cf731216137c3d5421f835e089c42c821e87f3017466941178e6e045c1fc8769047633642a98c3317210fe6213877519b2154c8c68a12822f017401d87390e36109c2b4851d251633640c4818f02ca0dbc4a7871d0cd6254c60d811707f2330a38ec553172233343f8847b24e11c6e1c786f103ee4c8c21381af21aa017401d851d03da03bc26b87390ad24a2a213ccd9084e2a1a212c63d0ff61ebc212933725a109261bf82488e07452c7d586248e0308b499946c7998e128465d43f9890a0fe2357d38d1049065e0cb80288cb7063c2dc42ab9f5600a415583ac8ca323dc60146278cb63162064d0810191118e24b840f0716047c380846288970cec3d7844b235d181603a8cba8b9705c412445a386d62402297c68b11ed135e0c4818f224904a625a852f080e04a42a5435781b2) (ReplayFast.packedGroup 6 0x1084000842d84ee01e43619063272a4b22000c0130e5e319c009872f0842048c28c8561096a15d49da87070e1e3d3c7c882d70bd207cc2a584310c0a0002210c07923360e743ea880d1fba29f21e2c0130ac212d40fb86eb1fb60f1420ac36f00f2145c009872f0dee109c27390911d650f1600986eb0696048c37b85190ac215d49c3836f0936035c76f816f1c250f065028277142d0eee51b827714390ede2f4885a83ff089c0ff43af8dea4eca1bdc2b506f50e962e483ae814b1564052439fa08201e2197c473076d0c2637888f88073108c01c427fa46a01e213bd00500f109162ac888c84874e1403c41fb8a3a196a0efc1ff22c1033e01680ce82c7141c236413988321b3a08ec55b0859031e27c8d2680bb0e9402e40a58a16130a010c55f0cd9004e01080a5002601e4063820304e24ef442b846b1726158428c807917062e1c1f08b88818f031c010c11d084a008208ec0130ac2146403c8021277a047409c8cb909960be45f24139951204760098021014a09c49de885708d601e408e86a506121aba08ec5610a3201e453c8a7f07c229f2010c11d0042004c39882710ac2146444888ff12061da41dd84aa823b0ddc052c11d014a004c03c813904062e4a09cc02114290476010801304e211ac2b0851900f2157c0bf80a5023a04e40b193bd0e022e1c5c48b8b0a264b5c304863d079a102443a8715221e4b420b1c079002600840528bc2827348b45e1411d802601e40bf80a5018e4ef417c8546818f004c0108bc300f1029600981df0e6100860528013186a0084009827108d601c465c40a58042158428c827d19890186818833710250086091801304e211ac2b0807902fe031c0108b730e62047481881910d1a211c1d48061027201e45c18fe510ea48845c340618322211c13885610a3215d425a81af0c56494440983f7068e029400d886d00c21ca40824139986a058a010c0c7002601e40bf80210272058e2af8357073a22245cd4139802601e4063802102fe09c42358c350271034e5cc84cb16c9008608e8123002609c42b085190e62058c47f84ab07b20eec48185ad0042090c12385bb0caa44ac21980d305ea16d42d6861904860914091834d04fe1084709416384e211ac28c8c350ed2240c0388930823b0ddc063c01300f205fc2af82710ac214642f18d45018e40c40c886b30d5a211c3988357023a0f1447a8368823b178c03c8b73018e3514009817f03221584818868d0e621bc4423816304e211ac2ba84b5186a10c42a5904700e207ec40688f3073e187c36840c78bc60cbc00980790e6205fc091811d078205942af807906ae0e7462d80c70fa504763988d4516e609c42b08519095619a424a866b180613fc27d86c924a2105421a81890052022408e8276865f004c61a80790e621bc46a28b7302fe125403c817f0a32196c61a827108d615842ba84b5065e01c40b288f3108e44fc9dd45e38bc601e4009873103be05fc2af83571711178e00980790e6214648b98c3503be05fc138846b0aa20e743ea87ef170e1d3c5c54495869212520efc5610aea12d40ef80c28aa301c452d4547869a125630f930c83031a140c0445d817a44aa213c079073a1f4c3ea833b101a107c46a90dc87cf2a641c08a5e86b301e428b81eb06b20e14346933b1bcd0f560fd84130de5095e1c280790e860e5c94e81650faa13649ab880d0c25004e0098730838303ec0e04139873a01c43e990811731031e34c805e80e301e42b08519274d004e038801300f208b42b08519142a04e40f5839d04fa1f443ea8cc51ee6095c667881f0cd6125465c83cb018d095e406823922ca32e48f98864827308a45c940c78ac21464304848f0f39004e1848012815b182428983e68027004c2af8071045a158405690310322211c1d48a0506ae031c1308c90818f1a3403c8c8f0c12123c89b9046815b0ddc009c55f00e22dcc09c8357015a095c0098937018d095e0c882610ac240c43468079073a1f4c3ea8257101a1b44304836b182102b62af807902720d5c03880ad18b61a641ce87d300be05941e080790abe0d5c62d8699073a1f5440686d10c121f4c12b8c2d05ea1542056c071045202b40b2832f8abe01e41ce87d30676017c102869903d62dd2056c55f0ac24d5c7f5868d0d0a02b42c781e90a8e0e743e9833b0f5e081c53586fc827301c41168b73065e04e40098891018f0e342b092df0322211c81886ad0d66058c378851906d223dc1fb808b25f23eac06340138322211c2b090310d5a1acc28c909910b6004c1b4c65109fe0cdc0f1413980e208b409c83c102ca0da21e0c56125be2dcc2ba935703024c84364868526ee0f5209cc071045a15841b48165108e4d5c0c083a90d1a1b241168079180619ac5048139079a2832197c071045a2dcc2b0858f065e40c40c883550d1a1ab4130855f00f2224450485130bc50cbe03885190cb608b45b9832f04c20ecc7bd81cd07fa4c8419883d307a90cbe28c865b0de22dcc25a836902ca4d5c7f593210d0a02b47d581b10e060cba1b4c36913f10cbe03c884726ae3fac1d4868d0d923d9c1e5813994122834304851308ee3db2038c0710e6103265108a1b0782287a038c071151204e4038830914f101c603c80c900e20cbc26e839d0faa20347de856d0c12331465c82611ef6059461e432f80e2)) (q (ReplayFast.packedGroup 6 0x8740fa8fb7005222541a49094815708ec009825d01561cbc5ca40ab80f2000400985190ac206bc114872f04e24944235930b03120b2c22b889f146a228496b82730faa02ac38b42cb800208a413884ab0ac201e4009872f08d614640a0837f27364b5c65d425d8476004c000922d086908ee00985190ac20e7413e80710fa60cec11d825d02ce2e2212ec5190ac209f40388b870477000400982290e5e1b1c13842398a320e8c3d2870d15d906f6332867b1092200c4088906811b023412b8013000201e404693d5086a06f400985190ac209f41e041bd80260e7403887d30676059c89c408d847200040468561037a41f44ec41bd847608e40de8079000202344ec870117162e1c8a38b888477004c397808d172908e604685610a3206f413e8b88837b0004046922d13b2004c046839d00e21f4c19d8167170d034e19d8166811b3514000c23904ba09dc1ac80d31706034c2b085190026000494a81650472097413b86b11e9e0ea40c581931baa08ec7bd925d00f2249c6488a050912439489287d310c21df41cd81bd0fea0dfc0d08bd7011a4f1a11dc23904ba00040099295032605943588dd5061601442d6823b01a601e411c825d04ee1b0c165430b81a601e411c825d04ee1b0c6e182cb991e2414502425d8472004c12e872f059640b45ca42cb802608e4069825d00021cbc03c8517252a05945d0923d02a9097606980790002004c94a819302ca1ac46ea85190ac21cbc12e8cc70aba0b2c92e822b1efa09c42d6846b02120dfc1cd87d30faa0cec96b8df919ed0b2e009872f04ba331c0698a1709ba327212ec01300021cbc3588f7b1b86285c124c071197508ee1158249021108e60698239036b09dc53c40d380260db4000c23b0002034c1fd80130e5e08ec63340d3802608ec0008a550e5e10b2000c23b01a6000428c856124ba06d412e82cb07a209dc62a425d80f2158492e80130dee097436183c513f109762b080130e5e497428c83d08477004c000825d0e5e08ec185841522ea172a210c6c3084d10560b880790a2e331c2ae8c3b0aba05c42108ba0861708ec0b8801304ba000437b830b0f8601e43de8b88861708ec0b880790a2e004c12e872f208e3ef483b8b94847708ec12ec07901a600042b0925d036a05c412e84150d860c2c3134427881219942388453037a13947dd9107206a2012185c0790b960dfc13b81710a2e14642b0827d073a42443e887d303421a54408833b061633e220ac25d036a1584069925d0026105439785190ac209f42ae8171144210869c68df8882b000400983c18e5e331a12ec56101a64974009800104ba282c37b834b06de126c07986db0c821c4471a425d80f206d4009800101a6097436186f7078909762b080130e5e497428c8cc704fa285a0dac56101a6497400085610a3229fc13e89aa81a7097406981b507820fee1ac8b7484bb01e406981b504ba0f0438c86c304ee10544828fdd13f6203422b83a718d50f46642827d1405097603c825d0d86243c00986f70cc227fc1e2c36f084d0976009872f08c5034e0da80790a32158412e83c50f7a09dc1e88b9901a601c417c89da87a301e40da83c50f7a09740b8800100261bdc1e887c317650f4603c863503690f16009872f00f209740da8171208e145c7de856d20ee18245dd425d836a004c28c856104ba08ac1e085cb06fe473c38791dc8783004c3978079078a06d212ec1b5000214642b082cb04ba09dc1e883c1143609f467843c185960f4403883c087a306d4000817100261bdc1b7849b24124efa165c72f0025097603c85190ac2331c13e8635146906d60da823b8472095c52b41b5800201e40da8457045609c4235823904762aa4555855d121e2a3c0f7825c847708ac138846b08ae14642b092d711060e9c941890f152508e6009872f151506d600080790a3215840da89b31362120c9d341b58a321584038827d155100060098dd50a32158425a8575000212841dc82611ef60ecc624829b0596093c355870d088206d4014841102b20f42000c01307f61cbc0008dd500f208e411d842108a2118c13b835916ee2dac47486eb0ada039c1d38b7c88c701e48d985a288a3275c1ac8a02847708e403c851700260fec6ea81710476118c3de82770cc223cc5cc86eb01ce11445da446380f208e428b801307f61cbc3308bbb034a424211dc2390a320fec000856100f208bc138917308d6118c3de89df04762782231c001002610d63978a1684730fec0008238885b095c53b423980261cbc21682391562095c52d423980f208e41f3c6c320c63f7211cc07900261cbc30485131baa297c45e81eb04722ae484583e70dd6039a11cc0790472411a216c9a904ae26e21fdc0130e5e01e42b080130002370c1fd84b5085a27fc501860904ee15b44fd83a703ee1bac7ed8a00885b00046e18a0900f2004c0008dc307f605c4304883887f726c41fd872f13710fee3618fdd10be203440883a7250626d423189ac8003004c6ea85190ac212d42ba8123000230d425083b904c23dec1d9822f18920a6c12786ab0e1a11040da841121620f462e083d10bee0fea210cb7b06b2320220acc6904ee3202038c48f00e1000600980010e5e10b42108415002510b6091822f04e211ac2a882571515108603c842d078b411c2b68609197500061e280130e5e) (ReplayFast.packedGroup 6 0x4d74647411980f201c4005805d0aca08a4290859108d6000401d80a504ee02ac28486c320923dbc36a837f10ce1c5c3b780f9023e193c6798c3519f1037613b80a500e23152055c509037a182411486c31fba3dbc433837f0ede1c5c8e780f9023e04648bc80ef18d62fb44b5826e814b3514005c25700ba159413b800b24ba02ac647400b814a000401d80ab04ee281413b800a8157000401d8079014a02ac34d817304ae142402e86f706de126c141839d211e1f4c3ea81a706763d5c7de841f040209140dc80dd01be371a052c1b500ba0db4052425d88ee06f212dc80d074d06f630481bc84af0f9c03c40a580e229c2009c05d002602943978b9500ba1cbc2b2907d1976000402e856520fa48b412b807900761cbc66387db0a421bdc30483ab04da07fc30e871106e223147934257a18a0f6c31540a5814a08f6397805c814b02945ca423b8bc20912052c05d002608ec397805d0aca4974000803b00f22a2c0b98a69014a309465d878b07be466211dc05d0e5e3274487801380ba1cbc00941e980e22dd2083c05d0dee0dc4262400b924a002a009ca1700020174083803b0ab2004c37b8c9d03d2126c108d38d0f3d07a60f4837100b907a60f7807900ba000401d85590a1214842b2807117020e7411487d30faa164419d87ef08d646bc6fc8c8502ca12848b9862b236632048038c8a820f004c64e8001007621a454540ab8ab202ac03c401380ba1cbc0098d451729004e02e872f0026285c545895b0015023611e87b480bb1be403c810704ba041c046805d084a2e4a083c08d0026156408381eb04ad058e2848609219a02b2083c08d17260174083823b011a004c03c845704560e4408682110442088c94c81e90a92068427f84a70e5a19740b181730bce1dea0b1cab7155e2ad42b7860902c508ee03c825b047609769ea805c84b708ec0f5808d0026156412bca89049305cc6fa80790a1205cc83b423b811a01744878b9280bb023402e8a14820f338c046c05d002601e4046823b020e4f542ac92ab0b3a281211dc07900e2004c284805d0d2e023408393d5142e07ac2f681650ab227e49c589e3068e0bd44f7863f0dfa21e443a88770f1e205c406884f040e130490483a9038228243048831205619da0e0c521013e128488f83fc827711dc9a3410780f2023400980ff00f21a5c13f938b05f22982046c01300ba1cc40838071027648b41168775011904ee03c807113b21a5c1c886d904520f2438b91cf01de0464502841b10ea20349b7889113f209bc4f141078e62004c13f807900ba26ac52b8697072208ac08682112532129c53e92af14fd023603c869717122dd4968887910ea205c406928f26de05944768b6280bb017404680130ab20704083813a83eb0bd4262410783d6326c9cf810724fa036407c80fb198a4dd466741c180ba023400981eb00e231942ac839d0fa60cec810836b093504ee671805d811a004c02e873081a7123c861405d8276034c03c81eb0d2e15cc492805d17ae068c17a8c0c80bb01e434b855900ba0e7422587d2827701e434b855906ae4e2c0d1813b18260bd45ed413b80f21a5c0d1850903d617b40b2812301fe05fc2ac8071038207d42b185210d2e14242c782f50276304440f8ffb013e30540d084fd07fa03ec86b413b8c12123c09d8407081e305407d83cd06521d3442f865d10621afc60141f585ea301a0e0c0790d2e068c9c58071179e0dac5e541a38c7e2004010405d80f21a5c0d180790a121a5c2f6817b0ab212cc1ce93a50fa21f4c36286c11eae1ebc260805d078617342cf41a38c1e055e9db839c81a73b3c03c40c9a1860702046c0130e6202345c980710192255c0ab8c64815705cc05540c995122554005408d8e62004c04680c901a601e434b8b83271607bc3708b63106e0bd45b6408d80261cc406480d306a201e434b85590a1201c49c58b6305ea2db431f80d70dfa023443c887707121e3c40b87bf0f9a080426082bb1efe05ec2ea825a82771a5c304848f1f9e0ea422086371095034e36c83770db2034c493815681a701e434b855901a5032606480790ab209fc34b8a7901a71b849e240c984fe01e434b855900e229c41b58a670c7e04ec37e8531104502ae31784e714c9023641087890731002e03c81730ab21424847839d09ce068c0d387d30faa299419d8f571f7a402434d8201048a06e41ef800a80e301e4000803b20a2412c40c401380760006055825700f202ac8028561000201c483e8013011a2812038c07100f202ac009808d0002401406489db17362e6438091471739032603c80ab200a02340008561035e08a4928930b02ca1d0c1bf8141140901c603c80ab00261c640468001200a48b428c89db081a0322009c07901561b0c0468001002614642b0900500e24b7c1ce827d0fa21f4c408833b02ce2e6c4b48967035e08a43d3929f06fe42e467c407180f202ac802808d000214642b0839d04fa01c43e889651732258c67881af045207ec8b987a719e60dfc10740ab80261cbc03c800101564f5404681f501a6288418193710aba1a347bd83ba81a707d400985190ac20e7413e87d301a6331a0fac079000202ac9ea808d049228d4510838127064a743ea84e723d102ae00080130ac208ec055907d13b2158483e92df1fbe08a439788a1113e06bc959818909ae))) (q (q (ReplayFast.packedGroup 6 0x59e0b380130002281c2b28171036e00043878ca9258209244828ca5193e0b5c7bd81b319421a542108ca282cf0dbc009856500020dfc0b3925d191a1b9c6548c9f0a2e1a420b3c36f06fe004c00081ed140e07bc0b8800119524b0412490cb120a32944408c9f0676059c80d8ca084931b0c42242438002315a11ec3571941084e28587a2842307d40008c570002004c6548793195507d639881b500f207d408041ff891e06f20fac6f7093600041b78127007632a411486f709360dbc009800118ae1b0c2ac800102fa414434f880f0902323440886090cae07fa093c001195208a42b28001002607d409381ff994610ac64f4127889a03bc33286c3045206bc92885210b2211ac00081270f4e0dfc39088810676084467281ff20fa2862108c00103de327c61a8649194107fe11481af0002339461a92b319ce059426b855d01b2439c10e41f5845206bc92885210d8615d498f81270f4e0dfc0f68ff5219507b60008c8c83ab000460741b58002329a0d3c48907ba2362093c001125504060008b8480f3000453d4013800232b2005c63d153900061cf80130002002c0db8127041a08c40808079040640b460c8a11192e035c23a836d18c1049e1cf8001171e049c1cf8013036a040400580790002069c1c88c19192e07bc1ce86d30fa61f543eb8cc1067620344278a6900761ac47bd8cb51fba182435f85450dd2332c32e9194836b0db40094127873e04040938372834f00040ea827719b9049e0008c61001601e428b81b7000242440d08131171d04061cf801306e20004005807918c205c414182f517c102ae0d981f3103901ee17c823280bb1a3434b9031007500d61c6873680170e7c00581a700f20e140f586c30002408c1cb92d518b20fac29386e50dc61f443e984d9035206ac2fc92cb0676422c10385c70bde00d40578947116d002e009805d0002069c0da800b05f22842005c00b000201e41b681008017002c03d82f9000201e4055810197c24cbc64b40ab869201e4000845918c22f843058243271600ec346851d0ad22bb40558f991dc60dbc1268c1880f70004508405d8202069c02e81ed00024c9c00580011fbe11f42ac81eb0f4207d202ec1ed000201740918233001601e403d81a718c2325c121847d0a3a15a41c081eb000201e41cb83eb0fa21f4c3ea868d1ee60cec7c88213235e059466082011ef6049c96b8cb483db07b41b6810083db0404000800b034e3184121839d19a21f4c28e8569067609f4660836f1832035c10081650e1e3e4a0d3c00100ba2e3a080c07900020174091823300f731745c7405d873e01ec005805d02820dfc1e7807900024b3c64b405d80ba00045088277192e07b49d08ccb01f215da02ec05d000209dc64b405d8e32000402e8c1880f70e7c0058001036a1dd4508800b020206d403d80131fbe00ec2ac81a70002084464b41a7879200049d080f903fe332a03dc00b020206d415883730002035c39c83c92742069c07c803b00f6321c0ffc47f20be0a2a0f4c2b105f904061cf8100834f0e2c0fb86f126461c3c0f680ef274214742b484d71f2104060d381b500161dd40008a11001607a408081f580020dc460c4101873a002c0f487d306761ebc0ea81ef235e000403c8cdb1982157c20d8d47020233420f4c775000228440008c19073a0f243e987d506761fbc17a800100f207540f791af03d200ec8e18c6083d3000403c8ccb17c23304826938b23e632d20eac001192d04063468100836b000466e41a780024dec60c4163a43e46b208cc0f30ace3b7a083c6bf0dd104062b3903081a317dc055c2590c31029624792d680f7487403c407189121eda02ec36f0e65002e1cf800a8027000439c400b950a000605280790002002c02e801327aa00ec2ac81eb0dee02ac1c28071020e126c13b8aad24fa208432e866501f2037c549903f152101c603c800b0026080c2c7835100f2002c05592c5070a1b0c00982030002017401d8559024607ac37b80710afa041c24d8399155a191493e8faf10421f443ea866502f605ac27281ab01a2037c408880d0fde040431687650ece1b8c3e287550f9e0c1403d8163092605340ea41078156002c03c92c500264f5417a8a608157017439780790016004c9ea8a8a814b0004005803b0ab207ac1244013801607ac0008013070a041c5078559014a046413b927d155a208407c865d0cca27c481f8a1e814b02ac0524119802601e400592c5020e0bd44f140a5814a041e009810700ba1bdc0058079000200ec2ac8277070a07ac96281f517ad041e009800100ba002c01d85590dee0dbc33e40dd8ab2157465f401380ba1cbc50b805d0e5e002c000803b0ab2004c0f5820d247a041c32f40a580e227e2009c05d06da01c411e8c6680170294009800b04ee2e0a052c0a501570db402e40a5802607a4005c05d0aca01c4000807900161484114859100760294055925d08ae1f6c91680dd200a11ac6348cf319e207fc204937f17d503762848609213e48b422b86c31fba20341d3896b19f24a443a081650c5502ae038800b035e08a402e8565014a02ac06e8079200a14842c8846b13f6286c94f8c3526ba287c4f28a1c81bb01e405280ab0d863f7442f881125062812055c07900e2002c02e8565045214842c8846b000200ec0528277015606bc06e81192416) (ReplayFast.packedGroup 6 0xb1e05d82c71ef110d61678f78805b016c016442d8a7644b2070c48f116502be057812501c110a65298075168507660ec81c90a0101fe6818ba6805b00b403f40e5856600dc07244278922121421340e18b8a108c0704427891628ba212d2971611108624484831391107e6258d35090634e220ac19110b510363dc8b54881328f45628ad515a20fd41c186e721b50fee43e8a4e87eb2b443048ac887db19945a943ab969a0eac5a1416182c2152a1f5c667163a0e1c59b43e796661a5c59843dd8d2e4b921edcba50c7a2eba1e8ccc707a22e6c1c18ba487a30e141c38ce687930f2424d864116950f2631f9162867f0cfc19e8f9c809b37f42208447009a0f1c2d3800287870f0c93743c5908e0f0e21b8270878300041cf8ca88417000464681ef04150eee6758203172d0e9e000855d0abe345a105c001191a0cbc440833b041632821cfc001170a4b84646439b9a56080c5d743598ae2000464686e7065e07bc12b8880865f1b9c65490eb1945095e0b98559067641b412b432780022a742ae8001153a2a8c54680df0c821b0c3739155153e115c52c92f1060b233444042d78ac615c421d848d080e2a7c40d888721d509fe0f7855902e608142ac86e703de15c400087870f161e44408870b00de195c24b8a2684cf33ac67281bd19d109268eb8445088214fc90242418ab24a3c40c870b0f2221d41048531231508e60038e6281eb1b9c07a88810e8d074e2a090f880df12cc122806f0a65069e2af863d01b2069a0dad13710e905be550869715450466290811882b7211c28c85611f7104660d78870820300044ee80d91749004e009824281bb037c71a4013820203740008013194d03462b484b505620cac7a7805301c5004e0098119000232a4158837d0e221c3c0db834b0aca15d41b986eb049200ec25a851904823e447a782d7053605640ad85cf00a6038c319930104e212d417c82df029a059c06885bc82cf00045ec4119802606dc1a580011952092401d82b106fa14641b986eb0aea04641208565036e1c3c3888f911e9e0b5c071815902b60b8c1ae85cf21aa08bc18284310b2104e60b28166824f14747f0877704f103760da80130202049c398856503d6000411c813901ba00ec0b7852103a6048c83e93d5045a09fc6858d150b2205f432084830aaa127c2048d1a83a707ac000920903a609fc638864104ce46bc2448c730f1a1dbc3ff884f24221664391806d268631ba0e9d20903d600040be82090f0e1e2c3c6870b0ede1ffc4279051145234543208599065e1c8c24492111a164d3468d416f80022a8c53981d3153904e62b28001027205bc380907d27aa34546858d1b0c82157406f848308121fe4629416f8562090428c856503d615d40008a73153a19042ae80df040e1e1c88c8a8d0dd6168428c85650e1e1c448ef8e451c420c6c716413983d60004904813902de09fc638864104ce46bc2448c730f1a1dbc3ff884f242210a4391806d0c020f7c99e416f82de0c1690482b101e609041b9870f0e2209f67058e1d08660c6c1af8e1082df482415880f3000205bc51286410e1e1c449ab81cf1c6905be158920901e600043879357039e05bc2448ca082730ac41068001045e26bc54e86410e2204e211cc239000209f462b4239864e0834398851904720c12137c48f193d08e615885190aea00041b986eb02320e2c1ac838b047228a444b8a2704de288c289860908ee0e9c1e687ef07c61c3c906438b8aca1c44246435980021a8c651430580022a8c1178304864f48b403c430b82ba47f20e3c63f0c82345a093c0130202000403c8521024e071c2b2830b0b2200ec2358359064e2de45d68ba502fa142434f80df03a6190485b432782020c9c03c43598a42049c1858001186a45cc1ac8327856235141b9430b800208a41168b79175a277425b8ba8838f0ac41be412780020c2c39881270e024ef41c5412786161cc4158824104e200041cd80f3024e2de45d689dd174a035c2ae864113ba15d4387871126ae49bc7228e2107520c6c4298e2d1c6a18240e3832717461a1c1f68fb0824f049c398439b8a420c2c3988001186a45cc1c5c359024f351409343899452289c12e8a2286b32eb45d3825d17450c2e1588001045208b44ee80d706fa0004114822d13ba23bc47885210aea1c1c387811926ae073c0b7848f09122e8c1378ba4860b30d48b982cb85962a6a181c5190aca15d42a081190e0a0b5a165c25d153d0b0632084288577190409c428b8002035c06f8a2d245a34620b3c3f50415040608081670516301c60c849b2052306a0aac1a503d60b040aa852721250a2e080816700260a2c0008ca919564b841b78c8c8517000462b90291951060628e81811f21059e0da81010e621bdc0b3849a84ff31dc9ea89fc842b12d422e41678002315c009821502ce09f601d81eb0002470c6544215800209620b3c1eb00020dbc35a821504ee09f40b38ca1118632320b3c0010ca6327c65184a102cd09f628986092626323213bc001195109ce0008c9e84df13a40c4826084db0d5c673425994f632a49ea8a068423158c16a82d3091907d606381e48203090c10881f5020206d212bc55909663d5c3a48245080e453a080c0010202303a0f6c0751a15059e207935e820304042b280010026059c22b925d1952328c64f92c10ea5)) (q (ReplayFast.packedGroup 6 0x293c1ce87d31eae44042d58b5881ff153407586f70e6200042dd85c7096e03fc4e1852106d6158c0008ae90c7e12349c586fd15b221e443a887710f60d1c3f98817101a213c7f6839906fe174c29085570a124a3c26081650752078c0e084ff161a45042478674891b1a3434b9031162503fe37b800101fe12342e589ba8b8f16ec2a680eb0dee168e39880011386171c37b80010b9612342908b090002168c3e987d50f5e20343f7841b0ba716d4589848f0c12064489d45cb800206dc11780ff073a30d43ea8ac90fde3ef429b45c78002273c5938ad103e20e0493e93c101f24dd45a945bb8a9a03ac00084950b7612dc26b89c306d600041ce87d30faa1ebc3f78fbd0a6e16f434b85b48b7b1bf431f8ae88b7703ac2a68495000212dc26b89c300020e743e987d50f5e1fbc7de85371612000420d85b5961a1454589454d81d615342b6c0010ada12da11ac39d046a1f4a2b6c9c300020e743e98b0f046b1ebc000848925a64b442b682348b574794154c2a90611153607586f70e6200042a6857706d6196407984b7161e270c5618ae902fe163c1344577800215dc58485a380024e0c561454d8dee00042ce836b03ee0f242a6839d00021f4c3fd87af0dfa168c34b8b0f0b56272c50784710ad916ae3d787fb000212249a0856d15e1168e4e78af3169216ac5a9459d873a15de0008b090fa61ebc0009201161d1236000848d149d029e24480a68adf163c70d456d8c7a4e421d9d08f073a05943e983b3108d030617080c087670ea41d94565882604821d9c7fb0f5e3d821b3c3670d7503ae249872f09ca124c38980eb07661cbc1148fa700022c5c11484258a5a0004212452d8d8600041ca87d10faa2044406928321723f74591929f163d0ece249872f00020ecc1b6852d15a2152656a9005158914b607580010a5a08b41018b168a5b124c1b680010e5e0fac1b8849b163600041fd847d8f722c9a1fdc0010f722ab41cc89c50cba19943e887d31646204423e87fb0c5a03e4293852d207e3b1459043b389261cbc389870f01d6148400083fb06de126c2a48ad115aa2b0436183b3245a08b483e8acb0b222b241fa864108d6348a1d9c00113760e74160c6c30fa61f543fd880d264a3f745678ac915da0ecc1d48acb0912036c160454989261cbc0008549163515764068609091e4b5c2e986d08aa311fc83c454980022c5c1c286c3072a1f443ea8811101a42e47ee800120fe180458887b116190fee249872f00020fec58d453b80024b148028ada884300043dc8afa87f700042a88b16875b0e341d640eb896e0fec24987110a760db41b7849b01d60d2c0fb8ebb000e0d7481b40eb81d60fec20484930e1e1c44389872f0a760dbc24d836d0002163c2c6822b01e60e743e987d50ff615742a493571e9e05941d491990c122ce44e4864108424ce22aec39d0fae213c3ea880d0fa61fec28b80010a8e19042ae89d30912236a2aec6410d864a2436a86010f620ffc4e583a909124ce22a3c001161d14ee249872f0aa9135629d8b288277213c09d44098002294452487110e5e151c1b6836f0936190448780f327c20d2c71a43fb81d6124c387872f09ae15741b6836f093600041ce87d50fae3ef426a884f26ae0594813919915962b5430083f50c824a243d88acc84d3122432088da81d70004249870f0e5e0fec075836d04d230d4101840908ae2c6c2a2c001200a14ee58f825d164509a6000822b04d2151a075c0010a8a30d442b8203033215942b684a50a7603ac48783728adb2b04567869f235515960008a53147e28f45238a4d0d86115c7fc825b14951516000822b09ae0e743ea8fbd09aa3dec9ab8165204e0fd48cc44d59f7a203400084d50a8a2b049928ace8abb0004134c55d04d22b522aec001200a1ef456243fb89260fec397836d0aab000458d80010aa3401458445478002294c8028a4287f7124c39783fb0606145c38780010a8e15249ab8165073a423c3ea84e7101a3f7458645498a2e00041ce87d5101a1354361916f0a66241459e869f15fd151e7bd8001073a1f5440684d515f24c94589453393824c9450744d59f7a20340008b070a662d72214c00113a640144e243038e5e00045298303186a291c12e8a4b092e103c08f84d522e50c0e0008a3f0e5e294c361858f200a0e7452187d506de20349928fdd149a291c1818c4887f700041178c3507f60e743ea87ef1f7a151c3de846d0852274a2a3c001137614dc564454580021ef4490902687f700045298a3d07f641fa29dc10d02a514ce34f85328a6f182403a848f23d514ce0bb90ee892b08a424a406f8f161e44385806e8a030e1c50c44f980022c4a274c001158513960008b1a89bb3fdc0ba85570d2e145c1ce846d274a1f4c3ea86c50d823d5c3d7880d098211cc97786d10b920f7c26cc6df0b3d135e0008a40898b2cb444d8b2a8987271c91a89ae890312046e244b780022c5a253cdd70f0a3ae224ac5210c560cd488d449380022c62246c00114a203fc51e44818bfe379223ec385259511d601d8b3088e7155c8c5446d8a2e0694846446388ce119427685370b2111767758f2b057238fa228c451056a0acc72144539e0a38a415c8edc88a33bbc15b8e22889b121451243a580660e92187c15f061d107e696841e802f005c8c4444b89ee078a21bc3b31ee1) (ReplayFast.packedGroup 6 0x203432b90d9080e3f745d3865d08c22e8a124cc0f03de1564284827f02ca092410280f324121e1c71a91190c82331a13fc1e303424b047e38cac849315640b28249040a0ea43c5870b208507fe1a8823d007603ac07e87110e0e1c4c3978371181e05ec0ff8173036e28b413f8a2501e6482445f41ff981e15642848aa7135e1b9c19181ff153a122498441ff986a2a6c0ff8691153e0dfc24b811f25310c8e4d78a59031b14e43cf417b8aea14843bf81dd03ca063419e84f7036248140718dfd0d12495a07ec48d001308f407586f70e6200240bd83b3066e0cd49ab803b054a03f4116923514f503f69ab803b0d2e1bdc10180fd191a0dac8ed8c0e81fb1a5c9168c8d06d603f46078a590c7e0c5e9318c2a854b4934191417b876608f40bd803b0ac2146425a80090dee1cc40758575054a163c116822b062e0ccc19f8c8d0de20dac2d08c0f0cb2038c1b2868f06cd0cce18b86f70a2a0ccc1a2836b181e18fc1ba816526ae1a3437e8875101a1b443048c9e86eb145c2af8c3b174618248cc878b10ea415c7ff43458a2a158428c837919ca132c5f443338dee0dd428a8419115a2a3419986f106d618240738c0f153e18fc23b8f171e32116499843178dee0d4423742a5847a05ec01d85610a3212d400486f70e6203ac2ba820310ae0a9418b86f106d6030c2d08c0f078a2e941ed80dc862f0024138856110ae0cfc23593bd047a080c19685190dee1cc40758b9719ca339c96b863d068a21d49b242a5801208f40bd803b04e2158442b833f08d64ef4101832d0a321bdc39880eb06a20de418b83e7054a1a341a243e785f62fba1a2c3451efa064c1f0c5ad12050c5e5d183e1174905ee11e86970a12157c00486f70e6203ac18b858f045a48d40bd8a8d06d6303c31f86fd10f221d440b880d09821b441d486010c120ffc54d417b8dee0d4415283790c1605ea18bc203062e0f9c64684c381fa2e121f3c3170dee32341b58c0f0cb218fc75d436999ce4b8c67243178d2e1bdc1a8924d105e0a941bc81650c1607740bdc2fb14c5002611e80eb0012163c0bd8337066a4d5c1b48b3107ce155c18b8d470dfa402c58e43178a120c5a1b4c337066a4d5c01d9235064629ec24a8a070d2e32341b584e3181d0c8e53d834709b905ee075817b16150c5e43c8875102e203426086d10752180430483ff165505ee2af80090b1616342c7823d0dee1cc4075831700760cb40bd822f06460ca450c835702d50ca618482e505c623ea191ca070abe0d5c194868d054a18241914333953a145454d43298abe0d5c9ab8165184e1e2c0528323993e1454650417b862e00ec37b849516e640c40c8868d0d661ab40f1911f09fe06c40d6817b0646225c1b48a188647157c37b835706460dac60781a311de1942191c37905aa0b4c4af8ce70ed221fc223417b854a1804304817a862f48d42a3836b0646286418b84c286470b4c16a836b0d2e14242af835706462a3454e8fe521a21112191c55f06ae0b4c16a836b0d2e142424a831719ce2e5c1088445088e07ac67483a9080e11fc2608329101d0c5e34b882f054a05943008609223e05ee2018c9e82d72a3467382ff0a2a339203bd03103221acc3568368801308f4075807716160cdc19a9357007648d419b833526ae00ec34b850906660c8c18b854705620dac16982bf14f612541a384dd14322e5c0f585ed1d223ac470e8ea902f605ac066800889bb1a5c15284d98c162f6203bc0eb161608f40758077246a00ec26e82d5059a0b4c15f8a0704e211ac9668dd71d06384c74e807306f501de26c803b04e210bc23589af09ba0b54966863d153a30d454d860905ea298c30e80771bb51376138846b0dee303c1e2863f2599136626e854706d6136454645478d2e303c53d8a07092a138e0d18b8489bb1a5c37b8351054a0de426c860b26b5136634b81dd06823af20e9c1650e8106de0db80d71c26074c72f43c58cb20f141a083c2899b473c2d9448d81d632aa0aac3870b2e05541e4c7ab00750ece0758b0a85ff123c03a8dec847b03ac65441c1953a0d5c4d7413b9a2a2ccc45d8a2881ff157c11e8a0681d703fc1d980eb0dee1cc40e084b70ed613a417f836b0d1e1064000839d007a2ba458887d70b6a18fc09d42ffa45a000417f43b381d61bdc39880ff038212dc1d983770002151c27493d5148218f42ad80010a2e2be434c92d30d1e472c4378b110d7e138c4018471269e300a1d9c5770dee0dac00083c909d24f54520800123761a3c5878517000223245748b1109ba11c41d98b12838303ac07f890f099903fe075854d01fe070400084b713861064000839d0fa21f4c3ea87af101a00f426c86990dfa1b4430086090cde167c3d884a10919167e0008b0c89b3000457c403d873a1f5440687d30f5e3d5c00085570a121a5c9478473179a130437e86d10dbe1b74362803d0b9a2324304859e89431284761448d959e2fd45a741c181d61bdc39880ff06ee0df436c8001038212344e089a721da16ac507448d81d61bdc398854d01fe0ddc1be81c10db21064000839d0faa05d40df85ab149906fe7de87ef101a000429b8b1315f22c3434c91f921dd05d60008a410d2e14242ab8001073a3fdc9d287d302ee05d427386c50d823d5c3d788c7037e130423986fd0b9a13620e0c6f706ee1b641be8001160a)))) (q (q (q (ReplayFast.packedGroup 6 0x28a46958c77154604ec109803b00e6163c11782ff1a1612847bd8f8d0d0a0aa2039cdd7186a07b2038c0090afa004c3978377016e03ac2ba85210db232a403b8c79130225fc5158baf03d6470c01d8561018e163c03881fb02b2037497f914902ca211c0f183bd00e501c6515821500e2345a06ec56103d6148406e878b100e08141008525019605640bd8dcd025639c20bdc1fb12fe26040c484c90886104c20792931a3a343423f90c682b312d4290857526ae3dec9dc81c31a1a4c64247908681bb158440680a501fa3432063c4b503ba07946e78165031e06840d880c71f5600a406e854b08260e9a03bc0eb001215f4009872f06ee32a436c852106fa02dc2ba80770b1e162c16a82cd02b227f444c889713ba4a040f5803b02f605949ab88470302078c4df92ff229217940d881ad0c7a0134512417b8d32157c02f820510c21e44368887b0c124b4c51180fd144905661be837705a605645b982cd0abe15f400986d90a4215d41ab817b02ca4d5c423818103c64c8497f91490bca06c40d6804d18e248a4247847f1a0a344496f82ab05da3d120bdc55f06ae0afc16982cd05aa062c5bc8ba50d32084402f8ba710c211fc9b78ee102f63c620c5c55f06ae07ac102878b0f221f2440680a510f605ac34c936f06421b4437e867302f738c41bd8efa82d731c407e8c6e82b3269435c8df11e3604ac71c404d877e013207ecf7b2112128203bc55f0afa004c36c85210aea07740f28165034213dc0d8815905aa0b4c03b803b0ac209c45b9818f08d603f44fe88971f5600a42a58413144a2fc417a89e681fb15d496680dd11de3eac014854b08260f6a06ec1eb1bae08147098125054101de25e869726b101ce0d881ad009b0f54014400981d6002458540259aee3aec74192050572384a004c009047a03ac0128337066a4d5c01d804d00e601dc116822b01ba0db4546891b172d0376552891b175d01ce1a8804d047a009419b833526ae00ec075807301fa1c44389872f06e2303c06e845724ba05ec0aaccad02e60d6410540dd81ba2a9c48d8bb081bb0d441cf8a7a80e703ac24a93d51709013607580fd06da323407580fd06e2303c39787130e0e1c4411e8025066e0cd49ab803b0ab207bc026849500e6163c122407386e20db419b833526ae00ec2ba8c0f069a01cc0b98a7a80e708e46b082970c6210fa026cc0f0ab21424039804d045e30d407980dd123605cc4ee91c1174903761918aa680e70d1c5c28cad09b24c4a012c0eb004a01cc062c36d191901ce039823d0012009403b822b045a162c2c680eb0aea1cc46768baf154a1bc41b5891b181e00ec06285151a2e19640e385a101b9031668684cb05f22fea03bc0eb00ee1c4c397836d1ed233bc1dd8ce50d86115c7ee825b19d101de075839b121e33b2012c073047a03ac2ba8351004a163c2c6858b045a08ac07e87110e0e1cbc1b88c0f00ee00ec94a833d018a14542d080e31bfa133c2e740c5818a2e140aa8cac818b2a9c54d8a590dce0e1c289869080ef08ac11681ef096615640268077123605cc5d882050ae21b9c3c388110fee195c203905b174d01de2ac84b3045a07bc1a88aa70dce0c9c0a482d6809b14240b5891b154e4c5454d402586a201cc0758575004a12d428c8561277a215c19f80fd0e1e1c44383837100a2168460785a70222038a012c073047a080c0f7835101d600ec2ac80770e1e1c44389872f06e23da43ed8c0f018a00940b5845702f605cc0c584a5009a06dc06580e9041204243c3837f1022432c65641b78d42038a0c5c03b08ae05ec0b98c0f0316190475d418b88ae0d441058cc682f70b2c553416b8a1207bc1a88a5917622e8c0b985710d861b9c34887411fba0f4412b8860818b080c916849503ba2e940e98ba280ef11bc039c00901d615d40bd85190ac20cb403980c50b1e01dc388870706da0dc47ef8edf1432303c134816a80ef03144bf873119da0ca403b822e818b062c383836d06e23b7c0628a1883171cc45158ced0de20dac76f80c58b86303a039c17b0ac2146425a80eb0aea0d44039858f01fa1c3c38887070e5e0dc47ef83b1252a3b7c607822f067a064c07182471bfa04442e7843b0b4e16bc2db82190436085c02888350d9a4c1a039c35102f6158428c84bd001203ac2ba842f00e61c4438383711baa4a5476f8c0f067a062c0c980e3048e37f42e780c503fa0b84266407383de0d445158379154a0ac46eb807300ea2fec686825f186a4a7c7418d171a3a1ea438d417b847a03ac01d85090ab207fc0bd858f01fa1cbc1b6837119de286460780d7036e2e5c24a8a8d02e60bfc1008ce50f161c2c11d9008836f1b0c0f582070f0e1e2c7b98803101a1e0c36a8fdd19d218043d88ce482f700ec07582490e221c1c389836d06e22864607817b036e2a32124c03b001203ac3988a2b19da1bc41b58c0f04922a940dbc173036d09265158c0f01ae15d429081dd03ca13dc70980f30ac648120ffc23d0076156400480eb03de07fc2c7858d0b161234388872f06e2303c124824584fe05cc102878b0e16402412286010c120ea41ff8c9e84ff07bc2ac84b3154e26bc2b886c30dce1e7c3c3878b10221fdc406865721b2101c7ee8a9f0cba118454d4249981e07bc2ac84b30aea12541248bb113ba15c436186e70f3e1e1c3c588110fee) (ReplayFast.packedGroup 6 0x5641b4879b098901760b48ba48043074c00480a706d60084069805d036e105427c405d8ac600240e980a706d60084069800100da13e48188191108e1a341d485b50a26182402e863f0dfa21e443a87f3101a02b2069c00100da1a5c02e863f0dfa21d4406936f13862b6404f80d3161901760008ae880431bdc0e98731014e1b641b585210012303c31f81b501e6196406c80211662072c2b08191064a045a010c52100761584439819100ba4c2c37e83d910f21e3c01040d9981e18fc03686970dfa21e443a878f01b22c2c010cc0f004206de04f82fc836b029c1b58c0f0c7e1bdc0e987310db2158c0db81f9138e2cc481881910a2a211c3468b2b07521bf4304848f036907e62b1863f001201b402e803b0dfa064428a884710f221d41d4878f0fe6203401085130c1202b686080ac836f2c2c60786970db22e140d18a0681b3430c2478a068043288c0108ba2814f074c00480d9000206dc0fc8061014e2c84592863d25c61a5c37e8b1f10ea027c406936f15b5029e0ff8201013e029a030c1af0452158403040a7800232fc50780a715c9080620a8001197e4d9c59e41ff80021a5c20d887910ea205c406928f26de059408c834715b107e60d782290002074c290800900da158c61a859108d6018427c8b090002106c43a90c3161906de06c81b70aed07b62ba884710b60fbc7d841b78dee168c06ccb0b03a6036411481b702b230dc01d41b7835e08a42b1815900c200ea0accc8d105e0594152811881b3074c0ac81b70076158402e80d8836f1a5c06cca07036e0b9c50380d9194105660e980090ac601740f681cd02b200ec28a88470752281c1378c8d1fca1f9443a41f18abe1824861873f0f1621d41d486d682b3074c28484b303da163c2b1805d0abe32347f282e710de21e40658817170a454c0ac84c1080e32c20f6c1d30ac60174290800900da45cc61a859108d607b401d903103220cdc42381e10752068464f85130c12488443a8fe5031e2e5c23c8ce883db14842b1859108d630d40e9805d001201b40f690c3193d07b643a913082b708b4916809b0ac217ec0ad41e59f0e113a0e9c4b71951072e5968c0f04d2271a0e3c1c72412386a0dbc0010abe09b20d8c44105ba110a0d3c1a7194106b60008b0883272ea40008ace831f286400089c48317277400089ba83032e8c0008ac882f700045034179944600044e4415b8a4215840c8832502b505ae61a85630a3216e49ab8847033645cc051914924ee1a0c22d40f583e203d20b4cba3175a4b8c5d441598dc212cc2ab869708e61bec8bb8878805708b4015413b878232b2095c03b134a190a094cca116f22fc45b340eb81d6081a090ca5904062a8a07ec0db04d219042b740f78e5e32aa075c2010ab20f22037c371181e035c2ba8cad00de00ec94a8edf02ca08043c38811191a0cbc134838b194101be2b88c0f01ae156453d8173191a08040f786e700de03cc1348ca081830dc42ba8519252a3b7c19e8193018210ca06ed24d007503363c387911fb24782063c3dd08e50296228845280ef1eec758831f1d01002e0058aa480eb375c70981251c9501c6174829c80d328b428089dc805714842c8907d093e2cac12e8b2e80130ecc004857d00261cbc1be82f70055019607b8b7880af1a640f5855f0c1211dc36892d710be21843c5887500be081c37f817902d223aa015c00900e200ac1a5404d934a00ec19c928114e500ae004857d00261cbc0758cab01d6281c004857d00261cbc1bb8071016e03ac2ba8ca9009a163c2c581cf00ca4a0401d84b503361b240e592810076066c33f935722924c845b9855f0db20d5c65092810076211c25a86990abe07ec130843703f20f5c03b805700d20cec3d7805f0dfa1bfc0bc81690c7618e42988207019a01d44ba89711a0e1d1423f86030056395203ac48f0c1237dc0928e5480cb073c2af857506ae31c403284b526ae211c0cd82610d1a0ea43648c6f0396123c304851307963db2032c55f134a1ae401d807500ca1ec442a935480cb1ae44d2855f06ae31c436c8b79122e2454290857518e611fc07d80731cae1804032840308b216a42db83d307aa048203acc6f091e18249d78f2e809b03ac65480090afa004c075872f06ee1b6403a92810076373c5b985610d32157c290837d06ae01344bc8ba5014a05948378181227e031c96f838d0555031e0b288470e9634147c186091d160c6475640a583d6157c1ab856100be08143ca88610f161b4443280a50c02459468287b11a2101366e78b730ac214842ba8c3522e601dc02f816520de4d5c423913f26424bfc8a483bd009901de3ca88610da221943048ba31a0e07ac8b240758abe14845bc835703d631c42b18c3522e616446378c7308d6182407d83cd00e602943c5879722860812039c9a500761b4442f88611fb21ebc2394071801215f4009872f06ee03ac0388073195601d44fe80f7135d01d605b872f00ea163c11781f70abe0d5c03b80f70d324a0454e803b096a189454f847f1e3645240638165108e098421b90871535031e78d8ded1ce2017c26488611e2203f436883df153501de2af835718e229cc91a82ff007605ac637812910c101d62af83571bae01d407b8699153a3af461a8a9b0c9a3fba03acc7114e630d403a8c6e80e701c4004857d00261cbc1bb837d01d6)) (q (ReplayFast.packedGroup 6 0x1f442a88211000210345914073800210845834069a45a018439787130e0e1c44015800100122d844e7839316a61ee424b8b2706de02e2030c02b00022c64030802106ee011c39886d900560004004806915822b2c34c92d317e221d455e880d013e0fd43684069a7aa15b2030c02b00022c640108377008e1cc436c802b000200240308ac10d3201a41fa815680d3000404f938b1579018601080470e620df4015800902fe163c108922d02fe000403486b900c227449c582f5137901860bf81d7000201b4030809f00e61a649c58f1b08fe2b8a039c00115ae2c0c34b938a80c3000403086991e36123c23f8b3a80c32bfc5808b03091e0322023c4b7005501060008b0107262c1a015c0210afa010402387130e5e004c59b802b1665011e020800900420ddc585822d245a026c04c85210afa004c36c839b008e4f5409440478c3a2fe46858d15090618340a385610b12269435c8f2e8083011c39780210afa0102023c021001201b41be837719521cc436c804700c22cd45158baf1a2e07ac24491af0f1a1dbc908406180da018457e89c7165a1a649698bf1091221e443a8add0fe6203404f8b2b0a263f52030c7310db2018401d856100e607240e6819b0d9207b2039c7310db2018401d85610a4221cc039929f17fe177c3a585fb02ca069c51281790c7a182478e406180c228944fe87fd25a501ce07785210aea1584439827109560fc404583f724de211c99081890662071439482aa80c314240308b79020205f4120406191760d8c638404799562c2c2b1802119521cc405b837706fa1484004857500c20734023889913fa4a045078873010e01a2023c009039a163c2b187310db215d4023809701161cf413089a50d7200ec94089151f5608445bc8c7308fe03ec6df8e570aca152a023c009039a163c2af85630e621b64290857500e6103c0d883a30752011c04389a500764a046378609091e3f3a043c4b51fd63f6c2df86c910da3eaa039c06d00d2269401d928118e62de4637847f03d607c2034c1cd0aea12d47f588470b621b2493b81d880c3281c36c8b850ac6148403686d922e630d42c8846b00c221cc25a80ef0abe15d40f5806918de25cc683869901f6033410281651fd616a42d885b70d920f54436819680d3158c290806d0db245cc61a859108d6018465186090a2607ac2b9855f01f6420c23c87eb0fda137c27381a903563f643fb8bf5087a229428183a10166102c33180d512263082030c03b0a1201845bc8ba7174641443048b5b1029018601d850906c631cc63780fb0c1201ca020c013161500862908009004201040348001010e026404d922d045a056c9ea861d15be018404d90c511c2238c5a082c316962b4c24192911e45021e03480410042148405387130e5e0db41b88fdf0936021c1148591015a0bf41148009035e00041a3809f012a022408c84ab030e457c7c440ad89ca08a461a852122e61512043c72f0e261c44000800901b203cc07880870b1e09a46638acb07a20fea043c0f10b22021c05640f18002274c4e287b9137502b6000854900020fac05683fb0856331c5ae83ab01b6190471e40d98e5e1c4c38387110002002406c858f017203b41f580ad07f6274a076c00115aa2b143958acc817343a42ba840f0716110438480ed0172115407840d9800245cc61a859108d6034c05689c913a606f44e540d395aa2b340de8ac8815b00041f583fb16524b1c5aa40a780d20084249406980820084290800900d2026404d822d27aa2fbc0538b35119e234456387131065029e004922d02b6026c862822d0a4200ec030809b013218744c0897f0736343468b9291262d01a6585802101ee0104290800900da1cc4388871306da0dc47ef8c0f007614242ac80690452164423580a7015a226444b80d8815b303c284855908d6029c90481af04521484069816501ea02b44c1898501b103d64af896101b102b60f780ad0411034e54a8118815b1e1c3c688110ede432c8ad812e814f08a42909173186a029c1c48a2c814f08a461a852122e6029c68f8d0f0c12420c7b592c110ce3f72053c0d7045230d429091730d86099c0f7832f1102220c19d880d0412059408c834717de1b52034c7311fbe00ec2ac8c0f015a03cc053858f01a601a45128a2d031e0c1486540d384d2339c5d2818d1a31029e60780a7145a0aec66340a7981e48247ef803b014e01a4512818f13ba432c32080f51102289c3fd842b0b3205e2053cc0f1fbe00ec2ac806d05fa027c05340ad8e623f7c01d8559181e01b40568a2d19de2ec4145879f0f1a1dbc096813501f203ec2478d1f1a1e103c7a140ad981e3f7c01d8559140e3234373879f0f0e2044925862c814f035c0538b9719ca07ac247883b01d5029e06b879f0f0e1e3488c876f053e0602020c0210a4232a40008041045a02b4004873100c31c4c0a34041804232a400080ad014e01840d782290a420024036873116c2237446f89cf16b21c44389836d06e2164459380410dce0e0c06980d983be0bf2069c59108d645cc61a83ed16a62cfc38f820f079a141c44287eb07ca20241d481e4815b1cbc5af40a7995200043988b6115a20db423e405d8e5e34aa010c0090dee074c3988021013648b40ad93d500ba00043ba818103264b8c565405da7aa056c916809b00ba4c7423a85570d2e) (ReplayFast.packedGroup 6 0x2c00b8ca9004a0db41cf4025801201b45528a590e261cbc22b925d154e2a7c54d85130c1211dc4514017940e009400b801b0e221c1c1b88c0f0e260db4060858f0a321cbc010806e804b009401d801b06e2281c0b98c0f0e261c1c388800900da035c447847f0912328c0448ca08037002c6554017802e002c00c8021001201b45d789dd045e1cbc1b6837117622e5c60781ef0dce035c07587870f1a20443b7865721b204d40968ba70cba11ac07c8462802f002c02e800900da1cc4514836d06e233ac60781ef01ae03ac3c6876f026a04b4247847f091203e46858d1b1e8e3452005cb0b0dee32a400c802100160df41bb86f70e62005c00d85ab00c9006e37b804c802f1bdc3988a590b560132005c6f719521cc400c8575002e006c005804106d6303c31f802b007612d42b080470456030a023c63f00122e940a680df023a158428c855f277a09c4518846b02710106005801b002e1bdc654873100320024023822b008200ec028c5190ac221cc9de8a3106820f8402840419952010400540478dee0f6c5cb8ba50056480401d887910ea1e3c4068c2702ca216c9ab809d0d1a459c5b3400b8036005c37b8731003200840048a59153a002c1158457153e11c40238a8d06d60e3c8ea8c0f0cb21c2409e903a808f22b42af81ef09b612cc01d85190ac221cc481401b802e1bdc39880190986009400b8ca90036370c01d8041a49a323200dc0191709005e37b8ca90e6200640108575002e0dac607863f0082196490480f31ab6006c015803b0ac20cb402381f701860c242c78f5f06cd011e4ee822f1fc62e92020c01706d6303c31f86f719521cc401080090ac60094015803b0a3221cc28a90f70146018c0338f670e52435411783c500c100ae34b8316802f005c07f401b8abe070200bc6f706f232a43988019004200242b18a7b002e48d401d851910e614541aa90f70146006c00e806300ce3d9c39487250e4e1b2c3649217020a192c20891290b1e0b2422340178dee1cc45cb822f002e0372012c02114f5006600c802500560024036846c805712dc00c40258042135c00ccb0b001200841068ca903d600ac397801906ee0df415880410a2e04ac0d282f700da08bc1388025074e0edc7ac83f726a501060f58aa514e6157c02685190ac221cc0208047153a2fc49698a6310f202743c7900117fd011e552804d0082048c2b0851914e61a6445688ab115e22c405b841901ce2a7c02b8a9b013a0984531816526de017c4304041954a083411789af11762a74012cc350bd205aa00ccca90012010400c836b181e00ac378872f03d60834010800900da15d41178047034a009401d85190ac20f1476f81c700c3158428c8873186a0d54051806300ce3d9c39383af242d011e4d78aa501ae22ec0d1863f153a1a340b783c324de09c421c8e1a803300ac39781eb195200240368019008e145c0d28025007601841d38f5902ca216c9ab809d0d1a01a48b48bfa80d32f6416d8c8c80c30024036804703d60694012803b0e5e1454655806d03d60694012803b191a157c28b86e1193e18243538ca3079a11dc1f487ed06761ebc1fc40478246096200cc02b0e5e07ac1068021001201b41178a7b034a009401d801701fe32aa00bc5610a3221cc25a8c3506aa005c051801900c6019c0fe880b1ece104490b402b995200240158041829a080a015c7310afa004c1b88c0f06da0834010813b0afa004c0f589af154e2a3406b91190f0e03aa012c50b210a05cc0dd40218056018437b800900421c3c389872f00820094023806906de126c388852100e6021c6a2818a80e7000409180f31a8a2b2c32080db060238d2034c0010a42022c2c88069160e239c4728ad52522274c039809f012e0fdc5738aed16ba1a7c5b4837f099901ce00088e5198e239c2908b43188e15745ae87d50bf602fc1ca406981161092012c04100c21cbc38987070e221c3c37b802b0002008429080090aea02549ea807306de126c079806913a60e141ca87d5101a14cc1959357031207440ca802480d301a407e8cc680d300040368385258a01a4570907f013e182459c4073812a4f54030872f0e2600ac000802100120fac03989d3138a1b0c29d92f1013e220c8f4817880e701cc0008521072a1f540538b290aba4cbc5a1809f15cd029e00087b91611025602080610e5e1c4c37b802b00021484004806d16c22d241c287b9164e0dbc24d8069139e021e116814680d3122406d83990ee204d2020c0610e5e1c4c38387110e1e1bdc015800100421484004922d008212dc043836f09360224034809504520e7456a82c103150256010802b00c21c4c3978041096e000400485210e221c1c916808706de022461a859108d635140694087a45a0004290808b22e630d4043817913a609744e5408b800208a42a44087800201a4043822901d9021e0008521186a13540438b430aba1f5494b8394810f0e0c296406996022b04583825d045230d457f4041a45a018439787130e0e1c44387802b000200840048069010e0dbc044804113a6272c36183850d25022624b80b880830004290806d00820e743ea87d7101a1dbc04481cd26ae022c5aa9325169d022e23f859a8113000461a859108d604cc07d8b5526e62cea043c069245a0184397802b085200ac01080610e5e00041f583730732))) (q (q (ReplayFast.packedGroup 6 0x18a035c09b0d7e4c1c495816280d3121423d897b21923442033c277002e003402a8f3f02ca06bc113805f0002019c23d906718ad019e0008ca2801b09dc28785530002003484e858110520cec03381652791019e13b80670076003413985530a1e000484e8581105615f45ee873880cf09dc0068553002e0004287909d00cd003600b82770a1e01540d785530afa000411388590e7201a404c800d0076147490f85691b9e01ac2c0882b25ae327a035c46b18f63b04245840f12ee25cc085400d84ee005c2878553000212f4006806780ce1602006c055000211ac63d8ec10916043c20784650ec625dc4b984ed001901a602a81af044e2164000834900d200ec496892b10c501a6000855300d215fc64f40698002019e4148f5720a2315a014c89708f601940148a2702363d1a014c46b092211ec032873d144e00a408a8f4680cb1244226406380523edc035400d835e089c42c85fd08be08740f98083043e47f4006818502a5017e087892e80ab015403c857d0002017a030c17d0285017e12a9185034204c46464055802e090a026c12301c1012600488fc808f005c7c64043802e0df2020c01706e5009600b80488043005c982401b85b2005e0048051002e00041ce87d91e823cdc58b850f0dde47d42da8b0e802f2c2c012855300560dc4607836d002e006c5cb818f03d61d7200dc02b06e2303c4fa8a07002f01940158371181e00847ef801700763cdc414833b1152328200bc02b00423f7c3b08f37104e3dcc026804103de154c414833b040a059410380cb0ad600243538ca91946005c1ec801b06fe45640d084e7212e017a00dc4a30136148c01586a71fbe1d8479b882d109e20ac40685050012006c27e84ff08060ff437483b505f23e5a00dc3d9195200247fd805f0036182c36a865d020d005e6548f37105a213c41587ef104e200c7b985050aa631ec00b8c9f008e0f34021837f07c61afc1d486e90cba21aa023c6090a0a154c023404d804a2e12021c47b0a0a18241e68042808300ac0108fdf0ec23cdc4138811004a0db402086211959011e8ac86ed09ce010e1f184bf05e501062a98bb1175a1b9c2f990eb21b2126403f4021804a00ac1b88c0f001208c4010806111520cec414878102410086015856b004a002411881210f0220a419d80470a2a32a40108183174500960328041004a00ac7ef855306e2303c3b080691e6d010601580251fbe010c02681ef0aa60dc4607858310520cec45482070eea032c650802b1fbe010c2b58063044e11ac63d810f081e054c0479060804b0194012855300560dc4607800903de010411b80670f0220a419d879f1152081c1028897145a289402380cb02ca23fc481856b0d621f0447e84af23e20efc8748054808307bc2a9802b06e2303c53d878110520cec4548207040a011c0658553004a1e04414833b02ca01040158569030632a2020c02b0ad21ac47c884f10f8204340048d0f1a0a0e44020881d11fa0544216402580560db4646855300560dc4607802500ce1e04034c82906761e7c503406793ea26ba012c1ef0056154c1b88c0f004a14342c188271052204419d88a9040a059453d80470d6215a47c884ed065e1d8c650402583de154c0158371181e00943c088271052204419d88a9040a011c0b286b10ad21f047c88d0b1a0a13b432b87631a0d00962a98aa3004a17ca032c0c50055018e0a0837f00563f7c021804d06da32a42c08827102232b48658c8c80af0e1402b405180a2329a030cba50042345202fcc9f1ff62f6202ec487194100961c18a7a8033009400c40578fa213847b988110a52149c92d405180022c52026c5051a11011e3b081ef1139010e79f83350d6d0106110822309e20a4a01ec0010031006e651801b17b100ae0048738804b00040048ca6804308340f3401b88f63f2200cc0091629005e64f86091951004e1a580e2801713ec27782888013002c00080250e5e2c64005801700260094397800100320084004801b06ee02dc274822b08ae0e3c0fb91d501de0d2c8e79323020604f4084808504e2024c30e8adf0d7213e434b8f1e8037004c015890f003500ae00b800b002600940008009003600f40208b09005613e2020c22b00a20022015c6e1000200ac063809d242900f611580011b8630d427c8b090057000437080c70c122c32009c00b0002270c015800b002e00943978013092600841ce856d046a1f540ba81be80570024036800b002e00943978013092600ac1b58001073a1f4c3ea87af1f7a16f40dc868d0d2e4cec589402b801600044e1800b002e004c000839d0b3a1f5420c87ef1f7a00f429b85b4804b006c012890f0016005c0208731004a00ac00d87130e0e1c443878001004200248dc834b008e1bdc1b7849b03ee2f542ba80430bd2066414d824f24b242c428f8f7b01a20d7434a8366808f4d5c28b8001274a2f9c57c4025804a005a020c02b0036005c39886f70016008418184088057005c398836d004b1554005401b8016000400c8ac2802f12dc00540138042135c005cb0b0016006401080090afa005c009872f175e0df41bb872f154a017463c817100da06e43be8f570b5641446924017801600640108009002e32a4012801b0e221c4c397836d06e200ac11580410076053c138404188ae0554607402b80361cbc00c8bb10042) (ReplayFast.packedGroup 6 0xfe1d780b28073022c07c40338bea3822018c017069100be7738ee10ce23b92016c0e300ba00b40108480805b00b401780e300660f7c018803f056e00e477887e9050a1d6404780f71cd60ba4729812500b202bc0b8807c807f38947138285002e023c07980f701a6034471c8e070b52004418e89f705d238ac3ef82eb1c060c543f18e3706a202d2018c02d0d5200be071802f056e04c477c402f81c604c4717402d81c63bfc71a823f011e008409884811e260f7c2e4802d1e422bbc074827b050a39cc77a805b080a1eb406787e102da0e92016c1311e26172404780170d1a00b407b8055010d00b61ef808f04f60a1477a85f1005a184434f80c0805b0f7c41f88410fc21d5c2d280db0059006e4ec803d140d001606b800500360a3c0a292c30869006e002804b005e006c0a48009002e00c411b401b800a012425a80d70ef214fc279853509d600fc22085910036308c20f8d7c807f00140a5801b805e001406e804b00923d8c09440058092006c25a80d70ef214fc29a8449197e00fc002804f0b1e12d40628d80809f035c148861c800b012400d84b50a7e14d406b8779089232fc279803f095213ac27a84f70a7a12c4002910908d100fe01f8d551ab610746ab402585f208da00dc049005e36bc25a84bb0036013c00b819c8037008400d853f0a6a12d406b87790892037c0178119096a035c3bc8017011e03b46d58d531a86359c6d6842307be05dc554401b804a037402584b501ae1de400d80f50101006e01780090036008406181190e7500be017828d003500be14684b501ae1de42a1853f097213dc29a801700de112404780df15de040c075812d025e0adc0178e6906ba0b8c0958225084632fc053810f007a45f4596412f811e12e425d8313025d04b625c84bb062604b2075c103011e12e425d8315058a04b409782b7005d01be075806e8263005c09840d7802e035c098c0ef01bd035e00b80d6825f352c6ae831d1aa104b66b58dc1063a36a2095cdbb1ad20c746d340d789e613ac010840101da037a049c0931c3d00a606b802908fe2d42094c0071d75035e01489cc80ab0344069801100a902360468274806f0acc01b4095871e0252042c08501ad049e13e808e824302f407e411d9f32041c0758444816b18a405a82a682371c3c021411989d6112a08bc1f70081024608b80908197032c9ec41178ad2007a08acdb50636363204cc099011d01de03b8e5d1ccd02c655e803d15b901a675e80691d5500de01b80b081cb1d8469040b1816203943af875b1efe1f8c79985950545044618d8f1a816702cc601406b890a11ec035848508f63442087c009177a00f468940c385f2036404fc0090082010c3758007058e0b9405d835d013e030c08691330e5a1cda086c0170695027e06c808f000e027c085c35f0081017677e8f1d056e38ca02bc50f00fd00f601e80570702000425b93710a1e4e0c41e92db0d1a1f642a78f410b0e2c3c5898f7b00b9015e08580010012014402b8b1a821706b400080090056014458b810b0d7e426c588839d08f61e62085c0010012014404783071626143c387839d1fa61f645868f411ef647d4587408f82160004047410b802e315a084c00d00a1032e15880ca81870ac4061408585620212083c2b1240d0416158835282070ac43b641018562049a07fc2b121c101161588044803f0ac400f40918562024207ec2b11ef103ee158854081f30ac408840f78562164a07ac2b127ad03ce158861a81e30ac438440538562014a077c2b11fc103b615887dc81d70ac48ff40e985620d0a073c2b104a103861588dfc80df0b4403740df859a01ba06ec2cf00dd0366169806e81af0af403740d5857e01ba069c2b104c90346158826280870ac4021404185620102066c2fb00dd032e8708025001e159c05e40c9826e4752063c09b20dd031601d8b590c122cf2061c14520b103061d293e30fbd02fe0038e8c8113022476d4015802a14aa05cc01522d902ce00a8ff2815b00542e040a9802a051407481f4814f2e940008aca8147397c75e831f1d05026604c8ad8813f397c2c28e82813300240008bf700021d848be8b66812f362c6d9831b1b4502568e783130611024e71c831b1c55023e00b8af8811702a40b040899e020c6c77b40879ce63c2c18e8f20810b005c1354083863e39ca03fd039216501ce039892a80f30bd403740738002232a013c36f00dd008e1198432803b0bdc0374015802a009c011801d125a00047c4405780ae0e141cb406f83aa2ba2036c6411a2600045a3406b80022d12034c31b1d05019e2b3827880bb122c586404d809a0172032c9c3001a2842031ca41001a2a12030cef31e2e0a046f6405f83062c3202ec427142101562d48312805311ec24889ca801b0154014805d0afa003498e860701f200042a9869d06de303c06b8491242501760008cad0e324e8a014c00d00aa00041e78a06801b000464682770a1e07bc02a85530002003402f806100521604414833b00c6017402f817a80c7154c9c94061802e000401d806118ad00a6248806504c207ec0c4802880bf003400b82770a1e07bc02a81af0af6154c000822710b23cfc35b805f02ca03bc1a48067007601a42c08829067601ac8ce868d1ef6018c4bc82fb0c8d018e79f8189035e089c90f805f01de026c35b8859050e)) (q (ReplayFast.packedGroup 6 0x13c1af809305720b940174007800e00c4007c003001201ea003c0030e220024003822700824e8439b82e30021001e018800300120092001c04100064d8c01b835f00061c3c005808f002e006c03b800701de008416f82f9001e0d3c25380b0803700dc1af80030e1e023c00b82f901ee0d240344007806e000c1ae801700120b9439b92b92281000e014870f011e006c0018007017603fc07e80768007006c01980290e0e1c4c00b8007006a0d7c0018d6f01c2022a00dc029004e07a41468021000e0024171804106ba234c03a801a804f07a401980290e0e1c4c387800b011e001c7458d6d1ade3a4470585c5004e01a47408287052a1a0473e8dd30be2016c17182e51c8e3a3c092862311260232013c017004d00de0038028806b0d7c04240338e1e1c4401482b9006a00cc1258127008100ce15a8033006e02ec07f809e806f0ad4125808f007e022201ac041011e09349b182f902ce02c2019c04106be134a014c0290e221c1c389870f011e005c76b8d851b063a3418f831b1cc63abc0858433017a0c2c01980e70082131c9564033802e0c2c13c8fc280531c449ef8711001600cc0148ed08067048c0f44029802e015400b8107008a03dc07787110e1e023c0198029006a094c3888e9905be03dc388808f0e1e005c07780350e26041437b8009007200dc000817d01c900e607b8711047100de76b85d11d5d00d67948e77063a3c3a014cdff1ba20c746f5402786be038401c40238002270c0008057162d007e5228009007a00560318a3c8027005c01587130026059400580730012014402b81830506270c5868ad9006e027403e8015093a01ac288837f0155004e0048f910a36017c028400b80160a5c018400b803e002c34280468017002439c801f002e002c00984d11f65004e0058711003e013400b80090046009c1af835b0e6e004c01a80290292038a014cc752242031a009d31d0026052406440238016010400e400b803e005c888804d0016008c79a8311061e16c4343861700de00ec02e4023809a019438387130e22007c00580170012009c1af81e90e6e0a6422c86170076019c1868029009208cc01180cb03b9019e00b83131f66057c0f1806e80cb15ec033405d9eba07841f9884303b1012600b803700dd00ee00b807d0a4601ba01bc07d05dd007e005804d00561c3c3898037004e0124047801f0f66002401d807f002e1874032807d00b901260158037004e023c026870f0f66007c0058049035e01e4032c0170c32187403e8064809300ac01b80270e1e0134041403780561c3c01b87070e22002c039800900821cdc34584590a5e0eb43e380ac806f00ac387800b00e6035402080370a5e012201dc08f001200ea03ec5230a360662037c08f001208dc0514067801208cc6bc4065811e005c2d885f7261e025a02ec1b3035e0bba02cc2770a1e2fcc5c240539e2a39bc18e8f06809b037c00b80ec8087019c703403b846201a2007c001001e00ec02e4035811e002411880a2803f04546d2400f80120abc39c400b8bb617642eb85dd0b52023c00b8009008600d439b873900de002c30a8299001e31d43d9831302be078c27786e905f208cc1788910801f1c4c13c80171f660be400b800f0012007c83580ff01b1007e04780090962013477081111e11002e00b806f0bb2010c2ed80090e721c4c13c8737016e00d42eb85dd0b52023c30e852300ca3ecc00f80530016070c0344053811e002403e805300b22c2a005c09b1ffa054400586e905ca038c00e4065811e005c3d983110626009c0af88d703d100d62ec85dd0b52005c03780811f6600d40418009014101660328059162d020e020808f0012007403ec23300d101be14b8348803f005c007807301b2007c03780fe806b002401a406f829202a2021c5d90bba16a400b800900de4d2c0218081033201f4020838f0e6d02060478017116a0202021c017269601bc2ed85d90bae17742d4808f0012020c021804101221ecc0cc86bd15d90246020801706be2444071813701f60c4a041c017269601bc2ec85dd0b52023c00480d500fa06643d980831222009c39a89090129020e2ec85dd0b52023c00b808186221eca03ec5db0bb217742d4808f002e002403e802b07720abc9d7930f0c3a01fe066823700d101f6004807c80df17642ee85a9011e005c004823100de4ebc0518fb300d101f6013873880df002411885d90bba16a42d3801700e6023c05c8739069e0ee40cc80a280cf38e418e8e2a8077023c004803b03d645f48e18d2880bb023c0048bab175a2b1c0cf8192807f004401bc0090e6d004602180410dd6005c004857903d20a3408d801101f6032c01482330186017476b402980820e3400b80090c0e0c2417892a30dd1004608d81e904f60a5c14682950082010c00b80730012008c303811706120e3c0868c0905e2073c0ed811f02261ba40528ff10e2613ec9518053265600440328029006e12b420b92b508ba169c1e3866f1cf500de0528419007e17ac218845d0cde3c0c77680371c8101960048b5716622d6402b8a0e80bb001c0478017017e10cc18f80cb1cc501660048509162a01fc032405380120422027c04100861bac04780171b6236bc772870f0e263c84041831b1e160d7c0ae836101c6014c04891fd00ce3f02025c03b1625012612382ad0165) (q (ReplayFast.packedGroup 3 0x401e870f00962c5c0098ac2800b0594047800502fa2c2c01e808f02ca00140be80090e6e01445618775004500163878ff10095000e00380030e221c1c389870f0016003c008802d0af601040478017001205240f480cb000a22d446980f100e1001600281208023003c08b80410e0e00241ae82e305ca3f2c39b400f8082001c00187110e1e002c004823302a20524007801b002201040048233029200b41af813f029a0544118808f002e03bc16f80f7023a0ffc88f80530086021c1728099084601b42338061197e4bb463d401b80161c3c3898711000e01040048003046605440a4801704620404008c08f005a) (ReplayFast.packedGroup 1 0x158001001201440118003003900060008b0b0032003402c4001811e00140008b0b02e229ea000c08f0012000401e800702ee0052003c001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31474 : (runProg 6 (evenMask 217) (s31474,get4 s31474 0) p31474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h64 h78 h87 h88 h91 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4831,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1887,Z5383,Z1887,Z1887⟩,⟨Z2628,(R Z6885 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z165,Z3882,Z165,Z165⟩,⟨Z999,(R (R Z4995 u27 27) u91 91),Z999,Z999⟩,⟨Z2060,Z5624,Z2060,Z2060⟩,⟨(R u49 Z2902 49),(R Z7296 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4322 u27 27) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1276 u27 27),(R Z5120 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u107 Z2241 107),Z5736,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7595 u28 28),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z483,(R Z4584 u96 96),Z483,Z483⟩,⟨Z1575,Z5246,Z1575,Z1575⟩,⟨(R Z2457 u16 16),(R Z6274 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z774,Z4858,Z774,Z774⟩,⟨Z1959,Z5455,Z1959,Z1959⟩,⟨Z2681,Z6942,Z2681,Z2681⟩⟩,⟨⟨Z188,Z4048,Z188,Z188⟩,⟨(R Z1064 u23 23),(R Z5015 u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2086,(R (R (R Z5664 u27 27) u91 91) u96 96),Z2086,Z2086⟩,⟨Z2963,(R Z7326 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z348,Z4464,Z348,Z348⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5140 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2275 107),(R Z5774 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3236 u64 64),(R Z7764 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z512,(R Z4700 u124 124),Z512,Z512⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5267,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2500 49),Z6442,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1990,(R Z5491 u124 124),Z1990,Z1990⟩,⟨(R u56 Z2750 56),Z7023,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4124 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),(R Z5060 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2176,(R (R Z5682 u27 27) u91 91),Z2176,Z2176⟩,⟨(R u43 Z3002 43),(R Z7372 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z388,(R (R Z4490 u27 27) u91 91),Z388,Z388⟩,⟨(R u94 Z1352 94),(R Z5163 u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u109 Z2323 109),Z5978,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4755 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1778,(R Z5295 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z6694,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z929,(R (R Z4940 u27 27) u91 91),Z929,Z929⟩,⟨Z2043,(R (R Z5593 u27 27) u91 91),Z2043,Z2043⟩,⟨(R u56 Z2792 56),(R Z7183 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z269,(R Z4182 u78 78),Z269,Z269⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5080 u78 78),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u43 Z2221 43),(R (R (R Z5706 u27 27) u91 91) u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3115 45),(R Z7447 u28 28),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4516 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1498 94),(R (R Z5191 u78 78) u124 124),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 Z2356 109),(R Z6170 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3378⟩,⟨⟨Z614,Z4777,Z614,Z614⟩,⟨Z1856,(R (R Z5358 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6787,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z696 u30 30),(R (R Z4840 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u45 Z1892 45),(R Z5440 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2645 56),Z6913,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z175,Z3886,Z175,Z175⟩,⟨(R u88 Z1021 88),(R (R Z5000 u27 27) u91 91),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u56 Z2065 56),(R Z5635 u124 124),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2937 113),(R Z7301 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4348,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1286,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1286,Z1286⟩,⟨(R u43 Z2245 43),(R Z5755 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u94 Z3191 94),(R Z7691 u28 28),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩,⟨⟨Z489,Z4600,Z489,Z489⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5250 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u128 Z2475 128),Z6298,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z810,(R (R Z4865 u96 96) u124 124),Z810,Z810⟩,⟨Z1966,(R Z5461 u124 124),Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z6968,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z192,(R (R Z4076 u27 27) u91 91),Z192,Z192⟩,⟨(R u87 Z1070 87),Z5021,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z2096 u120 120),(R (R (R (R Z5669 u27 27) u91 91) u96 96) u124 124),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2971,(R Z7330 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z360,(R (R Z4472 u27 27) u91 91),Z360,Z360⟩,⟨Z1337,(R Z5147 u78 78),Z1337,Z1337⟩,⟨(R u45 Z2301 45),(R (R Z5780 u96 96) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3244 128),Z7828,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4734,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1731,(R Z5271 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6518,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1994,(R Z5496 u124 124),Z1994,Z1994⟩,⟨Z2769,(R Z7055 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z244,(R (R (R Z4141 u27 27) u78 78) u91 91),Z244,Z244⟩,⟨(R u94 Z1129 94),(R Z5064 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2201,(R (R Z5687 u27 27) u91 91),Z2201,Z2201⟩,⟨(R u107 Z3037 107),(R Z7379 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4495 u27 27) u91 91),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R Z5169 u78 78) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2327 109),Z6018,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3327⟩,⟨⟨Z596,(R Z4759 u78 78),Z596,Z596⟩,⟨Z1782,(R Z5311 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z6732 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z933,Z4955,Z933,Z933⟩,⟨Z2048,Z5599,Z2048,Z2048⟩,⟨(R u87 Z2831 87),(R Z7192 u28 28),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z286,Z4202,Z286,Z286⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R (R Z5090 u27 27) u78 78) u91 91),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2225 43),(R Z5710 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3134 109),(R Z7451 u28 28),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z465,Z4524,Z465,Z465⟩,⟨Z1518,Z5199,Z1518,Z1518⟩,⟨(R u109 Z2361 109),Z6206,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3392⟩,⟨⟨Z618,Z4792,Z618,Z618⟩,⟨Z1862,(R Z5363 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6833,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R Z4844 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1924 109),(R (R Z5445 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2652,(R Z6921 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z179,(R (R Z4002 u27 27) u91 91),Z179,Z179⟩,⟨(R u88 Z1028 88),Z5004,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u56 Z2069 56),(R (R Z5655 u27 27) u91 91),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2950,(R Z7305 u16 16),Z2950,Z2950⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4424 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1302 u91 91),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2249 43),(R Z5761 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7748 u28 28),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨Z501,Z4620,Z501,Z501⟩,⟨(R u87 Z1618 87),(R (R (R Z5255 u27 27) u91 91) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2483,Z6350,Z2483,Z2483⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z4870,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1970,Z5475,Z1970,Z1970⟩,⟨(R u113 Z2720 113),(R Z6995 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4084 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z5028,Z1095,Z1095⟩,⟨(R Z2101 u120 120),(R (R Z5673 u27 27) u91 91),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2991,(R Z7351 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4478 u27 27) u91 91),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1343,(R (R Z5151 u78 78) u96 96),Z1343,Z1343⟩,⟨(R u45 Z2311 45),Z5791,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),Z7838,(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4742,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,(R Z5276 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z6556 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z898,(R Z4919 u78 78),Z898,Z898⟩,⟨Z2018,(R Z5506 u124 124),Z2018,Z2018⟩,⟨Z2779,(R Z7065 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z255,(R (R Z4152 u78 78) u96 96),Z255,Z255⟩,⟨(R u88 Z1134 88),(R (R Z5070 u78 78) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2205,(R (R Z5693 u27 27) u91 91),Z2205,Z2205⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7388 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u88 Z399 88),(R (R (R Z4503 u27 27) u91 91) u124 124),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1466,(R Z5173 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2332 45),Z6058,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3351⟩,⟨⟨Z605,(R Z4766 u78 78),Z605,Z605⟩,⟨(R u107 Z1818 107),(R Z5342 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z6760,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩,⟨⟨⟨Z152,Z3874,Z152,Z152⟩,⟨(R Z959 u23 23),(R (R Z4979 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u56 Z2052 56),(R Z5609 u96 96),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2843 56),(R Z7251 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z296,(R Z4216 u96 96),Z296,Z296⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5096 u78 78),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u107 Z2230 107),Z5717,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3147 109),(R Z7491 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z471,(R Z4553 u96 96),Z471,Z471⟩,⟨(R u94 Z1563 94),Z5220,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6238 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3397⟩,⟨⟨(R u45 Z634 45),Z4802,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1870,(R Z5374 u96 96),Z1870,Z1870⟩,⟨(R u49 Z2579 49),(R Z6846 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R Z4849 u96 96),Z752,Z752⟩,⟨Z1943,(R (R Z5449 u27 27) u91 91),Z1943,Z1943⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6927 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z184,(R Z4012 u96 96),Z184,Z184⟩,⟨(R u88 Z1034 88),Z5011,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2079,(R (R (R Z5660 u27 27) u91 91) u124 124),Z2079,Z2079⟩,⟨Z2959,(R Z7316 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R u87 Z343 87),Z4436,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1315,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1315,Z1315⟩,⟨(R u107 Z2269 107),(R Z5767 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,(R Z7755 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z508 u78 78),Z4676,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5259,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2493 49),Z6426,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z830,(R Z4895 u124 124),Z830,Z830⟩,⟨Z1982,Z5482,Z1982,Z1982⟩,⟨(R u56 Z2736 56),(R Z6999 u28 28),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4112 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,Z5041,Z1114,Z1114⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5678 u27 27) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2995 u124 124),(R (R Z7357 u16 16) u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z384,(R (R Z4484 u27 27) u91 91),Z384,Z384⟩,⟨Z1347,(R Z5157 u78 78),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z5818,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4750,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1771,(R Z5282 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6638,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,(R Z4927 u96 96),Z906,Z906⟩,⟨Z2028,(R (R Z5589 u27 27) u91 91),Z2028,Z2028⟩,⟨(R Z2784 u120 120),(R Z7173 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z262,(R Z4168 u78 78),Z262,Z262⟩,⟨(R u94 Z1138 94),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u43 Z2214 43),(R (R (R Z5699 u27 27) u91 91) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R Z7401 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4508 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,(R (R Z5180 u78 78) u124 124),Z1492,Z1492⟩,⟨(R u45 Z2336 45),Z6085,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨Z609,(R (R Z4772 u27 27) u91 91),Z609,Z609⟩,⟨Z1837,(R (R (R Z5353 u27 27) u91 91) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z6773 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R Z986 u91 91),(R (R Z4991 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2056,(R Z5615 u96 96),Z2056,Z2056⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7278,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z300,Z4231,Z300,Z300⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u107 Z2237 107),Z5725,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3163,(R Z7590 u28 28),Z3163,Z3163⟩⟩,⟨⟨Z476,(R Z4558 u96 96),Z476,Z476⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R Z5237 u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6256 u16 16) u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3418⟩,⟨⟨(R u109 Z663 109),(R (R Z4826 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1879,(R (R Z5379 u96 96) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),Z4837,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1888,Z5384,Z1888,Z1888⟩,⟨(R u56 Z2633 56),(R Z6891 u28 28),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z172,Z3883,Z172,Z172⟩,⟨Z1005,(R (R Z4996 u27 27) u91 91),Z1005,Z1005⟩,⟨(R u56 Z2061 56),(R Z5629 u124 124),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2921 113),(R (R Z7297 u16 16) u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z328,(R (R Z4324 u27 27) u91 91),Z328,Z328⟩,⟨(R Z1278 u27 27),(R Z5121 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2242,Z5737,Z2242,Z2242⟩,⟨(R (R Z3184 u30 30) u64 64),Z7619,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z484,(R Z4586 u96 96),Z484,Z484⟩,⟨Z1576,(R (R Z5247 u27 27) u91 91),Z1576,Z1576⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6278 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z775,(R Z4859 u96 96),Z775,Z775⟩,⟨Z1962,Z5456,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6943,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z189,(R Z4052 u78 78),Z189,Z189⟩,⟨(R Z1065 u23 23),(R (R Z5018 u96 96) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2088,(R (R (R Z5665 u27 27) u91 91) u96 96),Z2088,Z2088⟩,⟨Z2965,(R Z7327 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z353,Z4468,Z353,Z353⟩,⟨(R u94 Z1334 94),(R Z5141 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u107 Z2277 107),(R (R Z5776 u96 96) u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3237,Z7818,Z3237,Z3237⟩⟩,⟨⟨(R u43 Z516 43),Z4708,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5268 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6494 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1991,Z5492,Z1991,Z1991⟩,⟨Z2754,Z7031,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),(R Z4126 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2177,(R (R (R Z5684 u27 27) u91 91) u124 124),Z2177,Z2177⟩,⟨(R u43 Z3005 43),(R Z7375 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4491 u27 27) u91 91),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1353,(R Z5164 u78 78),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z5990 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3322⟩,⟨⟨Z592,(R (R (R Z4756 u27 27) u78 78) u91 91),Z592,Z592⟩,⟨Z1779,(R Z5300 u124 124),Z1779,Z1779⟩,⟨Z2522,(R Z6715 u16 16),Z2522,Z2522⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,(R Z4942 u96 96),Z930,Z930⟩,⟨Z2044,(R (R (R Z5595 u27 27) u91 91) u124 124),Z2044,Z2044⟩,⟨(R u56 Z2793 56),(R Z7184 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z270,(R Z4184 u78 78),Z270,Z270⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5081 u78 78),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u43 Z2222 43),(R (R Z5707 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3117 45),(R Z7448 u28 28),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z455,Z4518,Z455,Z455⟩,⟨(R u94 Z1499 94),(R (R Z5196 u27 27) u91 91),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 Z2357 109),Z6174,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3380⟩,⟨⟨Z615,(R (R Z4787 u27 27) u91 91),Z615,Z615⟩,⟨Z1858,(R (R (R Z5360 u27 27) u91 91) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6800,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4841 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u45 Z1904 45),Z5442,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2646 56),(R Z6917 u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z176,(R (R Z3927 u27 27) u91 91),Z176,Z176⟩,⟨(R u88 Z1022 88),(R (R Z5001 u27 27) u91 91),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u56 Z2066 56),Z5637,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,(R Z7302 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z333,(R Z4357 u124 124),Z333,Z333⟩,⟨Z1287,(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),Z1287,Z1287⟩,⟨(R u43 Z2246 43),(R (R Z5758 u96 96) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u94 Z3193 94),(R Z7693 u28 28),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z495,Z4604,Z495,Z495⟩,⟨(R u87 Z1612 87),(R (R Z5251 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u128 Z2477 128),(R Z6310 u28 28),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z812,(R Z4866 u96 96),Z812,Z812⟩,⟨Z1967,Z5463,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z6982 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z193,(R Z4081 u96 96),Z193,Z193⟩,⟨Z1076,Z5022,Z1076,Z1076⟩,⟨(R Z2098 u120 120),(R (R (R Z5670 u27 27) u91 91) u96 96),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2978,(R (R Z7343 u16 16) u28 28),Z2978,Z2978⟩⟩,⟨⟨Z366,(R (R (R Z4474 u27 27) u91 91) u96 96),Z366,Z366⟩,⟨(R u94 Z1338 94),(R (R Z5148 u78 78) u96 96),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u45 Z2307 45),(R (R Z5786 u96 96) u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3246 128),Z7833,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4739 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1742,(R Z5272 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z6542 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R Z4914 u78 78),Z883,Z883⟩,⟨Z1995,Z5498,Z1995,Z1995⟩,⟨Z2770,(R (R Z7058 u16 16) u28 28),Z2770,Z2770⟩⟩,⟨⟨Z247,(R (R (R Z4142 u27 27) u78 78) u91 91),Z247,Z247⟩,⟨(R u94 Z1130 94),(R Z5065 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2202,(R (R Z5688 u27 27) u91 91),Z2202,Z2202⟩,⟨(R u107 Z3042 107),(R Z7383 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4496 u27 27) u91 91),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R Z5170 u78 78),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2328 109),Z6034,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3328⟩,⟨⟨Z597,(R Z4761 u78 78),Z597,Z597⟩,⟨Z1784,(R (R Z5315 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z6742,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z934,Z4961,Z934,Z934⟩,⟨Z2049,Z5601,Z2049,Z2049⟩,⟨(R u87 Z2833 87),(R Z7217 u28 28),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z289,(R (R Z4206 u27 27) u91 91),Z289,Z289⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5091 u78 78),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u107 Z2226 107),(R (R Z5714 u96 96) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3141 109),Z7474,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z466,Z4526,Z466,Z466⟩,⟨(R u94 Z1550 94),(R Z5205 u124 124),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u109 Z2363 109),Z6218,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3393⟩,⟨⟨(R u45 Z622 45),Z4793,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1863,Z5364,Z1863,Z1863⟩,⟨Z2574,Z6835,Z2574,Z2574⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4846 u27 27) u91 91) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1925 109),(R (R Z5446 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,(R (R Z6922 u16 16) u28 28),Z2664,Z2664⟩⟩,⟨⟨Z180,(R (R Z4003 u27 27) u91 91),Z180,Z180⟩,⟨Z1031,Z5005,Z1031,Z1031⟩,⟨Z2071,(R (R Z5656 u27 27) u91 91),Z2071,Z2071⟩,⟨Z2952,(R Z7307 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u87 Z340 87),(R Z4429 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1304 u91 91),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2250 43),(R Z5763 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u128 (R u94 Z3200 94) 128),(R Z7750 u28 28),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨Z505,Z4644,Z505,Z505⟩,⟨(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30),(R (R Z5256 u27 27) u91 91),(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30),(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2490 49),Z6406,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z4871,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z6996 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4088,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1101,Z5029,Z1101,Z1101⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5674 u27 27) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2992,(R (R Z7354 u16 16) u28 28),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4479 u27 27) u91 91),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u94 Z1344 94),(R (R (R Z5154 u78 78) u96 96) u124 124),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u45 Z2312 45),Z5796,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩,⟨⟨(R u107 Z551 107),Z4743,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,Z5277,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6562 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,(R Z4920 u78 78),Z899,Z899⟩,⟨Z2020,(R Z5507 u124 124),Z2020,Z2020⟩,⟨Z2780,(R Z7097 u28 28),Z2780,Z2780⟩⟩,⟨⟨Z256,(R Z4156 u78 78),Z256,Z256⟩,⟨(R u94 (R u88 Z1135 88) 94),(R Z5071 u78 78),(R u94 (R u88 Z1135 88) 94),(R u94 (R u88 Z1135 88) 94)⟩,⟨Z2206,(R (R (R Z5695 u27 27) u91 91) u124 124),Z2206,Z2206⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7389 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z401,(R (R (R Z4504 u27 27) u91 91) u124 124),Z401,Z401⟩,⟨Z1477,(R (R Z5175 u78 78) u124 124),Z1477,Z1477⟩,⟨(R u45 Z2333 45),(R Z6062 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩,⟨⟨Z606,(R Z4767 u78 78),Z606,Z606⟩,⟨(R u107 Z1819 107),Z5344,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z6764 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨(R Z960 u27 27),(R Z4981 u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2053,(R Z5610 u96 96),Z2053,Z2053⟩,⟨(R u56 Z2852 56),(R Z7253 u28 28),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4218,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1194 87),(R (R Z5099 u78 78) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2232 107),Z5718,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),(R Z7525 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z472,(R Z4554 u96 96),Z472,Z472⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),Z5221,(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3399⟩,⟨⟨(R u109 Z657 109),(R Z4810 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1873,(R Z5375 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2588 49),Z6857,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,Z4850,Z753,Z753⟩,⟨Z1953,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1953,Z1953⟩,⟨(R Z2677 u120 120),(R Z6928 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z185,Z4016,Z185,Z185⟩,⟨Z1035,(R Z5012 u96 96),Z1035,Z1035⟩,⟨Z2080,(R (R Z5661 u27 27) u91 91),Z2080,Z2080⟩,⟨Z2960,(R Z7321 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z344,Z4448,Z344,Z344⟩,⟨Z1316,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1316,Z1316⟩,⟨(R u107 Z2270 107),(R (R Z5771 u96 96) u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3232 u64 64),(R Z7757 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z509,(R Z4684 u124 124),Z509,Z509⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),Z5260,(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2495 49),Z6430,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4902 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1987,(R Z5485 u124 124),Z1987,Z1987⟩,⟨(R u56 Z2745 56),Z7016,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4116,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5054 u124 124),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5679 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2996 u124 124),(R (R Z7358 u16 16) u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4486 u27 27) u91 91),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1349,(R Z5158 u78 78),Z1349,Z1349⟩,⟨(R u109 Z2317 109),Z5827,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3317⟩,⟨⟨(R Z587 u16 16),(R Z4751 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1772,Z5284,Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6646,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z907,Z4928,Z907,Z907⟩,⟨Z2032,(R (R Z5590 u27 27) u91 91),Z2032,Z2032⟩,⟨(R Z2786 u120 120),(R Z7175 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z263,(R Z4172 u78 78),Z263,Z263⟩,⟨Z1140,(R Z5077 u78 78),Z1140,Z1140⟩,⟨(R u43 Z2216 43),(R (R Z5700 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3108 45),(R Z7413 u28 28),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4509 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1493 94),(R Z5181 u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2337 45),Z6086,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3372⟩,⟨⟨Z610,Z4773,Z610,Z610⟩,⟨Z1849,(R (R Z5355 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z6774 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩,⟨⟨⟨Z162,Z3879,Z162,Z162⟩,⟨Z989,(R (R (R Z4992 u27 27) u91 91) u96 96),Z989,Z989⟩,⟨(R u56 Z2057 56),(R Z5616 u96 96),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7279,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z309,Z4232,Z309,Z309⟩,⟨(R u88 Z1239 88),(R Z5116 u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u107 Z2238 107),(R Z5729 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3179 u64 64),(R Z7591 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z477,(R Z4562 u96 96),Z477,Z477⟩,⟨(R u94 (R Z1570 u78 78) 94),Z5238,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6266 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3432⟩,⟨⟨(R u109 Z664 109),Z4827,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1884,(R Z5380 u96 96),Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4838 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1889,Z5389,Z1889,Z1889⟩,⟨(R u56 Z2639 56),(R Z6901 u16 16),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z173,Z3884,Z173,Z173⟩,⟨(R u88 Z1016 88),(R (R Z4997 u27 27) u91 91),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u56 Z2063 56),Z5631,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2928 113),(R Z7299 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4341,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1279,(R (R Z5124 u78 78) u124 124),Z1279,Z1279⟩,⟨(R u43 Z2243 43),(R Z5753 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3185 128),Z7627,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z485,(R Z4588 u96 96),Z485,Z485⟩,⟨Z1582,(R (R (R Z5248 u27 27) u91 91) u96 96),Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6280 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z776,(R Z4860 u96 96),Z776,Z776⟩,⟨Z1964,Z5458,Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R Z6949 u28 28),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z190,Z4064,Z190,Z190⟩,⟨Z1067,(R Z5019 u96 96),Z1067,Z1067⟩,⟨Z2090,(R (R (R Z5666 u27 27) u91 91) u96 96),Z2090,Z2090⟩,⟨Z2966,(R Z7328 u16 16),Z2966,Z2966⟩⟩,⟨⟨Z354,(R (R Z4469 u27 27) u91 91),Z354,Z354⟩,⟨Z1335,(R Z5142 u78 78),Z1335,Z1335⟩,⟨(R u45 Z2299 45),(R Z5777 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3238 128),Z7819,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4724 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5269 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6496 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4911 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1992,Z5493,Z1992,Z1992⟩,⟨Z2759,Z7032,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z237 65),(R Z4132 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1126 94),(R Z5062 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2178,(R (R Z5685 u27 27) u91 91),Z2178,Z2178⟩,⟨(R u43 Z3007 43),(R Z7377 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4492 u27 27) u91 91),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1357,(R Z5165 u78 78),Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z6006,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨Z593,(R Z4757 u78 78),Z593,Z593⟩,⟨Z1780,Z5301,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z6721 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,Z4946,Z931,Z931⟩,⟨Z2046,(R (R Z5596 u27 27) u91 91),Z2046,Z2046⟩,⟨(R u56 Z2795 56),(R Z7185 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z272,(R Z4186 u78 78),Z272,Z272⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5082 u78 78),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u43 Z2223 43),(R Z5708 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3119 45),(R Z7449 u28 28),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨(R u94 Z1500 94),Z5197,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2358 109),Z6182,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3385⟩,⟨⟨Z616,Z4788,Z616,Z616⟩,⟨Z1859,(R (R Z5361 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z6808 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,(R (R Z4842 u27 27) u91 91),Z724,Z724⟩,⟨Z1913,(R (R Z5443 u27 27) u91 91),Z1913,Z1913⟩,⟨(R u56 Z2647 56),(R Z6918 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z177,(R Z3980 u78 78),Z177,Z177⟩,⟨(R u88 Z1026 88),(R Z5002 u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2067,(R (R (R Z5653 u27 27) u91 91) u96 96),Z2067,Z2067⟩,⟨Z2946,(R Z7303 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z334 87),Z4366,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1299,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1299,Z1299⟩,⟨(R u43 Z2247 43),(R Z5759 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3195 128),(R Z7695 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z499,(R Z4612 u124 124),Z499,Z499⟩,⟨(R u87 Z1613 87),(R (R Z5252 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u128 Z2480 128),(R Z6312 u28 28),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,(R Z4867 u96 96),Z821,Z821⟩,⟨Z1968,Z5473,Z1968,Z1968⟩,⟨(R u113 Z2718 113),Z6988,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z194,(R Z4082 u96 96),Z194,Z194⟩,⟨(R u87 Z1083 87),Z5023,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z2099 u120 120),(R (R (R Z5671 u27 27) u91 91) u96 96),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2982,(R Z7348 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4476 u27 27) u91 91) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u94 Z1339 94),(R (R Z5149 u78 78) u96 96),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u45 Z2309 45),Z5789,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3263,Z7834,Z3263,Z3263⟩⟩,⟨⟨(R u107 Z542 107),Z4740,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,(R (R Z5274 u96 96) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z6550 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,(R Z4915 u78 78),Z894,Z894⟩,⟨Z1996,(R Z5500 u124 124),Z1996,Z1996⟩,⟨Z2777,(R Z7062 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z249,(R (R (R Z4144 u27 27) u78 78) u91 91),Z249,Z249⟩,⟨(R u94 (R u88 Z1132 88) 94),(R Z5066 u78 78),(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨Z2203,(R (R (R Z5690 u27 27) u91 91) u124 124),Z2203,Z2203⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7384 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4501 u27 27) u91 91) u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R Z5171 u78 78),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2330 45),(R Z6038 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337⟩,⟨⟨Z602,(R Z4763 u78 78),Z602,Z602⟩,⟨(R u43 Z1789 43),(R Z5324 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R Z6754 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z936,(R Z4963 u124 124),Z936,Z936⟩,⟨Z2050,(R Z5605 u124 124),Z2050,Z2050⟩,⟨(R Z2834 u120 120),(R Z7238 u28 28),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4208 u27 27) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5094 u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u107 Z2228 107),(R Z5715 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3143 109),Z7475,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z469,Z4536,Z469,Z469⟩,⟨(R u94 Z1552 94),(R (R Z5210 u27 27) u91 91),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3394⟩,⟨⟨(R u45 Z625 45),Z4794,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1864,Z5366,Z1864,Z1864⟩,⟨Z2575,(R Z6842 u28 28),Z2575,Z2575⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R (R Z4847 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1931 109),(R (R Z5447 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R Z6925 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z181,(R (R Z4004 u27 27) u91 91),Z181,Z181⟩,⟨(R u88 Z1032 88),Z5006,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2076,(R (R Z5657 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2957,(R Z7309 u16 16),Z2957,Z2957⟩⟩,⟨⟨Z341,(R Z4430 u96 96),Z341,Z341⟩,⟨Z1305,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1305,Z1305⟩,⟨(R u43 Z2251 43),(R (R Z5765 u96 96) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u94 Z3202 94),(R Z7752 u28 28),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z506 u78 78),Z4648,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64),(R (R Z5257 u27 27) u91 91),(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1647 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),(R Z6410 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z828 u96 96),Z4875,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1979,(R Z5478 u124 124),Z1979,Z1979⟩,⟨Z2731,(R Z6997 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,Z5034,Z1102,Z1102⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5675 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2993 u124 124),(R (R Z7355 u16 16) u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4480 u27 27) u91 91),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u94 Z1345 94),(R (R Z5155 u78 78) u96 96),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u109 Z2314 109),Z5797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨⟨(R u107 Z556 107),Z4744,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1769,Z5278,Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R Z6564 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3832,Z87,Z87⟩,⟨Z904,Z4924,Z904,Z904⟩,⟨Z2021,(R (R Z5587 u27 27) u91 91),Z2021,Z2021⟩,⟨(R Z2781 u120 120),Z7158,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z258,(R Z4162 u78 78),Z258,Z258⟩,⟨(R u94 (R u88 Z1136 88) 94),(R Z5072 u78 78),(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨(R u43 Z2212 43),(R (R Z5696 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7390 u16 16),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z406,(R (R Z4505 u27 27) u91 91),Z406,Z406⟩,⟨(R Z1489 u30 30),(R Z5177 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2334 45),Z6074,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨Z607,Z4769,Z607,Z607⟩,⟨(R u107 Z1828 107),Z5346,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R Z6766 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4988 u124 124),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2054,(R Z5611 u96 96),Z2054,Z2054⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7255 u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4222,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z5100 u78 78),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u107 Z2233 107),Z5723,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3151 109),(R Z7527 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z474,(R Z4555 u96 96),Z474,Z474⟩,⟨(R (R u94 Z1567 94) u96 96),(R (R Z5235 u27 27) u91 91),(R (R u94 Z1567 94) u96 96),(R (R u94 Z1567 94) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3412⟩,⟨⟨(R u109 Z659 109),Z4811,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1875,(R Z5376 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z772,Z4851,Z772,Z772⟩,⟨Z1955,(R (R Z5452 u27 27) u91 91),Z1955,Z1955⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6930 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z186,Z4044,Z186,Z186⟩,⟨Z1039,(R Z5013 u96 96),Z1039,Z1039⟩,⟨Z2082,(R (R Z5662 u27 27) u91 91),Z2082,Z2082⟩,⟨Z2961,(R (R Z7322 u16 16) u28 28),Z2961,Z2961⟩⟩,⟨⟨(R u87 Z345 87),Z4452,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1317,(R (R Z5138 u78 78) u96 96),Z1317,Z1317⟩,⟨(R u107 Z2272 107),(R Z5772 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3234 u64 64),(R Z7759 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4688,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64),Z5261,(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z6434,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1988,Z5486,Z1988,Z1988⟩,⟨(R u56 Z2748 56),Z7018,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),(R Z5057 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2155,(R (R Z5680 u27 27) u91 91),Z2155,Z2155⟩,⟨(R Z2998 u124 124),(R (R Z7360 u16 16) u28 28),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z386,(R (R Z4488 u27 27) u91 91),Z386,Z386⟩,⟨(R u94 Z1350 94),(R Z5159 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 Z2318 109),(R Z5851 u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3318⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4752 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1774,Z5287,Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,(R Z4934 u124 124),Z908,Z908⟩,⟨Z2038,(R (R Z5591 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2787,(R Z7177 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z264,(R (R Z4178 u78 78) u124 124),Z264,Z264⟩,⟨(R u94 Z1141 94),(R (R Z5078 u78 78) u96 96),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u43 Z2217 43),(R (R Z5701 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3111 45),Z7420,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4512 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1494 94),(R Z5182 u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3373⟩,⟨⟨Z612,(R Z4774 u96 96),Z612,Z612⟩,⟨Z1850,(R (R Z5356 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z6775 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,⟨Z992,(R (R Z4993 u27 27) u91 91),Z992,Z992⟩,⟨Z2058,Z5617,Z2058,Z2058⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7293 u16 16),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z315,Z4252,Z315,Z315⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R Z5117 u78 78) u96 96),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R u107 Z2239 107),Z5730,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7592 u28 28),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z478,(R Z4572 u96 96),Z478,Z478⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),Z5240,(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨Z2435,(R Z6270 u16 16),Z2435,Z2435⟩,Z3433⟩,⟨⟨(R Z665 u78 78),(R Z4828 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1885,(R Z5381 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z6872,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4839 u27 27) u91 91) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1890,(R (R Z5431 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u56 Z2640 56),(R Z6907 u28 28),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z174,Z3885,Z174,Z174⟩,⟨(R u88 Z1020 88),(R (R (R Z4999 u27 27) u91 91) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2064,Z5633,Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R Z7300 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z331,Z4343,Z331,Z331⟩,⟨(R Z1280 u27 27),(R Z5126 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u43 Z2244 43),(R Z5754 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u94 Z3188 94) 128),(R Z7690 u28 28),(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨Z488,Z4592,Z488,Z488⟩,⟨Z1588,(R (R Z5249 u27 27) u91 91),Z1588,Z1588⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6282 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R Z4861 u96 96),Z808,Z808⟩,⟨Z1965,Z5459,Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z6961 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z191,(R (R Z4074 u27 27) u91 91),Z191,Z191⟩,⟨(R Z1068 u23 23),(R Z5020 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2093,(R (R (R Z5667 u27 27) u91 91) u96 96),Z2093,Z2093⟩,⟨Z2968,(R Z7329 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z357,(R (R Z4470 u27 27) u91 91),Z357,Z357⟩,⟨Z1336,(R (R Z5145 u78 78) u124 124),Z1336,Z1336⟩,⟨(R u45 Z2300 45),(R Z5778 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3242 128),Z7823,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4733 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5270 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z6506,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1993,Z5494,Z1993,Z1993⟩,⟨Z2768,(R Z7053 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),(R Z4137 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R (R Z5063 u78 78) u96 96),Z1127,Z1127⟩,⟨Z2196,(R (R Z5686 u27 27) u91 91),Z2196,Z2196⟩,⟨(R u43 Z3016 43),(R Z7378 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z392,(R (R Z4493 u27 27) u91 91),Z392,Z392⟩,⟨Z1453,(R Z5167 u78 78),Z1453,Z1453⟩,⟨(R u109 Z2326 109),Z6008,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3326⟩,⟨⟨Z594,(R (R Z4758 u78 78) u96 96),Z594,Z594⟩,⟨Z1781,(R Z5310 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z6725,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,(R (R Z4954 u27 27) u91 91),Z932,Z932⟩,⟨Z2047,(R (R Z5597 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R Z7186 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z277,(R Z4188 u78 78),Z277,Z277⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5087 u78 78),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u43 Z2224 43),(R Z5709 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),(R Z7450 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z460,Z4522,Z460,Z460⟩,⟨(R u94 Z1501 94),(R Z5198 u96 96),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 Z2360 109),(R Z6194 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3390⟩,⟨⟨Z617,(R Z4789 u96 96),Z617,Z617⟩,⟨Z1861,(R (R Z5362 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z6812,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R Z4843 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1918 109),(R (R (R Z5444 u27 27) u91 91) u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,(R Z6919 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z178,Z3986,Z178,Z178⟩,⟨(R u88 Z1027 88),Z5003,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u56 Z2068 56),(R (R Z5654 u27 27) u91 91),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2947,(R Z7304 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z335,Z4368,Z335,Z335⟩,⟨(R Z1301 u91 91),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2248 43),(R Z5760 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u128 (R u94 Z3197 94) 128),Z7714,(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨Z500,Z4616,Z500,Z500⟩,⟨Z1614,(R (R Z5253 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u128 Z2481 128),Z6338,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4868,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1969,Z5474,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z6994 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4083 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1093,Z5027,Z1093,Z1093⟩,⟨(R Z2100 u120 120),(R (R Z5672 u27 27) u91 91),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2989,(R Z7349 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4477 u27 27) u91 91),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u94 Z1340 94),(R (R Z5150 u78 78) u96 96),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u45 Z2310 45),Z5790,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3293 128),Z7835,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4741 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1755,(R Z5275 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6554 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z896,(R (R Z4918 u78 78) u124 124),Z896,Z896⟩,⟨Z2017,Z5502,Z2017,Z2017⟩,⟨Z2778,(R Z7063 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z251,(R (R Z4150 u78 78) u96 96),Z251,Z251⟩,⟨(R u88 Z1133 88),(R Z5067 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2204,(R (R Z5691 u27 27) u91 91),Z2204,Z2204⟩,⟨(R Z3073 u64 64),(R Z7386 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u88 Z398 88),(R (R (R Z4502 u27 27) u91 91) u124 124),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5172 u78 78),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2331 45),Z6050,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨Z603,(R (R Z4765 u78 78) u124 124),Z603,Z603⟩,⟨(R u107 Z1815 107),(R (R Z5340 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z6758,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩,⟨⟨⟨Z146,Z3873,Z146,Z146⟩,⟨(R (R Z957 u23 23) u27 27),Z4965,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2051,(R Z5608 u96 96),Z2051,Z2051⟩,⟨(R u56 Z2841 56),(R Z7250 u28 28),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4214 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5095 u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u107 Z2229 107),(R Z5716 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3145 109),Z7483,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z470,(R Z4541 u124 124),Z470,Z470⟩,⟨(R u94 Z1554 94),(R Z5219 u124 124),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3395⟩,⟨⟨(R u45 Z628 45),(R (R Z4801 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1867,(R Z5373 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z6844 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z751,(R (R Z4848 u27 27) u91 91),Z751,Z751⟩,⟨Z1939,(R (R Z5448 u27 27) u91 91),Z1939,Z1939⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6926 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z182,(R Z4010 u96 96),Z182,Z182⟩,⟨(R u88 Z1033 88),(R Z5009 u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2077,(R (R Z5658 u27 27) u91 91),Z2077,Z2077⟩,⟨Z2958,(R (R Z7310 u16 16) u28 28),Z2958,Z2958⟩⟩,⟨⟨(R u87 Z342 87),(R Z4432 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1307,(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),Z1307,Z1307⟩,⟨(R u43 Z2252 43),(R Z5766 u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u94 Z3204 94),(R Z7754 u28 28),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R Z507 u78 78),Z4656,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5258 u96 96),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2492 49),Z6422,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z829 u78 78) u96 96),Z4882,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1981,Z5480,Z1981,Z1981⟩,⟨Z2734,(R Z6998 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5677 u27 27) u91 91) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2994 u124 124),(R (R Z7356 u16 16) u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4482 u27 27) u91 91),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1346 94),(R (R Z5156 u78 78) u96 96),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u109 Z2315 109),Z5806,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128)⟩,⟨⟨Z565,Z4745,Z565,Z565⟩,⟨Z1770,Z5279,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6630,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨Z905,(R (R Z4925 u27 27) u91 91),Z905,Z905⟩,⟨Z2022,(R (R (R Z5588 u27 27) u91 91) u96 96),Z2022,Z2022⟩,⟨(R Z2782 u120 120),Z7161,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z261,(R Z4166 u78 78),Z261,Z261⟩,⟨(R u88 Z1137 88),(R Z5075 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u43 Z2213 43),(R (R Z5697 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7393 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4506 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1490 u30 30),(R Z5178 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2335 45),Z6078,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩,⟨⟨Z608,Z4771,Z608,Z608⟩,⟨Z1833,(R (R Z5352 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R (R Z6769 u16 16) u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3617⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨(R u87 Z968 87),Z4990,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u56 Z2055 56),(R (R Z5614 u96 96) u124 124),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7274,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z4229,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z5101 u78 78),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u107 Z2234 107),Z5724,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3158,(R Z7578 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z475,(R Z4556 u96 96),Z475,Z475⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),Z5236,(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6254 u16 16) u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3417⟩,⟨⟨(R u109 Z660 109),Z4812,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1876,(R Z5377 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z773,Z4852,Z773,Z773⟩,⟨Z1956,(R (R Z5453 u27 27) u91 91),Z1956,Z1956⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6936 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z187,Z4046,Z187,Z187⟩,⟨(R Z1063 u23 23),(R Z5014 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2084,(R (R (R Z5663 u27 27) u91 91) u96 96),Z2084,Z2084⟩,⟨Z2962,(R Z7325 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u87 Z346 87),(R Z4460 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1327,(R Z5139 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2273 107),(R Z5773 u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3235 u64 64),(R Z7761 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4692,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5265 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),Z6438,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1989,Z5487,Z1989,Z1989⟩,⟨(R u56 Z2749 56),Z7022,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u94 (R u88 Z1123 88) 94),(R Z5058 u78 78),(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z2175,(R (R Z5681 u27 27) u91 91),Z2175,Z2175⟩,⟨Z2999,(R Z7371 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u88 Z387 88),(R (R Z4489 u27 27) u91 91),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u94 Z1351 94),(R (R Z5162 u78 78) u124 124),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u109 Z2322 109),(R Z5966 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3319⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4753 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1775,(R Z5289 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z6666,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,Z4936,Z920,Z920⟩,⟨Z2041,(R (R Z5592 u27 27) u91 91),Z2041,Z2041⟩,⟨(R u56 Z2789 56),(R (R Z7178 u16 16) u28 28),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z267,(R (R Z4180 u78 78) u124 124),Z267,Z267⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5079 u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u43 Z2218 43),(R (R (R Z5705 u27 27) u91 91) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3113 45),(R Z7434 u28 28),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4514 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1497 94),(R (R Z5190 u78 78) u124 124),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2339 45),Z6118,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3375⟩,⟨⟨Z613,Z4775,Z613,Z613⟩,⟨Z1853,(R (R Z5357 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z6783 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨Z993,(R (R Z4994 u27 27) u91 91),Z993,Z993⟩,⟨(R u56 Z2059 56),Z5619,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2893,(R Z7294 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z318,Z4282,Z318,Z318⟩,⟨(R Z1275 u27 27),(R Z5118 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2240 107),(R Z5735 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7593 u28 28),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z480,(R Z4582 u96 96),Z480,Z480⟩,⟨Z1572,(R Z5244 u124 124),Z1572,Z1572⟩,⟨(R Z2456 u64 64),(R Z6273 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3434⟩,⟨⟨Z676,Z4829,Z676,Z676⟩,⟨Z1886,Z5382,Z1886,Z1886⟩,⟨Z2626,Z6879,Z2626,Z2626⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31474 ok31474)
