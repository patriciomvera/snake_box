import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s28759 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087473688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 8855446054063609479208) (lf 26940786647049) (lf 26940786647049)) (node (lf 8117504253868195217548) (lf 5460875833932270125068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823949)) (node (node (lf 10403029131) (lf 774702701744455704) (lf 10403029131) (lf 10403029131)) (node (lf 7449436175) (lf 131953475846196) (lf 7449436175) (lf 7449436175)) (node (lf 134705007239381) (lf 9003056021156922195982) (lf 134705007239381) (lf 134705007239381)) (lf 68727329300565)) (node (node (lf 15944596496389) (lf 1008893184392282140) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730988573316399126) (lf 8855446074954330406990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728667) (lf 114360618450986) (lf 1728667) (lf 1728667)) (lf 2089213)) (node (node (lf 10478164980977407000588) (lf 6862945487022662680606) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 122606687027238) (lf 5302198343) (lf 5302198343)) (lf 16443580645) (lf 3260741))) (node (node (node (lf 1089541) (lf 918841537910636588) (lf 1089541) (lf 1089541)) (node (lf 127554691563656) (lf 7600896322462261133356) (lf 127554691563656) (lf 127554691563656)) (node (lf 8781650092566125297806) (lf 6567788564747913576460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826572574799)) (node (node (lf 112711552835723) (lf 9371657641756916432920) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 116560447045686) (lf 7583703081) (lf 7583703081)) (node (lf 680007) (lf 1098959680723877908) (lf 680007) (lf 680007)) (lf 1103514964915290292)) (node (node (lf 954846693886673028) (lf 819754091852234780) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 9372081013107238862932) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 15570108464) (lf 15101305037) (lf 15101305037)) (lf 3457297)) (node (node (lf 15033680024) (lf 98966650126366) (lf 15033680024) (lf 15033680024)) (node (lf 99135754527523827993837576) (lf 134154579509296) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15638257831) (lf 3359063))) (node (node (node (lf 2617319431) (lf 12483584058) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416811) (lf 8855446056262632734764) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223437) (lf 9002812825677532119052) (lf 6510223437) (lf 6510223437)) (lf 1974385)) (node (node (lf 113810124955783) (lf 8264961083723387158552) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929043885775664726162) (lf 116560715481146) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826967) (lf 801730897383931940) (lf 1826967) (lf 1826967)) (lf 8523833403)) (node (node (lf 10671546515) (lf 12482723868) (lf 10671546515) (lf 10671546515)) (node (lf 4228341791) (lf 1044957718224109576) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348696) (lf 134152364916786) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359007)) (node (node (lf 99517145063557) (lf 9298113863140357341214) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302231115) (lf 16376389748) (lf 5302231115) (lf 5302231115)) (lf 132506789159081) (lf 3211625))) (node (node (node (lf 4899282953) (lf 15033720928) (lf 4899282953) (lf 4899282953)) (node (lf 1062944631225090188) (lf 8265060178308352278580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322191048) (lf 93468018163726) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16175194345)) (node (node (lf 5436219401) (lf 8855392002071987912728) (lf 5436219401) (lf 5436219401)) (node (lf 99517816152213) (lf 138551887888456) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564270233) (lf 1062940778772693030) (lf 14564270233) (lf 14564270233)) (lf 1711436586065690716)) (node (node (lf 14563877013) (lf 1080980466318344220) (lf 14563877013) (lf 14563877013)) (node (lf 97926681079912863791333380) (lf 14966439950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 129757942218856) (lf 1892515) (lf 1892515)) (lf 3506485)) (node (node (lf 819747502366670982) (lf 7822239234749645635624) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114947084) (lf 8560036922513145774088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224444023324234301610) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 107214597963804) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 7231763265011608305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127590605)) (node (node (lf 11476787339) (lf 954846689523630104) (lf 11476787339) (lf 11476787339)) (node (lf 7449600015) (lf 9372080995515052818484) (lf 7449600015) (lf 7449600015)) (node (lf 134705007206549) (lf 91269397528596) (lf 134705007206549) (lf 134705007206549)) (lf 13724936101522781798452)) (node (node (lf 46731190509573) (lf 810740295393411100) (lf 46731190509573) (lf 46731190509573)) (node (lf 135252212596886) (lf 9298239990318203011150) (lf 135252212596886) (lf 135252212596886)) (node (lf 9224371956932425629850) (lf 134151828045866) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072817)) (node (node (lf 1279072873654419468) (lf 92369580261406) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503794375) (lf 14161362986) (lf 15503794375) (lf 15503794375)) (lf 15906676933) (lf 3342667))) (node (node (node (lf 4630618117) (lf 11543273516) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 7527172396562072010796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523156041) (lf 93467883945996) (lf 44535523156041) (lf 44535523156041)) (lf 8523735143)) (node (node (lf 918828891447050372) (lf 9297915701458217795608) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 9298167919530025418806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974871) (lf 129752305074196) (lf 974871) (lf 974871)) (lf 8523800691)) (node (node (lf 1237015) (lf 1080962874132037660) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 139653010145376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232471756) (lf 127550328651824) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293461)) (node (node (lf 417827) (lf 8264961087021922041886) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 1728574) (lf 114912455614601) (lf 114912455614601)) (lf 15503777959) (lf 3490139))) (node (node (node (lf 11208302727) (lf 1135017070347386952) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965257) (lf 107761535320076) (lf 7583965257) (lf 7583965257)) (lf 62129856913489)) (node (node (lf 113260302033034) (lf 7527109335172172431384) (lf 113260302033034) (lf 113260302033034)) (node (lf 31339638579237) (lf 131953878499386) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002143725928598) (lf 11006361636) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599019)) (node (node (lf 12282159239) (lf 13422362652) (lf 12282159239) (lf 12282159239)) (node (lf 8523341879) (lf 116007872364556) (lf 8523341879) (lf 8523341879)) (node (lf 1843417) (lf 15972810808) (lf 1843417) (lf 1843417)) (lf 3490079)) (node (node (lf 6641602578041397330052) (lf 9371954882630858309662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772262603) (lf 630578717843881992) (lf 15772262603) (lf 15772262603)) (lf 1080992019110232232) (lf 3244397))) (node (node (node (lf 92919001325701) (lf 1144037463741677664) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288686607) (lf 7822347327737772490804) (lf 3288686607) (lf 3288686607)) (node (lf 696403) (lf 1062927584633159694) (lf 696403) (lf 696403)) (lf 16175145169)) (node (node (lf 1225023082331226120) (lf 8855446045267516456984) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 99517749035156) (lf 8265096220299510841420) (lf 99517749035156) (lf 99517749035156)) (node (lf 679963) (lf 107763280150566) (lf 679963) (lf 679963)) (lf 16980549869)) (node (node (lf 2080612379) (lf 1080987063388209180) (lf 2080612379) (lf 2080612379)) (node (lf 112713432342661) (lf 116008409235476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1071971067906097214) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 1035927981061849222) (lf 9371765736944066543656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 9127198728) (lf 130305886871749) (lf 130305886871749)) (lf 68726792478797) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 1335324) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 7822230229749414133804) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 666609713886167052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298240007368016167116)) (node (node (lf 7453250302387237781643) (lf 1134990677302804504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 401453) (lf 8265042165009354391606) (lf 401453) (lf 401453)) (node (lf 9003002018649834406036) (lf 9002776801278559600660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134706483601589)) (node (node (lf 99516071190675) (lf 1080956277062172700) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 8855446078252865290324) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 1098976173398310960) (lf 8389402717) (lf 8389402717)) (lf 3162371)) (node (node (lf 10551960982613777399822) (lf 6862963501421172195358) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503777927) (lf 14160429104) (lf 15503777927) (lf 15503777927)) (lf 15369543845) (lf 3359055))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 7600977387255553949740) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465225) (lf 76969975087116) (lf 5436465225) (lf 5436465225)) (lf 140203773485263)) (node (node (lf 1171471) (lf 8264916047727113371672) (lf 1171471) (lf 1171471)) (node (lf 102816485367955) (lf 139650191573046) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777863) (lf 747687701318516772) (lf 1777863) (lf 1777863)) (lf 16577880247)) (node (node (lf 3691192343) (lf 837769590141796380) (lf 3691192343) (lf 3691192343)) (node (lf 137451504287914) (lf 139654889193596) (lf 137451504287914) (lf 137451504287914)) (node (lf 778271) (lf 1044942872669356080) (lf 778271) (lf 778271)) (lf 3490073)) (node (node (lf 1466531) (lf 9297996769550045495326) (lf 1466531) (lf 1466531)) (node (lf 128107668971721) (lf 14966882372) (lf 128107668971721) (lf 128107668971721)) (lf 13282160193960349040680) (lf 3440993))) (node (node (node (lf 13355835527) (lf 13691805772) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 9297996781644673400884) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 130851279847436) (lf 132505178595533) (lf 132505178595533)) (lf 62129722695729)) (node (node (lf 3288457229) (lf 9371783742546483036184) (lf 3288457229) (lf 3288457229)) (node (lf 64324987412517) (lf 8265060189303468556360) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 129753378816036) (lf 5973385241) (lf 5973385241)) (lf 17114816699)) (node (node (lf 10330428896601853558792) (lf 1080976068271767580) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 565315) (lf 950367282910494732) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 15972810814) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 139648580960286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 78074452492296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846266603) (lf 3482023))) (node (node (node (lf 756688309476966532) (lf 16912769148) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449485351) (lf 9371873829932193398836) (lf 7449485351) (lf 7449485351)) (node (lf 1728707) (lf 114358739402766) (lf 1728707) (lf 1728707)) (lf 16846332147)) (node (node (lf 10134659219) (lf 9372026936926361485336) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 9298167931624653324364) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608356753915930) (lf 93462649503786) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 3959676955) (lf 16107044892) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 122606552743972) (lf 117111747289221) (lf 117111747289221)) (lf 7852597349) (lf 3359035)) (node (node (lf 57727112241189) (lf 102265856147496) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 1044909887320424456) (lf 130306155323589) (lf 130306155323589)) (lf 68726792429645) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 10603487262) (lf 1597579) (lf 1597579)) (node (lf 92919873962120) (lf 6863008545114027376684) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405532717199) (lf 9002677717688710758412) (lf 131405532717199) (lf 131405532717199)) (lf 9298226494919463764140)) (node (node (lf 3020136461) (lf 6862900447727854010392) (lf 3020136461) (lf 3020136461)) (node (lf 925745) (lf 9298077847537477845046) (lf 925745) (lf 925745)) (node (lf 778329) (lf 936830091722620948) (lf 778329) (lf 778329)) (lf 134705544077493)) (node (node (lf 117108257235077) (lf 837764092583575580) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511025036863824265240) (lf 131955623329876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369933) (lf 134148203675696) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 1302681) (lf 9371720695450234617886) (lf 1302681) (lf 1302681)) (node (lf 44535120437257) (lf 14965784624) (lf 44535120437257) (lf 44535120437257)) (lf 7449927751) (lf 3391829))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 8265069181109560524844) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750395977) (lf 1071933684510490636) (lf 53331750395977) (lf 53331750395977)) (lf 1080995317913796814)) (node (node (lf 5301854223) (lf 98966247473176) (lf 5301854223) (lf 5301854223)) (node (lf 133602945163411) (lf 112162668904506) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023635) (lf 93469494558756) (lf 2023635) (lf 2023635)) (lf 1144050111280365750)) (node (node (lf 10268893331) (lf 12214255644) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 122604673761288) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826975) (lf 11945836594) (lf 1826975) (lf 1826975)) (lf 3440925)) (node (node (lf 88255274414894044026257412) (lf 113260301500446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8560262138234951729288) (lf 15839518828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108608430249) (lf 3539297))) (node (node (node (lf 1677795335) (lf 1080980466318344259) (lf 1677795335) (lf 1677795335)) (node (lf 95119165653132) (lf 8855337974269622157364) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178579145) (lf 81373390077966) (lf 132505178579145) (lf 132505178579145)) (lf 13577312605488242360368)) (node (node (lf 5436219407) (lf 9298077831044803428376) (lf 5436219407) (lf 5436219407)) (node (lf 64325255864341) (lf 116561655005256) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272277) (lf 91263223595046) (lf 15101272277) (lf 15101272277)) (lf 2072701)) (node (node (lf 10330573028832560971784) (lf 1008919572671741980) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1663171) (lf 1004396184921784334) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 129755526299716) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 100616656707719) (lf 98967321215016) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 90169080578056) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819) (lf 3187075))) (node (node (node (lf 900812294652502148) (lf 17046683715) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228210727) (lf 9371900851529957670964) (lf 4228210727) (lf 4228210727)) (node (lf 64327135043605) (lf 1071934784022233102) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 12013756563) (lf 774706000279355420) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 9372081008709192351820) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 11408965674) (lf 1810587) (lf 1810587)) (lf 14093884494345342271550)) (node (node (lf 12550627475) (lf 17046683676) (lf 12550627475) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 122606552858660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693637) (lf 3547567)) (node (node (lf 31338833174537) (lf 113260972589096) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 127552476479496) (lf 130306960629957) (lf 130306960629957)) (lf 132507057873069) (lf 1597475))))) (node (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 123156577386536) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707800064226900869260) (lf 6124958620587021942796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057823917)) (node (node (lf 11476770955) (lf 810731499300290584) (lf 11476770955) (lf 11476770955)) (node (lf 4228177935) (lf 9298239976024551850036) (lf 4228177935) (lf 4228177935)) (node (lf 121510599237781) (lf 8781713106670514438158) (lf 121510599237781) (lf 121510599237781)) (lf 68727329300533)) (node (node (lf 29139004497941) (lf 10603446300) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 123159127523406) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 127554758180906) (lf 2056395) (lf 2056395)) (lf 2089201)) (node (node (lf 1279072873654468628) (lf 7600815249972386922526) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4899528711) (lf 14161330214) (lf 4899528711) (lf 4899528711)) (lf 15638241477) (lf 3342661))) (node (node (node (lf 872488965) (lf 1080971124496269356) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 7822257251347178405932) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 91268860657676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523751535)) (node (node (lf 112711552835717) (lf 6715371531134182948888) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 9298113876334496874550) (lf 1466419) (lf 1466419)) (node (lf 778263) (lf 97866467393556) (lf 778263) (lf 778263)) (lf 9298262528114529304756)) (node (node (lf 954862087250813074) (lf 837768490630152220) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11585104751532957909018) (lf 131956428636256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 15838576688) (lf 14832804045) (lf 14832804045)) (lf 3522833)) (node (node (lf 303139) (lf 9297969747952281223198) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 1826872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911047) (lf 3539287))) (node (node (node (lf 79187223900077411688054791) (lf 13087752250) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 9395699724) (lf 7583965261) (lf 7583965261)) (lf 62129856946281)) (node (node (lf 86871016292486) (lf 100065759117336) (lf 86871016292486) (lf 86871016292486)) (node (lf 8929061900174174208146) (lf 123157785346106) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023623) (lf 97867541135396) (lf 2023623) (lf 2023623)) (lf 8255266875)) (node (node (lf 12282159251) (lf 1135009369000722460) (lf 12282159251) (lf 12282159251)) (node (lf 8523341883) (lf 1004380791624548364) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457348688) (lf 507960) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408159)) (node (node (lf 125906229469349) (lf 9371900839435329765406) (lf 125906229469349) (lf 125906229469349)) (node (lf 7181295691) (lf 127558314950718) (lf 7181295691) (lf 7181295691)) (lf 1080992019110461640) (lf 3260777))) (node (node (node (lf 92919001325703) (lf 15033172035) (lf 92919001325703) (lf 92919001325703)) (node (lf 129753983254668) (lf 8855355988668131672116) (lf 129753983254668) (lf 129753983254668)) (node (lf 1080987069898670284) (lf 9529851918) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175194321)) (node (node (lf 1225005487863463944) (lf 116558433779736) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702322573477) (lf 139651399532616) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 11140530214) (lf 761931) (lf 761931)) (lf 1711436585663037532)) (node (node (lf 14563877001) (lf 14227767324) (lf 14563877001) (lf 14563877001)) (node (lf 97926681115941660810297348) (lf 122605076463630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 130857453863016) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 1035927981128999074) (lf 8264961092519480180776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939107644646129676) (lf 765686706665242632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1941613) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 107214866432028) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 138549740404776) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465414) (lf 7674485122781442850828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127590573)) (node (node (lf 13624270987) (lf 1008889885857382424) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842870677880846) (lf 8264979114614571089974) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 134704470204565) (lf 6567806583544469602324) (lf 134704470204565) (lf 134704470204565)) (lf 13724904574675183108148)) (node (node (lf 46732801187861) (lf 819747494782369820) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 138552290541646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 97860293378096) (lf 1810525) (lf 1810525)) (lf 2072801)) (node (node (lf 1302559) (lf 9297915704756752678942) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 14966669354) (lf 13490512007) (lf 13490512007)) (lf 15906676901) (lf 3391821))) (node (node (node (lf 9463472261) (lf 13087637548) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431499) (lf 7600959372857044434988) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412365) (lf 801717702841729036) (lf 53331750412365) (lf 53331750412365)) (lf 8523735119)) (node (node (lf 112161729912970) (lf 9371702677753190219800) (lf 112161729912970) (lf 112161729912970)) (node (lf 102816619602099) (lf 9371954895824997842998) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038938879508502) (lf 130851816718356) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800679)) (node (node (lf 1677910035) (lf 12080021532) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 138554572243056) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 129749620342832) (lf 794719) (lf 794719)) (lf 3375385)) (node (node (lf 1351843) (lf 100066161770526) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 1826878) (lf 128106595147913) (lf 128106595147913)) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 13355786375) (lf 1080976073842098252) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 100067638165556) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096337) (lf 114358605185036) (lf 7584096337) (lf 7584096337)) (lf 62129856913457)) (node (node (lf 113260302033030) (lf 8855274908481676066840) (lf 113260302033030) (lf 113260302033030)) (node (lf 31339638579221) (lf 9372026955618059157562) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 107763145932836) (lf 1777753) (lf 1777753)) (lf 16980598971)) (node (node (lf 6715326495144419672198) (lf 1135017065582231580) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216672799) (lf 14161117196) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843409) (lf 16375513144) (lf 1843409) (lf 1843409)) (lf 3522847)) (node (node (lf 8412526040113757855906) (lf 131951999451166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758980235) (lf 76974940848136) (lf 13758980235) (lf 13758980235)) (lf 1080992018976014504) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 16107724912) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449485355) (lf 8265069185507607035956) (lf 7449485355) (lf 7449485355)) (node (lf 680003) (lf 97866064740366) (lf 680003) (lf 680003)) (lf 1085498367919587536)) (node (node (lf 1225023082331209736) (lf 123155503644696) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134152566751396) (lf 116561923440716) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007691) (lf 134151559610406) (lf 1007691) (lf 1007691)) (lf 16980549853)) (node (node (lf 1946378259) (lf 15033171996) (lf 1946378259) (lf 1946378259)) (node (lf 125908377215173) (lf 14161182740) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1062977062656868414) (lf 1990819) (lf 1990819)) (lf 3178809)) (node (node (lf 1384489) (lf 7600896320263237877800) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 74770951831560) (lf 112713566560397) (lf 112713566560397)) (lf 68727060930637) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 1597468) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 8855247897879028072492) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967751) (lf 6567707499954620760076) (lf 131405666967751) (lf 131405666967751)) (lf 9298240007368016167084)) (node (node (lf 1155085) (lf 1143997876691763224) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 109963377180726) (lf 7583703085) (lf 7583703085)) (node (lf 9002984002601856041108) (lf 801722100888240148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461525)) (node (node (lf 117108257235091) (lf 11274616860) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 123159530176596) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 458800) (lf 6510321693) (lf 6510321693)) (lf 3227907)) (node (node (lf 10551960982613777367054) (lf 7600833264370896437278) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8486430125394151096454) (lf 14965735472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9003074085041038983332) (lf 3457359))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578930204834) (lf 8265060173910305767468) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192783) (lf 882782497342357516) (lf 62128917192783) (lf 62128917192783)) (lf 140203773452495)) (node (node (lf 122891) (lf 8855211858086892765208) (lf 122891) (lf 122891)) (node (lf 133603213615283) (lf 9372080996614564446262) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023641) (lf 747687701855387684) (lf 2023641) (lf 2023641)) (lf 17114783975)) (node (node (lf 2080563219) (lf 918834384642424860) (lf 2080563219) (lf 2080563219)) (node (lf 137451504287898) (lf 1004379691844468744) (lf 137451504287898) (lf 137451504287898)) (node (lf 1843423) (lf 1044949469739221040) (lf 1843423) (lf 1843423)) (lf 3522841)) (node (node (lf 29140078370853) (lf 9371783745845017919518) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 14966980688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 108807456308923179341512744) (lf 3473761))) (node (node (node (lf 11208417415) (lf 1135019269370642508) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 9371783757939645825076) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 134149814779916) (lf 123709085573321) (lf 123709085573321)) (lf 62129722499121)) (node (node (lf 5435940877) (lf 109961363914776) (lf 5435940877) (lf 5435940877)) (node (lf 64324987412501) (lf 8855355999663247949896) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 134151425392676) (lf 6510288969) (lf 6510288969)) (lf 16846315707)) (node (node (lf 10330573011789929414664) (lf 13690830876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 614467) (lf 1071979316256817164) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 16375513150) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 1368103) (lf 9372080983420424912926) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 639585918038163464) (lf 1679437) (lf 1679437)) (lf 15906726091) (lf 3178869))) (node (node (node (lf 900803497552822404) (lf 16913031292) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228259855) (lf 8855392017465150701620) (lf 4228259855) (lf 4228259855)) (node (lf 1990867) (lf 129751902421006) (lf 1990867) (lf 1990867)) (lf 16443662515)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 131955086458956) (lf 134152566636692) (lf 134152566636692)) (node (lf 1827037) (lf 801734195918815274) (lf 1827037) (lf 1827037)) (lf 14093884496544902529118)) (node (node (lf 10671579283) (lf 1135039055815114780) (lf 10671579283) (lf 10671579283)) (node (lf 125908377182341) (lf 122606552809508) (lf 125908377182341) (lf 125908377182341)) (lf 7047258181) (lf 3391803)) (node (node (lf 31339370061863) (lf 9371783751342576058408) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912724033677) (lf 9127313416) (lf 114912724033677) (lf 114912724033677)) (lf 68726792233005) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 10603749406) (lf 1335443) (lf 1335443)) (node (lf 127554691580068) (lf 7822239236948668891180) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405532684431) (lf 738667307924226060) (lf 131405532684431) (lf 131405532684431)) (lf 9298240007367613317292)) (node (node (lf 5167620109) (lf 7822131139562495524888) (lf 5167620109) (lf 5167620109)) (node (lf 3288703017) (lf 9371864823832450269238) (lf 3288703017) (lf 3288703017)) (node (lf 729159) (lf 1044916484390125588) (lf 729159) (lf 729159)) (lf 1135041812513980628)) (node (node (lf 117110136316053) (lf 1080958476085461020) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405154423445291048) (lf 9372026969911710318676) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6241755165) (lf 507952) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 15100797081) (lf 6862999530218191224862) (lf 15100797081) (lf 15100797081)) (node (lf 57729259970569) (lf 116011630624816) (lf 57729259970569) (lf 57729259970569)) (lf 16040927463) (lf 3424597))) (node (node (node (lf 13221666949) (lf 13087719478) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1098955282677366796) (lf 62127843418185) (lf 62127843418185)) (lf 1144046262788374734)) (node (node (lf 647183) (lf 9297969744653746339864) (lf 647183) (lf 647183)) (node (lf 133603213598867) (lf 9371864826031473524794) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728663) (lf 90163711967268) (lf 1728663) (lf 1728663)) (lf 2056315)) (node (node (lf 10671562903) (lf 1135007169977434140) (lf 10671562903) (lf 10671562903)) (node (lf 4228341815) (lf 14161084424) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 1062947375842525234) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 99517413531813) (lf 9298086841542593069086) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 15973638254) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789388489) (lf 3162467))) (node (node (node (lf 1677795333) (lf 14228676692) (lf 1677795333) (lf 1677795333)) (node (lf 129753983303844) (lf 109963242962996) (lf 129753983303844) (lf 129753983303844)) (node (lf 132506252353741) (lf 747675607227482126) (lf 132506252353741) (lf 132506252353741)) (lf 13577312604388730732592)) (node (node (lf 3288440841) (lf 113259898847256) (lf 3288440841) (lf 3288440841)) (node (lf 64324987297813) (lf 8855446071655795523656) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 11140464678) (lf 14564368585) (lf 14564368585)) (lf 14020088513050675347548)) (node (node (lf 10268893333) (lf 13825064988) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 116008006582286) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 127557308317776) (lf 1925351) (lf 1925351)) (lf 3162419)) (node (node (lf 127005875314855) (lf 9297969753449839362088) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947140) (lf 747672308155727880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943787) (lf 3219847))) (node (node (node (lf 5033271307) (lf 17047249022) (lf 5033271307) (lf 5033271307)) (node (lf 2886000655) (lf 8855446060660679245876) (lf 2886000655) (lf 2886000655)) (node (lf 102762974726248130400632900) (lf 9002893891570336563214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 810734797835190300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 8265096221399022469198) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056415) (lf 1098971775351849002) (lf 2056415) (lf 2056415)) (lf 17114816759)) (node (node (lf 12550627467) (lf 1144052852273938460) (lf 12550627467) (lf 12550627467)) (node (lf 8412670170696942895236) (lf 1044957720103157796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315693605) (lf 3178821)) (node (node (lf 57728185999399) (lf 9298086847040151207976) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 129751499767816) (lf 130305886822541) (lf 130305886822541)) (lf 139104127639757) (lf 878304192119652376))))) (node (node (node (node (node (lf 1138821) (lf 107212987154460) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 9298167911833444024360) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132620) (lf 639588116121894924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091597)) (node (node (lf 13624254603) (lf 819738698689249304) (lf 13624254603) (lf 13624254603)) (node (lf 7449600039) (lf 138550545711156) (lf 7449600039) (lf 7449600039)) (node (lf 134704738771093) (lf 9003083042754686468110) (lf 134704738771093) (lf 134704738771093)) (lf 68727329169461)) (node (node (lf 46731190542357) (lf 1134993975837704220) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617260679318) (lf 9371954909019137376334) (lf 100617260679318) (lf 100617260679318)) (node (lf 1663131) (lf 129753781469226) (lf 1663131) (lf 1663131)) (lf 2089185)) (node (node (lf 1279072873654468620) (lf 8264898036627138740254) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302181895) (lf 14966636582) (lf 5302181895) (lf 5302181895)) (lf 15638241445) (lf 3424585))) (node (node (node (lf 4630585349) (lf 11543085091) (lf 4630585349) (lf 4630585349)) (node (lf 3959791659) (lf 102266124582956) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092016033906830) (lf 8781397853597086302220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211023)) (node (node (lf 94567463469188) (lf 8264898033328603856920) (lf 94567463469188) (lf 94567463469188)) (node (lf 32439284441139) (lf 9371900852629469298742) (lf 32439284441139) (lf 32439284441139)) (node (lf 974919) (lf 9932570644) (lf 974919) (lf 974919)) (lf 1135041811574325428)) (node (node (lf 954862087049461892) (lf 918833285130780700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751532957843482) (lf 9298240000213807661152) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 15972810800) (lf 16980353237) (lf 16980353237)) (lf 3358995)) (node (node (lf 319523) (lf 6863008537417445982238) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 14965784632) (lf 110514274869385) (lf 110514274869385)) (lf 16040911015) (lf 3359067))) (node (node (node (lf 9597689991) (lf 1135014320964337722) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 131952938975276) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192777) (lf 1098955282677432332) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946257)) (node (node (lf 927828394254614662) (lf 9297978751853001097240) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 9298167921729048674362) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 11006312484) (lf 1630359) (lf 1630359)) (lf 17114833147)) (node (node (lf 10671546503) (lf 1144016568389681180) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 950340894631034892) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457315920) (lf 15570108472) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440927)) (node (node (lf 99517413499013) (lf 123155906297886) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 130856849883198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1080992019110461608) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 15033983072) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288686631) (lf 112162266251316) (lf 3288686631) (lf 3288686631)) (node (lf 1080987069898670280) (lf 78069486714894) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16175177961)) (node (node (lf 1225023080049508360) (lf 9298113859841822457880) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 134702322573461) (lf 8265069198701746569292) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 1044926379994841126) (lf 1007709) (lf 1007709)) (lf 16980599029)) (node (node (lf 972861642219094152) (lf 1135023662652096540) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681115943859833552900) (lf 1004417075643023374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 130857722298476) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 1035920284480454790) (lf 100066832859176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114897932) (lf 765686707604766728) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727060930667) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 112163272884252) (lf 1138823) (lf 1138823)) (node (lf 57728186064937) (lf 139649252048936) (lf 57728186064937) (lf 57728186064937)) (node (lf 100948774286038799349235726) (lf 8781289767206029213708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 130307497500845)) (node (node (lf 11476885643) (lf 1080947480969052184) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567661928462) (lf 102266795671606) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 9003002018649834406084) (lf 765693304271880212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664576213)) (node (node (lf 83417800140907063963435012) (lf 927833887449874460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135252212498582) (lf 139651802185806) (lf 135252212498582) (lf 135252212498582)) (node (lf 6510321749) (lf 11945787440) (lf 6510321749) (lf 6510321749)) (lf 1974497)) (node (node (lf 10551960965571011592206) (lf 9371702681051725103134) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503843527) (lf 122606955511850) (lf 15503843527) (lf 15503843527)) (lf 16443547845) (lf 3457357))) (node (node (node (lf 10000343173) (lf 1135014320024813612) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 8265042159511796252716) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465229) (lf 76969572433932) (lf 5436465229) (lf 5436465229)) (lf 132507192090831)) (node (node (lf 918828891447050372) (lf 6641602569237720039448) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617462112403) (lf 131953610063926) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777875) (lf 134150351650836) (lf 1777875) (lf 1777875)) (lf 8523800631)) (node (node (lf 2080579607) (lf 1135006070465789980) (lf 2080579607) (lf 2080579607)) (node (lf 138001260109995) (lf 139654083887216) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 130849266188336) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 1368227) (lf 8264979101420431556638) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 13154017348) (lf 128107132035269) (lf 128107132035269)) (lf 1908841) (lf 3375457))) (node (node (node (lf 10134610055) (lf 13690830883) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 8855274923874838855732) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858317001) (lf 127552744914956) (lf 114912858317001) (lf 114912858317001)) (lf 62129856716849)) (node (node (lf 927828394254614662) (lf 102264782405656) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864371) (lf 138550948364346) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288981) (lf 114360215797796) (lf 6510288981) (lf 6510288981)) (lf 17114816755)) (node (node (lf 1253401) (lf 1144024264971190300) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 14966423564) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 13959299134) (lf 942183) (lf 942183)) (lf 3195173)) (node (node (lf 8412490009117514285188) (lf 9372026940224896368670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772278987) (lf 6272532570977943535624) (lf 15772278987) (lf 15772278987)) (lf 7315742763) (lf 3375473))) (node (node (node (lf 110512261111941) (lf 1135039060579942512) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228259879) (lf 113261777895476) (lf 4228259879) (lf 4228259879)) (node (lf 679955) (lf 9529966606) (lf 679955) (lf 679955)) (lf 7852679219)) (node (node (lf 3422724115) (lf 131951596797976) (lf 3422724115) (lf 3422724115)) (node (lf 134152566751380) (lf 8855446073854818779212) (lf 134152566751380) (lf 134152566751380)) (node (lf 614427) (lf 8781713119864653971494) (lf 614427) (lf 614427)) (lf 16980484317)) (node (node (lf 1946378251) (lf 1135030259721961500) (lf 1946378251) (lf 1946378251)) (node (lf 117111478853765) (lf 14966489108) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1071984262045827134) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211577)) (node (node (lf 26940786663461) (lf 8264979106917989695528) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871693) (lf 1044909887320358920) (lf 130305886871693) (lf 130305886871693)) (lf 68727060930605) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 138551552344092) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 98967589650476) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 666609714423037964) (lf 131405666967695) (lf 131405666967695)) (lf 8855504637150434525356)) (node (node (lf 1946263563) (lf 6198817661073102192664) (lf 1946263563) (lf 1946263563)) (node (lf 401449) (lf 8265060179407863906358) (lf 401449) (lf 401449)) (node (lf 9003002017000365523092) (lf 81367618945044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461493)) (node (node (lf 117110136283283) (lf 1144006672784883740) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772715033) (lf 9298167936022699835476) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369941) (lf 4161208368) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 10671579279) (lf 8264916051025648255006) (lf 10671579279) (lf 10671579279)) (node (lf 1646665) (lf 1728560) (lf 1646665) (lf 1646665)) (lf 1892455) (lf 3539279))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (node (lf 1053936882281627786) (lf 112161729380396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510223439) (lf 936825693676109836) (lf 6510223439) (lf 6510223439)) (lf 9372026984762366017742)) (node (node (lf 122887) (lf 94568200896536) (lf 122887) (lf 122887)) (node (lf 102816619585683) (lf 109963645616186) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777815) (lf 91270471270436) (lf 1777815) (lf 1777815)) (lf 17114783927)) (node (node (lf 2080563207) (lf 954863182198259740) (lf 2080563207) (lf 2080563207)) (node (lf 137451504222362) (lf 1004392885984198664) (lf 137451504222362) (lf 137451504222362)) (node (lf 1827023) (lf 1099005860212703280) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 88255274414894044227608610) (lf 109961766567966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7969930299079227113608) (lf 15571083368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 7822320306140008218676) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595529) (lf 8707745985290935238668) (lf 132505178595529) (lf 132505178595529)) (lf 62129454063665)) (node (node (lf 3288457225) (lf 8855355973274968883224) (lf 3288457225) (lf 3288457225)) (node (lf 31339638464533) (lf 113263120072776) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 1071946878650138660) (lf 6510288921) (lf 6510288921)) (lf 16846250171)) (node (node (lf 10330573028832560988180) (lf 1135019264605519900) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1614019) (lf 1098994316951322636) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 114362363281476) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 3691323431) (lf 94569274638376) (lf 3691323431) (lf 3691323431)) (node (lf 42336231399437) (lf 81372987424776) (lf 42336231399437) (lf 42336231399437)) (lf 15906726059) (lf 3252619))) (node (node (node (lf 900812293645844612) (lf 17046683683) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449600049) (lf 116560312827956) (lf 7449600049) (lf 7449600049)) (node (lf 1728659) (lf 130851414065166) (lf 1728659) (lf 1728659)) (lf 16577880243)) (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 97867943788586) (lf 1810635) (lf 1810635)) (lf 14093884496544902398014)) (node (node (lf 10671579275) (lf 1144046255204073500) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172896167502018) (lf 14161313828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047258149) (lf 3506491)) (node (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306960662733) (lf 107761266884616) (lf 130306960662733) (lf 130306960662733)) (lf 110016382146554406048989228) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 100067101294636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125297862) (lf 90169349013516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1957999)) (node (node (lf 5167751181) (lf 8855148807692109463576) (lf 5167751181) (lf 5167751181)) (node (lf 62125695672361) (lf 113261912113206) (lf 62125695672361) (lf 62125695672361)) (node (lf 974937) (lf 1062930883168043028) (lf 974937) (lf 974937)) (lf 1135041812513980596)) (node (node (lf 117110136283269) (lf 11543085084) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 138552693194836) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 13153894448) (lf 8389369885) (lf 8389369885)) (lf 3358983)) (node (node (lf 1843359) (lf 7822230222052832739358) (lf 1843359) (lf 1843359)) (node (lf 57729796874249) (lf 127558314950704) (lf 57729796874249) (lf 57729796874249)) (lf 16577798375) (lf 3490133))) (node (node (node (lf 13221798021) (lf 1008913531397734458) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 801717703244398604) (lf 5436448841) (lf 5436448841)) (lf 1144046262788341966)) (node (node (lf 5301854223) (lf 6863008534118911098904) (lf 5301854223) (lf 5301854223)) (node (lf 6863008549520194945170) (lf 113262180548666) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827015) (lf 11006246948) (lf 1827015) (lf 1827015)) (lf 8523849851)) (node (node (lf 10268893319) (lf 1144014369366392860) (lf 10268893319) (lf 10268893319)) (node (lf 34638576148511) (lf 14966390792) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 129754318340146) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490077)) (node (node (lf 95119098552453) (lf 8265096195010743402526) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443753096) (lf 15973736558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789388457) (lf 3195235))) (node (node (node (lf 2751668233) (lf 1135023667417153620) (lf 2751668233) (lf 2751668233)) (node (lf 1062944631225090188) (lf 9298059832039456702516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353737) (lf 91268994875406) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 5435924489) (lf 9298086838244058185752) (lf 5435924489) (lf 5435924489)) (node (lf 11363446580124630417428) (lf 123158724870216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14564368537) (lf 91263626248230) (lf 14564368537) (lf 14564368537)) (lf 1711436586065756268)) (node (node (lf 10268893321) (lf 1135020364117164060) (lf 10268893321) (lf 10268893321)) (node (lf 46734412161093) (lf 122605076348942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 129756331606096) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 127004935774343) (lf 9371756729744811786280) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344237589254090412032012) (lf 747672308692598792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846250155) (lf 3375485))) (node (node (node (lf 5033517067) (lf 711652306021744664) (lf 5033517067) (lf 5033517067)) (node (lf 4228210703) (lf 123157382692916) (lf 4228210703) (lf 4228210703)) (node (lf 102762089264516544363790356) (lf 8781587005880947834894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329415221)) (node (node (lf 1220629) (lf 819741997224149020) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 116562057658446) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826971) (lf 11409014826) (lf 1826971) (lf 1826971)) (lf 17114816751)) (node (node (lf 837756402512576650) (lf 6641584558137745408030) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172895966150788) (lf 1004396186532397094) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852564549) (lf 3195205)) (node (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629901) (lf 936823494652968968) (lf 130306960629901) (lf 130306960629901)) (lf 139104127639725) (lf 1080971123154092056))))) (node (node (node (node (node (lf 1204357) (lf 107214463729692) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 9371954888128416448552) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 78074720927756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057627309)) (node (node (lf 10403045515) (lf 900803493189877784) (lf 10403045515) (lf 10403045515)) (node (lf 7449403407) (lf 139650057355316) (lf 7449403407) (lf 7449403407)) (node (lf 121510330671253) (lf 90169885884436) (lf 121510330671253) (lf 121510330671253)) (lf 64328208916533)) (node (node (lf 46732801155093) (lf 1144001175226662940) (lf 46732801155093) (lf 46732801155093)) (node (lf 135252212596902) (lf 131955220676686) (lf 135252212596902) (lf 135252212596902)) (node (lf 2056347) (lf 130853293113386) (lf 2056347) (lf 2056347)) (lf 16980517089)) (node (node (lf 10478164980977407000588) (lf 8855193846986918133790) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 122606687076390) (lf 13893181639) (lf 13893181639)) (lf 16443613413) (lf 3162443))) (node (node (node (lf 1409392645) (lf 11544059948) (lf 1409392645) (lf 1409392645)) (node (lf 7181131819) (lf 9371783753541599313964) (lf 7181131819) (lf 7181131819)) (node (lf 1712209) (lf 765688905688498188) (lf 1712209) (lf 1712209)) (lf 8523735147)) (node (node (lf 112159649513604) (lf 92369177608216) (lf 112159649513604) (lf 112159649513604)) (node (lf 92484965266054652776169490) (lf 123157516910646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 581655) (lf 114359142055956) (lf 581655) (lf 581655)) (lf 2023543)) (node (node (lf 954862087250813060) (lf 1008905279020367900) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104749883086422042) (lf 138553498501216) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353229) (lf 16375513136) (lf 16980353229) (lf 16980353229)) (lf 3195157)) (node (node (lf 352291) (lf 7822239229252087496734) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 127558314950712) (lf 128107132035271) (lf 128107132035271)) (lf 16577781927) (lf 3391835))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 138550008840236) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223433) (lf 9395748876) (lf 6510223433) (lf 6510223433)) (lf 62129856946225)) (node (node (lf 113259295359110) (lf 9371765728147973521432) (lf 113259295359110) (lf 113259295359110)) (node (lf 1482805) (lf 9371954898024021098554) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 1044925280483213348) (lf 2023575) (lf 2023575)) (lf 16980599027)) (node (node (lf 12282224791) (lf 1008916274136809500) (lf 12282224791) (lf 12282224791)) (node (lf 4228309023) (lf 1004393985764278284) (lf 4228309023) (lf 4228309023)) (node (lf 1843421) (lf 15838576696) (lf 1843421) (lf 1843421)) (lf 3473695)) (node (node (lf 125906229502117) (lf 9298167906335885885470) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893214411) (lf 5239505895649074839560) (lf 13893214411) (lf 13893214411)) (lf 1049465172316979368) (lf 3178861))) (node (node (node (lf 110512261111943) (lf 1135030264486920288) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228259883) (lf 9371864822732938641460) (lf 4228259883) (lf 4228259883)) (node (lf 1080987069898653896) (lf 936826793187737614) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175177937)) (node (node (lf 1225023082331226124) (lf 9371900836136794882072) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702322458773) (lf 8855365009061525962828) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 11140579366) (lf 761883) (lf 761883)) (lf 16980599021)) (node (node (lf 1269787) (lf 1144030862041055260) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1071979316391034894) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 134156257230956) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 8486322021408760414342) (lf 9297978760649094119464) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323595) (lf 74770549178376) (lf 130306155323595) (lf 130306155323595)) (lf 62129722712141) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 123158389325852) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 9372080988917983051816) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 9002650696090946486284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104127393965)) (node (node (lf 13624500363) (lf 10200776728) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 9371783759039157452854) (lf 3288703017) (lf 3288703017)) (node (lf 8117540287063797563540) (lf 93468420816916) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664576181)) (node (node (lf 83418980840614172431630340) (lf 1008898681950502940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986125593821334) (lf 9372081009808703979598) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 1062947375842476080) (lf 6510321741) (lf 6510321741)) (lf 139654890127584)) (node (node (lf 10551960982613777399830) (lf 6715389548831227346974) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893165191) (lf 1071979318270083114) (lf 13893165191) (lf 13893165191)) (lf 16443547813) (lf 3490125))) (node (node (node (lf 11074084997) (lf 1080971125033140276) (lf 11074084997) (lf 11074084997)) (node (lf 129205167022219) (lf 109962706092076) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412361) (lf 9395634188) (lf 53331750412361) (lf 53331750412361)) (lf 132507192058063)) (node (node (lf 112161729912964) (lf 7822194189957278826520) (lf 112161729912964) (lf 112161729912964)) (node (lf 133602945179827) (lf 138550679928886) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827033) (lf 1098959680723992596) (lf 1827033) (lf 1827033)) (lf 17114783987)) (node (node (lf 1677910023) (lf 1144013269854748700) (lf 1677910023) (lf 1677910023)) (node (lf 102816283967642) (lf 9372081028500401651824) (lf 102816283967642) (lf 102816283967642)) (node (lf 1040479) (lf 134148203724848) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 1400995) (lf 102265185058846) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 14161576004) (lf 114912455598217) (lf 114912455598217)) (lf 62129453998121) (lf 3408225))) (node (node (node (lf 11208351879) (lf 13690830915) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 102266661453876) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573325) (lf 129751768203276) (lf 123709085573325) (lf 123709085573325)) (lf 62129722695761)) (node (node (lf 1006739465) (lf 9297996766251510611992) (lf 1006739465) (lf 1006739465)) (node (lf 29140480991253) (lf 139650460008506) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 127554355527716) (lf 5973385289) (lf 5973385289)) (lf 17114816747)) (node (node (lf 31337759285257) (lf 1008918473160097820) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 122604942245900) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 15838576702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 138549069316126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 639585917098639368) (lf 13893197963) (lf 13893197963)) (lf 16040960235) (lf 3457393))) (node (node (node (lf 110512261243017) (lf 16912449571) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288653839) (lf 9298086853637220974644) (lf 3288653839) (lf 3288653839)) (node (lf 1745107) (lf 107761669537806) (lf 1745107) (lf 1745107)) (lf 16577896691)) (node (node (lf 82814444134824463330082835) (lf 9298239960631389061144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1098977826827436180) (lf 123158993305676) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007643) (lf 11408900138) (lf 1007643) (lf 1007643)) (lf 1139548161054703836)) (node (node (lf 3959660571) (lf 1144037459110920220) (lf 3959660571) (lf 3959660571)) (node (lf 125908377247941) (lf 1004393987374891044) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 1071986461069115454) (lf 7315726437) (lf 7315726437)) (lf 3277113)) (node (node (lf 31338833174565) (lf 8855274917277769089064) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301381) (lf 9127264264) (lf 121510062301381) (lf 121510062301381)) (lf 62129722466349) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 139651063988252) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 9371756731943835041836) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813078204559) (lf 81373255860236) (lf 113813078204559) (lf 113813078204559)) (lf 9298240007368015970476)) (node (node (lf 1946263557) (lf 6715326495137909162008) (lf 1946263557) (lf 1946263557)) (node (lf 7583703081) (lf 112162400469046) (lf 7583703081) (lf 7583703081)) (node (lf 729171) (lf 9932505108) (lf 729171) (lf 729171)) (lf 139104664330421)) (node (node (lf 99516071190661) (lf 810742494416699420) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638497305) (lf 9371954912317672259668) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 127550328602672) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 999886538786652302) (lf 94568603549726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874309) (lf 1826864) (lf 57729796874309) (lf 57729796874309)) (lf 7449944167) (lf 3375445))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 7822347323339725979692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 1062926485121531916) (lf 7583965263) (lf 7583965263)) (lf 1144046262788374758)) (node (node (lf 253967) (lf 7379508360984463310872) (lf 253967) (lf 253967)) (node (lf 133603213631667) (lf 9298059835337991585850) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728711) (lf 8560036937906308562980) (lf 1728711) (lf 1728711)) (lf 16577781943)) (node (node (lf 3691241495) (lf 1008906378532012060) (lf 3691241495) (lf 3691241495)) (node (lf 1126002723126591642) (lf 122604673695752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2089183) (lf 1071986461069115440) (lf 2089183) (lf 2089183)) (lf 3391773)) (node (node (lf 88255274378863047984037892) (lf 112160789856286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560226109437932765320) (lf 15839420524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132506789404841) (lf 3514795))) (node (node (node (lf 1122313) (lf 1080980466318344227) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 8265042163909842763828) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 8707800028486463782924) (lf 123709085556937) (lf 123709085556937)) (lf 13577312605488510795824)) (node (node (lf 5435940873) (lf 112160387203096) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864357) (lf 8265096218100487585864) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973286937) (lf 93469628776486) (lf 5973286937) (lf 5973286937)) (lf 9372081034555501134010)) (node (node (lf 10330573028832560988168) (lf 1144026463994478620) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630403) (lf 1004393985898496014) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 127556503011396) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 88859811120682653817520134) (lf 6715425583125804515368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 738665108900970504) (lf 59928820162629) (lf 59928820162629)) (lf 16846282987) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 17046986878) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449485327) (lf 9298113875234985246772) (lf 7449485327) (lf 7449485327)) (node (lf 1744981) (lf 134149948997646) (lf 1744981) (lf 1744981)) (lf 16846315699)) (node (node (lf 12013723795) (lf 756691601501437980) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 139651667968076) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056413) (lf 9002812842170206535722) (lf 2056413) (lf 2056413)) (lf 14093884496544365527102)) (node (node (lf 12550660251) (lf 16912449564) (lf 12550660251) (lf 12550660251)) (node (lf 7822338331541218279556) (lf 14966620196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852630117) (lf 3350935)) (node (node (lf 57727649128487) (lf 112161460944936) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323533) (lf 114358336749576) (lf 130306155323533) (lf 130306155323533)) (lf 132507057873101) (lf 3539327)))) (node (node (node (node (lf 7158066364012550996100) (lf 878301994438541356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 9371765739143089799212) (lf 127554691580040) (lf 127554691580040)) (node (lf 8191291231262545068174) (lf 747674507178983436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826572574827)) (node (node (lf 42334217805837) (lf 86871619387416) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 9371873831031705026614) (lf 7583703085) (lf 7583703085)) (node (lf 729111) (lf 1071938082557001748) (lf 729111) (lf 729111)) (lf 1135041812513849524)) (node (node (lf 810731505810817156) (lf 1144008871808172060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11584834533905444192282) (lf 139652204838996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305045) (lf 13959299120) (lf 15101305045) (lf 15101305045)) (lf 3375377)) (node (node (lf 1843353) (lf 8264952079822667284510) (lf 1843353) (lf 1843353)) (node (lf 99135164195684672269221896) (lf 130856849883184) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638257863) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 12482723875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 9298113870836938735660) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 97865930522636) (lf 62128917192781) (lf 62128917192781)) (lf 1144045712696983758)) (node (node (lf 113810124955787) (lf 7822239225953552613400) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273753084066) (lf 9298086856935755857978) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023647) (lf 1044925280483147812) (lf 2023647) (lf 2023647)) (lf 8389615675)) (node (node (lf 12282175639) (lf 1080966172666970140) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705591) (lf 122604673810440) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 130853829984306) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522845)) (node (node (lf 125905692598437) (lf 116558836432926) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 16376291444) (lf 1663051) (lf 1663051)) (lf 128108474212521) (lf 3309923))) (node (node (node (lf 4899151881) (lf 15033172003) (lf 4899151881) (lf 4899151881)) (node (lf 129753983303820) (lf 9371846808334429126708) (lf 129753983303820) (lf 129753983303820)) (node (lf 8855446076609906966728) (lf 8707610878401625505806) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16175194349)) (node (node (lf 5436219405) (lf 8265096191712208519192) (lf 5436219405) (lf 5436219405)) (node (lf 11363716797751741530132) (lf 131954818023496) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272265) (lf 1044926379994775590) (lf 15101272265) (lf 15101272265)) (lf 1711436586065756252)) (node (node (lf 10268876937) (lf 1144027563506122780) (lf 10268876937) (lf 10268876937)) (node (lf 46734412128261) (lf 14161133582) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 130855843250256) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 127005875298439) (lf 7600878305864728363048) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827885064449117683724) (lf 91268592222216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15772246187) (lf 3391869))) (node (node (node (lf 9597722763) (lf 756688302966538264) (lf 9597722763) (lf 9597722763)) (node (lf 7449600043) (lf 9298167918430513791028) (lf 7449600043) (lf 7449600043)) (node (lf 102762974726248130400632852) (lf 9002947934765865107470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 64329148440629)) (node (node (lf 15944596496403) (lf 927828389891653660) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 9371900865823608832078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 107763548586026) (lf 2056403) (lf 2056403)) (lf 1148555360443678942)) (node (node (lf 1279038238836817932) (lf 6715371534432717832222) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 122606686961702) (lf 1630279) (lf 1630279)) (lf 15906709733) (lf 3227973)) (node (node (lf 31339370061861) (lf 9298113868637915480104) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898132676) (lf 8560226073697495678984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029) (lf 10939990040))))))
set_option maxRecDepth 524288 in
private def p28759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60a17fc49f093a0bfa741c46f1d053ba604d842d01cd38d62378e349dcf00dc05247cf8fa21f3a772c1311d293b8e1558e409dc30dac2464dcb8d6a372c7444eab88de14947554edf86923b7a6caccdf0422365276fc1d51dbb0a5466e4edb83aa0bfa76cc10503053b5e2378eaa9dab14740818ea11cf205526e5c6d102ee372c7674ed3868a36462978d909da3047408a801e9d9f14e40a38177032d3b361a186f49d9705bc7504ec9898a130c1844ec78a4a1bba762c09b03013b0e1e385089d5f141420343078a56144435e8eae860b0c1426383069d831cf43db87e69b2336440c74ebf89ee13e41994ebd882a032275dc7e10ee51d8e3f687628f431fb43d084aa9d731abc359856c9d6f13bc72e449189ba124275ac7f30f271f443c94eb38bd6026c1f04e8f8a620d2c7474eb1868e3602757c6f51cca15026e5cdcb06693ab61528d8c9d57046c2484ea98a5e0d3472c4ea785560bb2752c2d902a514f626984450a793a8e23985089d43040c0c14e9f80be054a74bc52f0d5a3a5a723c585039538de0b486bd068a060c71b8e469d1f1af47478d809d3b134c223853e9cb7144c72d4e9b8c46196270ac46f1c293a6672d812d0f72063c3a5c7790e953a5e1a486f48ecb1f5c3b24e958a26135472d8e9382aa3a463d8872f8fae1cba747cd8f1cb939ae73587409d1b1b3c366856c9d170a046924e898a6e1b4437f4e8788de148c2484e8588de1242741c36709193a062bf86129cff11bc24647b58f6e1ed215ec0f5057939f60b781829cf7060c73cc7370e5901e60b4812d1c76063a03bc077000601e273bc531016e064a73ac61d0cb139ce0828e4588d23912738c2ab065d39be35f86de9cdb0aac1994e698a5e39a2735c7ed0f59391e2978e469cd315043d687ed1c8f1d043f58e468ed31de43b44e6781fa0ba2732c7ad1cc71fb43f54e6185560c2272fc0cf0301397629786ad06961bd272dc4d50a81396631186f69caf05c435f8531026e0a9419e83230ee61f843a1818e9cab0e1c1dd47e39b421b7a3efc7e10fbd1e6e3f1879b08fd394e3d78d829ca31e743db87e70dbd393e6d08d828f371f5c3cd4e4d88d2133423f8e4b9b56360a724c7e10fdd1e663cc87e10e59391e0c784a90de9391623f879b0fae1ce40c14da19b421f7a3a4c7b70e911cde3f087369c87015c0744e41827e38fe35a83089c7b1af436f4e3b830638e63a08e378fda1cd271ac52306ce123a719c0831b9138c62d485a7099138be2ed86369c5b158c2b380f9058538ae2b3855b00920792714c03301591cc63db87309c4f020c0524e258afe1712711c5810b8938862ea808304aa08da700c5a11c01387e7088258815f023428440ab815600140574dd78b4a176c6eb81e89c3b17541194e178362385a70dc58d0d3938662cd86369c2f03d41728dd28e9b1d343ed876c9c2b147c2484e13811208d21f5c5091aee0fac0564e1187da0ff42844e0f81ea3836019811e9c170e2c00f4e0989b61322703c03b09160492702c5cf0c25380e0bd8179003d380602781e89bff158c31b47118e2200026fec04f046a156c0f44dfb82f20cca6fcc58b0c2537de32585b086fb0d541fd837c8eb70fe41f485088e671f643ad471b8e361cca6fac5a10b8937ce1aa837c9be301542644def809e07926e6c1ab1b99186e0d5861a8ea71f643a94ded835600f42c881ce9bd7166c2e24de98f8e17d26f3c35700a2106c2d183929bcb18442e9c5d10ba614226f1c56d003e077c2b6801f0d6e37860a4830c9bbf06ac2c7867303a2001c1604ddd8ce61a726edc5d504690a9e07682a68ed71d6c3ec876a8e530d5401e859106f11c5e1aa803d0b220dea087c10f0e2e1ca26ecc5d50c29375e0068234881312d41864403881213d42014dd589c20eea3bfc7d50efd374e33982c29ba306ac01e85910399373e2ef808f046d37362c786730586001c0e84dcb811237262ed82348eab17d43aa87d90f8d186e15e82bf000e15540e846178c2e154c30d4dc78fda1d026e2c59b1b11032e2c185c28193032400680ca9b8719cc17186a09b8322e402f8a5a9b7f27542d78a2e97cb087c10c85850b852f8e047850897a719cc2c0869a979b2f8c5e68be504d22f4a5e6c27304ce2f325f1cbeb179e09f45f14dbd811614226ddc0890baa08e26dcc5a50b9e18fa6dbc9b5131216bc4e545cb8cd217262e585510b9136d6299846f09b213226d9c5db0c7136c62ee82349b5f1b54369856c877b362c0cb8175003d0ede1de84b1076d17662ec85d70a1136b627081649b571ebc6d4c7e10f31369e3cd87d70e71369628981810a7e368e39b8da18fc21eba6cfc3cf0849367608d8164894712a425186f49b3714d41c383c7089a107a6ccc6cb0ddd2fce1e383fe97bf2fa45ef826d17e5365e3688677058536565ed8be703f62fb231ec5db047118ee31e855b0c75364e29881710d8206446c8c6f51b1f1d243db87f49b1b05bc19143318bbe1422197c3310a0e0cba6c5c14102e6065a6c4c5810b85361e2fd86090ad9182e2fe860b0ad9361603783b885bf0a9416f4d618c9219146b04d838a56133428685409b0304dc0c74d7f8a1e11041ee4d7d8a56112c26a85449af7143c29584411af3135429e4d77810202142844d758ace154c01c81d09ae703d416041b7834606da6b8c033014d) (ReplayFast.packedGroup 6 0x1e141cf4f9d8a2a041c342847e9c7f051c71f4f9b8a06101a7ccc1db0d6e16aa7cbc093080d3e5635a86fe9f2702c40cb4f9187c21e2c39d4f3982e23ce27c7c04500e53e360398f8b801e047a7c4c7930e8d3e1e35e8e5c9f0b1b242844ef18cf63bc27c1c6bd0de53e06018802b08053b9e1ff807f1dcd0f7628d87370eee060427683dc9eff00cc0524f7d8d620abc33c4f7b89d61bca7bccdc71cc63ade75b8d809eef15b41e6862d08393dd60bb82ab1d9e0ccc19786d51c253dce05b834d0326363c37a4f7182ee065a7b7c02d00e53db600a811e9ed7157434d4f598112372272ec34b1eb239727b4c4a7073d3d9e2f186569e1319ec7844f658bb210641e84f63870e107a7b0c3cb08011e1e1c0840c8b6316c43c387c09ebf12d40cb4f5d853203a27adc5870c251f660a487d89eb31fd47abc74903253d561a68ef69ea704b40b4818c9ea3371c3d685409e9f144c2a081691e9b1eb46e3818c9e9739942a04f499b521ebc2a04f478162103a7a2c47d1b523d0e3d7853e9e83050400f4f3f8d7a1bd2775ceeb0dbd3cf62f586569e7716341bc46a5878e107234fc6a50aaa1a7a79cc6c1067a364279bc4ed08193cce38a87889e571d243fa8edb8c461be2769c51d1cdd1e663cc81529bc307646f04ea1807a16440e84e9d9b8e1eb41b24e958782102a739c7370f7939362898f329c6f0aac1824e1d8c460d2437c43e787ce14226fec6bd1d51375e1c383b29b4b03f47434d9d862a3caa6c9c02d0062123a3f6c1490fc3012c26447db8072124a3ecc143003d1236237848c8faf147471b47d58a563a5203cc53100f11f4628b8e72877b14e41de47cb8a5636923e2c6ad1db51efe2868e4c8f7b147475047bb868a364a3dbc52b1d391ea628e8e3c8f4f06bc6fe47a5835e38723c6c1af1bad0a9e0d482a68a8b13746ce41918a6206421b2c52b0a890aa60d482a88453069c114436186a20d821b1c35106c506d61a883648347068c0da41b9834606e2206c52d081911fe234847e88f711a423d45438a56150a37ac52f0de90636298818c832714c40c946f78a5e1bda379c52f0de510462968410881714b4205440f8a5a103a278c7b709e11cf63db873c8e271f5438947878fb61e1a3bec7db0ef91c9e3ed87268f171f443c647218fa21c823afc7d70ebd1c763f0871c8eef1f843c547258fda1c92077c7ed01dd010e3f680428ee31fb43b847598fda1d6238cc7770e311e8e3bb87c48f071ddc3c1476f8f961dba2a7c7d90a9d0f163ec83c48e231f64388454f8f76153a3c4c7bf0a9d1e1e3de854e89e31ea427847258f4a13c238ec7a709e112ae3d184aa878b1e1c1e247198f120f12077c72501dd010e38e804280031c6400047138e2600020ebc6c102e23b4a0d2c1a503ad14f6295853c9e6b04dc0c7c531031d3cce26a853f8a5614fa798c01505853a0e26d85231d051be629786f89dc3149477042bd83620af2700c1ad1c01384e0d78e129bdf06b46f74e33835e38ca6ddc1af1b75370e2c78dc29ba706c46e94dcd85c637326efc2e31bbd3cbe2d28db29b6306bc6d84d9f8a6a367a6cbc1b11b2d18f60d7863c83a306ac0e841cf8356073a1bac35506e90dee1aa837a8cf311cc33c40fb88ea03ea0e5c1ab039507360d581cc839306ac0e441e7835a079a0f4c1ad03d108c60d7823083cb06b40f241e3835a078a0f0c1ad03c112562378494891f11bc247449388de124a1e8c35907a10dde1aa837686f30d541bc441f8a6a107a1c9c357072508e60d78238846706bc1194237835e08da11ac1af0469108629a8420883b14d420e44238a6a108a212c53508491bfe29b86fe858706c416142c583620b12160c1b105810afe0d882be9ae706c46b94e21835e38826e7c1af1b9d362e29c8d8a9dff01dc77f41978a72065a796c38909913cae0988d7989aa14ac0ab8e911af13ca61e384049e4f00ac0384f258aba1712770c46f0d263b82791c535070e1322790c349060d3c7e16c82db19893c7675d87429e37051c1844ba188f22e823cdc6850f353b9629583151dc93c6628e8e7c9c8b1a147224f1782d23a3a3c7c7e70f6e1e3a3cdc4690a3a1e6a3cec79d0fcd1e6e36f810b0f35396e2958e5a9e2b17ac04d8c368e831fb43a08eb09c8b147472245418a561502789c1691d6139ee73d81509e230f1c787c521089e0ffa786c5050bc13c2e298812d031d391e0d58e469e1303f474246c98d921b1c2b64f0389f2141c37747858fae1e123bcc7b91cfa1cfe3bc873e885310a451947eb8f5a1fb43f58e598d820d0c2978e589c931b04297833f0d5a1bd23b9c6ad1e063b3472487729e0f144c3608f0582de0d14734ce69093e12746c84f038d820cfc7564eab89ba3aaa766c6c10a5e3b3223ec46908f93c0604d8184891b1234741836b0c293bfe2d78bec9dfb01840754d33948a17245178dbf0892152c6994ec58a363b1277dc1ab05d539160858e449df3042c0c14eef85d63bbc17647ab85a6060a38ac0010f561c5277bc51302d23a662988e989d571a5c7554ef582f637260d78dc8892311bc29284909de70aac1754d818a620d2c6c04ef188d203f423f4eef80720732758c5311d611e763db879c8e471de439147918fda1e42776c6cb1cd9376e01580a482b306bc6ed415182b2127c0a84edb86923b6a775c4ef09ca)) (q (ReplayFast.packedGroup 6 0x415c82f905d19dd417e11e8249185141761218c2ea0af32f482b8cb8a0b708f41258d04a0b309146915057847e307282ac0f10295414e01c90518b1e07424d9c9b3151a0d0c55849b3868e0cec1a489b29af3017c6bc504f8d5a230a1d3c3b1074e13222cfc59f0b3a1322826c8e309aa2c4a825c58b04ae0742749ce931af53a4674885408f3b1e7471e4d2f853234ba821c3331b620cba80dc0050469401609689aa9ffb09540ac4769845a15b2398c7690fed055639881549f7305bc28e81849f6f0e1c22a83ba9f3b112c2a1407b80f628f276ac3131da91f5608187d49dcb040c8214eb785563afa759c137203522c639b818480f722c403d8e5f8e1a2912729c73d0ee934ce39b8e52824f149c30283fe8247049c00381229477110404d87ca836f1c543a781b6943716840f44a118e6e3c62458c07b11621c2452248b19162247450d88b51486291c6c187af1ff6284250dc8b100f6286c5218a1d1e42291a50dca450e06292203dc07b1479209e002807280f701ec38588b5123a01ec0ce8829104e265a3cfc12d02d2134408285170f3211fc3cb879f1b8e1cfc72f818c904f286c08284d102d2145c2a58549148e1f5c7228a25142a3ff41558ec9060a209c41585330c820bac17680390242003c23a80f3028638c41998daf038616144ea807107760a846994a1b8e1606744148a47132e3c5c50e48298e0a292203dca3d116a01ec52147898e2a1e221eac09b012a0d843c1800080f7247408288b10a2e360c3d78da908fa0d4423f867b0e6e286c414870107aa14e4524844b147601ec50a8ecb03060624512816701361b2c1998a35056a149c09186ef16d60f9c653407b904a145c0828d830f5e36a423f847d0afa1ec439787370f5a14ac17a82c71eea28940b78181012e026c7598153095204ac097807a9d67017402f831b06c21df43b64a3b8e0229244128d830f621cbc3d787370f5a14ac08287d502a212a4095812f00b628ec51286cb02ee3dd419982b50246329251bc0350149187e02e815087ab247452181050a2e360c3d78737146d01ee1a88e630a2e11a40b786c103021c94379802900f60f5430f4a379fa6265a50dc8291162247450d8a3711693a6e14c8e9a947f022400f4a37948628fc3808a49143a360c3d8872f020a145c3d78da908fe19ec3d68e630a5614e423481311dca0c4c72486ad02a61e84415882713aa2854512805f06fe1b2c0bb8333066a28bc1598a370b7216fc2b685df1f6e02ac51a82990692026c6184a3780ae3ee410f84b5146d28fe6c187b10e5e04148024a3b9cc6145c234816f0d82060439286f30136025430fc6210c3e1c6251bc6cb02ee0cd40cb87a781121e9a50dca4314361c045244a1b9b061eb450e8e631b8e3adc4cb48af81363042414c8b1123a22bc51e88291486360c3d78a47116a28466d48737020a3e7478c8997142a3dd451248299486291c45a8d830f621cbc3d78da90eee1cdc28b810508fe11f44128829143a1a0409881530896016c02f8059030613b40b5816d00021e0c75983608f13187c3c448af923a412c4578a3b1dee28441a08a22942328fc0b48a3b1cb61ebc39b87bd14221d0450d812d0f5a371c0c6864105560cbc38780bd0d6a40043688a370dfe05ec31882348e831d043d6504ba09622d277ac2ab0da2400435a832f1dea1bfa6fcc5d51bf1412e52181050a2e05a472d87af0e6e060a7fec67b1ffa11fa824cf19208f368c72d50459f121042821c31302a941066c1903f9ef21eb281ec7630e5540ee2288420a07311042238a28a06f0d6428450358b1e1a6a819c06101d140c63dc872301d139de1a68e76a05f143429f502d9b8e1eb43db502b9cd6360a814cd8f0df1409e35e86ad1ee5409614c80b701d13c863568f20a0471a1473750218b5a196274bc6bd1d2d407e2638196a03b166c2c0856ca0370d1c73b5019867a05c43d68dc71e69405e2ef9015811e08d2809c4b509663982808c3410321403e3b387650e921fc475b4eed82ee3bb2806c171068a1b04734500b806a0742804c06700da007a803c5b90b7e15b2802c15502622872801c5870b9e15b2800c2ab1fff1b441994ffd8f2e398c6fe4fb980ae053c7dc4ffb831606827fcc0b903193fde0b883411e153e960b88fa4916322c445784d5147522c626884cd1161367602e8d9c9feb18cc318856c9fe716241bc4ff182d236027f7c169031d3fb61c984c89e7304dc79c4feb81721e1a7f4c69f1fcf1a140858cac9f773eec0c64ee99dd2191c1f04fe58b0236247f1c55d0d393f867e98fdf9b4615027eec6710d393f6e03f80a49fb30e1c20e4fd78f5e3bae39b87df1dd53f5627583e09fa705a40c14fd18f6a150a7e7c3c10e493f3628684cd08720d747a24f499e9211fa7e5c37b0b1210127e4c04f03d13f1e7cd86ee97e711445f94de98a9e37a27e2ce6b0a7d3f0e15b86789f8312c426281649f7f1ab479f47198e32000273ac0b101aa39d42124fbd8b2237ca5e9c2e917a60bca7dccfb908f93eee253840c9f730d6c1dc4fb78a4e14242398fb59b0e1bba7d9c33d02e23cd27d8c6211f5f104420784a709da06327d6c38708c53eae2e786149f53012410d43dd81360f727d3c0cf0f953e961a28f0a9f4700dc1bc4fa18cee35ca75ac40b1d6a1bca7b1c4551ec51e663cc847e9f3f) (ReplayFast.packedGroup 6 0x78a5b3cb4d16bb2d745bb4b65801a08d25aec249172d2d6630e866a96af05c47854b41805e073259bc55b0c292cbe5978b4104022dea597c203165d2cd63328e2493072dc459b8209173906964c181a4965f083c59a4b09965e18ac58449f98b4a078a4c1cb97130627e45d14b47809e078259cc4fd09f639b2132cba704ca2ce45c981ef040a2d1a132cba703d62dc45b981f304162dbc1328b34967307ac0f681ff04022e041328b38968f07ac5d38b7f04ca2cda5a1c04903c92cf602481e093f307cc5c2498383d62e5c5d1820b041a2cf45da8265809216840f241a5834a024c4c181bb04c609644fc8265019b0224066498389f613f44c1833305562eac29c8b430a6e14e45a34b5396862d1e4c6834713d12d0e1a6834912fd260e5a18e5d13062d8a5a1c53716860d341a089f2968714dc29c898d068626024c1c5350a7202ec05b898296671ab479c49ed89e612bc17082e31d09033629a8539220a033410c426584ca27b24fcc9ff16c90996132827516b909961328b9893db2d9c5e28273173d277e288900c8f770794009856c86171af473441df83be0c2a2bdc51d0d7e3c12132c27704e22d8c8828b8684ab16940f241a5972e3e1c12a85350a6e14e406a89df019227b45b340418082069212acf87172e1eec12a825b1cba14d429b857b1b7227e45ac826516ad27e61348b7c8af72e3c1348b6684ab3e1c5cb857b04aa2d4c59985350a6e14e46dc8b4704de2d0c04480cc8af73e1c5cb87bb04c6020c29a8539177a2cf44fc8b8504de2d84066c0450199068e0d1857b17713e1e5cb82771cba2d824efc5350a7203844ef47518aea192c2cb87510345397629a853901912d964fc821a96bb0a145bf910505122d724ffc5350a6e197431d45ff8bfe15b24fdc5330a720682062c07f018927e629a85370bb6442a4f6c6630c7527ae044863c8f771eec1288b4c93cf05a428981808f772d343dd8b9693bf03245b247bba21e2e2c0dd8533221a277c4f58a0302e20d140c88dc70f5a14d43dd89e713f127ae29b8a0c93c3133481749df837613f427d853713be0cd44f949df84ae06ec27e84fb0a6613cc4ef89ed066e0aac17189e30dde04dc7c38a0493bf095c0dd82670a6a13f427d89e109521ab40c98dc70f5a279c4f589df05560cda4f3c49d086a0d924f0c9f10a6a13f427d84f3095e0cdc15582e105c61bbc74289e113f6279c4ff8435026e13348178e6b0325278635e8307093e133472e89e0a21b2e2c0dd84fd09f614e488683351301443629c81bb0a6e26343608533130a14d44c1843511ee144c2a187ad04ce09ac886510f84d22e2a886ce630ded442e2d2863e96fb09bc5be51098b4a37ba882c5350a72022402780cc974f44145d38b9304062dca807c1370696403c180510785aa334a882d105173a081c5b8510583fe08345bd510386860d344c8510185d6122c17450ff8b16094c87287090c313a7605c84351d3a064287ec62b0ded43ee3128433081d43e62698adea1ef19cc16050a78056429a87ac5cf0c2143ce317838d083943c629183c708a218041b783fe9f0b149c7c2437f86fe187421250ef89a610bc29f50ed89a60d92875c04f213543a66178cbd049e348a873c2330472020c13150e58baa162c1298614a1c7094401a80aca1c30c4c55350df8472096286ec7cf0f6537ce29285271be5436e0048017014943666818ccf047a3482861cccf189a09246904dbf9b7e2912122c2f301ea0b12121c243218630a41228c1ca187091c8614243989e33441218d04a1af001400a8120a1ab000c0078120a1a7065404380c2a1a30fdc23150cf82be01c2008c01100263ae2664cd1b1992092c6a750cd8b160732865c7230f71432604d80eaa18f163c0e550c5999a312c1248d1ea187093c65c4d3b806a0722660c099128130f611e8241047e330469d904b187943066bb8f7ea17f368c0c24f438e6e3d0a85ec5db046542ee031801ea173411c76550b794fa2b0c1528aa6a16b005409250b39aee420405250b18b16072a7e4c033024906262d28fc882ff05fc2738188a15f103c271853e9f6f17047db50ad8a1e14fa855c50f087e14fa060c0c1017e007a854c037214f01fc05350a58106029a851c0390929428601c803d091d427e2af85650c7142762ac80090ad6047c34e8e84a13707a435985a50dfd40fe81f8540a133136428f90910ce635cc84950978b0e1a72847ce7f211e3a1284ac1770341424e34e858d091d42467428e7f01ea423e01d811ea05313dc27c83349fe30d2c8148ff0a11b38c40f4508b813610f4072508988ca38d423150879b16421c0cb83bd0a0a0e3c20f5087898a051420f9085879e007a841c4230842131428281969c6b136c71a5081806600dc2474fa1866a3e84197504b806a412a6bcc07f018d1e8e2238d788ea316cc3d187508e831d046c1507f82ee0cca83ecdc71e2541ee25a84c5077140ae8158f348d43158c35050798d5a0c1a83bc6850f7d3d262868f488fab04b43ea43d5812e0f5283ac7af1cb541ce01580a6a0e31b2c199506f816e0a64073506d82f20b02802c131200941ae33b82c09e8305147a05069826204b447e506782d23c2a832c5eb0d7e1b82831c5630c291d9e3a4876689e313c43f34e519ca211fa830c6cf0dfd417e2f986e0a0bb09646dd8262a0af))) (q (q (ReplayFast.packedGroup 6 0xddc1ba8729006245ee2c18220a2f300e40e751778546088c19441a9834e06a41945175807244aa8b9c1bb05e5091612282eaa2e3154c2aa86d6a2df03d4161516d8ab2159c30a516b9f52019c1105169871e13228b3c7291b0945960f081e300a638c279dc4d91c2a3cec40f516383ca014c18451618bde0a7c04e8c36a2bf398c70e515d811e08e21c5c38b1c11418e2aa9062a2b7175411b5159835606bc12c51578442401c6c443e583620ad46f143df87be138c1f25155a2aa0d1419e8aaaa2ab2b1c1a58a8a9b13088410c85a11b11454e1518326a2a306ec131514f816e0a64632514d81ea0cca8a5c58b039d45262ea8610a28f175411c5145896612d418451438ce21b5a8a0c5530ac61a72206c0b9081944fe33886d70aa63f7289ec04500e144ee2a985630d3544e6182830d02860b0a89bc3870849442e10d910b044144d68969120a26712bc28451318ce64442897c5870b121252896c5550ac6184288dc22b223544ae2c581d0a25308ac19a51278bc6097a892c58f039d448e1a68341158d44862c3869aa23f19ec15182eca23b14d41c38e08a237076400f4fa99f52088288ccda11cdd445e35f905e8bf317e42b644098966102288ac99903763ea67d480729f5b02dc14880e687730ee47d683b6a22702c421251118b1e1a7287ac421084a0e1c23350618b0e43d48308610a21f401c10f4be38a6e1b445f18334a21b161c5bc510b809207a2883cfdd0d3a0adc19946a18aa61a82882c1ab05d143fe1128324891b136c24650e789de0642871c003000a030a868c67b05e5433e3708fd589ca3f52866c1bb043142161ab8471099141962f7865688bf0e3c22f5059856203ea61dcc3b08f2304207dc13901f5414e332904b044140be68e8d2708f2325a191cebb0645403e17982e90ce60b123ddc1ad0f753ff6289903e9fc314648324f018a363c02772c1311dc93f4e01690ce9c3b1ab470e4f878baa43fa7b2c2d9220d3d1611e905888db144c7e940ef88da03ba1e2c35307890c862c683209e7b020c8714f39811208c2787c6750ac6157431c86770dfd3c2e266850d1e89207e26c881e9e0b0b9c8294ee189b63b8274ec2a3064e088c12f482d821620b25d2c3230eea3aec3a487ef174939b62118421071e42124cac2ab038607044ca4e0988de3822734c50901163d92730c6b51cc1399609f806f0a890e9602583a507252f065e082f2967f11041f28b3f13c1394672284ef0f35212e02f8f5c905b14342668fe09043208441688530bde21b2411c6851ca1208641085eb0be6208a410c84b0bda208272ec35506b23c3a6c2c4d90a3e39fa5e2c35d0be631525e1c3550ad2155c26e848f1cfe046c34e4bb98c6e10925d2c171171f0d1437a8b8d8952063a5bcd0e704b52dde270835506ae17046c24b4f8a6e11c41ab8a218d6a2882093c45106aa0d640934b3f8f161eca511c4e10769288609f84c8943339346d18eca93f7051c1864999837608824cac30503b2076c7018daf0665264e0dd82ea9323110c79e498f88aa375a40fc51f091d0c86245837a863f0c84277831e8fa3000c08f46e389a21f4236ec59b0bae15b21bec6dd09ca1b8a0d1ce5b1cca3922066c1a50a6a14dc299853916ee068c4cc8995132623e428984350a861eb473180cd0d82263c87e40cd96ee069429c81a30a6a264c13289d509fa13ec4c88335019a02ec5b041a3834606945bb8b7902d20df450c881f0a26150c3d68dc7131e2e645a780d10321207e0d28b770a6a14cc29c8b8d14710df60d28b770a66290c0d28b77167e14cc29b81a504ca2ddc4ea89fb00de08842e0870f043206b40e984c10a8a12bc0b28b7902d214d427e84fb09e63c1c5d2837d066a0ccc15182e505662e3c377881f0baa401a1beca2314420df42668e9c974b06945bb85350a722ce45108b8d931e032405c8b6296f306945bb891c967f14dc5244a198a6a14cc50c8a39086228b250cc435088e28aa4ffc5130ea305a4185474d8a8639ac0c8437989ca13bc74c41a396ee068c0198751131e06945cc8b3f1fb603545b141a385e60ba43398379034a09945bb82c709fa13ec29984c10a7212bc0d0814d02ca00ac052801501060cd416282f5131e2e945bc83190e9a068a1bec34b068a28621bcc1a504ca2ddc4ea84f3095e0de438486e905e60bac019875101ea088410c857f13fe16842e1837d02422e34246437d897a12bc7558bb906fa0ed21bcc1a504ca2ddc4ea83790ea208844ff86650afe184c5c6c5d517191d460af89fa86f309945bb82c70a6e14cc27984af05e6161c6dc848f21021c3c1fd86650cbe0de41ca898f17322de45e28751178536e6179858717830ba4339869a971b263c5cc8bc504d62e325bbcb6f16ce020c7fe8b8096df2e5c5bb8b8a93072dbc4c14bbd806e16241be4bb18aca08d25b6cb6d178211e45d84bb98a6a14cc8684bb580ae03aa4c7c1a50a6e14e45da8999131e2ce48814bb5834a14dc1a68341068e289c59c8a1e974f0d044cc4ba385c20cca4c7c5370a7226641a4898e96fb08c4119800516f92e7e05b80bb13752e760418ffc971f1ab48074b87846a0cd2597c04900e1260e5978982970b06bc11b8565003d2dde11e8b7697032ee45cb824b16ed2dfe01a90cc96fb154c0e64b7b810608c25b9c58516e300d40e64b6f8b42) (ReplayFast.packedGroup 6 0x137476b403f89b600fa932c99505560cbc18282e905d6076c0ec8ed10d321a44117856ca4c7177411b52619a82334c1648d4aa4bf1e44731840ea3bf1cd43ee8f191da603f48ef43cf9eb2176c2d28dc90c7e38bc1e79180a127137429190931d0d49762ea85d10669108620e8421071e030a874cdc9001a079265dccbb198e07dc659424f849e43a41248c4e849f093c1258c2e983b334460e90e89fdb38c47f6524f8bba08ca926c10300f13eee3c88dc71f75375e2268dd6a3e7143c22085429f9f14b42878fce9ef703cc08f484b8892212a774c44723e5103e208840f094a3dea3cac4351f5e1eb4926924e8adf0f0421680b90a36026c0b4818d0f2a1d0c3a387770e423ba2011c0230ade0f641cd8360a4b7094c8954fd19fa2387292cc5d51c2540d681a82eca4af144c2a05163860a15743589162a4ab05241845253820a01e27d7c7911b8e3eba808c74720221e4c24d8410a49f150c1b284e3249d16ee2888542881b10d42dd87ad08194946288920481f705e407d447b899a11ea7e1c6b11f8545762ef915c9ceb035c73a499583562652859c46f2165427600d909c9dab04c476a479989a21e6288cc511223246d2351c2e30ce61a8a922c7ad09470d3425152098a2248225c7c1711cc6371c3608b8ea4831a1456050e7869a188c9204f8981263d9a273c5a51c5d128e6e390e70945103605c8435248a0d9427384e3093606447c4840ca37f02248df524f893e1e52873c0b721cd493627385428f2b02e43ca840ea49746d42698a2ea4933de491d524781fa1efa876c44721d9491621a85430b761eb2921c6690cca100a3d0c4e90f4149063d68b8d9b8e398c37b86f909de2e3291fc58f0d4548f612f914b04b1128e7318dc7069a128c73b4c1d849a307291dc7ad0a8548e67598e6b0a8548de01c81d0a46b175430952339e0a45d43774575a0a215d40e843e5856e0f92752c6bd0dc1055e75281569817302c06d8c66817b0d3405e523196620de4557522f88ea11cc16046898a9e1a2205ec6bd21fa02f43fa849f1eaf1ed48da40bda1fa1fd405e8f56a45b0e3420f47c5862a1f1279bc05d1e6d36462258d9c86f31354096834b0d5a40fc1bc84e71b213f467e887f4a45718748fa4f37862a055a2ddc7911b8e02e40c98191094e3cda2dac5bb0b6948a6270907b02c9489e0dd82e8a44b2f4c1104f519ea23f7a911c29501d116d62da856ca06f11c481b52218d6a3a1c1b784b523c63a3290fc6a7061948760af821ea43737442c891a706f540d681a82e8a433112c1b24bb581262ed290bc40708060f1c23252159ace34241208d26a427018c8d44e3d8a2238f207dc2b501f544160d89104a42301946d6520f878e1082906c60f0ddd482e28891b524133684370447b8a1a11ea903c47508e60b128ddc3c723761092902c6bf240717b43705201878e114420251ff88a243bc1ab86a4a3fb17041d9503b878e40ea877c46f0a6a0f1c22890f321dd3b0e29a8ec286e30dc42474fb19d662a3a3e0c535078e11448798bf30c0217dc751477d81723ec22d9c5b306c21df43e051fb879208d27d7c0b91f5d419614f90649ecf0f1c22691f5080a18747b351f9816e18947d751f78bda0a7c32d4e9986823a627efc1711fbd47d61e3844d1fb147ce02f80e8a33f14d48798ea2a1df43c48cf4ea38ada36bc7514fbb81723eea808c7471b8e1e4c3d690ae9fbf02dc8084f9f885e3e7c87749e78a263f7c4f351f1871a13228f7c10508fd47b6049817ea3d70d0477b51e98012006c08f51e786e212527e5c0f500720492190c03b064104460888fcaa3cb138408c803ea3c706c40d6830ea3c3437432c51df8cf638528eec1c504b1476e7fa86fea3b306c40d7832e9d8f1a5c76351d7869a06428eac5890b0e39fa8e9c03302411e563ca874b0319473e28e91cea3a3148c28451cf8be6471c8e6cec10dc1472e33d8492a08f411c7dc51c98ab6184a411c515104541663488f7c9d33144474c4fcb82f241623e9cfcb0801153e2a787d2a38f146c04f8184a38b0a9c087c0ed021d470e22380ea8ebb1a642bac36f092906e62ba81b8866f08ac19b410f821e1d728e0c099030946fe02780c286db4204053403f86da364c84090a1007d46f62f5851d0136110c0c2873b8e761cfc3c587e9219d46ee25b8508a3730dbc6c24f9f9f3e1ec28dbc69f0a0613dc7ee836f0b0e0ffa8dac5110a8146ce29b86b5027e3a2420984c89c37123c70d8e8487b7146437084eb07b546c676081849f23026c7c88f00a35f04f41c54fb780de3eda796c6b71e59444e1df9112a35b364c0b251ab8d6a3a228d4c13f02c9469e09f91a580de36b28d1c51920bd4686049825887a30cd42ef83d0a33f36bc284519d8556264a1f1c78f07c53fae21e83c11fd5385626c8e14a337137c1c384530769382e1ab8e0aa33310f407551979b8e3fda10ec5ad04391c7638e8742a32b17043354823820e208a8c9c57f0b85445e28c9116a3231acc37f47618d263a120aac1550ec1463e01a91249fc715447f1518d998a34e41678ca4a317155c2b4869ca31315a434d518783d20e342d28424a30b167c2e14e018432380411051838abe07925dcc55f06ae15941ac8bb8a3031094331841ea2ff01fc7de517d868e2aaa7dec04501850ebe1d783ad04420dde01e8fbc86eb)) (q (ReplayFast.packedGroup 6 0x157c382887b0c6a1884655419b90aa21cc409816f0a3a216c23483c110a23e5c43285210a660c742b285690e0a1b5c0cd92529f2f21cc28e885b0d7e1334219879b0a7e20dc3d687af0ee21cdc3ef92050dc220ac2f18ed982de1afc2b48f191f7203f40498e9d206939be2898ed88a5b396c29687ae9a83207c6c28bad81fa19ec278452d8a3a0d541ac87370fbe06147cb86e088bb1f7c39b851302de1afc7dc8d410dc20f645d6407186aa002c1ab801309be47f422e807089e3147478c873f0fd239ba1e0c6bf0a5a0f04278445b86aa002c1ac801908b54c7e2918bc2a63b11c41ab84dd144101c603883b4a637116430392a4a633207c7828d8488b7148422d83ff263210028fec35506ae137c22e91fca633181c05252238176488a930c0c7032d42fe0b785131c9a026485f42d185a249827e2cfc51fdd4c5e3659036a62b1344411531389ba123a81bc53902ee40da988c51f17854bd626e92f48ea30d343a8530f8a9a14fa986d0cb1dd13e4e0b38f92a61717cc61b50238a4a39fa2fcc6030bf13f5e72d81031fad1a8e2c786a29e8714447a19022a613046c71a530788964b32982d1b5093a3cfa0f7cc1f185a07bc60d530389aa41e2777cefb1ddd4c0682182350ac60b02787cf0f0581286e10c8a1b04414bfe0f48be4a5fb4bec5214f7d8222007a1b4c3bb076e0da47054d8f83de345a347c68f1ef91a266c791d68afb47bc8e3857d0d114bee3858a46a5f31ac497bc2b706113e5e2f18f96a5df4bbc8f94da3813647cc6d1817ea5eb046c24952f3816e3d3a278c4f11fc141161c08621017241147fc4e9f89ae3a7a978d0a120a11e7e33d879e9fdb145c76c4df19be23fb271cc16908da38e40c752ef9b463c02198c331067149f6339927c9cf339e40a947c582621f1280ac53902ee142480a8334a5db157435b82c306113e360168f8ca10b004c00e814b21094bae672820319b14ba60c687ad25cf127c29f52e586824932971c4d51dc94b8626a8f3782623cda877c52321dd1d9e09887c50ece39da926c51d24994b7e3a48fb2a4a7006400e817d206d3f6622a8fd8a15f11046ce4a2da18e428c0e44a2989aa017414a8435017603a438f87210f221ecc857442f8a2e494a215c123193d10a6215842f085110ae516842b1451108621080c887d700dc1f552dd89ba39fa020c0ed00814b6e29190a2a5b301cc96bc00d014900c60188ff2a5ab026404e8952a5a7158c30c52d1847602aa967cdd109254b36289816f013242fc2a152cb8e961fdc3a387930172188420752c9a3ae3aa66c78ea8a14700f485152c79e821322962c6b5061910461c0843108214b0e286851114ed3df63638f7ca0bf147482f52af85224aba8e3c10508f91e3e3c786e0a347471c27791a2a3df145c8f752c18d1a1b2c6b98332a57f14842278400a57b145c08281808f0f10c43c352bb8a4a142295ccdc71fdd4ade39a87371cc61ebc37a849d0a8146ee29391ba9dfb0a6c77e52b580d205928ebc0b723ad4ace2f191cca56315342a1529383764a4a957c09901d5470e02f91c29f8f149c3078fc6a55b4ab41a0834313194ab64c0834d13e537762c7832f05c637728bcc58f22f10af617082bca55706c40d68304a55305dc3688334a323078c4fc9190a54f15fc30852a58a460d9c1ff52a3869a3aa46c78fee9de7265477952a19b9e17540578236a53f033c0a9446588c63a0c232529d8102029a94dca4f248349045665299836206bc19c529788e60b0a94ad1db1341022e04580c6a3b7273c34289bea393158c1624d2b9a5234b43218d2aa0b73a348ed4a218a6e28823f0c13d0fc13d162a891c89ac744ec7ad4d6190b620dc34288729abf2cac5408685163133466688d611ab6190c6ae4cd19abe358c3278d64997332e482d8f4519dd32e665e8cd1048232e26a5cd4b19490b4616882cd05ae330a168ccc505a234e26a5cf1f1a954a4e4cc821b00d7012484d406580ca01ac948c01f1c0644a2947c62d1fb13be628b8ef8a51b106c064528b8a4e183c6cc47c38ede1f0a74ac7911cc63a5425286f2a44b01a408b81c12449480e28e92029e3b0d047fb8f1d21fd42b66d090ac974b1b040b8834517493a660b88e98a093040c82450ff82de43fa8afc6bf1b191a2e8af87ac8a9f153c34552899da603f4151867b05dd483e227920ea50f01540f2425d84460972942c6231719407e80f86fea25f18042b64f9f89a60e047cf4d41885642b47e787ac8cdb44bc24a8e8507f6136c7d143d787ae0e641b046158476185216dc5cd04510b3e1678c8719a60b4c66142cf859e328c1688cac859f0b6c1678d4085f300340028070855319b4154404185f20102941d0a9214e0ed2940c1471f2a141c0cb527f89c2382c00f8065076935e60228d788b4f0aac71b83090b4e37ba086c0ed021902a600c800b015149f61728d72a4f7160434e5279879a109293bc00f002a031a91ec005247949d6079817ca4e705a47a68542a47b022491e52718e6e1ebc2a14983930645923a6c1690e991d4e220809d0e6747cc2a6d0cb01cd01063a9873300821534154526f852e3372936cda31e313d0e3f387b513c10a3e1478cda8a33146404d8f431f7145e61739178a4d7022411c4c1d808a01cc00280c6849f093c60e5269893e129c1d15267a13643ac0a281969daf) (ReplayFast.packedGroup 6 0x127c7f78acd067a2aba808c6c509ee1b340b4846d1df203f47538b1ca0071c145934ead9d5a1c143628faf164e1b143688ecb8a2641d439b8ecb15993ab636288f28eeb0cf43ba8eac9b1b0d046c64fff899a2c727f5c51321713f3e9868fc29f8b34dc7e1c5130f6d3ebe3628a84855309fc692410f8e863f7a076c0ed004e043c1544b3b9676346a6a9cd430d8a1aec28e8faf0dbe1f9c39e8fc30d3e354a7e1c6cd0d8a1b4427f84f709ba3a9c07e916f1e322a347648a209f5f1b3436286d109ee0b641668e5315822a3475386b51e11394e78c8e5322bd0a9615288c29f2f136470d4f4d8da237bc2a882d725da001c0e74f09827e45bc1844ea789ba386a6fbc6851541354628e86bb09ee1cdc3ef81831e121b7a59dcd5104d609dc59d4c6b99b60a1c6924bbb84b2415c5234ba7837e096412d860d014d2e0e635926b19e91dd696f877496bf1b144bb4b3b98da49ac67e4a2788ea4a5a4fcd103174e289a136cba904da27e2137c47308de09ba4fcc275177527ae239846f0d3511c61268bb684df1ba434d426d84da37dc5c485db035e11cc238826f0b4a15b40e181c70b1e27e475390bc84df2e0c4f5826d1bee2e2459d8f5904dd2cee6fb8b89035e11c423a81c50456007c1378045167527ae6fb89eb171109be1378b5e84db37dc5c481af01263e5c17982631e9a16945c1826d175127ae4f58b5f04de2e0a7cbcdf71712176c0d782e905e642f4155878d1f2e3e441248b749f2f11cc238901c9f23086c0f689d49ecb173c2c386e90c2537de1338ba88ae3165c2b8820d1bed3d36239847120053d261098b429677036c59d4f25a1aa079276cc02d187539ae237847523a512b62569132848f348c617824719dd39760e382ea9bf305a435e92c89bc715442a9863695a7111c2258ad29b2b071c1304d8f802600640614d4ba48a360a69bce6b1fbd2b46221844b15a1105e29a84b7082e142216bcd4b1eca321c16b8cac987703d40904c33987630ca1b2d20906c933b60bb8ffe90ab0a7c42a4ce580fe48f266fc51324e5146622085188c6b133431a450f8a1e42ba65dc13f258932de26891c687af15e41eb4cb384a637e2658c4d123dd320e1e6928e977319bc93d4b7f977201c212bc25716fd317e72e8070824f049c0384c259bde156c7094c1986aa48821ead2ab1bc50d461a883d497e310dc8fc477d886e1df25f6c52323fd2f8e001916a967f143c59f4be1807a486a2bac5230ae90ebe221906486eb0ebc1ba4bdd82f62f8a3f2c65921ba27823c5c5131f891cce220873289d7146c3c584ed09d64734780478b8a36026c1f08f910f1613bc3f286e086e305a48e041ff80563f6a0fec6d31f8507d6291837083e307c40fa8d95041a082c5f041f583e22f7466c820f19c907c60f881fd03ea07dc5f841fd83e22f9c0fe8d1683e307cc0fd81f917d907b60f881ed197607cc0fd8cbe83e307c497581ff040e337a0f8ccb31962083465b41ed83da07c46c74c15839607242a98005046d304e60a8c19059a304a606cc0d19da09dc62f4c0d84e209bc6414c03849a300c138826f1819300e6128277180533866708d37050e31a26a0c5551e491d36289874c8f3713343cd41098a2e025c08481808abf15942b480190abe155c71b8eb705562f0c197869b0f7631f61558993046931e62898fd698af06ec5e94bd78d7a286609692a290ab0264073482b9cfe0b9c24747f985c20b8c24a4747823e1252378c3550016007408f918b092518d60828f488afb149498b456f855640d2296c4372595138e04e8c56894b497c91d445d841a081c5eb440b82d21ef21e1ce6b0b750f0631086ad0de50d3e1a49302833739cc3d7413b825a05a47fc40b988f232a2038c0130032031c42a819b017204ec4008813033a20740968169031a1d1c3c98071069e1c1443d407188b601c44288feb108d0d3e378881302d204ec400812d033621542b2855f10d618d421b856f0c42411463e834f10a102e605c819d1039066e42a80bb0032004c063819b10860f0440e8855078615942af909f0e0618fa1e1cecf107605dc0cb84c71d1221ec315834918f10f0609d880110ca215421a80b9025a204c0b48f4d1c9904ee0cd884310aa04ec0cf881d10ca204c2898435017249cc40983c10c3a04dc41d91ab0c5621ea1e0c51302d210d405c90111f5e4ba21a7c457108d04ee0cd8843027605dc00c801324c1066e42a819b078221ac296881d08ba21941a7819910010d3e219870110f6188436086d90ff20d3c26a8d7d0f5a1ebc3c88e631d2a497c6d48e490de62144058883b094a1aac3548527028e102c409819709c60f0c50c90bf0a0e15f441b882b10b61a5c906452d9026066c22e88651e0e1c0443d445d8e16066a1e0c70903372154409819b10d60f043868864878321cc28e816f0d7e0d541e08801086a14b498f88510a861eb43d78fcf092e1172296c43510e61afc28e885b13c21ebc3ef86e10bc61cdc3d687711e8620dc76c92cd10550f060b7852d1cb6216c3d787371cdd066e43988130a3a05bc42a819b1a824c4498f886510a23f841e087e7092e1ed48554d418336204c4398855100214b46a088648a5b05bc35f835509aa396c3d7845d10a2148c2964d4186aa35020cdc81310aa002c00e885b1f2e21940cd88010242041432088550aca)))) (q (q (q (ReplayFast.packedGroup 6 0xb3464a4c8d827e059425983089917322c6468cfb05a633ca645cc8b19220b2c67b4c8b85b20b346454e19a5e239fa32ec5cf0cba3862856cdc723ad427e72d88cca0eb38c42cf81eca0d7005400380a4807f149401f5065971e1cd2826c005216941260af802d023d3cc62a985551e6208da822c58f201512e625d84b9061140c610a8e46a03b00bc0e4501181c203546054f6b8aa23daa801c5c51bd61acc7444faf83f203a23c5c44b025a13543c54f8b81fa447a7b6cfdf0787112c1e14f4d889640c46be454d889615346be45958b2a38ba6cbcd9706093c2671b91ab0556365e2d28d968cb7112c32d4b439c622d0a780c17706693bf605b813719bd3bae3568ead8d7a04dc7b94dff8aba37fa714c32f20d60cd2703c5272419283e4c5834d141d37a628281791c0e101a6cbc1e303ca1ad492a41cf8aaa073a68bc34d1419331e09e9210997f183c2939216840b331c102820b197d331e68b8201198d35462bb8de89707042c23f4b5f9d76457a362c4430bd61b1259dc0991df92cde3d791f28e4311e436d418d8e3e1c846e387b325ce063219cc6d106712ba673187b526091de628987791b0529ee0918c3b05d529ae11a9017046605ec2844a579aee38a2474ce69032d1d862928760915b147477543618af200a41b0482d8112031a3c7c551166d1bf62918ec28df7148c79446e38a4e1002366c51324e205fa362c4ed09de1e3c1f0453f82de46f215fc6991d090a9682684cd09a223aa0aac2bf054a14fc52b815516be20b40b78ead2092238a15fca57054a048c29f870302aa2d7c36282bf0e0a23a446f868502160a6434f8ca0857f1c140aa853f054a2d7c416816f0dc62c4a152c2a5057e295c38288ea864703f453d42a5857e0a9429f8a5716be20b457482bf054a14fc52b815516be20b444f86b50d760d046a183230252127c184911905460b64729432382de3fbc71c874305960c8a15fc53f105a05545af904916be0554416853f25ca0a9438289c4854b055429f82a502061c145af882d0d9a1b4437e82bf1c7e0a8c8b78e53192e09d465542bfa092040c6a842a58a7e1c0c52b8b5f105a1b3436786d10dfa1bec15f82a517051bee37d86fd0e0a1b3436286d10a0613dc71f81472502365c8b792771c3644e488e84b10996107423388eb223219ec24a8f4d03b6306229fc70514ae20b40aa853f14fa22e40b78e5b0f5e1cdc7378a748a7f1c1453e8a5716763c040aa8b5f105a05bc28e86cf0da2141c35d8a6b089612d426584db0a7e4b341b281970f5e1ee42f180b124d61cdc391818501263c2412f88ac9e13212c52d4f018e062a0259dc82d0d9e1b4437e89a106822cea774c5ed155938ee0b7851d23623b4a6a9c4d9211d354685b8aa70676394a57dc735093e4ae2574c89f1cae230a12ec09304b91b8e34286e295af000c7c54a7b82de38ec7ef4a578e06295a535c44b1aa1295e5af815514ae20b2530c43f215a3f8252bcd5314c2112c5308a5703321b3436286d109ee3c044e58ea71cae45bc7208aac94c31c145918a571aa613dc38281990d9a1b147748ea70d3e3f9c2218449086e2ba456b8f6d15f5295e6a987051e1229ec2218449086e298452b8a6b1edb1bf48fa4f0988962a02780c16f15023ab458c4ee98d9a1b448b78e41138a395c5534d518a3a150c6a887ae9aa71c140cc851d0d9a1b1437d8ee91aa629f469bcd370a85354e36886cd1cae3c0436284f71d4e1a7c7f383411aa53c0628e80fd1e123c6439b87af0a862a9a774c51d09ee3ba407e8f190e6e1ebc2a189c49dd33a9c34f89a123b632b408589be9d5b13347224e9983b60c32749c0051ed936368889166861f37c41874d3f9c620c3a39dc51d1e0217ac04d873a905b20b438186d1159120b63688a4f16be055441686d10e0a2b0a416c51d0d8a1b4428385030d7613dc41688cd0206396c7eb87af0f621ee433d92410e6e1f7c3c2872f0e4611b40bf86e125c626bc04985e30bd62a340a38ab9032e3a0c20280b1156a109c74f8ee900be1944934482d8d9a1b1436884f7033220b428e86bb0dbe1b8433d92410bd626bc26e8ab902d2354474187af0a7a2ad2416c7e70e7a26bc416846d158203f475341558da225044958d3f16be395c49c815516be1c1436686c50da213dc35a8f091d4e1c0c4b8896b12c6112c7a14d3f82aa208e0cc890282ab05544474811820e41da0aac1550e0a25aa0aac92b1022204c0aa831712260c4c49c86b50d9a1b4489c81db1d1a250441184d516be053428384f7223246d433d87ad1b8e3fdc4818147032e0c246cb916f2122001c24a84db1f1e16448bd415596be208c26a85110a0e1aec0aa8d3f0cf636340a38197236a02c43d787b90fbe1c8c3708e930e0625c2749c5eb1096254c74189489b1b1b444a08b5f1d32240a69fc6d11282135488c8b5e82ab2d7c36889411046144436686c509ee24e40988d3f0cf604c426a85110f46252426d8e1b01fa055416f4d3f89aa13dc3d1894909b63a0c70d895301fa3a4a411c92b09aa2d7c35d882312c52d7e5af8ead033236343629002970734fc686826b04ee2e0a6c6c6c51b1a273a2c1c5830b0239fa6c6cead1f5e1b3436286d109ee404435a813f06120a8c8b78ea7159a1b147ff92570f5a1dc435d8d8ca0231b1436890110e6a1cdc6e387af24ae) (ReplayFast.packedGroup 6 0x3bdc09689671e9d006e7388ef5003608ac1168f091b2e31f42ab91889b2f0aac25c8e710e061ad48d58ef51cc22f742ed8d970fb231f44ca906105d200cc1314967887e17ac8ee49659e6e40f43e24961958225847ff8709163925865898fff054a3b6c575916b12ca258485587ad1cc61c0472c8966a2d72c4c7ff82a51db62bac8b588e111ca42ac3d68e630e023964473516b96263ffc904916a9fff258c7ff8ac0a3bb09cc14486569fff2c4c76d8aeb054a146276dcfff0e1a3ffc385896316323ffc0ce89bf1ffe2c746fc91dc8d131a2476d52058c9234828eec705163d44be14c8d1aa24f1c1458950ff8446449a869c5e322a13ffe1e98b1304ce258a7ced01924311276225923884bb178c12e41d7971e1eb490c849f093a075a076cf9d0e6e3aec3ef834301d93e763d787ef06864c1269bc5131f39103e27b85030801099e1338199081e3ffc3818513163234dc4df4fff881e099c0cc8b1f1e0e26fa69bc44b1a6d0bbe74e82ee9fef017c7cf4fd7a4362a824fec16f2381099e7eb840f21a643fc35a816f0a26238c72d87ad0f5e371c3b887370fbe3fdc4df81471ffe0c2415191dd24121afc7dc86e1240a457c19380930bc6099c13e8a3d22a244bc4fe52098e022c728eed0d3163146c61a091958f5a1ebc3b887370fbe03b287fd0ff22d7396c3d68e63163e396458c512f80ba3d3287fc5130a7623844738e590fea1ed41528540a1a73f5c207870311c6396c3d68e630ee2371c7fb89bf028e1c2458f83431d9a1a9c58e83090546457a7ffc8e31fd629d27ebc40f1ffe2a847eb88e31fd61c0453a833b1cb61ebc3ef87370f5a1dc42898b1d0d7e457c78c8f8b0dbd3f5e4718e5b0f5a398c7eb8aad1cb22a92816c33b21fd3ffe20785130a760a942a087ad1cc61c0c5508e49163d3f5e0d18b1e881f258c2078ac09f1340b48eb4ebd8bee44ba56cc0690431103e575840f03322b644df4bd5809e434a56ccad917aa3e2490881990a761c3c8d58b19053202dc2258d1f1d7a318a7c4d1b117ab2f543a88b1c97ab144c384916b16312b6656c8bd51dfb06644df4bd595422c7c3818b1908963bf256cc19915b226fa57ec45923292b66289816915b22bf43a88aa295fb40fc7478ffe95b31c2455085130d5a40fc7f884d3163218743108ad923ea2bf25acc0a323b9103e2078962964316b45ac86f2881f103c56048898f5e495a207c40f11c6222429d8aeb14d2051c7678b2105563adc7ba8e3f1e360cbc182822d0b4e1ac4044804f18fa031c34d858d0b0e2fcc3874b219d9e02c40a3812316422c7c38186b523561874954830d0446169472d87af0e6e1eb43ac81d30d3e2f54145829914e5326614c828a9643051c72d87af0e6e1eb4731869f163a2c8453a8c9903b62f5608182d702fe325c7a480db17a932660818ca5062e27f2590c6bd061a1a9c79f86f3050a09d466d4a79852230ba534c53b0341270672d851313821ebc39b81690f7a2c7252ac51314ea3d544e0c9c123b63f5a205cb211386102c53c440f91c622245758f2b15821c043848ecf1dda02c40918b1f1cb61ecc3e787b90e461eb473187910a4e144c64c8a730c46212c2258299081e29549588f8914d1326672d87b90e461eb40818b1908960a64311884b24be326456c844d15f93cae72d87ad1b8e1c0479589c3240702dc7a94f2b9eaa26fa5c6c34d00f11d462898750926b370c131489b8c46226c1a68b8d0f5a495c24f849d1e563fba444c889126a2b04550896311c648240bb8e5b0f5e1f7c39b85130a76483458e921124421c3c3688ced24ce2f4c03d91c109de480c58c523ba38213bc90152219cb61ec4397921ba5c227f2908c703163d483626a8f21163948264718e5b0f5a371c8ffcf13137d47f678989c097a706ec9498bd31db2086249ac96311c624d4550507da0fa1eb249ace5b0f621cbc9718a74911346c429d82a50e1222248fe8961126a1a2e3459218a3fb2a8472d87ad1cc61c2470e8b1891131c2444488bf11c2144c8fcc44b1fa147be7aa89a6a0f741ec7b851cd9d8618e28e3c09902fd46c63808b1ea3171c04473517b8fd635f28b5c44b248a150a8b3c34d250945567ba8e71045635c415584b91672404c71b8177028e3b3c1998e311bde36bc779858722a12cee3dc872316751eae037822081db05bc8af851d1da63c647dc87ab01d94526131825923aa4522587cb7b049d12de3118625161d105e2908ec28117014425b8509082e022a8a5d05704b22752899c1ed03e200bc8a542cf836206ac16750bfa17e3332891c66f0d71447e0a78d12a207341c13b8c60985b30445e4814f1859024627a84f90121437611f8d02a17f340411e8d1ea1730d5c1ac841d00e1351e6898c43049a351a6fdc2b11bf528e68aa89a9135a0cfc4e44a31810608da515d01b039910e66628cf9047a344a214c429147228c421c8a2aa16b335c11e8cda8037002400d8121220933ce679912306862722682cd2718a608fc6844b8b9a26325c1658d0c969b2e5c5c5823f1699091e12390b51a0a08fc6274d059a0a42d61268241185119e623792ba857315ac358801f057219e2857c34315570cec5554cfb8012006c0924cf7801e000c0924cf3a24626b221dc4dd19410f7e21d835d07bd32862928ea125e2408a649c5250929324611f8c931942)) (q (ReplayFast.packedGroup 6 0x227a662cd130492331274cc6b71d31449e01b83fe91d317648e688e8a1f716b410f48e98a7223a2855c523080d42960df8aeaa0ef0aac4c9506d837e098a832c22d07a941865f480cf18c5417e0ba819683ff07fc03f8a3704313fce05585232165117e7f98262871711bc1c5845f09913eb6334821e8d8706ec10d45c58b061712192c6cf09ee4c7426e811b1f59089e3618227064940267438728874f0e9c2e1421d8c4a08724dfc5ed137e0dc2736d00708ae40241b447698ed20cd21ecd0b91cd90106165804086c30f641b0426f8b0e09ba7b2c65f1ec927ae2c089ea996f0b8c89843d78a2e32da012c02507ad35fe26e8d7e990711546414065a3b201920d6c1ad22ad07e634b92c0808307e402050598a6a46ea1b8c51d06e13dde28f84d904c6096c041836c9aa7076c18247a18f421caa69fc6d320b10cc626186b11eed050e28f84d90a6611bc8488d5303fa46e40bc814306611f4674986df0fa2031a187c51f0a66207c70a830f06de3f8c8a08ea286630cc435b8d3e9d4705ec1e58ea2861f147c26c853308de38547cb81f50d6219cc3ec830ea07b3a8498c4e6982ee1b447678e6923553ffe05b80bb13713fc634c91b89fc3160c2e14fd7823a07d207dc11301f5105e20b838f1c053f461558f1a9f6f182c3648ec6882318ac2084fad857e15b27aac6050e77116477e92a48c5b18b4116873a9e5714d435b91f0894b10d431584a49e2707d47014efd879638d41b38459022649fa2d8c5970b613b2e7658a849de323cc77b89ce9db73ae4744425d864a09743704027804e471274bcb29154e271478b8b269c73134c4da4da58d263662198cdaf066215b21f1c67b1b49027e2f9809f239e417c27683e29aff04640fa4889865e41b419a449f88da38e439b849f11111b7e93b8d8a89df47cc6d192ef1afe1ebc07e84ef06b61f7c8e586de9aff026c8f992ef0f5e13b43bb8d7e9d1738b42ec405180a2106c41646c581361b148de4de588de47546f24e5d807a0eda6d0c41f00e11f6e75087da9b2f0dac24943658d7e0d924b1c5eb12c52eb671a8bad1d0534e62e9861299c712d47b84c7d8132291a58bcb1705d51eee1558e71060a451425c822d1c621eea0efc22d045615b400f86b703bd31ae34a8e5c983f05a40b789ae97af13847db4bd3813230ba5afc117038a0ba258fc1d5163b2e448b28cd896371ab47f84b19802a029a4c9c1bb13262c5e77882e8889f113c352479d899238c494341ad835a06ac10c433782921f64701833688ff1e7423f4b1583b6086a589c1d522ca3372588c74312c31cdc75d89608bff18342ff4aff8bde17b457a4aeb8aa216f48854285986230e41428c1e954b045c95a4aa38c3a28f2550c1471cc129de797833493f71ad44fd4a3d947a3a2253acc631d1633ba539cc6b18c528f62638f709433096c8c7825e942338cc12747e38fc646d2177c5e305dd25863ef896085fb34e467182fd1a85270e6898d1b05f6336a146ce311bdd087605d8437051a03a432c81d300ae08724e0c0fd142126fe760837c937b042c83b49a7817643ea4b1c43f0cad25868af92891e31239e312841181761042344c169069a1a22472c09b20dd000600089628e770f342f040018e763bf400048e39f5a02dc0c6473b9db62bac39d816925dd2166358830890af14ec387473b90ae1cec42c48e180de286a46fc1bb22a222fe852825a913717bc5234859a24e00040cc819f162226f458a8df9162d215e3868b128f072d7c3f7473b8e162c4a399d0651f71187e92291f28a3710fc2dd8da11fc100064b180010e1a146a2bccdc7069a419a28dc001033a000438588e300021c1458f8b19137e2f5c58e413b8d822862000c00112c5006e18b861e8003006c384801b12c200048c588df1db62bac28d88e1087e04ec2bc8fd1117d15e676780b108170a641eec09b0e6504ee00088df0036226c8c5400180361c244b0801b02761b2c0bb833305461c0476d8aeb1626396c3d687631cc6000404d83dd16362ab409886ad06921be41808271050e1cca1eecedb15d6110428d8b1f1fa22a82000ce5b0f721c8c3d7877709aa146c7678eed0162026c220873301ca016c02f80590532215c42c800114e50d3e87a846282772c4c795801b9db62bac09d801b11be239445f834f11c21c0c47391f30f5a398c74b434f95d6146c21f809b0d8a1cea00dc01b1db60d3a1b1c5eb088613aa00dc8e3163a2c4c26a813b00361c0c5508f21163d006e4b0801b02762c4c3878edb15d6396c3d7899d147a1ec439781770da233b49338bd31fad04ee4718edb12c2006c09d834f869e2c4a000c10314760f74276816b02da0f8400085790f060d8a1a7caeb14ea040c6d1413b828e3b3c7ba82ab0b4e476478d899303761ac434d82e90aae455200dc8e30276006c5898e5b0f5a371c4d3840b069e47ba205c9c31e262a9209dc01b1626396c3d78737081626fc4b082ab14aa27047648b131cb6006c3d68dc709aa04b47a780b123023d5409d8afe94ab140c28283328817295420549c180361c3a4cec7df0e6e468a00dc9611db614a4589801b134e1c0c4ce49a79cb61eb46e391fd154526764b08edb0a522c4c00d8e5b0f5a371c57591ff1cb61ecc3e784d5134e31f4556401b9382396c3d987cf09aa3b6c5758703003629dc4ce8a7318fb) (ReplayFast.packedGroup 6 0x2f4246ac21b0b4a442a44dc32d0cee0b1237dc6fb044121860178b2e905b09b45a547f399d633a423c8c888fdf2f2c06f8bf681ab03545e580d117a1035606a80db180d083e5df8baf08f22daa106c20d17f2082c6a2420d841e08345f74269a20609ac1348c74840734841038d12840308045ec820f199d0806101820117f11fa607080d518e11f46027882c8f43110456947938b123e8a3c4c09d12a11e0e20a8db28efb4574212838f230d1cf6311873c8ed3188c3128b048e7f2aac563473d92ea18944af473b8baa457405782388e5b0d04897471d82e21c72362c6c5164a226c57846c58d8a29042f58a3289af15542b1861284bb177436b418782de1474724833f0fde1cdc75d87df04ba061a1c0c05f09ae1e1439783808e57392419f87828be317c403c870b14f91c6e11d8d990dde498c65c45e9823e3dec8a6415180564b6203cc07902a217a42f88a7c8df700ac7d446c58bda17cc57645f182a2040c03c814d047602642f88e931efe29e22f8c291192d17a6386814d0be2048c000869f020a17a22f8c70d029a08ec28f84d9207a1b147498f7f095608ec0a686c51d263dfc11d903d09b21c34299854b0be2093c82b91b924691b1611d903d09b2147c237870d0a66385470d91410ce23d6c8598a6b048517a66568d5f053e325a2d8d0c70fb60722275c2650f3912ae11d84ea89371554969415182a2126c25585e90e1216c2331c4dd000117a624d91570bd112ae24d85e922ae12ac593462189ba3a8497892dc895701e40a884ab06e117a6475849b82a201e43859131033e22e424d823b01561c3430b85790bd1126e0b4862109360002310c4d90e1a08ec81e85210a66152c2f8909105a117c611d9141236e3d6c7f9824e8bd3026462745798af223bc2f988d48af317b42f788d88a5f1a144794487890e0dc2275c24f20ae47546ec430f9afe1cea0a8c4eb165101e603c8151061e17a453e852f0e162a12297c51d171a03f408280011c2a19ec3d485790fb901e62978151061e17a42f88b270e12040c03c8b228a5f0544187852f0bd117c6297870b020601e43868b2a8bd32a1c0a8830f165217a43858b308bd305a43de87351b8e480a03cc12d069a4a8c27280788a5f0d34926430f82a20c3c2978709165216c6591834d225d166631d844d076914be5948a7d02d22c9c28e834d0946350c39a87dd03060b643d4452d84f233ba253d0730441105e701801f1b5e44a2187c70b02a213ac0cf88b9116a23cc0b4849b0002129c466816909360004296830f0e1a235c8de88ec861f147428f84d9213a1bc42378533028619ec3d487e70e7a060c07e8f971c6a07d4338866f056e0c3c19b84168937126c479452d91e63c5c46144eb833e23d2255c4a30e69105e20b84c8894f2e3c8ef449b8d0a3be4243cec10f510e8629686211ff21df425487930fe63e0a17ecdf9155905460a8870b14fa054438589c522d60544385814d05fa1c240918103192e0a6459142fd85fa040c3848b2907422b0c59183c1868644ba1d0c52508de1b2c0bb8ecf0e122ca429c85090742051c29c831714062c8c74c82990c4623a469243a1829a350c6528d130fa2106413a8d4885fb438459482fd0782350a17ec6cb02ee0ccc08183a082a345ac17e815114f911fe14a8d1a88a336bc3b443a1829a0e82218c09321fd0f061a1834915150e8665280f5194a344c08f904900662fbc06d8c4287033da474f4151a2d60bf44e2870f164e040c0a6851d14862ca435e9315000205441c08aef013605fc39f87e90f521b8433d85e315de026c00084db10ca2184081814d0742320c2188e85211e39fc74981731b1642a412f83c1047110c61c3845509b613d47ec8f630cc24a0c4c78487182d0f0622a8c8309b6424473f8a5506d6467a1d0c10315de026c0bf873516522c0c216862b1d290e0629183671c6a181c22c8bf308061b7c051811e82a31af4431885f0c82040c56e805f07022bbc04d843d02fe13ac39a87390e7e17a42f88e630f0a1cbc3f48e9f02a21ea42549269062e19f42d886f287032b7435e93150002290c08185230c0e0e04291805f09ae114437d8bf301260d6c0bf87350e72398c3c2872f1d3e129c2548b2107410e06521860715ba017c26b886510c2040c0a68b03070210c424d8aa7028e1e2433183c115ae1f441de8197006600ec75743c18c5632aa17ec19d134206744e78103033a14741e082fd0a3a040c0ce899713a211fc38689cb0d8a26dc5d684571d060d9c4d7867b0f521f9c39e87bd02fe059c04991070c1a100a23fc103029a26d402f870d1396112475a42fd8a3a040c0ce82fd0783000494a84d108fe274217ec51d033a053484c89d113560c4c255870d13960f0436289b9136e47d46cd818905f912ae40d8819136a12ac38689ca89d31af435f8ace893714bc09886ad0f410f0635686bd086e18841e08e730fe2126c3978ee489571ab4098852f0206135c74f8ed50e561cb438d84e902d605b47318737115a12ac7c1859902fd3ad62a587889ce71af475a86f309da39cc3f747a19dca1e8476a4789994e3e345fb45998b320e0c33e8683012e1e228c5c4d11ca13c6e35882b71e350cc622a833122393a9e26e813f1d4e3a143588673061146263428b30a2d744c44759157833227128aaca9308222a72898c19d033e))) (q (q (ReplayFast.packedGroup 6 0x3fc1c1439f8d6a051c4fd8e9904261fbc5209089082a447437f84671832175a1c1c4d50a56144c1a9853b104a28d45d68523145e485c02f835b1f3e0e7c25083830e321c92746c56d1d173a347ca85db0b9e096a73ac16f1cb61ebc3ef87ad0ee2144c82386bf01261b842f18e9c991300b464441a38a76068a392c51d0e492fe60408bf89c9f0f2c8fd4e4386b2393a093c1271c852fce5f990868c5b1b5431648618426218221dceab08751e4e1fd879293db27b406641df835e077a734c0171d4537a627c8de89c9f35fc77e4e439afe3d52513c5391cd112f65138e8a857315a415c408b897a022a65ad0b519692b7e0f591328ec7147c7cb43af8a3a4702194d2e1151909c60e282f3006609620d1c70f075e390c1948aad165a04c472d87ad1cc61d8c356834903461be40bb86cb06660a8c18082711a350ca67768147165a396c3d68e630ee22b240b786c106863b3437b90fd0d4e1874583830905460ca413582811f9e0f7456f91f515e5068e0d18ac89c870ebc476465b8532196a1d7c70f075e3aea3e5c44b1d690ebe72d87b30f9e1ee439187b10e5e1ebc39b84d5075e0a642258e4f1c86283473a81bb176a37d430e86251b162c343e58acf02ee1b2c6ec905900ae432457b47cb83760c740b7900f01fa1f2c762809315ee183c8a84e7588960a642898a4913fa36d49578acf016202ec02b81770d960cd47b88b0d202e13140a28e749c9f0ebc43d88771cb61ebc39b8eed0d1e051c567816f260e2924773844b0532396c3dc8723141a01749118f4d21922c340588af71b362b8c655c5c91dfd0ebe72d87b30f9e1ee439187af1b521eb473186231cb238741d78a8d0532112c74d86cb0cae16b42f18ec7000218d41eb867b06b61bbc2938a9701360f7465590c901622a4c02b907a875f396c3d68e631cb2188c3d987cf0f721c8c776829908960ebc7948e4f13e13ca672d87b30f9e112c74d82990f5a398c72c86230f721c8c02e8a290b5e3d348648abd156a02c46cd8ab8875f188c72d87b30f9e1eb47318e590532112c32b85e30f721c8c26a8a25075e36d49578ab90176017c2938abd19822ad2773c1bb1d32182c8a88b790126154c95e8fb700013aee75d88f51d83144c8fc88c29d771c3c47a8eed0fd6233275ac29917693abe3da8d369ceb461c87d8e749d2b0d0c68d4e799f9e0d440714e739e422ab2737c1470b4e3b3a727c1bb1769390e9708ab09bb306ec50d8e011bb137d60588e431c012ed632c86570b5a178c1108bb504c52d1e5a381e11bb305147b84db58a260264225930e9b4313544b24b098a722e544e18b4719c6459225bc4b7161133061e3844d1b363b9c79446ab9e963922354cf211519153e6c187af0e6e23344a08a251982089e082817e83533a942bb83431d9a089c0d486a90d56153a6cbcf3920be08c2574c7dd15d21f9a6abd2b713f935262668d489aab439c6c147eb8fd634da6a4c1051a8b49b48da4d3392822a3478b89ae9a13265c783891c99d3144452289fd12e12cde2698f9c8fcb393c92847e38e6a1dc4674446b8a221f8a219c4330c4a1f92133c26702de39ba177c6bf02de144c72d87ad0f5e1dc439b87df1e323ee476986e101fa024c33d82ee86a70d4c2358724933b267459b475d82361d72675c0fd023611b46998000999f14746674ce9844a05bc8168327155a0a8c71f4ce789b6365a3aec5230eb9333e69b87af0e6e1f7c91d4cc399620002392c6bf02de1c921efc09b0bd60f7a656caf711ae26dc7d28ab89957017c8cc4ca59b2638d4023c073008e012c6da4ca39666240a644cf8f11d131d67598aac89a313440828152874b0e940b14c7389a2041473c8f1898db25e44a08345120531861a1894098bb08640ed8fe087b71ddc3ef83da95832ad471a8ac089c7156c2ae86d686d7110c2f784e286630dac1984c4fa32e477a602c65f21712f1e06c80df178d037606e8c04813f147404f4bd992f218ac4ad42d585aa2f62624c5510ab61862515c5d504a6162c515442f885e00025fcd06b02f92fbe67f8c8f08f234225eccd5b17ee0e6c6aa40d197b203445f74bf5847e312a5f9c35706b236825eccbd9180d2fbe63180d31a3d2f462ea8bd10f492f6661780d91895209e006882681a3037c0688c7084932dd45ca824916952f463658a6a905b20b45ca41f7982e312423c8c5283e707cc0fb8d448fdf1fbc5f48c2f01ba347a5dfcc17059630fa5d7d0db1b0e02aa53ac215146716146fa42698cde4442106c26914e908261068d211a2608445f44203840632f2100c201197a2fa41048d208fd31fa45198be8971b16948744b658aa2154c5b281e496d7000c96b4b2f847608d2520c0d514812c86639824118c12c161b380ca95e300d4835811f0ae92b4e0418251146d28ce5198d1e95a305a47c44aab8476029253cc1cb0392154c80d45d789ee3e6a224c14f0af10e762eb86368733112456842d58732355c1ce8bf484f70b5413d4399872e0e645fc42d585aa317413c8c6085ab0a0c13e8cd685930b2466182cb190d0b2616482d5194509ee6368ce704f633f2520d061185d28ce06b8c6291b301bc0d0416382c6057426447ef91b21fba4bac5230b05257e36b914322e219dc176900a92a308ec11948ef8a724b1a474cf41032d236607080db18951fa63f48bf701b2) (ReplayFast.packedGroup 6 0x181c5868d9b1f0244f20a2cb470e0628345248ab103aa0a3a071c043050e13548da80e31e421ee439180111cde2d1c8ec81771076279414a805d05de2a5c1d78a9d21de00040a28384875f18ac51441458f5e36a439b810507ae0d6c8f6924281c70a1c26a91b5008639bc5a38f2113ca287414a805d0132038c5ef8c2f028a3c9a143c0110e060a1a1c5c0bb086a144c04c829125610e168ec817703e207b417c81c5227a23a2143c0110086144c29d88f510021af414383291186413c1a48f210dea132c26982a50fea234c3da85c123e6150c46b843506ce375c46d43298086476436c8f75233a499478d867b0002491c2b7428791ea39bc5a388a71dbe230a141c1c105e5038e3dc87230f5e1cdc04c83af05363e4c071427991ea0cfc461426785063b4a021c0110e060ca40088043050e00441338329008614e40a38e9904f206ec9558e5b0f721c8c3d787df0e6e1b6428984e910860e1433d86db0bc645445bc825b0126176c1c58ab50df6111c02f91c30cd2039413982771ad10e2e0dd825b22a2020c57e85c120e626621c2c1bb05e60bac07e80f5055e17e48a8825b0126020c8e98e6b006609748ae8181014e059c8e8427980220ca40218e5b0f721c8c3d78737144a02641488279223e05fa021c6410085061e0c382a31ccd0ca613388cd06521afc28988f506862ba495b85e486531afc28988f5116a0d0c6ab426780221c0c133428789aa1aa45674267802219041338043159e099c00886410086396c3dc872313e20a5402e82ef157220fc35e87af0fbe1354289846b0dc219ec2bb8be900ee0e54741828700010bbe22090c8850f1ec439787af1b521cdc0828fed07ae054c0bf816b025e0d4213cc23b01322674957854f02fe2ae422380fd1581010e26a85130a5605bc35f85192232396c6a290470cf61eb43d780fd020203fc04c809505da1dc41a987df05461b848af83270aee069c2e685f50f8e1c4413e812f00b209e402184a1070a0f1439242839f1610c2133c8f5119a229c0d1c34308fd00460d1870100222cac00881a304ce05dc8008aad05060bbc0bb9001155a04c426a86d123b21c0472d87b10e5e0a1c9498dd900ae21ac0a980fd08290a1e36881772002499c556828714890bbe36881772002499c5568ced05664aa48ec87010ffa0bbc949822d045614fc6ec42ef91660a1e14889c2850723b472d87b10e5e0ca2133c28304ce004414381bb05de2b22143c2830022396c3d8872f050e2ab4194d2e114110a1e14182670022068c35a8147061239d45644283802223b2133c0110346144c1338e5b0f5e1cdc6748ac884cf232c45986bf0fc627f2008c1a30e02112c133828300222a8414381bb1a6e1ee43d987230f9e175a143c44b0c61004614c81a30e020a0c1c58267065206ec69b87ad0eb21ee439187b30f9e0a1c2258df5176a362c80780fd002118967b78a1a8023135413381a31a6e1ec4397828308961c0429d8aaf002204c419d816f02a63e9c63242878896233c14c88c506761f2c6fa8c65043a1874143828111ba33743be8cf0865334dc3d987cf0f721c8c0dd8329028e3a6435a8309055e4aac0dd870110063a343e585530c3a18945bc928111ba161c6dd80bf04e22e9a318c8f31c9a1ec43978aaf25c2282a1c5c28303461c041c58d370f721c8c2258a0b053201748648f4d24462bd40588b0b1b3632ac570438b8e0223ca141c2670896068c2dd87b90f661c8c3e7828303760e2c55085d785320ec229fd00719121056954822d19da0acc80381bb05e6315c34c8dc51db50ec66fa8aa317690e2e14c81a304ce14fc1418513089616ec3d787370fbe179420a81bb09aa1ecc3e787b90e461ec4397853b1bea2ed4008c1bb1b16403c07e861d0a722a34098862502a63a7c55e8057156a0e1c8418d9b1332286c93c83b10b7e051486a8011071510560dd844b0b761ecc3e787b90e460ca614c844b176a18747ca92810d9e02c493591a10a990a0e0d1832905323c2422585bb0f721c8c5a38b091a36344c66d89e505063eba194c4150a7e099c0d1844b0b761ec439785d7065227c22ebc44b0b761ee439186b5028e4aac4fd8309055e051c225884313e2017415080eb21923d349118093157202c455e9281032e18c42d28ff502ea17fc11c8d948a7f099c0d1853f0a26112c2dd87af0e6e1f7c2f285d7053206ec22585bb0f661f3c3dc8723176a37d430e8a3d11990a2668d828918c517967dc86bf0dc2024c86945d78376112c2dd87b30f9e1ee439187af0fbe1cdc3d687710a261ad40a38fd125560c241578e99054610c43fd8e8d0f960a642a9861d16f24a042ff80b107ba2322218c16f1f721afc3708431064d14fe0d184150a7e23344618299161114fe0a38e611199105622585bb0f5e1f7c39b87ad0ee2099c289816f1f723c6476986bf0dc2024c07e867b0bc63a7417642678346099c20a8d370f721c8c22587010a7e291c439887118fa2b3414f88551b9603ac0bb86d119da4aa4058805700be0174159901f15c2282c2ed878d221d14fe0d182670e0214e46678a2502ee1b44954807b08de405c14c85090a4602ac30b8f15146910563808383916a333c47942679a6e1ec43c287af0fbe1cdc3d681a308961c042899307148e14fc35f8fb91e321b840498097012a178c2f288b504ce)) (q (ReplayFast.packedGroup 6 0x25c07281031dca31e48c587bd1b4619ec00084ed10ee2ac443d8af71d9e3a0c0588ae310961e1c59690ef1619039604b8011150d036e1158e28812f06a40bb831d01da396c3d8872f0f5e1f7c39b87ad0f22135428986bd01ca040c7728c7923161ef48e38ea51b4605fc33d86830cfa00040b688570c8204ac04b8a97107620e474190ef22a9025e32080970126178c33d8e5b0f5e1cdc08191c70f62144c0a38ecf0162129406d86290c4e17d43e4877f036a04bc0a9884f109a35420a9c5231d06480456a412f888e0e0206dce5b0f621cbc3d68e630eb2135437986a70952055c06d830d03a60a2a095c5cd0eaa08a2072c1a901da135400888571e42292c0bb80ed1cb61ee439187ad1cc6004429c8513028e3b3c05884a502560004097861d08de20dc4198a6d17da299404d844101ca370414384db1e5a0cc2097c6bd0de620dc4198a6d0d4e43bc88e8a651b82422c52d412b8a26129435e8e5b0f721c8c3d8872f0f5e36a43d68e6309aa041431a83d7106229b4340835b050e054c254812b025e0c1c37982751cf10a1e02b805d1b8227642e08455076d06a60d480111d9603b20d4c85701da00440d482338466396c3d787df0e6e13542898a5304ee14646a289fd1f723b4c0008a6701fa285c049867b0a462eb424a86072402297c1ad8ff714e106a672d87af0fbe1cdc3d687910a2606a40818feb18f23a946d1817f157219ec94d85e30126148c7419201156a104455e41a9949e09dc35e8e5b0f5e1f7c3d68e630ee2144c295816f06a606a476942779a92293a076c27701da1c0c47640ed81da05dc1c1801104ee0554380864108960a1c1478ced075e0f14479836311ad0f1623786fc875f1b7c787438381da09dc38191ab1d9e187405892a913f6088c0e988ed1a6e1eb43ac8c9884ef23d41c182771d820eba1c1c8f501da05dc13b8ecf016214e4365833307060ebe38488ec8707144c25288db1a6e112c31182990f660f7495887cf11ae024c04c8657078e22d42f18679126a381a13bc8f504ee0a1c47986bd0f36000446183491e422ba47df84d30f521fd4469867b0f6a3a0c8f988d684ef23d447980ed050e26f400087ff10023b3c05881770a2609dc4768383116a129446d90ef11ae47cc6d183dd0f5e0a543ef88a70f52051c0bb8f1b1d323c7c1c5c1bf08a10e0e3ff8801133a0e2c46b90ef11b509de29d86410e1d03b646680ed0e0223cc14380ed0e021c0c28988ed1a6e0e0c3d687af0ee21cdc3ef8e7d1da60b4c21840ed919a23d407687090fd623b2076c28701da09dc47a40ed875e23d447982f508ee03b21d7c001119a0a1c194c10b0ef10a9654284d5149e2984532428f80020a3c6d589e0851f144c29d8001054a14bc5c14287802222e213bc773118508ce7f58ace83ff396c3d8872f09aa06267728feb1519038e9808e28816716b432d40a18e52117a03bd24f217a3e52021c67b0d2e18d4000401180221c24008870300862cc40088077016606ec0c48aeb0086144c14784d51cb61ebc6d482871bb211ac1438dd900ae396c3dc87230f5a398c55788730d5a0d2405086f915ea110404d80e304ee03920c4c0110e06010c598801100ee4aac0a380b30086144c14784d51cb61eb43d787711cc636a40c481771fa239c47678e37055641dc353822b0162013c0638333244e000435d8ed10dea1bcc30e827517da0f744294189959a040474c81bb02de1b04955887306863b342fc86a704b645dc18440b380221c24008870300862cc4008804300ee0a3c1198a4701320a441c580b3155e0d245708b0b186202ac6cd91f5031207fa119ca470a26051c7ba92ab1d32040472d87af0e6e27f4422809905220e2c0598abf156e320c119856d038632e482b860101550406157885880ef004438480770022010c08041b98c062de203bc0110e12010c03b8e6f168e06e44548edf11890bbe0ea834919b90a3e02188f280ef010c4798e5b0f5a398c5668a0b0d820d0c14a83af00ba1bdc58580e317d6187457a91f500ed0a1e26a8513159a1aac55741b989aa2abc4b28a0a82031c0c59840ff8e12291a071cd7b21960bba059cfc32196470a051cdd10ff1010e071801100860a1c14781bb0476396c3dc87230f621cbc3d78da9058e1c0c26a91d902ee1b6428980a310f621d443c83291bb22bac558805708d604c4050815315ee03f408080ff0882026c17782f301ca1a4413b80bb016a02cc1398451161a1c542db862f0e9e35b40dc8cd48147038c0088043050e0a3c0dd8e5b0f721c8c3d78da90f5a398c26a86d90a261af41e28dd915d611ac7908dd900ae20ec0508a970882026c17780e504ee09cc37b40a1a3b205dc30390ef22a202840518d7911d111ae0dd800117823b644c943c58d7a0044021828701c60a3c72d87af0fbe36a43d68e6309aa47640bb85131fa239c48ce8ecf1c6e0ca483b86a70cf61f4400580010de61b6c30e85e317da237a147c70323b205dc7ba8e5b0f5e1cdc1478a4910f602644ce838b02fe2bdc5868105070b43bc000428f89aa3c8472d87b90e461ebc3ef8737143a02644ce838b0522470c0bf8a97153a30bc71e8a9301fa366c7ed803521a105168e38a1c81c700440218e6f168e0a1c28980e3028a1c0c5068ab1062a0754098829500ba143c6ce87a317b62bdc213843515c6) (ReplayFast.packedGroup 6 0x426685130a82099c3d68dc705163f7c7598a8c8517099c1c58857000204fc25284ed020239042778ac9027e13b428984cd0a821ebc6d4828b0f721c8c3d687911b8e112c05b829917e2409483783dd0126143c0b082e1169e41741318ab9157a2d6c79585fe8a1f015c1798dad038e07141bd902e89df44ec34d8dc3221913b626685130a821ebc39b8371144912a62668513248a1502253c5410f5a371c2518fb0894b0004250c4cd0a263d42133c307002226bc00084cd0a2615043d787df0e6e1eb43b8801113fa099c4cb446b9fbe234222fc7b10e5e1ebc39b87ad1b8e05a4082812d1ea64a7c95e44459ce62732205c5271f690a3e6e38169051e102a218d167150d104600889a088173ac455843cd9c960d921c5c53b070700440d0438183420d9615590131c6e2ce475b8e71027e0d8c25c8b171c621c3c173ca2b1e92366417391a886c70aac58b8e7120ee265400c8bb086a700bc01682f2866300444d543078022273a152c53b0db21c3a147cffd22ce2ab2145c1b103562c5a143c011133626f44d842839aaa000213bc011135d099e28982671a89055e2fc862d02ad09d626e8545154a42ea08bc1170505089e08591c683ff16d472a4127a612049a0dac51309dd06a62698f20831302ec252412789c2049c22c852306ce3a0c7218401236e4c6c7f94183853202ec074414583623bea0a0c8bf04c503b629e84450b5e4782072c513088e2cec3db40978a26150469b90f880a3014489186b90cea0baa045c1b10ab206ac2b5869b05d501462ae8f6b048900460cc801080370ca4566401181da025c045870109aa396c3d8872f1dca0144557809701da396c081808b002213543d8872f1dca01440aa801b0e0605dc63c8df71b462a5c1e280e480a303b404b81030022022c0aa801b0e0605dc94c87010a72051c8d586b51d9e38fc15b92a91b9627ec02891090b4a3cbc0a08783078a11bc7048a2709921e842418ca6812f022c381809681cb0ebc6764097802203b472d808b012e055400d817714962a0493382991385025e3d6875900360044045870323563b3c30e80b113f64aa40e9822319322a0200dc01101161c040aa80ed0a72025c0ff81471f2a006c7f581031b462ae200dc0e50002396c3d8872f0206006c0ff8feb0f5e1cdc566852308de1c0c3de816713e20f142ec8e990c7103967f5918b1599025e045870301da0044045870101ca2a041528e5b0a26025c07e8144812f1c0404b80010a46396c3d787df149e2a14769867b1d0e12d40aa812f0dfe187404b80010a46112c2378e5b0f5a1e4429c8a8503060f14284819714da0efc7a341839cb61ebc39b84d50a26059c0ba81850c7a024c12f85e306ca293a0a2c7af0e6e060c0b78a4e825f12cc3578e1a81cb396c3d787370a26039452689fd1425039672d87af0e6e28542898ccf13fa294204bc2771509022e04b870901da396c3d8872f09aa04bc77287b30f9e1eb43c880e502ee025c36583350116004455681450312112c0bb85390d9619e41df852506662ac43118299134e195c54e85e3078a366454b90f707ba02c46c541899cb61ec439784d51dca040c00081230c6a19ec94582d705322a5c12888ae828b022c0768e5b0f621cbc26a812f1dca040c3d78737028904be04b870901da396c3d68e63002204bc0458011149504be5408e1d150d039604580ed09aa396c3d8872f0312144c00880ed09aa022c0978a868117025c38480e5012e05dc3658333056e3b3c058833523b203b40d481470022396c3d78737036a08b40458e990452000409186350cf64a2c16b81bf08a221ac2058850811703940bb80970d960cd40d480ed1cb61ebc39b81030f621cbc00d81b5045a1ee43918333056e3b3c05891d9028e14e411380010a4a08a404586b71c12282442589f4844f396c3d8872f0206006c31a867b14124a2c14c83dd13ed06d60bb86cb066a3b3c04480ed002214e4365810302b2405c11a86790d4201ec6cc852725aa05fa072c0ed03523fac56780ed0352025c00881031fd6396c11392ab036a051c74c87b30f9e1ee439182750a4a14e456488430c460a6422586570f96178c0df81bd0d920394377868d0ada0f3433c8f7b1c5a2e2a13ace5b0f5e36a47f58001024618d41eb867b15920d6c14c902e844f396c3d8872f0206006c7f589f0836b396c3d787370206471c7f58a248353025c38481a9012e05dc3658333056e0cd476780b123b203b472d87af1b52051c00881b51d3238bc113822d0452000409181050c6a0f5c33d835b25160a1c13a840b14cd0a1e4178a630c1615b47e681bf0b2616fc52c4275820a188c14c8c9e845315f4292860b1b4a15b2113c0ed1cb61ebc39b8539202e19e403d80010132089a0daca81025627620d4c0ed00222a1c72d8a4f0f5a398c72c8a8082af06fc2b6412f949e1aac525412b80ba0a847a64097812e2cc404b81a901da396c3d8872f09aa215c0958ee5155e03b472d87af0e6e040c8e38a4702ee1ec439780110a26051c76780b1094a04bc74c8f1b02822c2c05f887302a7476422885f921de16f40df84a704c505068ec800102461a7c31a82d71ac20e2a097c01b141504ae0088a8481b747640bb814101b63d02072c63b0dbe047c64f4097835205dc0768e5b0f721c8c3d8872f0f5e1cdc3d6879109aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42f45dd41819a8a0f8c88c416d86823bc20b5c3410a263bdc47691950a7a234a099d1eb11e9042e1268d1e816b066c72d409b80361c24021c01b0e02000426685130a821eb400880431396128c596404380360004021809b0d96133428985410f5e1cdc3d680b502d210c408582270f7e28ec33d84a31492381c57b40b580360004021809b0d96112c26685130a821ecc3e787af1b521cdc008853b1342206440d89d10216089c311818905323a6c3df847d132e195c4dc85730cf619fc70385e3136e366451d83dd06be179c27a902902da05ac05880b51e66165487a409b899a144c2a087ad013610c419484a3159d026e00889a1065226ba021c01b00861c0400084cd0022144c29d85410f5a1ebc6e38da90702026c0998c74826b287481f8a488267000426685130a82026c29d80110086006c38087af1b520e04099849d0896000426685130a821ee4391828311ca2a6a099c5130136127400d85270002133429d85130022010c38085410f5e36a41c0809b0f5a04cc22581690f721c8c6e3828f2516183c33d847b06b641bc0498cbf0806101c22683bf1f76475c54f413381360264289844b02d2238a04ac1bb0129026e000853b0a260044266804300361c042a087af1b520e0404d41098a260f8204dc0111396144c00883e0812b331c47040438002133428985410f5e1cdc04a846d013602540b48001099a144c2a087ad1b8e006c38081090002006c04a809b0e02010c099844b01fa05a400084cd0a2615043dc87230f5a371c00d80110a76129c05b8299204a41bc09f819107ba36d402b809313f22aec6d68cbf0c1e1c5c1314133899a144c87385408137129404ac011135e00444e5801b0e02144c00084cd0a821eb473180111cb22742021c01b0002133428987010a821eb43d78dc70e6e36a404a81050086117c1eb835b0136004428989af02de060451d80931f8e32b204dc001099a144c2a087af012a117c39b80110a2626bc4fe8996812b0004266801b0e02144c2a087ad1cc6004404d80948213475c565409b82d2144c2a087ad1b8e475c23540959132228472c889c803700440008095058e042c00d809b0e06042c26685130a821efc3d684a32311026e94a87be8037000404a810b099a026c4f385130a8226f43d78da908fa1ecc3e787b90e461efc34387ad058e006c6af886f016e128c24e829908963d3c0749189155e04d409991ab06a218741cd86588037000404a89bd0035026e000809502161efc00891da812b025438180010306026c2548a86812b026c542809b0306215c54082670002133428985410f5e1cdc0b4810906e21ecc3e787b90e461eb43ac809b0716112c05b849d20de3d3c04a81350266292c14c844b063a46ac65d861d03a6326432b81a705b61d5c41a87128307104404dc001099a0cc428985410f5a371c75982670716060c771809b155d060e00084cd0136060c28982870663026c18342878a821eb46e38eb309462aca0c1c09b0716099c0008513055604fc2af8101206a03f40c18e71002238dc8df82ab14aa3b2475b8001099a144c2a087bf0f5a1ebc33d8dc71b520bac779847d14562b4c1ad840723020a1c0b480b7147606441a68af8850f274c0c489ba8307133429d83cc8137026c38181830002133428985410f5a371c75985130002060c2668541050e1eb42518ab0851f128c50f42878002133428985410f5e36a41c5826705560d8c8b18ceb0add060e04d838b04ce000426680110a26060c1988f2113a1060e26685410f5e36a4155813f06c63b2452a85a7230227440c489b88137060c133838b051e3b8c04d8aad02d21d04000409b8306144c24e809a80c3112c1508060813700040c18169089627843d987cf0f5a1e446e3809b04ce0e2c1478ee30da20a1c145806589c2044441d8a9705322fc40328a9d070e0e8a145cccf14390a1e000844b13c21ecc3e787b90e46333c50e80b388962a4c05b906f204a0a1c049805713ca45444cc85e30165060e00889cb00021334289801104ce0a3c2a087b30f9e1ee439187af0eee0e2c77186d108960cc41b284ed0532060c1c3828b070e1384088881d136e01941d1d1f5089a187481083ba83073b8c368811100e201940648299089626e47ff8183086616b44cc8989232207541088c5a86cb333c2258001099a144c00885410f661f3c3dc87230f5e1ddc3d687910da20d944cb89b507be0a6422289b70cb218741d144458b5a4a4c6db43a3878e207422591d91d12130c35986af084a17fc05892b1050e024c8a8898886cb26e447389b4851f11141c5828f04cd026e22584cd0a2615043d7877701350a3e29d8513000213342a087af1b520d94147409b813617ac7ea850e851f000426685130a820a3c3d6437f8cba38bc12d406180c216bc076837f0745143e26685130a821ebc3ef809b0bd62cfc3908a3a888b0e2c222826689db00446678996888b14ec2898011000213342a087af1b520d9422283e193a247e44d5428b8896144c04d85eb12c60f741f0861d22250a1e150903284cf000426680110a2615043d68dc704ce0a1c5288fdf13450a1e1438267149d0a1e00084cd0a2615043d68dc71fbe099c00084cd0a2615043d787df00220a1c94a8ed284cf0a2c56684a504cd12866998ace85170004133828b094212a43818ace8517) (ReplayFast.packedGroup 6 0xde26e828f02824764237848f06aa071c11580371c6a07d409c813d02ca012c3878537025e132209cc01f00ea04e40b241c7851e0cbc50c825921ee42041fd8b188283148c75f902921ee08ac00380a70282161c0e3428f9bda45e4892848f000e43dc75f4113a3b21374237828f045608b40e7836525ba3a1401d80370226056c42b8355003e0dbc29b8eb909923a241c8838f0c710d9626e85231d7e00dc24981191ae644b40a0403786ca0dcc01b81c686cb029c0a08589038d073e26e8ded25ba124c75f8119039e35ca147d02909ba4b747428ded00763e8412c828f04b50d7e04d838b066f14ec19b43519b1e2dfa19bc4dd08de1c3c198c13f0a6e1ad43ce8cba86534a746f24269a3b206fc0de8cb704d23f7419b8308864b08842de83068647199458a85f8860f476433486610cca16dc85c856d08a236bc1168f0c856f0adc8b142bfa3b212cc35986af025e1bc427c8450835b32dc33981ac8537276454085af14b5049e8ec825f04c608ac11681bd0ada03963ec8e9880cb025c04d838b0236441403280b305160394381811b052e049c26091a481cb0194381809b071602cc04b828b01ca0192093c169044e0a5c74781271492267457b428b8236441426e82ab1d6e157c8d482e9057e49945a040e58236441426e81150cf605a41458e8f141a292414d80e5133a2e5c571812715ed0a2e50e8487156102ce032838b0136046c04b870301660a2c04d811b012a0a5e0b48227026e3a3c57180b709a63d3a145c09b012e0e2c08d806501661c0c0d2846f09ba45940b482271d1e283414a81d519b5089e3a88ab0822f044408d84dd1dae4bd417982ed09ee0d540e28183198e0a0a059c2ab244e004a032c38b0136046c26e809700ca215c0d380b3034e1b4429b811b220a137423781170d32089c034806302ba01bc84d9185043632dc75f83331786380a113c1170da214dc2378545098e04f47448a1b196e0cbc75f85db14d5045e368811b09ba4bd41798e87022e0d543948cc700de426c113821e8167026c08a867b051602cc4ea89bf14110a2e1458aac822b0bcc08a82ec80cb026c1c58857034e025c36881a5023613742378065012a45cc0dd92931b121a640ae918484ef1724801855104ed019604d81a70da2144c03280b3093a2822059c6d1232207541a38edc80cb05a42898aad13ca0a5c2258d37016e1eb43d983dd031a371c3c887cf00ca02ca16dcb2d093a2ac209ac4d502690a3e1fd929c850747649484277a006388c6734267a02e372421242338b363a22113cdfb23b2007c7018333066a0acc1179006838f0964131822d0c21060e1709009092506061178334822b0b84967401385560c1408a801323050456738822d04560aac69f816d05d20bac08e81150d320f520b6ce7104562ce48ec81c5038e1f643dd416b87fe2e74200409782d605bc099809725de2bd20b5cacd026705ac0b78133012e004497789b682d709dc099c13302d605b404b818102d2060c72b92ef152d060e0b492ef14c906062bd816903021c0c9778af683030bd404d814d02d211dc9778af3236234da0b5c183012e026c0c084dd157205ac564416d82d2025c113816d04664bbc2bd870315ed08ce0b492ef15e62a5c80c8d3682db05b43818227002212820b6c22702da2b24546843f20fa16ea113c13302d2025c11392ef0af6026c0d38af6844f026c0998227034f046c26e91a9027e11bc29b931d0d6a32ec3f681011c6207947a48e6505e61a64133413382661c0c0c091eb034e146c47641a7812e06048f588d6830304cc38188cd030205b20cdc5530ab63a2a0c0d09f0f5a371c7a98ef70f661f3c4b38ac882db025c55c4133844e15ec099416b887e17ac2dd87af0e6e1f7c236837d0cf603f4249835b07b5025e0b58acd03021c0c0b5828f02d205b452780b5012e05ac141828e812f05b40c0816b051e026c29188cd1d4e390407e8e1708da3a0c39b87af012d06060b58acd02d62b3c3a8828e82d705ac381819a82d7026c0b5828f0a2606041928e3501fa39f424f8737067a1ebc69b8aac830305b414781810136148c28983231d4d06060b6816b051e06047f588f283030d040c0419b82d6066c147418191761e2c541416b851e15ec0b6809b175a05ac0c084dd065106062bd8703046623d20b5c09b175a05ac26e8181034e43e433d8d371d0e27043d7416b81362eb414786bf08ee0b6c3ba816a85b705b4147809b175a3f148f588b6851f00444d78011139e0b6c04d84dd00222eb414742db82da00444d08feb113d05b60b68acd05b605b404d838b023638d47e28ae085b70c1c0b6c38b02da026c26e811b1c6a0b6c0c1809b1e0e0ca60c084d30e062b8a16dc09b0236137471a8011135e0044147ce390301060e381822682db0a3c5668011051e026c0b6811b1c6a273c88282db03060c965958ae1166e2aba16dc011139e066e7838b3082db0a3c008816d119e066c4d8416d851e0c1c008816c851f026c291846f071613743ae8ed702364c7c33d86911c6a069c13b885704ce0a0e2898ac9093a2a32133c537220a1ad45108cbb23521fb42d4905b0725089e3a88ace834f060476990f91d5e1f9a0cdc4d5025a4bca0c8c8d11e2e22f20c1ccbb09ba11bc51085a9027e390429b931f0a461d7476b8101064a32dc7468ff31f2a)) (q (ReplayFast.packedGroup 6 0x43cf82ea838f0aac7388e371d9246fc2738422838b1c1403041b780c2016c0db870d0e0a06740cf82b706a20f6c0b682ab002638dc1758577206906de030805b0e0a1c340cf819d036e07145988aaf052a14cc18a8b910a92459417741c5833e06740db8295033a07145568ab10d7a401495189aa838b14cc18a8549163d06de38688f30ade225c17e88c6827347646d78451056641fa030c05b00c200440cc88eb00ba0a5409c8ac31d2a346c594833b154e27ec5f48049809238ac43082f91e4e437a09cc011027239bc2f88193878627ea09cc19911d62a9c5a381d5062a3362075c341138d018603080eb052a271428e8ac280c303ac0d0806102722ca44e2834d08fd04e665d8ee3235602cc34f8255000233dc1b740eb80b6025c030809b056e068405992ab09ba11bc289813f0e1e03ac4e889cf103a06240da89b9136e3cac09c40eb80b6025c04d80b325561374289813f02d2064c3a88873052a02dc7c4834d15c203ac632419380260adc07d84dd10f62cc40da8295016e2bdc63186071afe0324672862d21e20f5209cc5f921e218b42b640b389ba11bc198406180c2016c74b805b00c2068404d84dd02560a54059412b9356089c55740b3813611bc28c831101662e6458940b381660d244e840b3869602ca030c05b00c2025c23f80ed836e26b40db83471515018636891910e06068402d80610036271459181c7154d018626e846f23b21c0c368853700c2045c08d869904ee07c40f681c51bba32dc1168ebf06662f0c7018eb90fc1018638184a709ba073c0a084ed03d9016e02d870d00b601840cf819d111e25e44b88903069a04b405b81930e9225dc3fa8dfc81d316ec8da844b09aa223202dc96b12ee03b4095805b02724aac07482951d2a2502074c1a1212a3b3c73780b1111e13548da87b90e4601742888295031203a4220881306fa256c8778952827306844b5813902e3223c4b8917b128104e676780b1094104ae03080ed025600240cc8903033204e440a896d0946187c3d6895521da360c303894b061e000209cc52f12d602f6288834d017a128c30f830b12b61eb44a981671026360c1c2412b80c21c3a076c06112f103ae15b85a70192339422a8c831f7a07fa02dc06100b606740cf80eb12762214386854e81d703ac356813907461d9c48240eb9126241c2358315068e3acc3a2872f0eca0bfc79b405b92720184075805b01da368444740ed92f6144421940eb8332018405dc50f1205018638281710e0603b40d08147052a25ac447897112ee35f402e84d50256112c28887b10f721ecc05880bb0f0a1c8c3e79281032e256c075861d09f214140308093132225247b38952878746ac8848ece81db05c40cc870301da0dce4b58971120625dc7b6894081db0a5465d819923561874884896b12e2240c4bb851106ca112c07680b718ce25245ad84e1236505c638283cd03320dcc1e1893b128624144b68fb3067a05c42068dc7205625743d6800121da47cc26e894b12aa0e1c71a8367089a057c1da43c38e0606641b9896b127225c448183c312810dce38186d123220dca217d0671b8e14fc8ef842e8a7f14fc4f745779ed63c922b7c56f11e23c5c44e456f91ea37e444f454f927a2ab435e906911fa3aa473b4543869245f44e443cd8e060f344b5453f9bf227ca29ecacd159e2b246fc89ae8a5f25ac4bb852b9282240c4ef89788a3b0d0468d451b927225dc4b589710a22127228cc1d517262c72059cb29166202cc543450f92f224e4775897689db25d4801439b9226006c1cd44a98da2380c19a44a78da20a3a24bc49712d62c0c553862b163512664e3809b1209125e04d8bd906c906e62a981bf0371100e4e78b3316610f0e1e18fb287432af41d08ace85bf2b3c4d788cd06f22a3216ec0970be106de19d8341135103be04b8b2680fb0cec561405b8806243a02cc1030262217c4318ac3164e42dc0b7851d0d7e3c6476a8e7b0e6a1ce424c849700b601643b880ef0ebe1c9419382df05ba01f434181b6894b13544b544a1911e04ac4b8447d9c8a2bec77c40a7838a001426c851f014d06460c88898814f3f5c02540178a7617c2004c017001206ac0d79159014e181c12d446b83aa24f222fc979088b328c49c4345868a0cfc47e443f88220d0c49e44339126135474892e088630d2439f441186760d244a2440392de25b449b83a311150f364bb851107990f8e562833b15510f864bb8f43128102863658e070a4a4b742488d990f2600ec0504107920624ac0838685069a32ba1efc9d91a2e49321edc53b00f10f5e00081231fd1078e48489d712fa277478b89da83c30d348be400f83c607842ae800f05810f3644789391b2225c21d1c7c506921cc47df439b940e26144f1890f1e2e28121c9cb3d13050dce1b989028717280c0088912870300b42f4437d80021a7c091836f013625dc4958811111d0dce49c81c712e10dc6501809b12250dbe4b58b271fce29f21b2c9030f2a256a147c01906c9073e26e828f039d0d960068005002a0a0a0a0c04b02820d921afc0010136143449c8971093a240a0e3c34703aa49ba09cc87d1d5a2242097d23111e5044e72d889e806f0d7c04b809b0716137403285130a76044c33d828f028200dc07e848b24fa0cbc52a822b009605ac2138543115a1eba025c36d2291) (ReplayFast.packedGroup 6 0x3560e280d504d207f206ac4dd01f604fc74c81c5037e036c18381d9243a484a02fc03701aa025c53e803700121c0c06a8097002605040cc8ac302de1ad46f083d7164623ac8de810305322bbc64b8bad1ede2b7402f8be882832c8c4e2872d1585035600481550d6a1bfc01b8013094e02fc06a817703323b3c95489fb0fa2106420d8a7d028e1ad40aa87030a6e0f5c23785090992120424182d704a609441cf40d5817e4aac35a8de10342390406182b500b2000434f8a7d02821a147f38d2700de3f2406a405988de016205fd2ab0d6a378404d801108de068407d8059a63a137400f8a2100d204647e0400980b200dc2f880bf00b200dc00881a10012055c008812a82af026c26e8011036a055c40e89d1136e181c18781a91369055e04d81691d1e21ec57b8607061e0a5a05fc70f00b31c0c01b80bf002607ac11d8157037229f455388eb062601620dcc037017e055c0cc8a7d154e271472b8ac282af055400984a723b2055c0d0909520fe4aa491783af045a499c1be81a3878a05e40df81bd0bd20afc744863303462f942338f8f17e5068e26d83870de223ba0bcc21b04324a9c839826282af066400984a7006e02fc035800102ae29f44e2816908f9055e55383471389050672884cf15b902fe00980970136004438184a7034201ae26e91d908de055429b806b037e06f405f8153028213e40bc8bc30506018c09e821f00aa055c26440bf89ba11bc0d180bf0b7205020d1d1d90a6e13e40bc8bc3050646bc0abc6af1d7208b444441418666050419a822d23b214dc75c8e8902ae16942d18163043d055e19a833323b211446d982bb050604f48b441538a6e46142e184c7046502fe19980bf028300742b482c0817f0cd4116833323b214dc2b68eb9057646bc141406b89ba055429b81410a4602fc0a9821b00d608820a9c4dd08de3f942c1918502b63a1205fc06f1d06088450d8bb9235d00de4b581530346004c01b80bf001206ec2888979039e055c297814702023a640dc888f094a46d43d68e6310262504191856d03123b341a1915112b61a9c641830d12921bec10b844700be19a45fe4157802600dc05f81a302a6055c0e7c00903760aac8ce9013244e19ec07e87bf0002046c9328d3f22021a6408e8071036f0c1c4c7911482af0664297415392d6054c0d181b682a7068c0cc80ba817f25ac0d18157031602fc030894112f2129449591b50f5a398c3b886bf22320d0c6a18d1b0dee0b34135831e817f073c0ab8013028e3a6428881a3006e3c6c7678979033205dc009881306fa06244ad80bf02a5073e0d18157033206de4bc8939111e06dc2529078836f0d2449c415792d6068c29781b7034600dc0d08013001214440ab80bd12f1055e09f8e99100a23ec4838189038a23fc13481fd02ad071609f81c50d3e03ec0e7822100d2018c0af828309ee3a9a0e7c5bd17724bdc18341c583fa0b5c0af8324836f02ec0d1c703006d05b600981bb048a3a0c89688de82cf0bcc07a82ea806f00dc387413b88963d7206dd1d9037e06f420b403792d6004c01b80db0276059c409802d828e04040dd8e9925561ad46f0819b1d1a2de430685870afe0bcc110802d077a429c82e416792e200dc0aa8f95002604ec06d81991c7e0a8c0a38e990a6e112c14c892b1282223c1f086bf094a35f40008d1b223229843d687b90cf6254c3b887231d06148c4a484bd109618e413e83c502ce0c9a09dc03701b627ec0e98ecf23564aa40cc80b10c3a088c4b580e90f5a1d6464c897081b706841b9803700261ad46f084a70186036c4808969016e0a6463140db802600dc35a8de1094e390415a91ab255618744b8844b0b761ee43d987230f9e1f2c0de8813003d00de387896b12e200dc49c405b80b613141c783bc80b7367c212850511d100de2258013006e016c0cc888f128204c46be829906761eb43d887b90f6634543ac872f0e461f3c189892b03761f2c6fa821d0c3a362c632895b201e0a0407e8cf11d3e457489b894880b7112c2888013006e4aa4676819923b208b407487b90f661c8c3e78813111e04c414c83b1037606fc0de892b01b60ebc1be8eb9062644743d18948806f146c481401380b6282c009870d00b60e2c02d80130e0605b45068a030ea22622009c05b027600dc0b68705033a067c1a888a700264ab4217898713020f044c6401393120adc00983de806f00dc02d838a806f00dc0b6413b80b6282c09d870d0276016c0b687030346278c4f4801112fe2d4c4ff41a380b60e2c02d813b02da1c0c0e2413b80b6282c02d89e500b6068c0ce813b036e07164c48f17141906de38281a28277068c0ce813b00b6242c83488f70e0a409c48a41a3827605b40a681a100b60044501416d80b6244a09dc05b0276067c0ce88a310fe22543828f17115504ee02d813b006e066400888a4806f00dc02d8988806f016c01b8a028277016c43f890b1222243c0cc8511093a23da030c9030332223a02dc061033a068c4e781a302da06dc030805b038a2cc43868acd02762caa0d1c05b00c206dc0d18705033a073c386853c839f067414a8e9513a1068e02d8061036e05b4382819d0e1a04b402e853d18e6313c000416d836e01840cf816d034623320b6c061033a067c0b68705114105b60db8061033e0714468834108fd004e155801302da))) (q (q (ReplayFast.packedGroup 6 0x24036815508de004c25381a1212a476483f92a9075e499c11681a2806f1c3c0168009006e01b6593806b812e25da01bc013094e01aa016c00912ee006c5934017925a006c53f40098026005c0dd8009005a00dc386804b814e012c7f8870d0376147c26c846f0a66067c2a5806d01163ea47f0918503b6052403990cc81173a0c1b382e5060a3b241da8217076501f69559265038e01c2036c46f05e638d46c48fa900e605248c240178012067400480370a3e1364382870d06a201f484e806d08de00b429980130a96005c7498ad724ea030c04581bf037a047c3ec80f51d320c1476483090426085435883bb0ada36342e985d907921014128820c8117147c26c804b030e3e3462e8220802f0024009854b006e147c26c87050e1a0d4403e909d00da11bc01685330ec638543588dff0ce619c41828ec90612022c0de8213042a1f641dd8d771e76113c1e584051966005c064892b171640445e6408b9c2a147c26c804b030e32946c4406d80121c3401b802d002647640cf854b00da3a4c56b808b009606fc0de80e5018d022e8ec851f0286450424591b702d60e040d6406da3b213643b18e150aaa1ac413491071bc23c4c025403780121c34004819d006e00240458705002606ec036802d0a660d4403e8547019702ec7b5913b22862de46dc913504de17fc86b873b02022d643ec40bb83760bcc0b390d714f6474c138914722a101b6016800900261c140ce870d23b2151c2a58037055638dc8ce8e7106a2489c0ed81d9045601460289151226a161c0b5803b018d01468ec80331ae2031c2c6816a806f00240cf870d033a1c1429d869f000201e40918979020e220c476887d0d0a0d34697402d80120674004806d028200b4028867b002614cc26c81bb033e1c34053804b1fe200dc07e8705017613c429e405180261c3405381bb033e3614122816d0aba032c88a403788de06ec174900f1c6a03dc8c29114805b00240ce80010a2a0504009805101fa0414016800900da050400981bb00021c140cf805101fa041408b80370cf632c43cb8dc7183e2b3c4d78d81151900de004806d0282004c0dd8705033e014408290d520aa1524386853305d600dc1228a7b240e26642aa803b230a466c60f8ac9074226ba08bc19104f2045a082c0090e0a117c036894080a300240368141033e14cc00981bb0e0a01442a490850a8e1c34000851505d20bcc8078bc11b72481c33d913b035a03e48b8915100ae142404983bf033638ec0c881050f3204b409889a4833714542348c6d111e250435f89030a621c745ab418f990e332c23c8cd281e3193c690404b8a3e136407880050095061e23785331c6a3a0c7499141227e49d411c8e1f16f101b6004807d0282011e3868013037601b40c384d90a3e029c88a8fe10b3a16840238218830f004c0dd818713322f8c37d8f6f1b7245420c3c1bb18ae4354312406d802606ec26f806d0a3e029c07884571d0638d41b3927d02d503c628f85331eee0ca48a4406d802606ec078899900da442c2a88f6b14f62f02078c1bb0e0a315c86a8a1b0b72137c29983ab00da29ec09089eb224603c4264416b94aa05ac197417992420d2c47d414180121c140ce80bb021f1c141ed40c79b5e380c00f83330576114203ec19f001100de00981bb05e60bac1a98f6f02da30ea016c6bf02824acc78c4009806e004c00481bb018e025c087807d028e0404955802d0e1e2b0c0a083230cce30120a0c6bf02de06ec8a8825b0126088c71d8fb90cf61cd4175877122a500b6432802c80fb00dc0638097002600240dd807d154e13a45948ac3030e1caa03ec037018e025c381807d225e2c8a08bce5309e20a8c33d82ea80fb00dc063809700fa2a9a087c037018e025c00980090376045c67989c5158625840874117818e004c00481bb022e4aac0d08cbb034e04fc72081db020213bc8b9816102be2d3c4cc8e8d033615fc5bc4117806e00240638097002606ec0768aa7138a2b0c60f81371622063a063c0090026045c0cc811d0e1e050471b90131ce23c6c76781d90456031c09c855700160d540db41399ce208ac71b81d91d9e031c0ed82ab244e3c6c8ce8eb723b205dc0dd8323027245442c687c11ae1050600481170026047438791d9033205dc01b8011037642946ec805710ca2a9c59488eb02721ab409883490b6e3cfc10d8be30fe2074c3978765060213441518001244e0cbc1158ed0823b47640cc8177002606ec9548703094e1b4467690012526376411682b324ce05e40a08523078a40dc20a9007023a307447441419db2315a08bc0090026050408b82ab1c6e4aac738870f03422d7c0ec822b03523df208bc117034105761c68d9e822f0024088814100264764387811700260024912803700361c3c0dd90a51782057c4cc8e010cd219841ec8b29092e271208bc1a508de137408b86990d220c1c4cc86c300c6054e0ae908c8283002401b80130e061b440d08ee300be006c0dd929318ae057c7008aa71646271404ac347229d017e77186d10e0611bc26e811b022e4a4c04a869902a5002601b805f05ba017c01b8009002217c2004c0130012017c3878037034217c404d8141150e1d444d041a986ae0d640388d8f2301049e836812682af04fc74c91a716ee1704037921d0442076406d414189ba035498f81b510a1) (ReplayFast.packedGroup 6 0x11bc26e8a2100aa4aac02c928d01222f72067c6d9012e03ec7ca8cbb08de1374510805525561ad429b813f001237c46f391b3066201640bd83c52072347c6a6827318e102fe05f84dd027e11bc06782a5034e1ad40aa8f231f2a18741b240cf89ba1b6400482a50a6e069c72081551fe63e5406790bd20ae091c6e687db2255033e65d846f09ba288402a8537027e1ad46f881a702aa3e5412a84131bce00247f992ab01f601640bd83c50c2e1e84127821317ee030e8088c0b019e30d205fc4dd027e11bc36c80090a76025c14580c301b60a940aa86b5197646ac05f8f2302f629da06dc6d9012e04fc06184dd255603ec004828b08de0a9429b81550d6a288465d91ab1fe637c46f0841300b205ec1e286170f42032e6ae810b1895030e36c8336817713542698886816f04648d64095802225e2045c43f082224c202eca871342292c1bc88b880af0d1449e833d120d012e29192dc80930e4c0f6403783e20dc2016c817013621a2004c0090e1600b40cc818b009600dc0048709028e1c04045896b16522c8c14c8095158617c402b83430532030c68a8de30091015e34792ab0e023a6402b4049871637ac02e8d2917d607ec0248cdc812b06640c5804b011625ac7768a7d02061b2c0bb8335045a41fc15a8f1b0e122c8c14c87011652188c9558147012a280c74c82291c5e10aa04ac05d062e2f9c8248c9481171c24380801112e225e44098d7d22f61ee43d989410e461f3c3658ecf02ee41fc14780b1066a1284116838b0116025202bc709037602ec02b80b70187188c1a18d2c817738bc31b85fd04b502de41e86230c16096c7178d2480af06ec4b78869158e182c0b7915116f2024c2a98fb7000202ec95e8da700ad025631187ca811706fc0de83e480fb2cb450682a10405014626e8ded2142449496e402d83420024380802d00a2307c03e89c515862ca436092c90e122c8a03ecc1f00121c0404d85130a4a01f404589af03121b041a189b9256e4bbc68d8185136e0a64049860f2402272a045c5131e0e42b442088430f5a187c7c48d3715722ad4564860f061d01f62898c1f13a22b3c05b83411fbe1d343a18d1b01be22c2028c0090e021c24050402d806e068409f80090e021b2c384828f06a20284028809b138a2ca45918299005a1a24061804f243d014607d84dd00121494028813f25f21b2c14787090e0201f404a86e90d26286404590648143240c4b5897912e2187c14c8623016e128c225895306ca1c7c3d687cd0a4e039c87680931ece252204ac13f25f2476474c860b024e1b2c147852509ba03ec03e908106da1a4c14183d50792484c0ec80631bc208b42f0848b17ca130c2cc408ba1424204131407d81f6149409f92f90d960a3c0508d991dc247942fe83d480a304fc97c82ab1ce204446358b5f03bd00de03e803700a226ac553806d802224e2035c8850022230202bc67b0d2e330a025c8eb00ae227a01bc0090e1601ac025803700120684045870916522c8c70e82990fe21d943e28a0316522c8c31183491a2a34b4189806d14f9022e26a801112f21a2c384897080d700dc0d088eb00af00444474051806e00243858ffa806f00dc0048051033201aa028c03700121c2c553804b033200dc004870b0a861c240288b22806f00243848199006e272c0cc80090e0200dc0848902806f0024384870103321c2c1af8057006e25c428982db201a2b2201bc0371a6e1eb46e38513093a128c7ef8a8e80af02dc02b8aad026e25c41a3851319be3d3c20682db088243e45838b1b24562bca02bc0b709ba3aac14c844b006e05a42898cdf07ba1d340c6849d256204a41a6813b01262a6c02b860f251605946f481f8806f00dc49c407d8e160022036c1bb11aa166c1bf406b8e16271202fc94112e2075c4bc4051826e00dc7f78dc70e961eb43fb8d371c3a2ca201bc13712f225ac356803723f1012e3808008808f1e841cc8adb087a2bb2016c0b7069a3192009c12f139d0026023806b0026017c004819d005a1c14386854700960d44028404b80be1c340048013005a06ec0254051a55606ec0d280ca808f004c02f8009033a00b438282ab233a39c475b870d255638dc2a58351244e08ac0ed81d900fa0142004c05f033a011c02f80090e0a2b342018aae808f01ac023805e80d7067c02fc08b001203bc036805f005a0024009806b0342073c433813880db00240458013005a017c0778111055639c42af92ab1c6e2d7c88d405f8116002402f8011164d017e02f81a080d701ac016405f80be0024077808a80bf0024036802d02220664045801300121c3c36884a700be4764912801b0932219c5548b25003e018c86690eb012903561a6914e808f011c016406b83420474387402d8116043c0048b27005a0024035402d805a068400480a7964e00444bb402d805a0024053870f164e0664009800901b6006c28980fb02ae06a406a8a8913462b4452e40db80260664004881512f624b448280d5018f352c00040a7805a004c09f8e992556002438186b51c8246ac2538de1056a187402c8b2700020024009809b1b0620544b987b90f66036c39187cf0f9500b60048b27011600b41c1408b801225da016c02d001201b64bb8b270e06144c0cc8009002604ac4e78347050e134c570840d17ae2c2a01bc4e51ee500b601b870f005a)) (q (ReplayFast.packedGroup 6 0x220c14f87530a9a24940498d87049d039e36583351d9e022429c8009202e08d433c86a102460b5a063cea112e2204c14f840b0156254c96a916122ea30ca050c19901ee00c429d80a0817b14ec05e81a11d9e02c401884a1122502f60188009018e02f480e8e470412244a063c19901ee00c4004853b123e23e407380c6817b04fc97c819901ee00c406d80011b061eb405e853b12e20dc414f81b3197903de01880df80a225da018c0110a76068406f8051001203fc06f8709027e4be404d84dd01be004400480f700623a8408180bf2222012c81484930156026407e815f243a46fc07dc6cd1796035c60340f78012026c26e85b101be004402880f709e613dc27c852320523fcc04c824f188e199492e8619141e2d9456f40f781be014404d800909ba16c409f8ea7016e03f40af80e90cca0044100898b141e127a06fc0110a76068404d80110a76215c06f80e7827e149405b800908761b2c97c92ab01f613740738e9906a203dc0af80630ec2380c00f81810ad903de955822104323f8480381d91c06060400f40e7827e149421d86cb09ba11bc4ea82651fe641d42e28f9103ca13ac6f78b43001a0154181816514aa0cbc1998bd11c5e099c6cc848b1bd20ee41a784291b7e08145ff40b789ba02da06fc09b10ae04fc97c801101be024609f8e99001210ec95584dd00ee059408c8351012203a206fc09b027e4be406dc525001210ec95584dd027e11bc03b8165023203a437492dd06aa02443c786b707f60c345b3879c812314945d78d87095501de292843b09ba057c6c984910dd203a2028c0770db2014400d8009123901de03b8703012201dc06786d900a2000400d80da819f051c35a91e30012372a03bc0510db2033c00d8076819f14ec36c8091033201440048f7506f9024636c80510036002448e809100a2000436c801b0012033c77a870301b725c43f28940819f014400086d90036360c3d689790946240a05ec8fb094624ba048c6d900a2006c00080610d3e360c3d78da90f7e11ec07e835b052240ba030c6851255016634f91ab02aa002409f8e4119760ad45c685a5066a05ec02c90b1146e091a02cccb920ae38947e48ddb21b20b5c6d6829a80a3014400480cf00c10146030805100b21c0c0048f75002201de14880da80c30164028806101221b64004828b14d1018602886d90012025c809828b05563adc8ec80611056039c1aa926480c31b6403282eb05d219ec07e88ad0f5e044a028c6d90012014403080971239018695580590e06014406f800900c223e405e891e80c3016402880df001214ec0d092ab027e4be426e86d90176424c03b806081bf0024067c011123902ee0da8a3480c303f406f87370f5e492a028c0590e06144436c800900a2025c0678ea10176062c0cc8061128213542a087af0fbe445c08285e301ee091c0838dcf215503de57880aa81b7346c6308978819f1b640048051012e016438185110176062c030894109aa44648da867b0f5e1f7c08285e3049e32e40558b6b20d6020c2918b851efe479a05dc6d900a2025c02c80918e0614aa028c0590e06144436c800900a200440cc81771d9e02ec0d58ea101ee040c06780db099610247ac87d1012246d43358bed0f5e109c3bb87df020e17cc04e90ce820f041c4ab40f7801216c40e481cb000615440f28408817701447678177028e14e402c846f0012476405d8e991e3604241278cb90156148c07b41098cce197c33290b904423af492c90a720ad03de04490171b62142205dc0511e363b3c0cc801100b21c0c00480f70176093c65c8fdb184a00cc20481f48177144436c85e3212e041474187e701763d5a083c6bd0a221b842f98952820b3a944bc40cf9d4202fc27b80ce82073a8481885bd081248dc08140db865e40a415a80da81230024750912b000a001c0ac832f2052036a028ca690db2002409f84dd25f201443108ea1222213cc27b84931fe6057c6ba90291c262902028c051027e4be402c86d9006304fc74c92ab001200c412780ab00ee0242018c4dd0cce197c33290972172088475e806f02be00c42494103891e124c27c8581220d04061959017095903de00480ab0db2093c82b8c490cce2cd40688c2515be244a028c53b0342014409f92f9001213742d880ab0db2093c82b90970baa18642c4849302be05640448a4080a3016495586d90a76068409f92f900a201de98f807680a3148c09f92f900a20024048cd7f012203a61278e271971024698f84dd027e4aac2378ebd212e1adc795804b061a37c41fd8b6680ef0c3c84b8e8280b3002402c8011123a01dc02c82a5034e00247ba801101d21ebc3ef894124a225c203bc0590022002448e80590db2002407b8101054a1ad40aa8e3f1bc23e5403b8009028e3a6429c80910206185c05582468207148c1e284bd0c7102460ba81730586374c26b82b9012200d4123410180b24aac0048dcb054903de02c86d901ee0a940aa8f95028e00249628e3f2212362c161855509ae072c07740f780b2064c15240f585c6060a077cb0f1971039e6e8882a81cb002404840db996e036a06fc46d132d036e8518746819f3afc65b84930fb617a205fcea11c3102465088cb880b329a405f84dd00120a9429b81a702aa3fcc48e8f9519761ad426e813f08de1b6404b80cf1e463cbc05980fb1976) (ReplayFast.packedGroup 6 0x13dc004815716e215442aa816b16e600d40a48dd1041202ac5b5906b1fa60ffc793807519260bb400c83a90002058c18180ce82db00240ab8b710aa215540d58133015505ae0d586cb1b3204cc79e902882af3c0c0a480091ba200c40ab86cb1d8e2e8c0b3c1370001055e0048b7d0121052600490b11a76052460a8090829300240e480050396154c8588f030d962e1a0a1cd05205e07dc11f8c8f08f233fa0a0c6cb1e0104fe51c805f00af015c4a0413b8276024c0cc8eab0136000428b898502d2061439a8dc70e02475c503413b80623aac04d80990e12280409cc29f185d04de81781f7049a32a46ac84791acd04d60f0899e80b73574666824b1a3d002e005805a8267002c20540c180160302098c00b04e904be00588e8825b002c734412b801639b2093c00b1d7904760058ef28233002c4ca4117801649fa089c00b0f810446005919e821f002c36e410b80163e12084c00b1c05041e0059006820b002c7fa410380163b4207fc00b1d7103ee00583d481ef002c6d740ef80160ef2073c00b0ad9007e005801e81b702ec4b5404381b6010c59185af15b9037e00584a881b725c42d7894881ab026c59140cfa05e07cc3f940c782f224ba05ec00901de00c205dc2c70be1013600584c1097601347018dbd003d01260f58048812b322c04a80b0816f055438740b597362e845b4401d803a29f2059c523212e125204ac2d905a60252058cc91182502a655685ef0bda2a62050c00916f5025661e8d0a80fb02643c4407b80fa01ec216843515d901f621b844308962b9203dcb0108822b9a03bc1af0356456482b803080e3096c65c803080cb06bc0d580090062415c65c85590ace01c430c83fb106615ac84b806480e31c240048031035e06ac65c916d035e002401881ab20ae32e41fd88330dd2019616791e9009633ea016c00b035e28fa00ec09b1255006680781cd0aaa1a5403d400b80e221cc409800b10ca0074099400b801201c401683550016159400c85572632029403e8076803b0024409807110e600b42b28569003a006400d80111076207403281691e2e20dc160887b016a20045e184f9012901c6038870b10c901c6409801b0022144c380883b103a21ec9248b1b084e187485c402d814200b403883550aca155c058885d001200c4059861910a61c344368821015202741b58c5508a60d7442440b3814200b42b2855718be116c30940b18166028400485650aae00b43098c5f10a221ac0188071015202c41b58453108d02ce38680a081630d5442d8851013a2f12016c02d0143204c04d8864805b1c0438383510e020004385802d0142004443240a18012002c00c80a50aca203c00d8809016227843d68e631c92202c36580a081630d541ac842708821b8c40640a1846a3c0204ac235067101de30c8565003208d403b4091848e097c018407d80e20d541ac92be80f70b14176407980fe3dfc51b82f080ef0984121803080b30f242e983fe80630164018891d00ee01e43828a4280ef016436c92fc80b3247400d80110062287450a899700b222d403b8a47068e00444cb81690136137479a849f1b8e03f43d680bb1f8638d45174077923a006c50e8011132e144c3808a4906962c6c9248d1b0e121934522405986261f52018c91d0062016452180110136144c4cb80771d561c0409a88b480ef0194523405f812e3aac04d40598062017c48e8a1d25f63c5c414403180b200c402fc19d132d00c648e805925f600c43828a2514922e3c3eb8ba50fba3e2c76940598036290a018c01b1486397c71b8ef51ce23dd48df8a4901aa265a00dc07d0a760684018805f0136002421d8525027e02dc02c807d00361c043848e9900ee03a411080910dd2464c741906280bf01f402f401b80fa00c40048701003601ea03ec03100360024008870900fa066404a89190142246a04ac07d00621c240a380110036025449f8009044a0d0c1488d9719e102560cc807d0022006c04a40a1a2f6220204ac94122f6223a03ec0310e02025202cc0310e0201f404a805880fb0164008801b00fa06640b8407d8e1200c202cc05900bf00c4380801b12061c2402f407b944a3424524405994d200c4384809b0a4a1374755801b00b235042e286b70b4244e202cc0310e12026c292813f016e3aac00486210e02006c02c807b1a1201f203dc70909ba3aac00485250c4211bc06d807701d2158c363868d04021234811879322962d9c95040598012289404d85251d5600243108077040227c2028cd31193611e469a40318036025c06f401b8062033c29d81a100a200c438087032356033c00d8009148e016465d813f25f21b4477a80e51d424444109897700a200245238537013611bc26e8ff30926288404c80fd251a03ea00dc0090c2e3d942e786130b12012c00d897680b3002477a87030e0202cc02c4031801214ec0188f7500f6068415584b91d6e2ce471b8e7120263aac09f80011c6213342868d830f5e36a41b182e7162d01ee01880091eea14ec0d0800900623dd40288e711c6e46fc1558ec9079e2954212828b003600044bd895d0a1a0622018c0f70e12028429d80f7017a068429c90950d96002419a8f1b028e3a6401880b1202e19e400091d91d9e022411a86a1018e01ea058c53b03423b3c05881471d323c6c84a91d90012039c48b8929100e)))) (q (q (q (ReplayFast.packedGroup 6 0xb3e03882bb001204ec15f870b02c6067c1fd8d8503e6474c11e42bb80e204ec00492d10bee18041fd83fd0486199438487030e1a02ac5b782bb05e60bac0ff80d701ee06840af815b02c2012c110907506e10aee968800f05760b5c025904d04490b0617982d7001d0afe37683fd02c508f609d866d031f04ec0048001177a40bc5f7823d031d0aee16382d11c1e0b5a15cc6cb01490ade225843712b10a9e23a80f30eb5096e857825b15150a9600c8cb2854714ec38280b885034b4455583fd010235dc373820a848f162c01c816c84531c2c0b141e984c644820f1c1c7039202bc0b5400f8e1a003a024c5d50531003e0f1804905020a9c00487030e12003c0e9832f205205e415b82a525ba0a8a007c1e9009200240f182a7065e003c1488cb50a5a346a0f4c04900e2197c09d828120a645fc10641e38e061c2415c4069845215546b94049801201240e982b7054e091c0a98069037605c42a885530b7a2cbc006808303d2087c0af8009026e198c06740698012012412382b705020a9c001800521c601a401a8b2f0186156c0f48fac82a70564002925a80930adc14082a700121c0c38482a5054611bc26e82bb02922d9c0ac8665001a01240f18a1b02a6086a15dcb9d25a235fc07442b985ba0a04153892311f62484599892e85470a9c000809b2586133415142b783420a0614082a4854f1c3400d82a5924e1c0c2f842a391f624bc81f8920854317c449342698c9209a2085c55302150406196810084b70bd421840a38146096a118c2310011038633b80e0832306440044299965e002209dd057027505160a28064852f06c433980e68257137c095424f8e7a05a20a4c24f02910a5632f8665024e3e642628e9881df08e4077428f97122e541208bb6851700d401787ee84bb02440fc807084970b840d640e1865a097206ecb75176e092c5ca40d382b2022406840c381862fdc07080d3179d030e06180dc82230f1c300811082df076c0b7419b811206dc0cd40e181c240445fb40e1a0222f1a06bc6770dad034e06c80d31791030e06b80c281bb302c07080dc850f0fd41f342838ba616240ab4281802224aa13ec58b023909de6a78cfd0482346a13ac4d5111d09962c582648217156c1e4810a82cf162c0b6816684e7074c1ff42719a36311c11f8cfc84d315cc1cb85970b6508ee3508b2e82d325c405c801b155a05a405c8011139505a60b4851300122cb47bc87352381029611d80a4804708ec0114267847628c2132c23b1c09098e11d849a80f308ec03c4261847634ea12fc23b1b2d096e11d8a2c820308ec08040bf847602fa074c23b01d1028e11d80a2822b08ec08a40318476099a004c0090061096611d8cc084ab08ec62440e38476038a0a8c23b02a1094e11d8f4484a308ec6ed4247847629e2122c23b16c9090e11d90da847308ec5b5423784762f4211ac23b168108ce11d8bf8846308ec727422d84761b12115c23b09ad08a611d9236844f08ec21d422584763dfa111c23b12bd087611d8ff2842f08ec81e420b847634e20acc23b02b1081611d8f30840708ec3c742018476295a0ffc23b218107f611d931883f708ec82241f9847628da0fbc23b14d507d611d8ca083e708ec83541ed84764a820f2c23b1d01078611d8b7a83bf08ec7b241db8476456a0ecc23b24b1075e11d8faa83ab08ec1f541d384763a820e8c23b2029073e11d8d62839b08ec80541cb8476498a0e4c23b249d071e11d9016838b08ec5f041bf847648ca0dec23b0ae906ee11d9050837308ec7ad41b78476410a0d9c23b225506b611d9174835308ec3d241a784763d620d2c23b1b91068e11d8fda833708ec79c419384763c120c8c23b1ee9063611d8eee831708ec3d3418984761e320c3c23b1c65061611d8dd0830708ec6e74181847637320bcc23b1bbd05ce11d861a82e308ec0e8416f84a600c20b6c23b039905ae11d823082cf181c01841638476185a0abc23b0c3102b611d80ac829f08ec11b414984c600c209dc2590061047611d8612817325c459180b90e162caa05cc0bb15022c8c05c819f001200c4596819d1396121c78b8aad159219ec004811d055638dc77782eb0b0a21841048a088173002401886bf027602e40a488f11e3a27320a4c0090062026439989ca81730024018809901721ccc596413b833a2c8a086c2e305c2050a067c0090062124c0b340a596d602940848083066902e60cc89ca81572e245ca823d16e9010638d808300e100968178bef048202e46ac4023905602fa010c0090062024c00c824920ae093c5ae86ed17a10066004803100323c142c790c70d2e370c0e68b4116e20b1c01087090e161ba46a380cf0046093469e8ca917f6053c10580ab1a9d008e00480311a8e374468d8d0d192e34745f482f7029e008c3bd878100821dbc66d831914660822011cd2300460d840128d21072a172c68f40cf803200242c78b71218e1a5c6e18c3f00321ba4004858f16e200c46a3870b039a008486382c716823c146178c171796053c1058c4701570bdc18c876d0e4e043409d88a680eb0bdc153876b063100660048dd10032162c0e680391926001412b8031000205640a1405f80020024018809912d624e44bc904112050066004815716e215442aa816b0e16052400c8a030716068402f8912803305b428184fb09fe) (ReplayFast.packedGroup 6 0x7742d5821f098e018c022805f9ee20682014c0d30012035c0b79207169a1d6c07c817d032a0832006c01701a6016c06682e10012008400081431966199c014800d038e1002014c27f0011003602d801705c200240698021019a00040a180b701ba06c42c585d501ce32cc33384f521e605640048001028632cc32f86670e1a1c0c18880d3001a00140448167005206647b884b5098a0ecc03980c2805307ac1e980011ffe017c0148c0108f23022014cc7b18fe303c6428c81005209a206ec2c5002a05ba066c5230ff102de02d82b303ad016e0698017001200840d992db035a074c114805982a60022010c1930ce60b8c374923f03a602ca00bc009002e008409d814904922d9c2ea86e901a6161c0dc82970e063dac070852303ed008605b80170ce606c4004802100e22e0406e808300b60cb41958b2f0792016202dc021014201c202cc5530a12042c291869a8043005c00486e90b0e0ff41fd83f7004238845b780ab00b6384410580590e06450a02dce2100560024040819504a21fa2010c009004201840bb802a80430fdc1fd83fd002e161c37481b1001249740dc82970cca1c340888f6b1fc609bc15d80cd05ca008471a848f005610e485f90d9096a054410d82111406004421a890c804338841968e10802f005c0698009004211bc291805b0a72038c09d83fb0cda00cc0ff8e7f0346141c7af40e380b6005c06980210a46002403080e31cfe12d40ec405b8042005c015805b01c7002403080d30a4611bc1fd83e916ce142419681d680b700ac00481c90042005c06985231cfe12bc004802b0baa11bc0fb402181c6016c00b80d3036200240c785d5173a0b3c17990d714f6076c1a9803b065a0acc072924303ca1c0409981690b4208640108371053a07ba167c12305ae00720ecc1d9032d063e0718017001204ec0f991d3031d038e02d801701a6002407186ed07fa0fe4291813b0baa07540f6d24303c90756072815f05ae0bcc00e40e580120b7411080e481c70024071813b03aa072619681c883ab005c071813b0baa00245b3824903ed039600490c304220dc2071c017173a066401540618a0e13f428084f9065607b202dc70b0012005c38680d30a4206742a582cf0baa04742c480490083020c7b040178292002400b80410a4e4b4200bc071017a0cac196814901060024112800901ba2e040a482d705e60c3c07184f503aa125400080170a761c142a592d100b63c4407285ed0be201846b340e5861e10dc537401780020b5c179830f0012005c2f68d6714fa026c03040e385e60b5c00480dd170214242a380e500e20524041800903e6038a072c00900360a8407291aa862f3a4c025904c862b34ac18a86510c8e35b218ac3151ad50a0e3ad8282862b192c6b743138c0a034a188c66519650c3e0078a80861b12cc011430b8ba21b5a183cd13059a3432181c1ab035e01c2180c3d10a11059626384b304a208940b242ff829203a489392d085fb00bc72e42f598ee31bc23c8c5885e30afc174800e85df1b2c0e542e785d6003a12ecd7704b90b264a880088583435c81a42bf85924632142c46f08ea0664090427f855606a2136cb4b08e22e52135cb95040f0a4400440b5816a081c1368b54840f02d41368b4508f22d420f4cb89169608fc5ca41d783520022058c2d9182d025604a8c8b0162075c11f8d11059634620ebc095040e311204ec099013a253a069c1e901a50436086813a81a7075c32f80d2840f025460982cb1881034e05b80d318a230a41358c2e83bf15c43e1831a83af00240b1870102d2081c0eb80b703be09fc626864b18a109fe00480b701a609c410381d7184e09fc61c41df801202dc10381d702c61c040b481df003208541498284840f162c0efc0d303bd06d64bc80111651034e05b800903d206d429c80d30e021c243768169053e2d2411b40d3801202dc0b1866701a507a696a8008836b07a40da4203813a02644aa41b59f0e080c2ea80b700120b740d087090cca055c86185870582057c0b08221042227dc4898a03141606d41b842038baa02dc00481630406439430a87010afe38bc96a8009218605a40d082bf08ce1eac10342dd998a310a15fcc510c96192461a420782d200240108c471886081c506898914060d2c00d89e4840f0a741038c1a84e734045fa8d1e84c70264004425582760024851803d007208a60a1800083d300243868228808706cc139402b801201c409d802b0dd207a413182551fc60ff41fd80430577046c989404380861c340d042118422117210dc21b0df6136c71841e980e200ac2c386e9001202ac09d8b6f0d3e1a6c0f4867107fa07fc6dc426380e200245b7813b015600ac374804305760afc13142db812e31b215fc00925a21a440048243024d098e2c390971fba384413142bb801201c4021870d015604ec5b784f90a0e07fc0ef83fb262606820efc13b016f4b440044043801204ec038802b0dd2058c1fd81b90ba20afc0ef80ab16de07fc0e7881f091e1c3c25986fe80570024055813b16de01c415d82bf059e0b6c96883f707f6012c0158281155615fc3048d7721b202dc179815f04420edc02183708057002409d92d107ee0fec01580331f820bcc16b82dd144617248c985a115b10b7600490d92452088414d42db859e0682169c2bf0ba6082c30a86e71c21)) (q (ReplayFast.packedGroup 6 0xe40058087012e09c46798097001209c47ca80ec810f0024010827104e6034c15b86a509863b2437f808a801700240f48b4d01a60a1c079808703320654090800b08c9021e043927480ff0b6c67940798012162c02882650042073403c820c80e7008403680d3001201cc09d802b07fa07cc0cc807f045602ac1758e0d047902ae2c3800d05d21a7203fc2f100fe03e2039c02100da034c00485d51c42076c039852307ea0fe486281ed218602ac00682f1037102ae00082eb061e413432a902e80e700240ed808d1c422d9c12481830baa00842848073008208ac1758155061501ce0048703017203e2036c0d30012149c373805b015638840ed818304922d9c057405b8dd20514189870102d2008406986090bf6002400c81d7024a049c02d806d04e1016e0cc8539004200240e6807308de016a036c14100222504036833f12f105060048ac3025a24dc09fc29f17a504b619f81b4824f051c6a983090d62039a092c1d70dce1ba40108701024e049400d8cf2824f034c2938609001209c40e682ed17522eac0ff8008824b1c044d94123878e48b2055c0710012149c37486e7027602ac112823c823f19a43f7411d89c21182088c09712e1040e1038d22819b1af400d920b127209d41a5882280ef03346b3403b8e1a32ca006c5870326040c03b813b16ce09242ea86e90372055c088811d001a3dac34d86670cca197c08d80f7025a19bc190803b054e47d47058121074a3752006c1030dd204740068ebe823b064c08181a90275046e3338231080104460c981030276175437481b90cce161c0ab824916ce122c244840f03ed02ae041808116de02ac70841038dd201fc0c98b9d02c606e45b780ab07fa17440ff407f8dd2064c5ce8b6f01560474088858702ae0fec32f86650cce3f8c7b582e5090a047c283823900fe1acc197914280ff046c2b080ab16de00cc081807f024616a471883b31f5245940a3802a824716ac26281970055047e3748587023a055c1fe81fe823b1ba42c385630ba217dc10084890d35044612186e90b0e055c1fe8193173a02ac5b780e70ce207fa086cb2118c5042e090903481f705ac4a88015239103e616882e681e306bc20e83d9071e00b2072c5290601038e17c825081c3047c025812481b7347c9028d248173053c8a18183015d01062c3805080531c3438580090052085c28f804100cb0674004854b00c901260048049026d00a60cf81230002067402080090a961c2c38685470d3e00a4032c02b002e031417f80518baa0472014c00902e207340148cb304a901060048041042e162c2c7854b0a8e067c0008123005101062aa855100ca03842c380db01a615fc2c491b90a421c1429d80b9001201942a4854b002e06740cf82d1005600040918041018a10040f9825104420da402840e18012152c00b854700e2037606282fe80a30a6c14f805081b7049c06940d98c86349206bc0d7180629ca06bcc0d19c10336693824d18a5031652a8182816f02dc32980f0816f356c3288d1e816b313486e8d2080e7002401a8aab21ae0bb202dc0350b160a02021c1c5034100a60e98137006a07e496880850085008601080f9002e00a401a81b10102007c11c8008804300a4004801701a6008412583fd0cda0fec1f6904b04ae162c02d82ab00e6000410782d30a12174c3818709044501ce06983f7097e378429a8539018a2e5c5b080d91765016e0148009002e034c010824b07fa19b41fd858b0002083c03982d30e061c3402d40738a6614dc02dc017001200a401a81a300522e7402d80730e1e197c10640738e12005c01480350b1606c400482b90342481c29c82d280b700a4004801701a6008412583fd0cda00041fd80350346016c387865f20760bd40cc8ffe80b700a400b8009006a068c06983fd2096162c0d887090dce06640529207027e0b4c7618fff16c500a600480170052016c0a9406181b629f202dc00d0012005c125802900c2034c37380190e16008402d8073019a000405b80b5050d02de00481c70dc501ce135875a80b700241258539098227b40008b6d0e2e46940d04029801209c400b80d3004200340f48b4d0bf61b9c38086ed0e16162c12a81b300520fc43ad80f900b601cc157801b01f605d4679407381f206c4162855d00e606545f9863f041901ce06e800880b700240f4800d0dce2d34069801700421bb412a81b300521d6c1f883e904961c2c0d88141021206846638ed70fa500a600480cd021a0002006c009002e00340c2805b01a606c401482af052a034c00683f90012005c6598b4d04fa07a42e9802900e6099402d82ad05561c3c0ce817d010f021c106407380121c0c13e82650ba23e52014c0170012003406983f107d20fe4014827d04ca08ac65985d1169a07a414180f9058a05ec0bb842101a100a600b805b0012003406983f90e061994386865f0bee00a403980d7240e02dc5a6828302ea03764d98270816f034c2fb82c880e7005c02d800d0e061994386865f0052002406982e1058e00840d882b3024e034c2fb83f907e200241f480730fde34140c281eb042609c406e82a9047e310c6288c4d016e308a06ecd0319f2335c6838cef016f0bec0ef407382f600240c280e1095a3a1c38b826b0712074446c83ba8053034c2fb8009030a00f40d8802905660ac4093801f0722) (ReplayFast.packedGroup 6 0x84048832d0dfe1acc259800b05c60b8415981ab019e006c2c880e6803700840038091065a1c3c29b8009065609b40e385090206001c00582b10042024411781ab065a1c3c37f84b305c20b8c067803d003e00240c284c7002a007407a8e87003604c40338579185a191c5954015802a002200ec0070042024411784b30e1e14dc196832b0012002c13682e305c2033c07283ef019625dc32280d4803712cc7438202802b34941268c50801f010c0b4400b805e002c00780010012074c3518fcb0286016409b400f801200bc007800b0002074c00a800902061a7c02d4015835a06cc002869f0012012404a400f803a002e03c802f0012074c0038d47010e040c007801b056a002c02f896d01761c0c65b822d002a4b6c070405f8012040c00d85ed16461c0c030400f80f2040c04380091a8e05e4034805f001e005603b82d9002a093464b405f800e01e40488087065a00bc00481d302f2033c25984b509ba1c3c37f81a700bd021e0048079005e074c0038ebf14aa02fc20391450012351c081807f01260bdc054800f00b60b2c0c98c97049a305a03cc02f0012074c00380d3035a02cc2918495045632dc08d832e805f001c004802f0042054c197402f8032001c004809100f205ec7818709005e08ea01fc0c7013604d2017cf03037600bc00184f90d9606fc048832b09fa09b40fa803f228a07dc2ad92fe80f3024400386cb0012074c19980791f9601c203cc525020207d2038c0090002370c09b406d849a040a00ac0b100ed002e036830e800f01c4004800701560052003c00b002a01c4050807f003633cc00580150036001c3818b2300862c9a038c007002a006c038800b060600240488277006a021c03c87031646010c0758ac4810f00240d1814701dd005604387030012002c00a82770116021c38180090016005413b8007012e096a043c007001602b4004800b002a09dc0038087012e2c8c02183e2810f0024005801504ee0cec4a040158012078400a8007001600246a38087020601fc04982f7015b2ab4021893b012e2aa2049cc3f049a3432043c00b00fe1c0c0038087012e022a043c00b00fe1c0c12d408384c62a5417b8c3e80bb002400081370e2e0ddc22c80d0808700242f68102802b03ec004400780e2002c004801900ba06040038173057a070c0e0804303c201ac44d801505dd01ae0048ec70dde00046f981368087001c380800b001209dc02180870115010e0048007001609dc380825a800f002c038800900ba060478180190e02006c00381c1008601ac03cccf304ed010e380801b000e00240f08042800f001c15040438036002c038800900ba060478187010e1205a400c81c303820b84035804309ce29d467983148087002420480cf1be63a14021406b8012051c0cb825f0346024202ec70100e2002c004805d0072064c7818079010602b404881a300d6024c00d80110136089c16f409399e6065c0a3825a80d70024038805d0072002c05680910346024c041807903263c0c07e870102fe1ce439b872f0f5e02bc67981991b16065c968812d23a604a40a38e8300d63a7c54840af8012006c04d8e5b044e09e2056c07900121c04384816900e22b4c09f40ab828e097a043c0111365020e005800904ee01c402e81930606020c0a781cb0ab6158c0998f3d00fd020e005800904ee020c03fc0090206346c1268c4680f301744b5800b001201e413b801b128201c401c870112f2021c0cc8ad304ea0a1449c86ab0a1601fa043c01b088901e600d8701011501763808071000e01e400d80870116006c00480110136089c055805c810f01e403880070016002404380110136089c0d040ab8d2e0bb2043c00904ee006404380ad03c202aa056c1c11255021e37580868157002404381bb105a01fa043c2ed125501fe03f800880f325ac004800b0e0217c41768079105a1bac048807f19e614e40f1407f81222eac0f140798012078437286eb0e02002c004828f04ee33cc29c825c80e3002c05e406d8bda29fa003c00b0012001c0388149002e0afc0418224800f040c163800903a6001c0b881bb0aaa01b48b782c3040a00540489215015a01ce01281bd000101b6163800702e2154c0dd805b04ce4854183824119f20b3467a405b9a8e01dc18382cd049a30fa003c2c7000a001c01a80390122351c0a7856305862e2c1268bbe801700242f1806d058e0084039805b0016074c82581b300fe1c0c3338665000a00bc17e81db05aa2534138894b019a251a039c2bf001a0b42036c06d01a60024010807300161c0c2fb865f0cce01e403f808712a20c140458270810f034c04382130fdd01fe00481a90016197c06985f70e06162c0d5802100fd021e145816680ff002413881e9169a025c03f825b028e0c148a28127051a083203cc0091c4200d40d1820c8017034c005807907f60ff4387800904fa174413286ff061a073a03cc00b0156002413e85d10b160144129826501a61c3c37f81cf0966148c01183f1160a09cc06d86550169002e0108079010e002c055c1111645021e2c5800900a208ac06982ed03a602cc114400b8b160024028807904fa174413281ab0072002c043870f033200242c58051007207a45a6827d0ba2099406986ff09861a9410681950ba6148c36f8120810f0024132858b00a209f42e880790356))) (q (q (ReplayFast.packedGroup 6 0x3e004800f006a004400385330e1600a4382819f033a15242a381c315a607e41198085002a138c0094015801207cc284821d08e60a3c010810a8027002400392d115a600d40d1819d0e1a0a8c382870b0a6613fc1408043073a483c5cf810c8023004c08c81c30022003c01a81ab0012068c569823903e64b44052832f205213fc27d80f705c200840bc801d002a3b5c7428ce30341007638682a3033e06742a585490296048c2cf863b19a10056004800f15a60cbc0108013023205e490a82e1000200d40d181c30356029407b86d30daa4b440088103004a0fcc38b8107016e05a433585a504f5004e00780350012074c82581fb15a607e49689215062e01ca008c00f006a06ac00486d10149003e0d58009001e14dc38087050e06004c003800b065e3afc52a8ced0da2070465981a1066637ec136807f02f6042400f813d0a8a000400a8427003a101c1ad8717198e0eb412c80fd002236cc0648f0b16460a4c69080d91ffe31a200ec427001604f42a280091a8e001c08c801308ce0dd427083b90b5a085400e8aad00fa0bec17b8c20803b000400480230136360c3d987cf22c247dc4aa4015835610140658377022e011a007c009002a14cc3858547003a003c01d826d03c5003e00e80150052070c2a3870d05461c2c299800f001207a404882710042082c132802d004e04e2016c30517aa0832013c0090132015a00ec01d01220084197401d802a151c2a4854b0e16002401d801d005a101496a8026805b00a40d580090a06177c062808f1bf60acc17180cf1d0a1c5c0958376804f0024385803b0a8e152c38682a3080a0a7c57f8c36803b002400a854b0e1600ec01485470e1a0a8c1708a55080a4b5409c8008802b002c0e18007005e1b4c283801b065e0b1c18e801d001e07ac004870f005a064c34d84770342053401386670029009e0048d4700fe00c4022803d1a1e009c64e4045985601d4608403d812630bc64b802785ee009a018c009020609340498075182d00b600581c3000e06ac01780f7003a1c3c2db801b09f613fc00782ed034200460b0921d02b638c2007c009033a0664003801b212a0cbc0cd819d000e00bc36986bb00360cbc00581190382070c0cc9095035600246c5812f1ee212d40078189021e087c0088826804708b404e829f186d00460ce800700363afc00e800b03320024387810b0cbe008c1b38d4700fe0d6c96a80a7005a004404f8082801f06740038f71098e131400d832f001606ac0e1802f01ee0074004800f00a20c4433385ab0426030a00ac19b01a1003e00581c3000e06ac01780f700360cbc004850703361774597815d003a0054007800b0386001c0d5802f01ee16dc01884c5098e16ac1098009000e006c197802f0a0e066c52040318016070c00381ab005e03dc2db866b00360cbc00485070336295475f81c11ee200c401e821301ad00c6003801b065e0024017850703363dc400581c3035603dc27d84ff0342118402291a51c624872017c00b0036001c52a8ebf065e04640e081c3003a06ac004907f0666140427e817b0212007c0d281f702b2156c2b18015005e087c027805300aa00c4007866b0d72132401e8045823a068201ec40715fa06842a2837a801f003c25b402f8016001c00d83330356007483f81c10212007c08f870e803f018c0d0401d8036002c0d5800700121b2c38080190386070408c8709065e3afc52a90711bf6140427e8109003e00bc11b81f70dde00542ad824f22460072017c17b0349007e0058019038206ac003801b20e204240bd84fd0a021c0438486cb02d237ec52a8ebf065e04640e18009046e07dc0d286ef1d8e156c04d9123003a1da400ac0151ac90076078838f084a01340c58045074e087a00dc00b000e004c00c81c103860b8436582e3004201aa009c00b000e006c381802101220cb4195800904da0aac00e89ed0026007c0e385090a464b54623802d0022040c2f98aee805b00244bc834912660a44985401f803a068400580070012008404882e305c20ac497a84dd030a00f407a806f198e00b45204013803a006c010809100160b8c170800705620024009819925ea13740c2803d01ea3a1c5eb8cc704062e7c0168c068027002c003801b0e060aac4bb8b270022004a00ec01b0042002400582e100e206142c8803d06f602441bb8afd034e0b8c02e401b800e0084048832d0012002c13682e10e1e14dc00d85db034e07dc00e852300e20fbc068401d80420244004801b0e1e09b429b85db000e0cb40fb800b056606ac294801d003e0414231401f85c60b846738466803b00840488009038e069c005800705c60b8415981ab019601ec082841f038612c408a401b800e0084048832d0e1e1bfc26384b30012002c6a382e305c20aac15881ab0036033c0c2803d0b2203fc117801f005e03d4743813100ce012400e90eb0012040c00a824d051101260048103182e11245e5402f800e002c158802101220cb438786ff09660b841718537019e00f40d5859101fe08bc00f8009030a0cac13681c70a1214a41bd83ef00ce1fba00ec00900da002408189c31dd1006e003802101220cb4195870f0a6e002413681c70a121bfc261801b083a109401080910112131c259800b05c60b8400382b1035600240678185007a0fbc06085290262068200dc70f000e) (ReplayFast.packedGroup 4 0x12a001c2f101f200340a4803301d10006004800f030a002c000825703f24b4404285210a960ffa000c00b0012003c0c281fd0002000c00c8005030a024412381cf02850016005819f0012003c0c281fd003200ec0008009030a001409b803921ae05b42a98010800b0064004858f227605b400280108017000c007800b0012061400c80070026006c00a82a50e1e09b475f8ced17ba068415d8b2f0aa644ec0c64015865e001a009c0070006003c00c81ab001200d4569823901be1c3a005c0090052002a001c70d000e002400780190026163c65b816d000a000c0bb81b68007003c00480130b1e05b4001870d000e006465b8ebf046a064c00e8703030a068415d8c8d1f823dac1cd81e703e2171c3348a228027003c386801d000e06ac0048013002a13dc75f80a500350056386800f003a001c0048185002a028c97a8e7f065e42540d084b50336065a00ec00900170984005401580021c0c38680070012003c0c281ab002605b42c580150332007409b81a303f24b4417a808102263ffa00ec1990b0a001c007800905c2057c197801d048a38da00ec00f003208241cd4015801e0024009816d0b1615542a98007003206840c88015003602441608b2e802b16142a8800f001208e407181e7006d004e01a803900360bb2008c2990121)) (q (ReplayFast.packedGroup 2 0x41fc38080090292332407492d1044a09446bf82e9057e323401f40038012000400b8003000a00a42a3854b00ca0674175858701ba00aa002c0090002005c00180070e1e0cbc3688ced06660684046800502ca061c37f40058002005c003800900061c3c67681a1065e052406985d5008201440f281d50b12) (ReplayFast.packedGroup 1 0x24000801700061c2c003832f20e202340ac80030e16001c000801720e24254197808d0d96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28759 : (runProg 6 (evenMask 217) (s28759,get4 s28759 0) p28759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h23 h30 h60 h64 h72 h78 h80 h87 h94 h96 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u32 := (R u96 Z1625 96)
  have u95 := (R u128 (R u96 (R u80 Z1661 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1670 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1671 80) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28759 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4112 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,Z5408,Z1001,Z1001⟩,⟨Z1991,Z6884,Z1991,Z1991⟩,Z2772⟩,⟨⟨(R u65 Z225 65),(R Z4906 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1164 23),(R (R Z5647 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2193,Z7165,Z2193,Z2193⟩,Z2963⟩,⟨⟨Z470,(R Z5068 u78 78),Z470,Z470⟩,⟨Z1386,Z5843,Z1386,Z1386⟩,⟨(R u109 Z2324 109),(R (R Z7599 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R Z693 u16 16),Z5197,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6364 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2550 113),Z3637⟩⟩,⟨⟨⟨Z35,Z4340,Z35,Z35⟩,⟨(R (R Z1041 u88 88) u92 92),Z5457,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2046,Z6948,Z2046,Z2046⟩,Z2795⟩,⟨⟨Z283,Z4936,Z283,Z283⟩,⟨(R u8 Z1220 8),(R (R Z5695 u60 60) u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2216 43),(R Z7236 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z507 u78 78),(R Z5115 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1488 u30 30),Z5862,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2357 109),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3395⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),(R (R Z5244 u60 60) u124 124),(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨Z1861,(R Z6486 u88 88),Z1861,Z1861⟩,(R u113 Z2605 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4542 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1099,Z5499,Z1099,Z1099⟩,⟨(R u8 Z2064 8),Z6990,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2840⟩,⟨⟨Z344,Z4997,Z344,Z344⟩,⟨Z1304,(R (R Z5740 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u107 Z2237 107),(R Z7434 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1586 23),Z6012,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7703 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3460⟩,⟨⟨Z923,Z5301,Z923,Z923⟩,⟨(R u45 Z1892 45),(R (R Z6596 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2673,Z3794⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4698 u60 60) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1146 u94 94),Z5627,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2097 u72 72),(R (R Z7098 u30 30) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u8 Z372 8),Z5043,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1341,(R (R Z5814 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u107 Z2277 107),(R Z7508 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u80 Z604 80),(R Z5179 u78 78),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1754,(R (R Z6136 u30 30) u94 94),Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3569⟩,⟨⟨(R Z983 u87 87),Z5357,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1967,Z6801,Z1967,Z1967⟩,Z2731,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z5412 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1995,Z6894,Z1995,Z1995⟩,Z2777⟩,⟨⟨(R u65 Z232 65),(R Z4915 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1168 23),Z5652,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2200,(R (R Z7206 u30 30) u94 94),Z2200,Z2200⟩,(R Z2968 u60 60)⟩,⟨⟨Z477,(R Z5075 u78 78),Z477,Z477⟩,⟨(R (R Z1409 u92 92) u95 95),Z5848,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z7603 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5205 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R (R Z6414 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2554 113),Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4359 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,Z5473,Z1067,Z1067⟩,⟨Z2050,(R (R Z6962 u30 30) u94 94),Z2050,Z2050⟩,(R u23 Z2805 23)⟩,⟨⟨(R Z296 u72 72),Z4950,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1278,Z5700,Z1278,Z1278⟩,⟨(R u43 Z2224 43),(R (R Z7261 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z512,(R Z5123 u78 78),Z512,Z512⟩,⟨Z1492,(R (R Z5867 u60 60) u124 124),Z1492,Z1492⟩,⟨(R Z2381 u78 78),(R (R Z7662 u88 88) u95 95),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5253,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1870,(R (R (R Z6570 u30 30) u94 94) u95 95),Z1870,Z1870⟩,(R u113 Z2617 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R (R Z5507 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u8 Z2068 8),(R (R Z7002 u30 30) u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2846⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5004,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1309,(R (R Z5747 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u107 Z2241 107),(R (R (R Z7453 u30 30) u94 94) u95 95),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1590 23),(R Z6054 u88 88),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R (R Z7738 u30 30) u92 92) u94 94),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3465⟩,⟨⟨Z930,Z5306,Z930,Z930⟩,⟨(R u109 Z1924 109),(R Z6719 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2679 u124 124),Z3813⟩⟩,⟨⟨⟨Z181,Z4708,Z181,Z181⟩,⟨(R u23 Z1151 23),Z5632,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7114 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2883 128)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5047,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5823,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z7532 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u45 Z622 45),(R Z5183 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1770,(R Z6186 u88 88),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z7805 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3579⟩,⟨⟨(R Z988 u87 87),Z5362,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1975,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1975,Z1975⟩,Z2742,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z5437,Z1009,Z1009⟩,⟨Z2021,(R Z6905 u88 88),Z2021,Z2021⟩,Z2781⟩,⟨⟨Z244,(R Z4919 u78 78),Z244,Z244⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5675,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2204,Z7225,Z2204,Z2204⟩,Z2982⟩,⟨⟨Z488,(R Z5084 u78 78),Z488,Z488⟩,⟨Z1415,Z5853,Z1415,Z1415⟩,⟨(R u45 Z2332 45),(R Z7641 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3317⟩,⟨⟨(R Z748 u16 16),Z5211,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1830 107),(R (R Z6454 u88 88) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2558 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4457 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1089 u87 87),Z5481,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u8 Z2056 8),(R (R Z6974 u88 88) u95 95),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2827⟩,⟨⟨Z300,Z4961,Z300,Z300⟩,⟨Z1286,(R (R Z5706 u60 60) u124 124),Z1286,Z1286⟩,⟨(R u107 Z2228 107),(R Z7399 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z522 43),(R Z5127 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z5872 u60 60) u124 124),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7668 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5266,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1880,(R (R Z6576 u30 30) u94 94),Z1880,Z1880⟩,(R Z2650 u60 60),Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4640 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,Z5606,Z1127,Z1127⟩,⟨Z2078,(R (R Z7006 u30 30) u94 94),Z2078,Z2078⟩,Z2853⟩,⟨⟨(R u8 Z356 8),Z5011,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1316,Z5791,Z1316,Z1316⟩,⟨(R u43 Z2246 43),(R (R Z7457 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z586 u16 16),(R Z5168 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6074,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R Z7773 u30 30) u94 94) u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨Z934,(R (R Z5311 u60 60) u124 124),Z934,Z934⟩,⟨Z1939,(R (R Z6739 u30 30) u94 94),Z1939,Z1939⟩,(R u113 Z2712 113),Z3830⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4722 u60 60) u124 124),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1155 23),Z5637,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7139 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z434 65),Z5053,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1358 u94 94),Z5830,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z7570 u88 88) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,(R Z6304 u88 88),Z1775,Z1775⟩,(R u49 Z2524 49),Z3589⟩,⟨⟨Z993,(R (R Z5370 u60 60) u124 124),Z993,Z993⟩,⟨Z1981,(R Z6843 u92 92),Z1981,Z1981⟩,Z2751,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4241 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5443,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2038,Z6915,Z2038,Z2038⟩,Z2785⟩,⟨⟨(R u8 Z261 8),Z4926,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5685,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u43 Z2211 43),(R Z7232 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2992⟩,⟨⟨Z500,(R Z5091 u78 78),Z500,Z500⟩,⟨(R Z1434 u32 32),(R (R Z5857 u60 60) u124 124),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2337 45),(R (R Z7650 u88 88) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z5221,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1850,(R (R Z6464 u88 88) u95 95),Z1850,Z1850⟩,(R u49 Z2587 49),Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4502 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1094 u87 87),Z5489,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2060,(R Z6979 u88 88),Z2060,Z2060⟩,(R Z2836 u87 87)⟩,⟨⟨(R u8 Z309 8),(R (R Z4988 u60 60) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1296,(R (R Z5729 u60 60) u124 124),Z1296,Z1296⟩,⟨(R u107 Z2233 107),(R (R Z7414 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1518 u95 95),(R Z5992 u92 92),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3454⟩,⟨⟨Z908,(R (R Z5295 u60 60) u124 124),Z908,Z908⟩,⟨Z1887,(R (R Z6588 u30 30) u94 94),Z1887,Z1887⟩,Z2664,Z3764⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4679,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5621,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2087,(R (R Z7044 u30 30) u94 94),Z2087,Z2087⟩,(R Z2865 u64 64)⟩,⟨⟨(R u8 Z363 8),Z5034,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1323,(R (R Z5804 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u107 Z2269 107),(R (R Z7502 u88 88) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3158⟩,⟨⟨(R Z591 u16 16),(R Z5173 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6120,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3536⟩,⟨⟨Z970,(R (R Z5349 u60 60) u124 124),Z970,Z970⟩,⟨Z1962,(R (R Z6784 u30 30) u94 94),Z1962,Z1962⟩,(R u113 Z2719 113),Z3866⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4727 u60 60) u124 124),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1159 23),Z5642,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2175,(R Z7149 u95 95),Z2175,Z2175⟩,Z2942⟩,⟨⟨(R u65 Z449 65),(R Z5058 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,Z5837,Z1362,Z1362⟩,⟨(R u109 Z2317 109),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1780,(R Z6320 u95 95),Z1780,Z1780⟩,(R u49 Z2528 49),Z3620⟩,⟨⟨Z997,(R (R Z5400 u60 60) u124 124),Z997,Z997⟩,⟨Z1986,(R (R Z6851 u30 30) u94 94),Z1986,Z1986⟩,Z2764,(R (R Z3962 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R (R Z5409 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1992,Z6887,Z1992,Z1992⟩,Z2773⟩,⟨⟨(R u65 Z226 65),(R Z4908 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1165 23),Z5648,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2194,Z7167,Z2194,Z2194⟩,Z2964⟩,⟨⟨Z471,(R (R (R Z5070 u60 60) u78 78) u124 124),Z471,Z471⟩,⟨Z1401,(R (R Z5844 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2325 109),(R (R Z7600 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5201,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1793 43),(R (R Z6366 u30 30) u94 94),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2551 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4356,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,Z5458,Z1042,Z1042⟩,⟨Z2047,(R (R Z6950 u30 30) u94 94),Z2047,Z2047⟩,(R u23 Z2796 23)⟩,⟨⟨Z292,Z4940,Z292,Z292⟩,⟨Z1254,Z5696,Z1254,Z1254⟩,⟨(R u43 Z2221 43),(R (R Z7239 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2997⟩,⟨⟨(R Z508 u78 78),(R Z5116 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1489 u30 30),(R (R Z5863 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2360 109),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5245,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,(R (R (R Z6536 u30 30) u92 92) u94 94),Z1862,Z1862⟩,(R u113 Z2613 113),Z3724⟩⟩,⟨⟨⟨Z113,(R (R Z4544 u60 60) u124 124),Z113,Z113⟩,⟨Z1101,(R (R Z5500 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u8 Z2065 8),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2841⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4999 u60 60) u124 124),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1305,(R (R Z5744 u60 60) u124 124),Z1305,Z1305⟩,⟨(R u107 Z2238 107),(R (R Z7435 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u107 Z554 107),(R Z5146 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1587 23),Z6032,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R (R Z7733 u30 30) u92 92) u94 94) u95 95),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3462⟩,⟨⟨Z924,Z5302,Z924,Z924⟩,⟨(R u45 Z1904 45),(R Z6612 u95 95),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2675 u124 124),Z3797⟩⟩,⟨⟨⟨Z175,(R (R Z4699 u60 60) u124 124),Z175,Z175⟩,⟨(R (R Z1147 u88 88) u94 94),Z5628,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2099 u72 72),(R (R (R Z7109 u30 30) u88 88) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u128 Z2874 128)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5044 u60 60) u124 124),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1342,(R (R Z5815 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u45 Z2299 45),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u80 Z609 80),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1755,(R Z6140 u95 95),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R Z984 u87 87),Z5358,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1968,(R Z6806 u88 88),Z1968,Z1968⟩,Z2734,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4148 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,(R (R Z5415 u60 60) u124 124),Z1006,Z1006⟩,⟨Z2017,Z6895,Z2017,Z2017⟩,Z2778⟩,⟨⟨(R u65 Z233 65),(R Z4916 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1171 23),Z5658,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2201,Z7216,Z2201,Z2201⟩,(R Z2970 u60 60)⟩,⟨⟨Z478,(R Z5076 u78 78),Z478,Z478⟩,⟨(R Z1410 u92 92),(R (R Z5850 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(R (R Z7633 u88 88) u92 92),Z2329,Z2329⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z724,Z5206,Z724,Z724⟩,⟨(R u107 Z1819 107),(R (R Z6416 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2555 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4360 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z5474,Z1076,Z1076⟩,⟨Z2051,(R Z6971 u88 88),Z2051,Z2051⟩,(R u23 Z2807 23)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4951,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1281,Z5701,Z1281,Z1281⟩,⟨(R u43 Z2225 43),(R (R Z7262 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u43 Z516 43),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1509,(R (R Z5869 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7663 u88 88) u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5255 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R (R (R Z6572 u30 30) u94 94) u95 95),Z1873,Z1873⟩,Z2626,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4636,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R (R Z5595 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u8 Z2069 8),(R (R Z7003 u30 30) u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2847⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5008,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1310,Z5749,Z1310,Z1310⟩,⟨Z2242,(R (R Z7454 u30 30) u94 94),Z2242,Z2242⟩,(R u109 Z3141 109)⟩,⟨⟨Z559,(R Z5163 u78 78),Z559,Z559⟩,⟨Z1591,(R (R Z6066 u30 30) u94 94),Z1591,Z1591⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3467⟩,⟨⟨Z931,(R (R Z5307 u60 60) u124 124),Z931,Z931⟩,⟨(R u109 Z1925 109),(R (R Z6722 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2680 u124 124),Z3823⟩⟩,⟨⟨⟨Z182,(R (R Z4712 u60 60) u124 124),Z182,Z182⟩,⟨(R u23 Z1152 23),Z5633,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7119 u30 30) u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z2889 u88 88)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5048 u60 60) u124 124),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5825 u60 60) u124 124),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z7537 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1771,(R (R Z6198 u30 30) u94 94),Z1771,Z1771⟩,⟨(R u113 Z2519 113),(R Z7808 u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3581⟩,⟨⟨Z989,Z5366,Z989,Z989⟩,⟨Z1976,(R (R Z6821 u88 88) u95 95),Z1976,Z1976⟩,Z2748,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z5439,Z1018,Z1018⟩,⟨Z2028,Z6906,Z2028,Z2028⟩,Z2782⟩,⟨⟨Z247,(R Z4920 u78 78),Z247,Z247⟩,⟨(R u23 Z1205 23),(R (R Z5677 u60 60) u124 124),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2205,(R Z7227 u88 88),Z2205,Z2205⟩,Z2989⟩,⟨⟨Z489,(R (R (R Z5085 u60 60) u78 78) u124 124),Z489,Z489⟩,⟨Z1416,(R (R Z5854 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u45 Z2333 45),(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3321⟩,⟨⟨(R Z749 u16 16),Z5215,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1833,(R (R Z6456 u88 88) u92 92),Z1833,Z1833⟩,Z2574,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4458 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1090 u87 87),Z5483,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2057,(R Z6975 u88 88),Z2057,Z2057⟩,Z2830⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z4962,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1287,Z5707,Z1287,Z1287⟩,⟨(R u107 Z2229 107),(R Z7401 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z525 43),(R Z5130 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5956,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7673 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3439⟩,⟨⟨Z894,Z5267,Z894,Z894⟩,⟨Z1884,(R (R Z6580 u30 30) u94 94),Z1884,Z1884⟩,Z2651,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5607,Z1128,Z1128⟩,⟨Z2080,(R (R Z7007 u30 30) u94 94),Z2080,Z2080⟩,Z2856⟩,⟨⟨(R u8 Z357 8),(R (R Z5026 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1317,Z5792,Z1317,Z1317⟩,⟨(R u43 Z2247 43),(R (R Z7459 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6092,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨Z936,Z5312,Z936,Z936⟩,⟨Z1943,(R Z6740 u95 95),Z1943,Z1943⟩,(R u113 Z2713 113),Z3842⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4724 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1156 23),Z5639,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7141 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z437 65),(R (R Z5054 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5832 u60 60) u124 124),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2313 109),(R Z7578 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z5188 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1777,(R Z6312 u92 92),Z1777,Z1777⟩,(R u49 Z2525 49),Z3591⟩,⟨⟨Z994,Z5372,Z994,Z994⟩,⟨Z1982,(R (R (R Z6848 u30 30) u94 94) u95 95),Z1982,Z1982⟩,Z2754,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4243 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5448,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2041,(R Z6934 u88 88),Z2041,Z2041⟩,Z2786⟩,⟨⟨(R u8 Z262 8),Z4931,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1213 8),Z5686,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2212 43),(R Z7233 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2993 u124 124)⟩,⟨⟨Z501,(R Z5098 u78 78),Z501,Z501⟩,⟨(R (R Z1435 u32 32) u60 60),Z5859,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2338 45),(R (R (R (R Z7652 u30 30) u88 88) u94 94) u95 95),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨(R u80 Z810 80),Z5236,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1853,(R Z6466 u88 88),Z1853,Z1853⟩,(R u113 Z2602 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4504 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z5494,Z1095,Z1095⟩,⟨Z2061,(R Z6980 u88 88),Z2061,Z2061⟩,(R Z2837 u87 87)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4989,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1299,Z5731,Z1299,Z1299⟩,⟨(R u107 Z2234 107),(R (R Z7424 u88 88) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3105⟩,⟨⟨(R u107 Z545 107),(R Z5136 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u23 Z1583 23),(R (R Z5994 u30 30) u94 94),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨Z2435,(R Z7693 u92 92),Z2435,Z2435⟩,Z3455⟩,⟨⟨Z920,Z5296,Z920,Z920⟩,⟨Z1888,(R (R Z6590 u30 30) u94 94),Z1888,Z1888⟩,Z2666,Z3765⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4684 u60 60) u124 124),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5622 u60 60) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2089,(R Z7085 u92 92),Z2089,Z2089⟩,(R Z2866 u64 64)⟩,⟨⟨(R u8 Z365 8),(R (R Z5039 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1327,Z5807,Z1327,Z1327⟩,⟨(R u107 Z2270 107),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 Z592 80),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1731,(R Z6122 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3553⟩,⟨⟨Z971,Z5350,Z971,Z971⟩,⟨Z1964,(R Z6794 u88 88),Z1964,Z1964⟩,(R u113 Z2720 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4728 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1160 23),Z5643,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2176,Z7156,Z2176,Z2176⟩,Z2946⟩,⟨⟨Z455,(R Z5060 u78 78),Z455,Z455⟩,⟨Z1365,Z5838,Z1365,Z1365⟩,⟨(R u109 Z2320 109),(R Z7595 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u109 Z664 109),(R Z5192 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1781,Z6332,Z1781,Z1781⟩,(R u49 Z2529 49),Z3632⟩,⟨⟨Z998,Z5401,Z998,Z998⟩,⟨Z1988,(R (R Z6852 u30 30) u94 94),Z1988,Z1988⟩,Z2768,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,Z5410,Z1003,Z1003⟩,⟨Z1993,(R Z6889 u88 88),Z1993,Z1993⟩,Z2774⟩,⟨⟨(R u65 Z227 65),(R Z4909 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1166 23),(R (R Z5650 u60 60) u124 124),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2197,Z7170,Z2197,Z2197⟩,Z2965⟩,⟨⟨Z472,(R Z5071 u78 78),Z472,Z472⟩,⟨(R (R Z1407 u92 92) u95 95),Z5846,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 Z2326 109),(R (R Z7601 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5203,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1802 43),(R (R Z6368 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2552 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4357 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1044 23),(R (R Z5461 u60 60) u124 124),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z2048,Z6956,Z2048,Z2048⟩,(R u23 Z2797 23)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4947,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1255,Z5697,Z1255,Z1255⟩,⟨(R u43 Z2222 43),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z510 u78 78),(R Z5119 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1490 u30 30),Z5864,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2361 109),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3401⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R (R Z6540 u92 92) u95 95),Z1867,Z1867⟩,(R u113 Z2614 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4548,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,(R (R Z5503 u60 60) u124 124),Z1102,Z1102⟩,⟨Z2066,(R Z6999 u92 92),Z2066,Z2066⟩,Z2843⟩,⟨⟨(R Z348 u72 72),Z5000,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1306,Z5745,Z1306,Z1306⟩,⟨(R u107 Z2239 107),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z556 107),(R Z5147 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,Z6034,Z1588,Z1588⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7736 u30 30) u92 92) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3463⟩,⟨⟨Z926,(R (R Z5304 u60 60) u124 124),Z926,Z926⟩,⟨Z1913,(R Z6620 u95 95),Z1913,Z1913⟩,(R Z2676 u124 124),Z3800⟩⟩,⟨⟨⟨Z176,(R (R Z4700 u60 60) u124 124),Z176,Z176⟩,⟨(R u23 Z1149 23),(R (R Z5629 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2100 u72 72),(R (R Z7110 u88 88) u95 95),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u128 Z2877 128)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5045,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1343,Z5818,Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R Z7526 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z615 u92 92),(R Z5181 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1756,Z6148,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨(R Z985 u87 87),(R (R Z5360 u60 60) u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1969,(R Z6810 u95 95),Z1969,Z1969⟩,Z2736,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4160 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1007,(R (R Z5416 u60 60) u124 124),Z1007,Z1007⟩,⟨Z2018,Z6898,Z2018,Z2018⟩,Z2779⟩,⟨⟨(R u65 Z237 65),(R Z4917 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1173 23),(R (R Z5660 u60 60) u124 124),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2202,(R Z7217 u92 92),Z2202,Z2202⟩,Z2978⟩,⟨⟨Z480,(R Z5081 u78 78),Z480,Z480⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5851 u60 60) u124 124),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u45 Z2330 45),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R Z746 u16 16),Z5207,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1827 107),(R Z6420 u95 95),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2556 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4364,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,Z5476,Z1077,Z1077⟩,⟨(R u8 Z2053 8),(R (R Z6972 u88 88) u92 92),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2816⟩,⟨⟨(R Z298 u78 78),Z4953,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1283,(R (R Z5702 u60 60) u124 124),Z1283,Z1283⟩,⟨(R u107 Z2226 107),(R (R Z7263 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z519 43),(R Z5125 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1510,(R (R Z5870 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7664 u88 88) u95 95),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5263,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,(R (R Z6573 u30 30) u94 94),Z1875,Z1875⟩,Z2628,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4637 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z5604,Z1111,Z1111⟩,⟨Z2076,(R (R Z7004 u30 30) u94 94),Z2076,Z2076⟩,Z2850⟩,⟨⟨(R Z352 u87 87),(R (R Z5009 u60 60) u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1311,(R (R Z5750 u60 60) u124 124),Z1311,Z1311⟩,⟨(R u43 Z2243 43),(R (R Z7455 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z565,(R Z5164 u78 78),Z565,Z565⟩,⟨(R u23 Z1592 23),(R (R Z6068 u30 30) u94 94),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2496 49),(R (R (R Z7770 u30 30) u94 94) u95 95),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3489⟩,⟨⟨Z932,Z5309,Z932,Z932⟩,⟨(R u109 Z1930 109),Z6735,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2688 49),Z3826⟩⟩,⟨⟨⟨Z183,Z4716,Z183,Z183⟩,⟨(R u23 Z1153 23),(R (R Z5635 u60 60) u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7137 u30 30) u94 94) u95 95),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z414 1),(R (R Z5051 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5828,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2310 45),Z7561,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u45 Z627 45),(R Z5185 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1772,(R (R Z6200 u30 30) u94 94),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R Z7809 u95 95),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3582⟩,⟨⟨Z990,Z5368,Z990,Z990⟩,⟨Z1979,(R Z6824 u88 88),Z1979,Z1979⟩,Z2749,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4184 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z5440 u60 60) u124 124),Z1019,Z1019⟩,⟨Z2032,(R Z6907 u92 92),Z2032,Z2032⟩,Z2783⟩,⟨⟨(R u8 Z249 8),Z4921,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5682,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2206,(R (R Z7228 u88 88) u92 92),Z2206,Z2206⟩,Z2990⟩,⟨⟨Z495,(R Z5087 u78 78),Z495,Z495⟩,⟨Z1421,Z5855,Z1421,Z1421⟩,⟨(R u45 Z2335 45),(R (R (R Z7644 u88 88) u92 92) u95 95),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3325⟩,⟨⟨(R u80 Z752 80),Z5217,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1837,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1837,Z1837⟩,Z2575,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4459 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1091 u87 87),(R (R Z5485 u60 60) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u8 Z2058 8),(R Z6976 u88 88),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2834⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R (R Z4963 u60 60) u124 124),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1292,(R (R Z5722 u60 60) u124 124),Z1292,Z1292⟩,⟨(R u107 Z2230 107),(R (R Z7402 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z530 43),(R Z5132 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5972,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7680 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3451⟩,⟨⟨Z905,(R (R Z5282 u60 60) u124 124),Z905,Z905⟩,⟨Z1885,(R (R Z6584 u30 30) u94 94),Z1885,Z1885⟩,Z2660,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4664 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,Z5619,Z1131,Z1131⟩,⟨Z2081,Z7018,Z2081,Z2081⟩,Z2859⟩,⟨⟨(R u8 Z359 8),Z5032,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1321,(R (R Z5799 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u43 Z2249 43),(R Z7465 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z588 u16 16),(R Z5170 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6094,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩,⟨⟨(R u23 Z941 23),(R (R Z5324 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1950,(R (R Z6755 u30 30) u94 94),Z1950,Z1950⟩,(R u113 Z2714 113),Z3854⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4725 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1157 23),(R (R Z5640 u60 60) u124 124),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7142 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z5055 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5835 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R (R Z7579 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z659 109),(R Z5189 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1778,(R (R Z6314 u30 30) u94 94),Z1778,Z1778⟩,(R u49 Z2526 49),Z3595⟩,⟨⟨Z995,(R (R Z5387 u60 60) u124 124),Z995,Z995⟩,⟨Z1983,(R (R Z6849 u30 30) u94 94),Z1983,Z1983⟩,Z2757,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4244 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),(R (R Z5451 u60 60) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2043,(R (R Z6937 u30 30) u94 94),Z2043,Z2043⟩,Z2787⟩,⟨⟨(R u8 Z263 8),Z4933,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1214,(R (R Z5690 u60 60) u124 124),Z1214,Z1214⟩,⟨(R u43 Z2213 43),(R Z7234 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2994 u124 124)⟩,⟨⟨Z505,(R (R (R Z5099 u60 60) u78 78) u124 124),Z505,Z505⟩,⟨Z1466,(R (R Z5860 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u45 Z2339 45),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3340⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z5241,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1856,(R Z6476 u88 88),Z1856,Z1856⟩,(R u113 Z2603 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1096,(R (R Z5496 u60 60) u124 124),Z1096,Z1096⟩,⟨(R u8 Z2062 8),(R Z6982 u92 92),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u23 Z320 23),Z4991,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1301,(R (R Z5735 u60 60) u124 124),Z1301,Z1301⟩,⟨(R u107 Z2235 107),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z547 107),(R Z5137 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1584,(R (R Z5996 u30 30) u94 94),Z1584,Z1584⟩,⟨(R Z2456 u64 64),(R (R Z7701 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3456⟩,⟨⟨Z921,Z5298,Z921,Z921⟩,⟨Z1889,(R (R Z6592 u30 30) u94 94),Z1889,Z1889⟩,Z2667,Z3767⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4688,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1144 u88 88),Z5623,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2092,(R (R Z7086 u30 30) u94 94),Z2092,Z2092⟩,Z2867⟩,⟨⟨(R u8 Z366 8),Z5040,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1328 u30 30),(R (R Z5808 u60 60) u124 124),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2272 107),(R (R Z7504 u88 88) u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u80 Z596 80),(R Z5176 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1742,(R Z6124 u88 88),Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3560⟩,⟨⟨Z972,Z5351,Z972,Z972⟩,⟨Z1965,(R Z6796 u92 92),Z1965,Z1965⟩,(R u113 Z2725 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4904 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1162 23),(R (R Z5644 u60 60) u124 124),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2177,Z7160,Z2177,Z2177⟩,Z2953⟩,⟨⟨Z459,(R Z5061 u78 78),Z459,Z459⟩,⟨Z1371,(R (R Z5840 u60 60) u124 124),Z1371,Z1371⟩,⟨(R u109 Z2321 109),(R (R (R Z7597 u30 30) u94 94) u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z665 u78 78),Z5195,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1782,Z6352,Z1782,Z1782⟩,(R u49 Z2530 49),Z3633⟩,⟨⟨Z999,(R (R Z5405 u60 60) u124 124),Z999,Z999⟩,⟨Z1989,(R Z6857 u95 95),Z1989,Z1989⟩,Z2769,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4140 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z5411,Z1004,Z1004⟩,⟨Z1994,(R (R Z6892 u30 30) u94 94),Z1994,Z1994⟩,Z2776⟩,⟨⟨(R u65 Z231 65),(R Z4912 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1167 23),(R (R Z5651 u60 60) u124 124),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2199,(R (R Z7193 u30 30) u94 94),Z2199,Z2199⟩,Z2966⟩,⟨⟨Z475,(R Z5072 u78 78),Z475,Z475⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5847 u60 60) u124 124),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2327 109),(R (R Z7602 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z696 u30 30),Z5204,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1815 107),(R Z6372 u95 95),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2553 113),Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4358 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1057 23),Z5463,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z2049,(R Z6959 u88 88),Z2049,Z2049⟩,(R u23 Z2802 23)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4949 u60 60) u124 124),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1275,(R (R Z5699 u60 60) u124 124),Z1275,Z1275⟩,⟨(R u43 Z2223 43),(R (R Z7259 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2999⟩,⟨⟨(R Z511 u78 78),(R Z5122 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1491 u30 30),(R (R Z5866 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2363 109),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5252,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1869,(R Z6552 u92 92),Z1869,Z1869⟩,(R u113 Z2616 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4612 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z5506 u60 60) u124 124),Z1105,Z1105⟩,⟨(R u8 Z2067 8),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2844⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5001,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1307,Z5746,Z1307,Z1307⟩,⟨(R u107 Z2240 107),(R Z7448 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z557 107),(R Z5160 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u23 Z1589 23),Z6048,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3464⟩,⟨⟨Z927,Z5305,Z927,Z927⟩,⟨(R u109 Z1918 109),Z6713,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2678 u124 124),Z3810⟩⟩,⟨⟨⟨Z177,Z4704,Z177,Z177⟩,⟨(R u23 Z1150 23),Z5631,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2101 u72 72),(R Z7112 u88 88),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u128 Z2880 128)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5046,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1353,Z5819,Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R (R (R Z7531 u30 30) u94 94) u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3186 128)⟩,⟨⟨Z618,(R Z5182 u78 78),Z618,Z618⟩,⟨Z1768,Z6160,Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩,⟨⟨Z986,Z5361,Z986,Z986⟩,⟨Z1972,(R (R Z6819 u88 88) u92 92),Z1972,Z1972⟩,Z2737,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4172 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z5417,Z1008,Z1008⟩,⟨Z2020,Z6899,Z2020,Z2020⟩,Z2780⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1202 23),Z5662,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2203,(R (R Z7218 u30 30) u94 94),Z2203,Z2203⟩,Z2979⟩,⟨⟨Z483,(R Z5083 u78 78),Z483,Z483⟩,⟨(R Z1412 u95 95),Z5852,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2331 45),(R Z7639 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z747 u16 16),Z5210,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1828 107),Z6440,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2557 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R Z5478 u60 60) u124 124),Z1088,Z1088⟩,⟨Z2054,(R (R (R Z6973 u30 30) u88 88) u94 94),Z2054,Z2054⟩,Z2819⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4960,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1284,(R (R Z5705 u60 60) u124 124),Z1284,Z1284⟩,⟨(R u107 Z2227 107),(R Z7270 u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z521 43),(R Z5126 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5871,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7665 u88 88) u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5265 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R (R Z6574 u30 30) u94 94),Z1876,Z1876⟩,Z2647,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4639 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R (R Z5605 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2077,(R (R Z7005 u30 30) u94 94),Z2077,Z2077⟩,Z2852⟩,⟨⟨(R u8 Z354 8),Z5010,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1315,(R (R Z5751 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u43 Z2244 43),(R (R Z7456 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z579,(R Z5167 u78 78),Z579,Z579⟩,⟨Z1678,(R Z6072 u95 95),Z1678,Z1678⟩,⟨(R u49 Z2505 49),(R (R (R Z7772 u30 30) u94 94) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨Z933,(R (R Z5310 u60 60) u124 124),Z933,Z933⟩,⟨(R u109 Z1931 109),(R Z6736 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2708 113),Z3829⟩⟩,⟨⟨⟨Z187,(R (R Z4721 u60 60) u124 124),Z187,Z187⟩,⟨(R u23 Z1154 23),Z5636,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7138 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z429,Z5052,Z429,Z429⟩,⟨(R Z1357 u92 92),(R (R Z5829 u60 60) u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2311 45),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u45 Z628 45),(R Z5186 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1774,Z6296,Z1774,Z1774⟩,⟨(R u49 Z2523 49),(R Z7812 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3585⟩,⟨⟨Z991,Z5369,Z991,Z991⟩,⟨Z1980,(R (R (R Z6839 u30 30) u92 92) u94 94),Z1980,Z1980⟩,Z2750,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4188 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z5442,Z1025,Z1025⟩,⟨Z2035,(R (R Z6908 u30 30) u94 94),Z2035,Z2035⟩,Z2784⟩,⟨⟨(R u8 Z258 8),Z4925,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u23 Z1208 23),(R (R Z5684 u60 60) u124 124),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2210 43),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2991⟩,⟨⟨Z499,(R Z5089 u78 78),Z499,Z499⟩,⟨Z1427,Z5856,Z1427,Z1427⟩,⟨(R u45 Z2336 45),(R (R Z7647 u88 88) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3326⟩,⟨⟨(R Z776 u95 95),(R (R Z5219 u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1849,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1849,Z1849⟩,(R u49 Z2576 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4460 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1093,Z5488,Z1093,Z1093⟩,⟨(R u8 Z2059 8),(R Z6978 u88 88),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2835 u87 87)⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4982,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1293,Z5723,Z1293,Z1293⟩,⟨(R u107 Z2232 107),Z7406,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z531 43),(R Z5133 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1517 u94 94),(R Z5984 u88 88),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7682 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3452⟩,⟨⟨Z906,(R (R Z5289 u60 60) u124 124),Z906,Z906⟩,⟨Z1886,(R (R Z6586 u30 30) u94 94),Z1886,Z1886⟩,Z2661,Z3763⟩⟩,⟨⟨⟨Z141,Z4677,Z141,Z141⟩,⟨Z1140,Z5620,Z1140,Z1140⟩,⟨Z2086,Z7023,Z2086,Z2086⟩,(R Z2864 u64 64)⟩,⟨⟨(R u8 Z360 8),(R (R Z5033 u60 60) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1322,Z5802,Z1322,Z1322⟩,⟨(R u43 Z2251 43),(R (R Z7492 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3153⟩,⟨⟨(R Z590 u16 16),(R Z5171 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6116,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3521⟩,⟨⟨Z960,Z5340,Z960,Z960⟩,⟨Z1955,(R Z6781 u88 88),Z1955,Z1955⟩,(R u113 Z2718 113),Z3861⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4726 u60 60) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1158 23),Z5641,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2155,(R (R Z7143 u30 30) u94 94),Z2155,Z2155⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z446 65),(R Z5057 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R (R Z5836 u60 60) u124 124),Z1361,Z1361⟩,⟨(R u109 Z2316 109),Z7586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1779,(R (R Z6316 u30 30) u94 94),Z1779,Z1779⟩,(R u49 Z2527 49),Z3613⟩,⟨⟨Z996,(R (R Z5394 u60 60) u124 124),Z996,Z996⟩,⟨Z1985,(R (R Z6850 u30 30) u94 94),Z1985,Z1985⟩,Z2763,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4324,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5453,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2044,(R Z6947 u88 88),Z2044,Z2044⟩,Z2789⟩,⟨⟨Z267,(R (R Z4934 u60 60) u124 124),Z267,Z267⟩,⟨(R u8 Z1217 8),Z5692,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2214 43),(R Z7235 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z506 u78 78),(R Z5101 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1487 u30 30),(R (R Z5861 u60 60) u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2356 109),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3392⟩,⟨⟨(R u96 (R u80 Z822 80) 96),Z5242,(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z1859,(R Z6484 u88 88),Z1859,Z1859⟩,(R u113 Z2604 113),Z3715⟩⟩,⟨⟨⟨Z87,(R (R Z4541 u60 60) u124 124),Z87,Z87⟩,⟨Z1098,Z5497,Z1098,Z1098⟩,⟨Z2063,(R (R Z6983 u30 30) u94 94),Z2063,Z2063⟩,(R Z2839 u87 87)⟩,⟨⟨Z341,Z4996,Z341,Z341⟩,⟨Z1302,Z5736,Z1302,Z1302⟩,⟨(R u107 Z2236 107),(R Z7429 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z548 107),(R Z5144 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1585,(R Z6000 u95 95),Z1585,Z1585⟩,⟨(R Z2457 u16 16),(R (R Z7702 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3458⟩,⟨⟨Z922,(R (R Z5300 u60 60) u124 124),Z922,Z922⟩,⟨Z1890,(R (R Z6594 u30 30) u94 94),Z1890,Z1890⟩,Z2670,Z3773⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4697 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5624,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2096,Z7091,Z2096,Z2096⟩,(R u128 Z2868 128)⟩,⟨⟨(R u8 Z369 8),Z5042,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1330 u30 30),(R (R Z5811 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2273 107),(R Z7507 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u80 Z602 80),(R Z5177 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1749,(R (R Z6134 u30 30) u94 94),Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨Z982,Z5356,Z982,Z982⟩,⟨Z1966,(R (R Z6797 u30 30) u94 94),Z1966,Z1966⟩,(R u113 Z2726 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4905 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1163 23),Z5645,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2178,Z7161,Z2178,Z2178⟩,Z2956⟩,⟨⟨Z460,(R Z5066 u78 78),Z460,Z460⟩,⟨Z1385,Z5842,Z1385,Z1385⟩,⟨(R u109 Z2323 109),(R (R Z7598 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3263 u95 95)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5196,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1784,(R Z6356 u88 88),Z1784,Z1784⟩,(R u113 Z2549 113),Z3635⟩,⟨⟨Z1000,Z5406,Z1000,Z1000⟩,⟨Z1990,Z6869,Z1990,Z1990⟩,Z2770,(R (R Z4110 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28759 ok28759)
