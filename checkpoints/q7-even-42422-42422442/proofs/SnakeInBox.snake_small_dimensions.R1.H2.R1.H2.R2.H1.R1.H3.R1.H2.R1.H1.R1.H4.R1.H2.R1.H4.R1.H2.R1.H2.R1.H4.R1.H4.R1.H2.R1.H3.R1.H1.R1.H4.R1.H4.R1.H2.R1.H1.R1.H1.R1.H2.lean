import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791194952532022) (lf 57349) (lf 57349)) (node (lf 16308953267) (lf 113263388508236) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 8707610877302113878028) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 104457765879850) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13758472325) (lf 8264961087021922041886) (lf 13758472325) (lf 13758472325)) (node (lf 173727132655674) (lf 1062972117136277518) (lf 173727132655674) (lf 173727132655674)) (node (lf 761883) (lf 7010510423617259749390) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 140749836877880) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269907) (lf 1117002666804314152) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 140752455073840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 114359947362346) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 31339370061861) (lf 7600977394952135344186) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344237589254090412032012) (lf 8707601867903835865096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 8707655926492527198244) (lf 1925227) (lf 1925227)) (lf 3260771))) (node (node (node (lf 1089541) (lf 12482797626) (lf 1089541) (lf 1089541)) (node (lf 34638441930791) (lf 9150666037728258162766) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 8560081960708442816524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306159701) (lf 1071986461069115434) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5436219407) (lf 8855301933377975222302) (lf 5436219407) (lf 5436219407)) (node (lf 140200686117047) (lf 1004399484933111844) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728667) (lf 8707800029585975410702) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 1071964470836232252) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777399830) (lf 15033172008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 129757338239036) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 101165807665208) (lf 6778560549) (lf 6778560549)) (lf 3195187)) (node (node (lf 2885984269) (lf 9372026955618059157562) (lf 2885984269) (lf 2885984269)) (node (lf 8117504253868195217548) (lf 6789194527430081380360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957302051020) (lf 8707745998485074772004) (lf 131957302051020) (lf 131957302051020)) (lf 3441009))) (node (node (node (lf 1006706695) (lf 1144024269602144328) (lf 1006706695) (lf 1006706695)) (node (lf 9076653868811560468630) (lf 1004393985495842824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 1062926485121630220) (lf 1777863) (lf 1777863)) (node (lf 17114800375) (lf 1098975073886765104) (lf 17114800375) (lf 17114800375))) (node (node (lf 1243039678052057092) (lf 9150593953745941037086) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356260921) (lf 116010288283690) (lf 35738356260921) (lf 35738356260921)) (node (lf 778319) (lf 101159096746004) (lf 778319) (lf 778319)) (node (lf 9482770504547611443392) (lf 140753863868476) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 15101075617) (lf 9150449851752004452406) (lf 15101075617) (lf 15101075617)) (node (lf 99135754491495030974873608) (lf 1099008065611399276) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 6912794663) (lf 1071961175657136190) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 12819243175) (lf 8265069192104676802624) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125297806) (lf 1098953083654209544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 828753594928267302) (lf 16175194319) (lf 16175194319)) (lf 3506553))) (node (node (node (lf 13490004103) (lf 1144050657881211000) (lf 13490004103) (lf 13490004103)) (node (lf 2039993) (lf 122604942082060) (lf 2039993) (lf 2039993)) (node (lf 6510288969) (lf 1153051256375050252) (lf 6510288969) (lf 6510288969)) (node (lf 136905775456441) (lf 1153049059767681072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458903) (lf 1008908577555300392) (lf 12416458903) (lf 12416458903)) (node (lf 141300197630113) (lf 130856849883178) (lf 141300197630113) (lf 141300197630113)) (node (lf 8302034753247350751392) (lf 828752502127525924) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293455) (lf 1153052362329145452) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120682653817520134) (lf 9372062982216054931510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 639585917903945736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 8781397866791225835556) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375445)) (node (node (lf 4362477609) (lf 7600977402648716738632) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192781) (lf 828739301008375820) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 96761050169386) (lf 62129454063665) (lf 62129454063665)) (lf 900827138461597726)))) (node (node (node (node (lf 1204357) (lf 1008913531129298998) (lf 1204357) (lf 1204357)) (node (lf 8929061901273685835922) (lf 8855446073854818779212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898670280) (lf 76969840820236) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 129749620326442) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961593097067773902854) (lf 7084387480700872769566) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 69823350956091) (lf 17181597716) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 1062927584633110542) (lf 1007643) (lf 1007643)) (node (lf 14093884496544902398014) (lf 8707800052675719594040) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579275) (lf 1080976068271767592) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 950363987328352312) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 17181179946) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 57728185999397) (lf 8265069188806141919290) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082829) (lf 6494001586253917896712) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 8707691955289546227748) (lf 16040960235) (lf 16040960235)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 954870336271843392) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407757334) (lf 123159530176596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 1153018271025725452) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114419) (lf 801737494722134064) (lf 16712114419) (lf 16712114419))) (node (node (lf 5436219401) (lf 7822320294045380313118) (lf 5436219401) (lf 5436219401)) (node (lf 12819325111) (lf 1004407181514620964) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956932425629850) (lf 96767761055764) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358969569) (lf 1071971067906097212) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88521357615247) (lf 7084387493895012302902) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503777927) (lf 17181696060) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1062950677867495480) (lf 15638241445) (lf 15638241445)) (lf 3506487)) (node (node (lf 7315218445) (lf 7600959383852160712768) (lf 7315218445) (lf 7315218445)) (node (lf 8707854109071898083468) (lf 8560081958509419560968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 8707908128071660404772) (lf 69826572574799) (lf 69826572574799)) (lf 3178869))) (node (node (node (lf 4765048839) (lf 13826023502) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136297) (lf 116007604027400) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023635) (lf 7231979437793722482700) (lf 2023635) (lf 2023635)) (node (lf 16577880247) (lf 1153025970023153712) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563207) (lf 131951999451166) (lf 2080563207) (lf 2080563207)) (node (lf 1441187619047702584) (lf 122607894986794) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827023) (lf 114354578489364) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 1153051259730493502) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 7822320307239519846454) (lf 352291) (lf 352291)) (node (lf 114912455614601) (lf 140753462091886) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 140750643003460) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 16040583345) (lf 8855392024062220468288) (lf 16040583345) (lf 16040583345)) (node (lf 44535523156041) (lf 8707745983091911983112) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 882796790993616934) (lf 17114718415) (lf 17114718415)) (lf 3416479))) (node (node (node (lf 2885787659) (lf 837756396002148382) (lf 2885787659) (lf 2885787659)) (node (lf 34638710399019) (lf 122604942229516) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 747685508603494414) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360888) (lf 936846584397135922) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14564139169) (lf 900825483422728232) (lf 14564139169) (lf 14564139169)) (node (lf 1153027620231053472) (lf 1004403883784994864) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 843877) (lf 1062939682751217700) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 15503515783) (lf 7822284280641524072506) (lf 15503515783) (lf 15503515783)) (node (lf 5302231115) (lf 87970057371656) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 90163980353572) (lf 136905372803303) (lf 136905372803303)) (lf 3473751)) (node (node (lf 925745) (lf 112163608428616) (lf 925745) (lf 925745)) (node (lf 6510223433) (lf 738678309214519308) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107241) (lf 1062946276330831914) (lf 132507192107241) (lf 132507192107241)) (lf 1080971123556745246)))) (node (node (node (node (lf 1204359) (lf 1144021519950659638) (lf 1204359) (lf 1204359)) (node (lf 16443187365) (lf 136353133035596) (lf 16443187365) (lf 16443187365)) (node (lf 1728707) (lf 1044912086343565324) (lf 1728707) (lf 1728707)) (node (lf 8255348851) (lf 1062953972912341034) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706439) (lf 8855274911780210950174) (lf 13892706439) (lf 13892706439)) (node (lf 34638576148511) (lf 116010289201200) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 8707691943194918322190) (lf 1810635) (lf 1810635)) (node (lf 141304358985967) (lf 1153051259327840312) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14832377997) (lf 1117005965339246632) (lf 14832377997) (lf 14832377997)) (node (lf 7822338331541218279556) (lf 140751649833016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 855780696961564720) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 57727649128457) (lf 8265096210403906191418) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 8560036922513145774088) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 936838887815741476) (lf 1941613) (lf 1941613)) (lf 3195245))) (node (node (node (lf 4630814725) (lf 1080971125838446656) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 7231952416195958210572) (lf 729111) (lf 729111)) (node (lf 16712114389) (lf 8560118009296671146032) (lf 16712114389) (lf 16712114389))) (node (node (lf 1225023082331226120) (lf 109961766567966) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 17114325179) (lf 140751649669156) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 90163980304404) (lf 6241820749) (lf 6241820749)) (node (lf 141304358772929) (lf 1071984262045827132) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191210140627843072142) (lf 8264979114614571089974) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874311) (lf 140752455188542) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 114359947362364) (lf 16443547845) (lf 16443547845)) (lf 3244349)) (node (node (lf 4094042125) (lf 109964048269376) (lf 4094042125) (lf 4094042125)) (node (lf 100949364644900102929465414) (lf 828737102253850632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 1153052357497307172) (lf 140203907735787) (lf 140203907735787)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (node (lf 12953526455) (lf 936823495659749384) (lf 12953526455) (lf 12953526455)) (node (lf 1826967) (lf 8707745985290935238668) (lf 1826967) (lf 1826967)) (node (lf 9372063017957968363702) (lf 1153029268558086192) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237127) (lf 900819985864507432) (lf 1237127) (lf 1237127)) (node (lf 106115691389105) (lf 122608297689130) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 17180360724) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 1153051260133146692) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 112162400469046) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 6493884492663606050824) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1062977066146562152) (lf 1908841) (lf 1908841)) (lf 3424585)) (node (node (lf 16040583311) (lf 8855446067257749012544) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 9002947931467330224136) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 1071947978161750054) (lf 62129856946257) (lf 62129856946257)) (lf 3441023))) (node (node (node (lf 13624254603) (lf 954849988058611742) (lf 13624254603) (lf 13624254603)) (node (lf 105015911276699) (lf 122606285078542) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 1044923084010487822) (lf 16711950553) (lf 16711950553)) (node (lf 9445854496202495295672) (lf 8707800049377184710706) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118759605141654) (lf 1080969471201902632) (lf 118759605141654) (lf 118759605141654)) (node (lf 581699) (lf 950367285326413872) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1044926383753330726) (lf 1925349) (lf 1925349)) (lf 3227925)) (node (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 1044923083607834632) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 1062939679261016100) (lf 136904835899593) (lf 136904835899593)) (lf 3375457)) (node (node (lf 7583834161) (lf 116561655005256) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573325) (lf 936836692819181580) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074417) (lf 1062947375842476074) (lf 132507192074417) (lf 132507192074417)) (lf 1144021518340046878)))) (node (node (node (node (lf 1335435) (lf 954870335869190202) (lf 1335435) (lf 1335435)) (node (lf 134152768077988) (lf 116562057658446) (lf 134152768077988) (lf 134152768077988)) (node (lf 64327135043605) (lf 140746883940364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1062963868517138474) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288457229) (lf 7379562407478526738462) (lf 3288457229) (lf 3288457229)) (node (lf 12953575611) (lf 1004393987374891044) (lf 12953575611) (lf 12953575611)) (node (lf 2056415) (lf 1062927584633257998) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 140750239547452) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14765211788) (lf 1117009263874179112) (lf 14765211788) (lf 14765211788)) (node (lf 1630279) (lf 116012436029500) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1098975076840013872) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 4094042155) (lf 9150593969139103825978) (lf 4094042155) (lf 4094042155)) (node (lf 121509793800333) (lf 882780298319052808) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 1098968476816998436) (lf 132507057823949) (lf 132507057823949)) (lf 3244399))) (node (node (node (lf 11074117765) (lf 1144021520621748288) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925158) (lf 136355548954736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974871) (lf 855760899175579660) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 936845484885508144) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 8265069173412979130398) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833759) (lf 1004403883113906214) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 4026875924) (lf 14832804045) (lf 14832804045)) (node (lf 1157564758855909600) (lf 1099008059235991612) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 15100813471) (lf 9371783759039157452854) (lf 15100813471) (lf 15100813471)) (node (lf 57729259970569) (lf 140751650029648) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 17181179964) (lf 7449944167) (lf 7449944167)) (lf 3440961)) (node (node (lf 7315365925) (lf 8855355995265201438784) (lf 7315365925) (lf 7315365925)) (node (lf 114912858267791) (lf 882780298319200264) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 140748628770854) (lf 132507192058063) (lf 132507192058063)) (lf 3408249))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (node (lf 136902151184567) (lf 1004380791624548364) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002143725928598) (lf 1153035863212032012) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496543863466033208) (lf 9002947953457562779696) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671546503) (lf 12214255656) (lf 10671546503) (lf 10671546503)) (node (lf 141300197744801) (lf 127557509644330) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 140753326931988) (lf 123709622460577) (lf 123709622460577)) (node (lf 3449251) (lf 1153051260938453072) (lf 3449251) (lf 3449251))) (node (node (lf 125355399856260) (lf 123157516910646) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906121) (lf 8707493781512778776584) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 6494001601647080685604) (lf 62129453998121) (lf 62129453998121)) (lf 3408207)) (node (node (lf 130854635831438) (lf 131954281152576) (lf 130854635831438) (lf 130854635831438)) (node (lf 7583965263) (lf 639588116927201292) (lf 7583965263) (lf 7583965263)) (node (lf 62129856716849) (lf 8707800042780114944038) (lf 62129856716849) (lf 62129856716849)) (lf 89620801191966))) (node (node (node (lf 5167489035) (lf 10603528222) (lf 5167489035) (lf 5167489035)) (node (lf 1126004372998078618) (lf 1004399483456716814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2040025) (lf 738668407033200654) (lf 2040025) (lf 2040025)) (node (lf 17114816755) (lf 1044936275599523896) (lf 17114816755) (lf 17114816755))) (node (node (lf 1269787) (lf 918844280247222312) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1044957720908464176) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 101165807632426) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 57727649128487) (lf 8265042167208377647162) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 6493992579054663139336) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461640) (lf 7010555471708161441828) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490145)) (node (node (lf 11289920815357227327522) (lf 139651399532616) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353743) (lf 738667308729532428) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347177) (lf 1044936275599491114) (lf 141303419347177) (lf 141303419347177)) (lf 123156241842216))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307492667850806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550824083) (lf 9371873843126332932172) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 1153012773467504652) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057660081) (lf 107756703416362) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112159649513604) (lf 9150404802561591132190) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564735) (lf 14160314388) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 828740400520183822) (lf 680011) (lf 680011)) (node (lf 1144052310303654074) (lf 1153025970560024632) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1269899) (lf 13422362664) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 116010422599730) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 127554087092266) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 26940786647049) (lf 8265060181606887161914) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827885064449117683724) (lf 8781388844198808289288) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 8781442902787499622436) (lf 7449976939) (lf 7449976939)) (lf 3309923))) (node (node (node (lf 872488965) (lf 13087752250) (lf 872488965) (lf 872488965)) (node (lf 31339772698647) (lf 131955220676686) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679573217476) (lf 8707655913298387664908) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528306045013) (lf 1099008059235991594) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3288440841) (lf 9150449838557864919070) (lf 3288440841) (lf 3288440841)) (node (lf 12953575583) (lf 1004403882979688484) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 8707908115977032499214) (lf 2056395) (lf 2056395)) (node (lf 9445881518900173848766) (lf 140750642249788) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777399822) (lf 16107044904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 130856849883196) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 855785095008075832) (lf 15906709733) (lf 15906709733)) (lf 3277107)) (node (node (lf 7315218469) (lf 136351925076026) (lf 7315218469) (lf 7315218469)) (node (lf 8707800064226900869260) (lf 792708305234821128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307833233612) (lf 1153029267752779812) (lf 130307833233612) (lf 130307833233612)) (lf 3457393))) (node (node (node (lf 2617319431) (lf 13691543628) (lf 2617319431) (lf 2617319431)) (node (lf 1515577) (lf 116007603879944) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 1071933684510588940) (lf 2023641) (lf 2023641)) (node (lf 16712130791) (lf 140749300006960) (lf 16712130791) (lf 16712130791))) (node (node (lf 151738241949700) (lf 123155906297886) (lf 151738241949700) (lf 151738241949700)) (node (lf 35738356260913) (lf 122607358050346) (lf 35738356260913) (lf 35738356260913)) (node (lf 1040479) (lf 1062950674377408532) (lf 1040479) (lf 1040479)) (node (lf 1157561459784024256) (lf 8707746012778725933118) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15101075617) (lf 105565330604086) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877768) (lf 1099008066416705644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 140750240350270) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 11879637135) (lf 8855365002464456196160) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125265038) (lf 140746615652360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 7674674288259443916838) (lf 17114718443) (lf 17114718443)) (lf 3539321))) (node (node (node (lf 13490004101) (lf 17046986878) (lf 13490004101) (lf 13490004101)) (node (lf 16711688377) (lf 950356287794053132) (lf 16711688377) (lf 16711688377)) (node (lf 8120967257) (lf 1153052355886694412) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283625) (lf 8781713125362212110384) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416376969) (lf 1116994970222805032) (lf 12416376969) (lf 12416376969)) (node (lf 869299194036617376) (lf 134154579509290) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9445746397716005191840) (lf 90170691387428) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375377) (lf 1153055660864077932) (lf 3375377) (lf 3375377))) (node (node (lf 10847144912192639614982) (lf 139650191573046) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262142083443769480) (lf 74770817384456) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 1153012775078117412) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391829)) (node (node (lf 401449) (lf 7822338331533634011208) (lf 401449) (lf 401449)) (node (lf 6510223437) (lf 76969840640012) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488510795824) (lf 882802288551657514) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 954870333990141982)))) (node (node (node (node (lf 1335429) (lf 1116999922186387510) (lf 1335429) (lf 1335429)) (node (lf 12416606373) (lf 123158993305676) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898653896) (lf 855760899175432204) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419117745) (lf 130849266171946) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671480971) (lf 7600896314765679738910) (lf 10671480971) (lf 10671480971)) (node (lf 35738356211743) (lf 122606553661476) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 792711603769704462) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 8707908139066776682552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550660251) (lf 13690830888) (lf 12550660251) (lf 12550660251)) (node (lf 125908377247941) (lf 1004407182856798264) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 801737501433020464) (lf 1597603) (lf 1597603)) (lf 3309861)) (node (node (lf 57727112224777) (lf 8855364999165921312826) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 6789149491433807593480) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 1153022670682914852) (lf 16846266603) (lf 16846266603)) (lf 3260777))) (node (node (node (lf 1409392645) (lf 1008911880586788928) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091751) (lf 131955623329876) (lf 105015777091751) (lf 105015777091751)) (node (lf 729171) (lf 801717703512834060) (lf 729171) (lf 729171)) (node (lf 16443662549) (lf 7674647272159237783600) (lf 16443662549) (lf 16443662549))) (node (node (lf 1225005487863463944) (lf 8265042151815214858270) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 105015911309471) (lf 1044957720103157796) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 10737909780) (lf 1810525) (lf 1810525)) (node (lf 141304358969537) (lf 1098992666072973372) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 105014166282383) (lf 7527109351664846848054) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486430125394151096454) (lf 1044957721847988286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 140749837697080) (lf 16443613413) (lf 16443613413)) (lf 3227961)) (node (node (lf 4094042149) (lf 8265042170506912530496) (lf 4094042149) (lf 4094042149)) (node (lf 1695823) (lf 8707655911099364409352) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573222) (lf 1153049058962374692) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3195253))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9597689991) (lf 9597689991)) (node (lf 66524816023593) (lf 122604673794056) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 8707718963693170966540) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 7674728336952530599984) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 136350046027806) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047702576) (lf 14160461866) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2089183) (lf 127550328635412) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 1153052359242137662) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 109963377180726) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 140753864646772) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1044949473497514064) (lf 16577781927) (lf 16577781927)) (lf 3211591)) (node (node (lf 16040468623) (lf 9150539929242110165056) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412365) (lf 8560226073697495678984) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 936839987327369254) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359103))) (node (node (node (lf 2885804043) (lf 864777994169024542) (lf 2885804043) (lf 2885804043)) (node (lf 33539064487979) (lf 1004407179904008204) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 792721504877281294) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 1062947375842558002) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139145) (lf 918839882200645672) (lf 14564139145) (lf 14564139145)) (node (lf 9445602264933327044768) (lf 116010288382000) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 942183) (lf 140748495519780) (lf 942183) (lf 942183)) (lf 3522833)) (node (node (lf 1035927981061849222) (lf 8265006138411358617658) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 792721504474628104) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 855774093314965540) (lf 136904835915977) (lf 136904835915977)) (lf 3490135)) (node (node (lf 4362477609) (lf 113263120072776) (lf 4362477609) (lf 4362477609)) (node (lf 7583965257) (lf 87970325807116) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363565) (lf 1071953475719790634) (lf 141303419363565) (lf 141303419363565)) (lf 1116999920575774750)))) (node (node (node (node (lf 1335431) (lf 864793387331960867) (lf 1335431) (lf 1335431)) (node (lf 12349489316) (lf 139651667968076) (lf 12349489316) (lf 12349489316)) (node (lf 1990867) (lf 1062926485121482764) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 140750239547434) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892837519) (lf 9150422816960100646942) (lf 13892837519) (lf 13892837519)) (node (lf 69823216705591) (lf 14966587452) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 882783596854083598) (lf 2056413) (lf 2056413)) (node (lf 141304358985919) (lf 882809985133166652) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10738679948) (lf 13825065000) (lf 10738679948) (lf 10738679948)) (node (lf 8412634141899923931268) (lf 140752455139384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 882802294725836848) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 57728185999369) (lf 9150539925943575281722) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960662733) (lf 8707610875103090622472) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 1044925280483246116) (lf 7584194637) (lf 7584194637)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 12886237248) (lf 9463472261) (lf 9463472261)) (node (lf 105015642841255) (lf 136354475212896) (lf 105015642841255) (lf 105015642841255)) (node (lf 778263) (lf 7674674273965792755724) (lf 778263) (lf 778263)) (node (lf 16443547861) (lf 8707691961886615994416) (lf 16443547861) (lf 16443547861))) (node (node (lf 1225023082331209736) (lf 7600977379558972555294) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 140200551866527) (lf 140752454975524) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 140748494503956) (lf 15101305045) (lf 15101305045)) (node (lf 141303956250849) (lf 1099005860212703292) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 8191210140077751713934) (lf 8855274924974350483510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 1062965523690389572) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 127554087092284) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 7315365937) (lf 9371846814931498893376) (lf 7315365937) (lf 7315365937)) (node (lf 100948774286038799349235726) (lf 7674674271766769500168) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 1153055656032239652) (lf 132507192090831) (lf 132507192090831)) (lf 3342709))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (node (lf 1515703) (lf 1044957718224109576) (lf 1515703) (lf 1515703)) (node (lf 2023623) (lf 1153029266142167052) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 8560226095687728234544) (lf 2039929) (lf 2039929))) (node (node (lf 1499287) (lf 927841584031383592) (lf 1499287) (lf 1499287)) (node (lf 141300197744825) (lf 116011630624810) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 1062953972912341012) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3318163) (lf 8707908152260916215888) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 113261912113206) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 6789032397843495747592) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500754985) (lf 1099008062188847212) (lf 66527500754985) (lf 66527500754985)) (lf 3457353)) (node (node (lf 104465417158798) (lf 9150593972437638709312) (lf 104465417158798) (lf 104465417158798)) (node (lf 5436465225) (lf 1153035862943596552) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946225) (lf 1098969576328626214) (lf 62129856946225) (lf 62129856946225)) (lf 3473791))) (node (node (node (lf 10403045515) (lf 1008893184392364062) (lf 10403045515) (lf 10403045515)) (node (lf 138001528610995) (lf 1004392886386851854) (lf 138001528610995) (lf 138001528610995)) (node (lf 1843417) (lf 1062937482520002574) (lf 1843417) (lf 1843417)) (node (lf 2056315) (lf 1153049059901898802) (lf 2056315) (lf 2056315))) (node (node (lf 118759605059720) (lf 1116998268757737512) (lf 118759605059720) (lf 118759605059720)) (node (lf 1614019) (lf 950373882396278832) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1062940782262845478) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 57727112241189) (lf 9371810782835944980538) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 1062937482117349384) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 1071946878649974820) (lf 136905372803273) (lf 136905372803273)) (lf 3408225)) (node (node (lf 16174817457) (lf 123158724870216) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595533) (lf 1062937482385784844) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363537) (lf 101159096746026) (lf 141303419363537) (lf 141303419363537)) (lf 107214597963816)))) (node (node (node (node (lf 1597579) (lf 1008913531397734458) (lf 1597579) (lf 1597579)) (node (lf 16376021156) (lf 8855446074954330406990) (lf 16376021156) (lf 16376021156)) (node (lf 102762974726248130400632900) (lf 792710504258076684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 140751447654442) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435940877) (lf 7527136360068471586846) (lf 5435940877) (lf 5435940877)) (node (lf 106115691405471) (lf 116009482928164) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 1071934784022216718) (lf 1826971) (lf 1826971)) (node (lf 140204578824383) (lf 936856480001851452) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14765260940) (lf 14227767336) (lf 14765260940) (lf 14765260940)) (node (lf 5302198343) (lf 122609505796156) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 140749300826160) (lf 7315693605) (lf 7315693605)) (lf 3326251)) (node (node (lf 3288686605) (lf 123157785346106) (lf 3288686605) (lf 3288686605)) (node (lf 130305886822541) (lf 936823494652805128) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 140748494700580) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 1117002671837872200) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925142) (lf 139654083887216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038938879508502) (lf 882782497342455820) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 1044931877553012784) (lf 8121147447) (lf 8121147447))) (node (node (lf 945853788618670227) (lf 113260301500446) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 17114325151) (lf 122606687060006) (lf 17114325151) (lf 17114325151)) (node (lf 1810645) (lf 17180213268) (lf 1810645) (lf 1810645)) (node (lf 1157564758855909568) (lf 140753326932028) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 12953329823) (lf 7527136373262611120182) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 140752455336016) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 882809991307231294) (lf 7047274567) (lf 7047274567)) (lf 3506497)) (node (node (lf 7315169293) (lf 9150503900445091135552) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717199) (lf 936823494652952584) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 6789194543922755797030) (lf 16175194343) (lf 16175194343)) (lf 3424633))) (node (node (node (lf 1122313) (lf 1144046259834699888) (lf 1122313) (lf 1122313)) (node (lf 16711622839) (lf 122606285062156) (lf 16711622839) (lf 16711622839)) (node (lf 6510288981) (lf 8707908114877520871436) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543862660726840) (lf 1153035865627951152) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282224791) (lf 864793387331960872) (lf 12282224791) (lf 12282224791)) (node (lf 106115288670369) (lf 129756532932650) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441441) (lf 747687708834709540) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178761) (lf 8781713156148537688168) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 9371954895824997842998) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1152998479547695112) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 747687702123823140) (lf 66527500509225) (lf 66527500509225)) (lf 3440975)) (node (node (lf 1071961176731336846) (lf 136352327729216) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750395977) (lf 1152999579327774732) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 1153051258119880742) (lf 62129722695761) (lf 62129722695761)) (lf 819744752982736926))) (node (node (node (lf 5167489029) (lf 1144001175226744862) (lf 5167489029) (lf 5167489029)) (node (lf 137451705688218) (lf 1004403881503293454) (lf 137451705688218) (lf 137451705688218)) (node (lf 761939) (lf 738668408241160206) (lf 761939) (lf 761939)) (node (lf 17114816747) (lf 1062950674377441336) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080595987) (lf 927851479636181032) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 1062965522348212272) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 10737909802) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 31338833174537) (lf 9150485882748046737466) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 738665109706276872) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 7231916400593078714404) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795)) (node (node (lf 11289920815357025861650) (lf 8265069198701746569292) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556937) (lf 8707601870102859120652) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 1062950674377408554) (lf 132507057856721) (lf 132507057856721)) (lf 123158389325864))))) (node (node (node (node (node (lf 1106053) (lf 900827140072210486) (lf 1106053) (lf 1106053)) (node (lf 16308986035) (lf 9150539935839179931724) (lf 16308986035) (lf 16308986035)) (node (lf 1080978823360118984) (lf 792710503452721164) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419314385) (lf 114354578489386) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (node (lf 35738356244535) (lf 14160461844) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 78069352448014) (lf 1007691) (lf 1007691)) (node (lf 2089087) (lf 8707746009480191049784) (lf 2089087) (lf 2089087))) (node (node (lf 1532059) (lf 927853678659469352) (lf 1532059) (lf 1532059)) (node (lf 117111747322053) (lf 1062965522482430002) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 129753110380586) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 57727649128485) (lf 112162668904506) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 1153011673687425032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 1153018272636338212) (lf 7315742763) (lf 7315742763)) (lf 3178857))) (node (node (node (lf 1409359877) (lf 900827140743299136) (lf 1409359877) (lf 1409359877)) (node (lf 65424767508519) (lf 136353267253326) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716114) (lf 8781442889593360089100) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1675403390463279188) (lf 140753326932010) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5435924489) (lf 105563719991326) (lf 5435924489) (lf 5435924489)) (node (lf 17114341567) (lf 116009483075620) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 1153051256509267982) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 1044949469739221052) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777367054) (lf 16643981352) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503843527) (lf 134154579509308) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 882806692772347960) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 4093992973) (lf 9372062984415078187066) (lf 4093992973) (lf 4093992973)) (node (lf 8707854109071898132620) (lf 7231916385199915925512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957302001868) (lf 8707800041680603316260) (lf 131957302001868) (lf 131957302001868)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 13691805772) (lf 2617368583) (lf 2617368583)) (node (lf 35737953558569) (lf 1004399483054063624) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 1098955282677465100) (lf 1777815) (lf 1777815)) (node (lf 16712130743) (lf 7674701315354766327856) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 9371954882630858309662) (lf 1237015) (lf 1237015)) (node (lf 35738356228145) (lf 116010422517802) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 104457765879828) (lf 778271) (lf 778271)) (node (lf 3162371) (lf 8781587032269226901566) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 9371810780636921724982) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 140753327775852) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 936856485370658884) (lf 16577798375) (lf 16577798375)) (lf 3260741)) (node (node (lf 16040468647) (lf 113262583201856) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092016033906830) (lf 7674701293364533772296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 8560118003799113007142) (lf 16040943823) (lf 16040943823)) (lf 3187075))) (node (node (node (lf 109960357789828) (lf 17047249022) (lf 109960357789828) (lf 109960357789828)) (node (lf 1531963) (lf 1004399483322499084) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 828740400520003598) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283577) (lf 9003074054247129382960) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416458889) (lf 12482723880) (lf 12416458889) (lf 12416458889)) (node (lf 1153027620231119024) (lf 17181597738) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9445746397716005126304) (lf 936838893184614436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440913)) (node (node (lf 12282290311) (lf 7379562422871689527354) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443753096) (lf 936823494652624904) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 792723697592254500) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359063)) (node (node (lf 532529) (lf 8265060189303468556360) (lf 532529) (lf 532529)) (node (lf 7583965261) (lf 855760899175251980) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488242360368) (lf 936845484885409834) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1008895937332641822)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 16443187379) (lf 9371954907919625748556) (lf 16443187379) (lf 16443187379)) (node (lf 696403) (lf 882782497342308364) (lf 696403) (lf 696403)) (node (lf 9445818464107210014928) (lf 134148203708458) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892706443) (lf 7822257243650597011486) (lf 13892706443) (lf 13892706443)) (node (lf 69823350956087) (lf 14161281066) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827037) (lf 828740400788733966) (lf 1827037) (lf 1827037)) (node (lf 14093884494345342271550) (lf 8781713129760258621496) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550627475) (lf 1008919572671741992) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289221) (lf 1044957721445335096) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 828759099197292592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 31339370061833) (lf 113262180548666) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871693) (lf 747672308961034248) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 855774093315112996) (lf 15906726091) (lf 15906726091)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 1008913531800387648) (lf 2483200005) (lf 2483200005)) (node (lf 135802505339063) (lf 136353669906516) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 7674647252368028483596) (lf 729159) (lf 729159)) (node (lf 136905641205973) (lf 828759092486406192) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1225023080049508360) (lf 8855337962174994251806) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 140200551866551) (lf 1062965521542905892) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 104464342564884) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904033) (lf 140751447654460) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8191075032088930599054) (lf 7600896327959819272246) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 1062972120357503038) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 104464342564924) (lf 15906676933) (lf 15906676933)) (lf 3277113)) (node (node (lf 3288637453) (lf 8855337980866691924032) (lf 3288637453) (lf 3288637453)) (node (lf 61028331806735) (lf 1153018270757289992) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503521126143666995278) (lf 8781713118765142343716) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3228021))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (node (lf 1405189058732695606) (lf 936823494854443016) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827015) (lf 9002866868873060663308) (lf 1827015) (lf 1827015)) (node (lf 17114783927) (lf 8560172052492199690288) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237139) (lf 139648580960286) (lf 1237139) (lf 1237139)) (node (lf 1441187619047669808) (lf 14965768234) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 129749620326420) (lf 1826975) (lf 1826975)) (node (lf 3252619) (lf 1153035866970128452) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 7600977392753112088630) (lf 1351843) (lf 1351843)) (node (lf 119311039013061) (lf 140753864745076) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 1062963872007028816) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 12819161231) (lf 116561118134336) (lf 12819161231) (lf 12819161231)) (node (lf 5436465229) (lf 8707800026287440527368) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 1044926379994873894) (lf 1974385) (lf 1974385)) (lf 3383707))) (node (node (node (lf 9597722763) (lf 900806791724859422) (lf 9597722763) (lf 9597722763)) (node (lf 34638576115755) (lf 140752454778892) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 828750301896310798) (lf 1777877) (lf 1777877)) (node (lf 9187586568371679461560) (lf 140749434224690) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101165808402568) (lf 927847081589604392) (lf 101165808402568) (lf 101165808402568)) (node (lf 1153027619828400288) (lf 122607358148656) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 106994141370981130044981282) (lf 828753601639153702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 26940786663461) (lf 8855301948771138011194) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772262603) (lf 87970057519112) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 936838887815594020) (lf 136905372803301) (lf 136905372803301)) (lf 3391835)) (node (node (lf 62126769446953) (lf 8265096218100487585864) (lf 62126769446953) (lf 62126769446953)) (node (lf 7584096337) (lf 792721504743063564) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 1098975073886666794) (lf 132507192107185) (lf 132507192107185)) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 864793387533336634) (lf 1597575) (lf 1597575)) (node (lf 134152768077988) (lf 8265096221399022469198) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728659) (lf 1071933684510441484) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 1062957271447273514) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394254614662) (lf 102265185058846) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823216705567) (lf 129757338665068) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 936826793187835918) (lf 1810587) (lf 1810587)) (node (lf 141304358953199) (lf 1062953972912341052) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 120957017735308) (lf 1144027563506122792) (lf 120957017735308) (lf 120957017735308)) (node (lf 8412670170696942895236) (lf 122608297689148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1044931881311469616) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 10994736881380117200906) (lf 116560715481146) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510062301325) (lf 792708304429465608) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429734148749317144652) (lf 1062939679261163556) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162479))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (node (lf 135801968418983) (lf 9372063005305799114848) (lf 135801968418983) (lf 135801968418983)) (node (lf 974919) (lf 8707691942095406694412) (lf 974919) (lf 974919)) (node (lf 1117027414004498644) (lf 855780690384879664) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1204243) (lf 8265060166213724373022) (lf 1204243) (lf 1204243)) (node (lf 12819292319) (lf 116009617145894) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 91263491948564) (lf 15101305037) (lf 15101305037)) (node (lf 141303956250817) (lf 140753058463804) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1319071) (lf 9150422830154240180278) (lf 1319071) (lf 1319071)) (node (lf 44535120437257) (lf 1099000917779185732) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 129753110380604) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 7315267597) (lf 7600977398250670227520) (lf 7315267597) (lf 7315267597)) (node (lf 100949364644900102929465358) (lf 8560117987306438590472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 792724797103882278) (lf 16175194347) (lf 16175194347)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1144037463741677664) (lf 11208351879) (lf 11208351879)) (node (lf 16711622839) (lf 1062965519663857672) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 8560226075896518934540) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 8707800048277673082928) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546515) (lf 1008906378532012072) (lf 10671546515) (lf 10671546515)) (node (lf 106115691323553) (lf 116012436029482) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 140750642249748) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 8781695128555888640080) (lf 3326211) (lf 3326211))) (node (node (lf 10773348921001831055364) (lf 116560447045686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311039013001) (lf 630578718649188360) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 140753327358060) (lf 66528037642313) (lf 66528037642313)) (lf 3391821)) (node (node (lf 130854635831462) (lf 123158187999296) (lf 130854635831462) (lf 130854635831462)) (node (lf 62128917192783) (lf 1153051256106614792) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 140748628918310) (lf 62129856913489) (lf 62129856913489)) (lf 3506559))) (node (node (node (lf 909811796654784651) (lf 1080950779504033822) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 104466155454618) (lf 116008006533134) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711885001) (lf 1071944681774759950) (lf 16711885001) (lf 16711885001)) (node (lf 8523833451) (lf 882806686598266936) (lf 8523833451) (lf 8523833451))) (node (node (lf 972878685320429704) (lf 12885426216) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1630403) (lf 1004417077924724784) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 96767761055786) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 31339370061863) (lf 7527172404258653405242) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634004080183119200394) (lf 6125057697579801018376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 140748494553124) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440993)) (node (node (lf 16107700401) (lf 131954818023496) (lf 16107700401) (lf 16107700401)) (node (lf 123709085573321) (lf 738667307521572876) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363505) (lf 882806686598234154) (lf 141303419363505) (lf 141303419363505)) (lf 105564055535656)))) (node (node (node (node (lf 1597587) (lf 12482723875) (lf 1597587) (lf 1597587)) (node (lf 16376070308) (lf 9150593980134220103758) (lf 16376070308) (lf 16376070308)) (node (lf 102762089264516544363790356) (lf 7231916387398939181068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 1062977062656868394) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288457225) (lf 7600923336363444011038) (lf 3288457225) (lf 3288457225)) (node (lf 140200686117051) (lf 122606552694820) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728715) (lf 1098956382189092878) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106334) (lf 1044942872669356092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302559) (lf 1144030862041055272) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 127558314950716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 97867272781874) (lf 7852564549) (lf 7852564549)) (lf 3391789)) (node (node (lf 7315267627) (lf 9371954898024021098554) (lf 7315267627) (lf 7315267627)) (node (lf 130306960629901) (lf 1062924286098227208) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957302051044) (lf 8707718976887310499876) (lf 131957302051044) (lf 131957302051044)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 13423108168) (lf 13221798021) (lf 13221798021)) (node (lf 9076626847213796245654) (lf 139654620758136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 936825693676208140) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 1062946276330930224) (lf 8523800631) (lf 8523800631))) (node (node (lf 151734014066692) (lf 9150539910550412492830) (lf 151734014066692) (lf 151734014066692)) (node (lf 9371810785588751548574) (lf 1044957720237375526) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810637) (lf 96761050169364) (lf 1810637) (lf 1810637)) (node (lf 1157564758855778496) (lf 1099009158747635772) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1581217) (lf 7600923349557583544374) (lf 1581217) (lf 1581217)) (node (lf 99135754527527676485877828) (lf 1062977069569114216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1044939577892864062) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 7315365901) (lf 112163071557696) (lf 7315365901) (lf 7315365901)) (node (lf 8781650092566125297862) (lf 1044909887320457224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 792724797909237798) (lf 140203907735759) (lf 140203907735759)) (lf 3449251))) (node (node (node (lf 4899282953) (lf 16644333688) (lf 4899282953) (lf 4899282953)) (node (lf 1581241) (lf 1004392886252634124) (lf 1581241) (lf 1581241)) (node (lf 5973385289) (lf 1153049057351761932) (lf 5973385289) (lf 5973385289)) (node (lf 13872496542763149099064) (lf 8707908134668730171440) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12282159239) (lf 927843783054671912) (lf 12282159239) (lf 12282159239)) (node (lf 141300197695665) (lf 129757338239018) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 90170691239972) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211529) (lf 1153051262549065832) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912192706764834) (lf 131953610063926) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7969930299079227113608) (lf 720654014831771656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820872) (lf 8560036937906308562980) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457359)) (node (node (lf 130854635749518) (lf 9372062987713613070400) (lf 130854635749518) (lf 130854635749518)) (node (lf 62127843418185) (lf 76968632680460) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 1153055656166457382) (lf 62129722695729) (lf 62129722695729)) (lf 878301993499017246))) (node (node (node (lf 630797) (lf 6863008537417445982238) (lf 630797) (lf 630797)) (node (lf 137451504287898) (lf 122605076447246) (lf 137451504287898) (lf 137451504287898)) (node (lf 761931) (lf 8707601871202370748430) (lf 761931) (lf 761931)) (node (lf 17114816699) (lf 1071957873766400056) (lf 17114816699) (lf 17114816699))) (node (node (lf 3959676955) (lf 1008916274136809512) (lf 3959676955) (lf 3959676955)) (node (lf 46734412128261) (lf 1062972119417978928) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 104464342564906) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 57728185999399) (lf 109963645616186) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 7674584199774221926408) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117024664621465800) (lf 7674638258362913259556) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3539297)) (node (node (lf 12550856883) (lf 8855365009061525962828) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579145) (lf 1153011673955860492) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 1071957873766367274) (lf 132507057856689) (lf 132507057856689)) (lf 1597480))))) (node (node (node (node (node (lf 1138821) (lf 918841538581725238) (lf 1138821) (lf 1138821)) (node (lf 133602945163411) (lf 116561923440716) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080987069898670284) (lf 828739301008556044) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419314353) (lf 127550328635434) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5301854223) (lf 9371765731446508404766) (lf 5301854223) (lf 5301854223)) (node (lf 35738356244511) (lf 129756532932628) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 1044913185855193102) (lf 614427) (lf 614427)) (node (lf 14093884496544902529118) (lf 8560226100085774745656) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579283) (lf 1008918473160097832) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 122607895019576) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 134151156957226) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 31338833158153) (lf 7822347331036307374138) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114897932) (lf 747672307753074696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960491) (lf 828752495416639524) (lf 7449960491) (lf 7449960491)) (lf 3211625))) (node (node (node (lf 2483101701) (lf 918841539252813888) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407855638) (lf 139651802185806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109380) (lf 9002803818478277361676) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675405039932047444) (lf 140753863868458) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 5436219405) (lf 9371810767442782191646) (lf 5436219405) (lf 5436219405)) (node (lf 140200686117023) (lf 122606552842276) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056347) (lf 10737762324) (lf 2056347) (lf 2056347)) (node (lf 141304358969585) (lf 1062963868517138492) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 86441664369572064459407374) (lf 17046683688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893165191) (lf 17181597756) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1044936279357980728) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 7315365931) (lf 139650460008506) (lf 7315365931) (lf 7315365931)) (node (lf 8707854107422429315212) (lf 7674638242969750470664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1153035864822644772) (lf 1957999) (lf 1957999)) (lf 3506545))) (node (node (node (lf 4764852231) (lf 13825761358) (lf 4764852231) (lf 4764852231)) (node (lf 66524816023607) (lf 1004403881100640264) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728711) (lf 140746884087820) (lf 1728711) (lf 1728711)) (node (lf 17114783987) (lf 8707718983484380266544) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080563219) (lf 9150666011339979096094) (lf 2080563219) (lf 2080563219)) (node (lf 35738222010417) (lf 116010825220138) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843423) (lf 107756703416340) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 9003074061943710777406) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 7527172402059630149686) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 140753327874156) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1062957274937262148) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 12819243151) (lf 9371873836529263165504) (lf 12819243151) (lf 12819243151)) (node (lf 1712209) (lf 7674728314962298044424) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 8707691956389057855526) (lf 17114718439) (lf 17114718439)) (lf 3219847))) (node (node (node (lf 1138699) (lf 819741997224230942) (lf 1138699) (lf 1138699)) (node (lf 34638710399027) (lf 116007872462860) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 78069352267790) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812360920) (lf 1153051258790969392) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563942537) (lf 1144016568389681192) (lf 14563942537) (lf 14563942537)) (node (lf 1153027620231119008) (lf 17181696042) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397715736690848) (lf 1044925284241702948) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3457297)) (node (node (lf 15503646887) (lf 7600923351756606799930) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 738678308946083848) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 828752495148089380) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424599)) (node (node (lf 7583834161) (lf 8855355999663247949896) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192777) (lf 882782497342128140) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 1044931877552914474) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1008913529518686238)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 16443138213) (lf 131955086458956) (lf 16443138213) (lf 16443138213)) (node (lf 1745107) (lf 936825693676060684) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 17180360746) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671480967) (lf 8264979101420431556638) (lf 10671480967) (lf 10671480967)) (node (lf 69823350956063) (lf 14966587434) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 7010591488410552565774) (lf 1810643) (lf 1810643)) (node (lf 141304358985975) (lf 9003074058645175894072) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10805797005) (lf 1080977167783411752) (lf 10805797005) (lf 10805797005)) (node (lf 8412670172896167502018) (lf 1062972119954849848) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 96767761154096) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 57728186064937) (lf 9371873833230728282170) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306155323589) (lf 7674593206973476683784) (lf 130306155323589) (lf 130306155323589)) (node (lf 1126030764565946570) (lf 882795691481989156) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 1080969474624847936) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 139652204838996) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 828739301277106188) (lf 974937) (lf 974937)) (node (lf 16712114405) (lf 7674674293757002055728) (lf 16712114405) (lf 16712114405))) (node (node (lf 1225023082331226124) (lf 9150485867354883948574) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12819325087) (lf 1062972118612672548) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 129753110380564) (lf 6510321741) (lf 6510321741)) (node (lf 141304358904001) (lf 1062977062656868412) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8191210140627843104918) (lf 7822257256844736544822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 140751649882174) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 107762877497404) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 7315267621) (lf 9150485886046581620800) (lf 7315267621) (lf 7315267621)) (node (lf 61028197523471) (lf 7674647250169005228040) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538450182222) (lf 1153051257985663012) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (node (lf 1405189058262908968) (lf 950373879711924232) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 2023647) (lf 7674728317161321299980) (lf 2023647) (lf 2023647)) (node (lf 16577781943) (lf 8707746005082144538672) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302679) (lf 837769590141796392) (lf 1302679) (lf 1302679)) (node (lf 1441187618913452080) (lf 116011227922474) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843297) (lf 130849266171924) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 1153049061109858372) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 8265060179407863906358) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 630578717441228808) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 140751448309840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375433)) (node (node (lf 16040386703) (lf 9371900858127027437632) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 8781587002582412951560) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1062940778772791334) (lf 62129856946281) (lf 62129856946281)) (lf 3408255))) (node (node (node (lf 10403029131) (lf 927828389891735582) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 87970460360718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 882793497424855054) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302006923448) (lf 8707718984583891894322) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118757994446984) (lf 1008911876090232872) (lf 118757994446984) (lf 118757994446984)) (node (lf 565315) (lf 1004407182319927344) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 91270203015206) (lf 1892581) (lf 1892581)) (lf 3195157)) (node (node (lf 31338833174565) (lf 9150449853951027707962) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 936836692550746120) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1044925280483098660) (lf 132506789388489) (lf 132506789388489)) (lf 3318163)) (node (node (lf 7583703081) (lf 9150539933640156676168) (lf 7583703081) (lf 7583703081)) (node (lf 114912858317001) (lf 87970325954572) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363561) (lf 140749299908650) (lf 141303419363561) (lf 141303419363561)) (lf 13087522846)))) (node (node (node (node (lf 1204363) (lf 878307492936286266) (lf 1204363) (lf 1204363)) (node (lf 16376070322) (lf 9150539936938691559502) (lf 16376070322) (lf 16376070322)) (node (lf 1744981) (lf 1098955282677317644) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 140750642249770) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739465) (lf 9371783745845017919518) (lf 1006739465) (lf 1006739465)) (node (lf 69823216672799) (lf 17181696160) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 1044913185855340558) (lf 1827019) (lf 1827019)) (node (lf 141304358953151) (lf 1098982770468175932) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14765260954) (lf 1008922871206674472) (lf 14765260954) (lf 14765260954)) (node (lf 8412670172895966150788) (lf 116011630624828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 1062946279820984368) (lf 7047258149) (lf 7047258149)) (lf 3326247)) (node (node (lf 3288686629) (lf 9371900854828492554298) (lf 3288686629) (lf 3288686629)) (node (lf 130306155323533) (lf 74770817564680) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 1071946878650122276) (lf 132507057873101) (lf 132507057873101)) (lf 3211631))) (node (node (node (lf 13221568645) (lf 1144019869408149568) (lf 13221568645) (lf 13221568645)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 581655) (lf 9002839847275296391180) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 882802288551755824) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 112160789856286) (lf 3422724115) (lf 3422724115)) (node (lf 17114325175) (lf 1004399485067329574) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 96760244813844) (lf 1843421) (lf 1843421)) (node (lf 141303956119745) (lf 1071986461069115452) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 12953329823) (lf 102266795671606) (lf 12953329823) (lf 12953329823)) (node (lf 57730333745221) (lf 140751649931332) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 134151156957244) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408193)) (node (node (lf 4093943821) (lf 8265060184905422045248) (lf 4093943821) (lf 4093943821)) (node (lf 100949364644900102929432590) (lf 8707691939896383438856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 91263491981350) (lf 140203907735783) (lf 140203907735783)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 1117024662070427760) (lf 13355835527) (lf 13355835527)) (node (lf 12953526455) (lf 140752454746120) (lf 12953526455) (lf 12953526455)) (node (lf 2023575) (lf 8707800028486463782924) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 8781587024572645507120) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159251) (lf 1116992771199516712) (lf 12282159251) (lf 12282159251)) (node (lf 141300197744817) (lf 122609505796138) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 140753058463764) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 8781713142954398154832) (lf 3350935) (lf 3350935))) (node (node (lf 15369281669) (lf 9150593966940080570422) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035209) (lf 7674476113383164837896) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 747687700915863588) (lf 66528037642281) (lf 66528037642281)) (lf 3359055)) (node (node (lf 130853696225422) (lf 9371954901322555981888) (lf 130853696225422) (lf 130853696225422)) (node (lf 6510223439) (lf 1153055654153191432) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913457) (lf 8560226090190170095654) (lf 62129856913457) (lf 62129856913457)) (lf 3539327))) (node (node (node (lf 1155085) (lf 1116979577059868702) (lf 1155085) (lf 1155085)) (node (lf 137451705688242) (lf 122605076299790) (lf 137451705688242) (lf 137451705688242)) (node (lf 1777865) (lf 140748226936846) (lf 1777865) (lf 1777865)) (node (lf 8523833403) (lf 936849882932019256) (lf 8523833403) (lf 8523833403))) (node (node (lf 118759605141640) (lf 1144019866924613672) (lf 118759605141640) (lf 118759605141640)) (node (lf 1663171) (lf 1044951123838697520) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 97867272699946) (lf 1876131) (lf 1876131)) (lf 3326229)) (node (node (lf 26940786663433) (lf 7600959380553625829434) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 738665108498317320) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 792723698397610020) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473761)) (node (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 6493992581253686394892) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 936849882931986474) (lf 132507191877809) (lf 132507191877809)) (lf 113260637044776)))) (node (node (node (node (lf 7158066364012550996100) (lf 12483584058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 123159127523406) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 7674638245168773726220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 140753058463786) (lf 2007157) (lf 2007157))) (node (node (lf 5435940873) (lf 8265006123018195828766) (lf 5435940873) (lf 5435940873)) (node (lf 12953575607) (lf 950356289404665892) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 140747018305550) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 1062957271447273532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960965571011592206) (lf 1117015860944044072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 129756532932668) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 855781796473192498) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 4093992997) (lf 131953878499386) (lf 4093992997) (lf 4093992997)) (node (lf 8707854109071898132676) (lf 140746615504904) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 1153025969217847332) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3375473))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651826838) (lf 1004392885984198664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827033) (lf 1044912086343712780) (lf 1827033) (lf 1827033)) (node (lf 16712130803) (lf 1071953475719888944) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243039678052057092) (lf 116558836432926) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581121) (lf 140752454991910) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 936845484885409812) (lf 794719) (lf 794719)) (node (lf 1157564758318907584) (lf 140753461166140) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1843361) (lf 8265006136212335362102) (lf 1843361) (lf 1843361)) (node (lf 99135164195684672269221896) (lf 140753059438696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 1062953976402378814) (lf 7449927719) (lf 7449927719)) (lf 3547567)) (node (node (lf 11068532865974057336844) (lf 7822347334334842257472) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 8191291231262545068174) (lf 1062924286098374664) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 8560081975002093977638) (lf 17114734831) (lf 17114734831)) (lf 3473785))) (node (node (node (lf 9740205152082650513412) (lf 16644595832) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16711688377) (lf 116007872315404) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 9003074034455920082956) (lf 8120901717) (lf 8120901717)) (node (lf 141303956300021) (lf 8781695110963702595632) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10805764233) (lf 954865381221548072) (lf 10805764233) (lf 10805764233)) (node (lf 141300197695649) (lf 130856044576810) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005191888) (lf 792723705108496420) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293449) (lf 1153055660595642472) (lf 3293449) (lf 3293449))) (node (node (lf 10847144904496058220550) (lf 136351656640566) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560226109437932765320) (lf 639585916695986184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 8707610890496253411364) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3539279)) (node (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 792710503452540940) (lf 5436448841) (lf 5436448841)) (node (lf 62129722499121) (lf 828759092217905194) (lf 62129722499121) (lf 62129722499121)) (lf 878307491057238046))) (node (node (node (lf 13758472331) (lf 7084369466302363254814) (lf 13758472331) (lf 13758472331)) (node (lf 4362575931) (lf 1062965520066510862) (lf 4362575931) (lf 4362575931)) (node (lf 1007709) (lf 747675607495917582) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 1098979471933276216) (lf 16846315707) (lf 16846315707))) (node (node (lf 1302683) (lf 1080973869248479272) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 140751649767472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 107762877497386) (lf 1892515) (lf 1892515)) (lf 3473695)) (node (node (lf 57727112241161) (lf 9371846811632964010042) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 8560027915313891016712) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621449416) (lf 8560081973902582349860) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162467)) (node (node (lf 12282388627) (lf 9150512914241415659596) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 7674593209172499939340) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 140749836845098) (lf 141303419347153) (lf 141303419347153)) (lf 139651063988264))))))
set_option maxRecDepth 524288 in
private def p25526 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbec20d47258f9a1c927bdc4bb022d3de62e18f768ecb1f343b2843a9eef191c325850c975f103c5d74f7589123cc27b9c40f08da10927b8c61f0cb11cf639f873c8ebb1e943ae4f6f84ba03b27b6c3651ed13dae20984a89ed30aa413d4f5180de007a14dc4cd05353bc623083e909a10a6e14d8ef08ef31cd439d87cd0ef61be43bc8f5102411c0e39f87029ecf07f432282a904751c9e3de87268c7f190c31f850c9ecb12dc7ad4bd397a60482777c7350e761f343bd86f90ef2048424084d2979f2f3c3e542af899a033c1578eee9ec716f41de42a789960a9c09784a70d3d3d167a286f89ec319ec33c850c9ebf104c33c861c9e7f148c2bc47018e023cfc1654f5d881e12e42124f5b881e10927acc5230b393d5e69182c71a21108620784209eab1dec3bc4f218ada3c823d4c5430a461ea27a9c5a70bc93d4621884d29e9f170c2e3850c9e9b18a4317850c9e9707f413a4f4983fa09e22dbc5b10b6e14327a3c47901e13ca62618f289e8b1f343b84f2989a61dc43e686f90f963ca278fc4791e3d3d0e09f84b7022d089608c822504253d063bc8f3f8ef61cea79ec4750ae619ba795c4c708e23caa79dc7711e731f343e54f378c8a036c0fe825504753cd6261863d051a1a22799c7711dd53cc6261863d052e1a22795c1411e553cbe18f83629e5b131414380fd02413cae25b86b709c53ca609084390d113c96158869e9e43190426585690a1a19ec2d8869c9e3f034c0784f1d83fa08ea78dc08701613c663bd870097a70b245e8c6f9179f1f3439a4bcd81a6193411d4bcb88d212ec211430589720c14211454d8a9a152c22c4bc58cfa193434f46d7829e153436b41558a4615da0a2c14502a92e6e23a84588f5f162c5ab461982a2186411a87af02d52e3e22b80f289b3110422184d88e8f1dbc3a34b658d9a1c125abc38d073a12a2528c38b0951293e1118b7d1776067c5cd4a4d8646007a3d9c2ef08320c023d8c4770af51ebe00882088f5b11a422c47ab8a4a15e23d4c5e90af11b5e02c816a8ce31b5c3d946698cd2110c33847898f6a1e22398c5890b391b1636280028d931b2400147238a5e167238fc7ab0f8e1e1a38cc58b0b450c5e179839b062d1c4e177851d08320c0a111c223174e0534389815900722d5c0d88bba8e27088c5d3852f179a06cc5dd470f8f8a1c7a369c62501821b4c3d8405780ae116237ac2f3062d1bb602c84588db31d14368c79b0f5d1b363e2870e8d971b3438946c78b3618462c5858d09510a063e387188447088c78c8281173609a45dd42819e262f1c3088bd10dda2ecc0a68f1d007205642948bcb0caa2eec5b284190a3a2ecc16086270f5a1b3439882808c2305342998f1e84472eec1118b9a8b5f1b44391459f8a660cbe0a682248447088c5e88533029a06945ab822580720562111cb8f029a1bd45dd8223179614a40ac80391e35088e3768bb302fa14f432a851316ca1b2c2b1832d1e4a189c3d486c70e1e1bb45d986550a262d940be853d0d96158c1968f250c4e1ebc36887450abe089411182210c3e293c19b832f178d0cde179803d0a6a0c4a197cb65065a3c943768bb302fa144c5288a4d05de00bc19b832f060610ec3b386d90eb61f442cf85931799167e3ca877f0b9a14f4289814714a214bc2cf85810b1213b45e78b9b0c223c4434485af06d20eca527cb6506ee293c5e382ef005e0c0a527c6ed176608845e28a4f05e600f429a831509721094235846717a63c845e64f278a0216725e9c5cd0b9e2f4c5e782d70d321b02792c41708322f1c791c2f3007a14d418a46cb8dda2ecc32a851316ca1e1c36587ab0c4e105c20c8bc705e600f429a831717763c845e681a717353c865dd839b1e351bd65c78b650dda2ecc7898bc70a3a10647908bcb0caa3c8c313415d828e0572369c6d30de93c8e0be853d028e1ea4363870f02b93c6e78d8b569e4314a40a68f1f82b200e478ecb5717763c6e0d28b9a8e431c443e387209e3307045e243a9888a08fa1d1c3a909220e8a78bcf0b02313c562348baf89761092376cf13178e3c5c0108b65041608445d78bd11776052c05b86130832030478a86ec9e2f3c4c5e3814d02b2082c108850f16ca2ebc5e88bbb016e10640a586130c4a1ea478ac6c70e3e07ec1358b9a9e27053401e853502b1169601c81188b43168427885a49e230524022815e94431f3437c48c7918e021c51048af808614f40af48ad8c7221d632d84db859a1eec3de873889b3131c26d84d90d3a128c1de457f8afe21b4457855711591d4e3d287528aff15fc43b855510e915fe2ac855b118d15f62bf84ef0af92dfe0bc816d16fd3c3e07f812c9e0313247804ef584fa0d96340867f0a19042677a81330212007a1afc36508820d7a786c47701e53c2e0808103003d3c2623b80f48ec71dcc2b3c7c90ec515962b384e90ac93c1e26584590d1e12a2219c43908661a22782c4c9063e0dac1f783be9e07131c1fa8f01863e0f0a77fc67d0d413bf61b5839e9df719f413d4ef997122e840be8ba884ef131407e8677024603de34487010ef61f52076c0f7088a03b213ac277094e09d277bc5390b0e16b277ac0d5020e04ca779c5250ae93bc6085812e9ddf04d47744eed85163b9a775c4bf08b612b42694ee981fe04ba773c0cb02413b9625783e3070101be03780710951) (q (ReplayFast.packedGroup 6 0x19f43525055a02a04627aec31f077922be25c8f5d0846187c17c88aea0a71dbc3a888ae9a4b0bec69250518886115c077504f80760c42826c45701e1412e040801ea09314c418a5047810e048a822c3150a5a0e92047c1330117022c047801ea0870214820c3f306d63faa81fc4bd1e16045a77ec3f31df940f615686a4a0771a9c320866ea073190434e503780b6090c0765035876e02742f2503388821154079503186d60f12817c5350de940b622b80f4a0571d743bb5029819e03d2813c4370765409614880fd1fc93f7e0688fdea04716a4810c3b7076a10dc80fc487023d407618f8406a037098407650198f0a1dac2d5501788a60f1280ac03b0625404e03680829ff70fdc7fd50118802403e25b846f09c104be07f80db056a04ba806c751067d3c8607e8f20a0170ed4804c75d0dfd401e21c8658a00b0d84229866ea00700dc01983a28d0f12143434ff780de020a7baca211e723b9e7ba8ee69f8f0dc42d983bc81af035c7e34fed80fe3fda798c2971fda3cc2800c5910bc53ffe33b8ffd8c72130a7fdc31f077d3fe623a845508ae0d6c33685310de93fde1b783a09feb0c6c1d94ff3806e0c427f8c52b0cd93fbe295859c8f3b0db425440dd81ba1e727f6c7d51e3204927f5c5c107811d8e3b1841a9f0312dc7c04fe981aa007a7e3c1ff01753ece29883129eff3dfc20d4fad86d60ef27b1c4b709c13c8633b829101ed3bc624383b29ddf035405d4b7f8a4e0c4a457c657086a0cf23e6ca210f931dc40fc47c783fa08da3e2c6450cd91ef618f835a8f7700dc21147b581ba1e9602884588f3b035c00f479b88f23f1a372c3d30dc912fe25f8eee8ef312fc3bc4109899a04223cac0fd1f651e4622e8fac8f1f1a9c7904277852a09da3c1c3f71ec51e0625f8ef08ef7162c2ce468982ee2dfa26bc17f115d048e262812283f312fc26b414b829607e20fdc14b03f5057e0a3815e82c7051c0b141958292065217fc2ef05fd0c06177830086070bbc18143b389820eca20fc40d083d106e206841a89ab12fc26a44c389861a22093c4c5024d047e262811e824b1314092468b89861a2a343c4c30d0d0ede26083b6876313041d843b589820ed23a5c77b0e951ba63bd86e88de31ed4378472b8f6a1caa364c7c70d911d0e3e387428ddf1f1c37747078f8e1c1a3bfc7c70f211b9e3d286e68e9b1ef43a6476f8f7a1eea245c7c909151d563e487548e3b1f2438e472f8f9a1cba399c7330f391db6399878e8e931ccc3a4431d8ede0c72370c76f0dc11b7e3b786de8e5b1e6c39646f38f361bca3b4c7c50ed11b163e286c48ed71f143ca44ed8f0213b23b4c77f09d91d9e3c184ec89171db4245443b8ed210ea3a6c76708751d2e3b5843a863b1d3418e46d58e960c72001c6d500051b3e36780029f2b19dc07e8f949fcf14f40b0c14702c13f960658121898a0482268c4bf09a13f8e07f81351fc3033c097468d89861a32776c4c51dd93ede23c8fb69f1704fc7c54f1f84b63c7a5e5c40f179518662a586188e2700bc3894f0f899a3c3a77fc4cb1dfd0c3e179830e862b0bcc18a461d8826187205dc415017505660a6815882d7053c0b544e5898e1392271c4c709c5138626384e089bf131c26f4429881e10a2211c40f0845109e207842686eb0bdc1ba431185e60c42189c2f306250efe26483be89cf131c273432b85ea0caa1e0c4c907810ef626483bc878713241e143c589920f12352c4cb0d491a76265869c8d43132c3504b7d84462df2104c151041104c626681309dd31334774412d899a04b2097c4cd025d1a7e265869e8d47132c3514fcb88de3f2a7afc6471ebd3f7e00f8fdd819a03ba7d6c3df1f593f6e23a85730cd904ce2668132884b11ac25d840f08493f6619084589faf0bec19f44258c6210927eac36b07493f4e292863509f615da7e8c5450af53f3e264831f08b13f360bf8d5a9f97131c25a83fb09c13f2632086a71e493d9e13080d31ecd3f1e32082610cd619bc3148f209e4b132c33e8f2489a712fc2694fc5849218ec32c4fc3896a0fc41cf4fc184a63e3a7dfc3e70bc92f3e5e782cc9f7b10c437c4fbb8e6a0b2a3a8c7bd0ea11f2e3e684c30f961a227dcc67709860a4c31e86889e533ca4217c431085e03da7dbc64504b619ba7dac2610cd11b9602e86e49f67118c33b82951e513ec6124863b0cb53ebe1fe860c9f5b156c02e82fb06893eae057818d01591076206841c9f5301745d64fa785523a0a7c2c4c51f091be626282cd0e6a1ce43e687bd0df21eec09084390cb53e9612582cc8dcb3e7c05887510f7a1b927d1c31b06851e862f387bb0f7a1e8210ac14d04293e86337854708b13d261568f489dcf131414b8ee6978b132c5e24f63863e3d8a39fc45501dd1bae39f86ea8eaf1f343ab4305881e0c127cfc55b08ca017418d83d306853e7639e82ce8f471e943d14f9b888a115c3354f998e6a0b3277ccdbf03263be27cbc3f71e012f4e2628bd2979b094c5e64f498cfa3d227cac29501ef130c07b4f939efe19627c8c36b09513d260828f48847316fc3614225844a085c2998212846f08dc22b823881ef03dc0904f8f81a63e3623680f0978b0ab45e24f8b88e63e1a7c4c105022d3e1e069825301e13e160908bd197a20b327c1c1fd04a6085a7c0cf0b02293dfe2b387b89e2b103c78a4f7d881a) (ReplayFast.packedGroup 6 0x2c2c0fa80f30c0e00cc8898b2b03124504886c53302b12cb658390fb221a2aa68a88b2d15a2067c55490d38072434a8a8c1a715a1443615f825322392c1e5a182bf162a44740f08aed04a60afc2278451148e2c1c11d81f50c0e2c748898189041e2a9a5a1c2bf10d22c5413f88e491bb09fc46e4aefa21a2bba59ac50f0a42147c28d8b35168600ec18b514f9e9a19b28a6c529065d29ee26584c70d7929e653d8a7d058e29e28a5cb13156605bc55f514981e6451e2949144a227113c26584c7087e444a8a2c03502b1450e24c849b04f9444622784cb08a213348884b318ed61e12577caef16160b1c58a4a47948e2cc28a0caa905822a8a89fc44f0996131c21f86bd0d7e181c336513d8c1207d289dc4cb098e182c35f4ae98996131c30086be956f17f40fa4a4796260b045944a45948e2ba4522817b156d44e61ab8064948f44e40ba8177148d44e655c818d148144de87c90faa26b17bc887513389fa05a400f51318a9205aa897c04f0096075a88dd11b1651205e26584cd102e20e414a87dea257021c538511d8996133488e912b223244b688a88a6a257447426584cd10fe2514494c295125144a68948ae9154205bc55b5129a2522a640c08ab8a25305d40b68aa2a24f1524892c04f02d52a4e59482e115252a5e16a82d7152d0946227845104a1448e1d68ef69e4318f4790512196ca441a886d10d15da0b045744b498b522d2288ec4cd223a447e147828d051221f288ec4cb099a447449c8287110d447626584cd050a0a2c44b511b96260b1c58048f7895a3ca2434c4cb099a21a426584cd223621ac14a88f6a237132c2668287051221ea88cc2970526222288bc043220144561488972a22719b435e5111857a070411e510f8996131c35f50f98992133487c510d85860b14583510b8bae442629c8560a20f0114880492d8992132c4c78297125921a646d886911cf0a3c47351058a86132426585890bd2172a881c6c11565440629f815ea1ff01b404a425184a208fa87ec3d707da243a87dc49b091a046287cc06d21d943de337866b0ad23d3283dc45b20f543d67a2812491bb13242668869010e2372879c15f21e31584877c76d0e2d43b60258094a1cf439c5868ae9030a2a8a875c47309c543a623c866ea1cf439c57c81891541439e0c0818f1555439629785a2a1c704f408947cd810e0f5c3e68122a1c30c6c1e783b28b7316e419283bca1bf12e41b583f30b320c2c1cf435386a6149c01b8314a1bb04fc8085061879a418286dc46103f14326216843709a23d14090505388ca15548294b89806e149c1a983128dcb021c3724b75971206140bc819116e92e26864818b02e62e22864d0c916f143368668e071b26065c71d50cda19a06640d58d6ea19b35fc0cf8de6a197432c6ba8c19036e383a865ce71034a067c5fe4e71a19a366a5fcce71219630240d18bf8a19706a48654e71988236540d08e0897f72fec0d281b71ae12fee609819f17f530b67348c2d037a39c286cc1a91d4d435e75a8e1f033e36aa723c17302f235da61cc5e902a9302e61c8c0b1c2206946254c0b834e06f46054c399d2a38040d48c389c6b0e5c2034d799af238d46ce81b31b1938d60d581af1d2935e66bc8e47037238d286ac03521a714bc0ac50d18166433e375877ca19b311c0d08e0e97d32fac0cf8be8a19706ec6b450c982fe3562863c46309a5431623e84d0a18712bc2685099819618ec23182972132423684684d2a183041408c50bf89763e22060c6f30181120e37f875d0dfa1314043831b0e9a120c1d950bd8b923bfa1d8c485076142ee17c8344a173124c24a827a86e70dcc00f430588d20c1285bc46906c542d601d842282373ddc35141138226125408d4f798d3e3de435050b381fe42c625e8116a0ef128c1cf4fe5888a11541b04eefa0ee3f92083c1071ddd035606a8ee8a15f03fc08b4fe989461a8206cc0d91fd10ba614c82e889cf11bc20084e69f270bec7c9841aa15b0a9435150a78c7618e44b14bf797ee42b48538de1036e3012856c197035a06ac60450a7833e068460d4bf7a14e35dc5fb81a51ac9429e8538bf5036235a2855c197035e06ac70450a9833e068c71e50a7833606645fc50a59c82309c0d28deca14711fc269441f8962107a2a3c5470a8a1162850c19f035637ba84fc63d2127424c268509d92aa22fc14b8a2e883b0bec20e509b87f2139284cc48108fe03da69dc2fb1a75425e1f684d4a12b0a2c06584bf059109e6082827886130c245e5507d85f6314a12cc2590c8a41f2849c7cb0ee11d2623a857306b5000e3a48002a123024c1e247698ed21d02847ceeb211b3dd43b8508b87e60f02844c2f70951421e109867f210b14cc31a50838b7e1a8a840c5bf1dfd41fe02e80b085cb1ad412c82e4a0fb1ad479e42e583e60a64172507b895a134283cc5bd077941de7a28eeaa0eb150c7b0507388ae04ca833d067003d41c67b0869ca0df3bac14880fd0ee228847f2506d8e521c9c78c87d11dcd3ca607e82950cee3ca2835c7670e8e0bfa834c00720cd09e633e8278a0cf12f403f8f16a0cb01dc08c501f810e407c1da5063815a047c03b80f90231418604380aca0bf12f425447af86da12f41d0839f021e1eba82ec52d0625416e19584589e43032c7904ff5810e3fd2813d027023d41667aa84d2a0af))) (q (ReplayFast.packedGroup 6 0x2a8a559c54318712abe25e8fec8f07132c3c1429b819e0a6a259c4670965237609f88dc955719dc1448ffc8c9708147af43b18b520ec434546478e02048a1b9c3c307820c9c1b9429b82760a6a2dbc64b0c8e3d842db86a08f5b103c3d64aa9843a084c30b86349547104417a84790c821162161cf5705820b0c6864aa19c3239540cc8ea6953b21142c98858953311ac2134a978976294a54ac2f305ee3f0a549c2f314a52a3e34184a895173b4c72985d31da92a060068a7d89ea056253dc4a7022d291625690928d132dd452286891aba060c5c84a7985e60bd423b836094ef3f947844a73852a130c536c439024129ae0a98bf903722fea52ec4cb08220bd44c5c64d1315296e14a904694b311f41da4a5388da108a523c47706b929165ba8ba91afe05c46df474985e60bd43a44a4188d628fe25d8422934311e420882f50c8a262e069845893131a9c81c493387ee1ef2496c20f04e912ce259842291bb12dc87548919e8a048a434c2510b4b16944348acd03562a72434c19911b91ba6002800f010516ee52285bb035606e457e45bb954206cc557448d891a078c11288f4891b094424685a595da2a840cf8ac2862f00ec296831689330f7c4d544978b7616d4286448d891a12640ac85330a52444c24b4499807243ea246c49b0932132c263820b04fa21a4374911d04aa1af424b849b091a16940ac48698932082c24d827d0996131c26682bd0456095435e8251044a29e447a44978a5e2c2a128c251152e133411288a504a2071c11284970992021c4e247a78c0607d2128c2510dd32c545688aa9034a29aa24bc49714ed094611284cb0dd2277c374825105060894264849b093213343d381c5038609ec53b8ae11482291c14a8ae7113a182c1d68ad68f4f1ba4141844f08a21e9c129823e8f4f0a0c24d849904f64472374c251151e0b8457342518506132424d84990996131c13d886903e628fc13486e904a226744c48297010e24c43d3849684a3126c24c828304f621a40f98a3f04d2132c44882e1034e0694128892d1341094651f849b09320a0c13d886903e609a4374889105c206940d38251092e1324043898b125b0fb45294251852e07cc14181cb038609444968b491265224651f819f034e06945458a5b21a62a52445c4c9098e38d23d3c1c304a11ba60ef84c90996131c22884cd087e225c448888b111e069c0d283d50b52178c3d386e904ba294c17080f514af016c0594a538992131c59d8b471c6a29b251fca9310d3126c24c828304f6113c228911d10d2296411f824104aa082c52b81dd147e294c55390f9034229a251fc19f034e06945578a5d156e43e451f4a578996131c52b819f034e2abc2f6910294af2aec5538a5702e6441458e4a59844a126c24c828304f6132426681c50386125c5208269164607d452c8295113a2ca41d6860b1635296626484cb099a229c04389c6948f13242668295113a16a44504a418992133444484d7810e259a24bca7d033e069c0d28a731502434c52c4225892e291c52090fb08a210fc26b8a7b1546089407981fd006643e489781d702d613bc27c913302b201fc2d18a989547290426b911b092e0afc8a1913515d2444c1078a99948a295c55182c7154129ee24b849b08a2080c05d4a47893612640a8827c89af2904228843f01e6290424b82bf03ea450c26b8601227e083c5238a5794ae2b340d18b2094af067c0dc8adc948f2a9c55781a71539135e24b82bf228607d452084d716522b9c585819f0bfa2c1c55944d7857e290452381c1092e450c55c81f4828f051c26b4a5394962a9c0b88aba94832c3c580849721f60afc246843f15de03940fa8b0d04c229048a18a53041a3d6c53d8abf1566295c59f8147004e2cd426b8b650289294e30385fd15662d1c0dc8b28948328fc3038abf156605c452b4a3f94822a64555817f147d290655e8a4102e6294a55ec17103162af2587cb01092e126c24c81c104f52c061308b01092e2c3624d8499041609f2580c2bf0996131c35e8b01156606ac5944ac9a1f229f253ccabf160205b40bb81791566295c8a38b3e892f0afc26584cd15920af4129849691bb065c5534497892e2372522cb2115da06bc55348dd899a132c15f8ac9057a113c228823d029e089624d848d0449125e24b911b148a133426582bf15920af4228843f046603cc89b8a7903ae23745748acd164206745764ae98bd6443a24bc2bf092e2ba45858607221d2ba624b82bf156d125e15f8ac922222914583849715d22ca4573819f15652bbe24d848d022d125e2278ac9057e070422681c90a9e44440a88a4515de2b2426582bf092e12640e4858f21f6131c2468b0b0d7a44ec7a6801b001a0bcc1cf808296172ca457381a7168d2bbe15f844f087e2bba583c2bf089e10fc1078aef8cda44fc59f8b13169a19544924a45899a132c15f8ac9057a43ec577911b148a08cc583914d04252c1e873803902b214cc8894a45a236133426582bf15920af42278451047a44a45229147041e444a577c2bf1592114421f9111038207d40798ab9857e2ae4577914722952bbe5898abf02fa2cfa55cc607227e083c55c8aef155605bc55e4aef82fa062454c4ab995722c340b98aa295930afc5a18b07165a291c5778b0b058207d45648601034e2c3a585caef148e43ec15f8451087e) (q (ReplayFast.packedGroup 6 0x12c417d841b0caa0cf203cc4b108be10341e68369098a0c6c17d8ff50eb21d6c3aa85670e9a0e0420e80c7019201ec03c86ce8f3f1e7c2f3c1e90bcd3c0e31c8f3918fa3c0c3464bd181fa0a1c5e88122890f121c84d515f8e6a45760f282cca23b193415b911c89b7136c32c515b86ca12a28acc097067d401e3b79006a2af027419f515583ca0b2a8a9c087015d3fd61ef83691fe942061589080949b0bd45265151820a19f4158827aa2971b8c0584b7f83fa0aa413a446788ce42d45bf514380fa31828a0c1e50f9544ee296852306b544de17d8994a26b193415b86a4a253193415b9082a23b1ab4841509b8eaa0e161f2807d0b260e12781c0850b4e3c0a26cc6ad0b7a0fe484d84d909bd3f1632682b70d453f0e0cb8d9a8d9f1b3c37980bc9eff18ec1238658975f155c71a4a8f86d216ba53dc5eb03ad2676147828b12b5188e143862292d7266c7a48a368aa7124c2a94939843a14ac5544931894a0462428c04713a9213e3198bae84731a7c11c86a48ecf0ca42a7474b820612a233ac67512d60a3c4ce4675850e0a544eb4623851624c2310c49314f5154e2538118808f194c09e8047096e11cc2708f8b04ba0a847c480f11e86438c01980d100ca138c1a8821704262a5c0a685331e16141c31a43af8a9a05aa18ec4f509fa15da176c4fd0a0e19445a6429d8a0e140c17b8a8e84af13d427e8574824f13dc27f8576808f04f415f83770ca64474023825d05ce0bb451481f31daa0f94093893913e6102c7bf4127a1c60a8409e825d08ee3e1c14c9134808f44741bb865304ba0a84871825704ba4474514845f081a213c42884c50ca628dc35c8639053a085c0fb89211f860a0c7e286230c420a7c4ac80cb0492089c39487250e4e3c643a587b70fa2196c7fe868d0ab6154c24486750ece049c02383af06393f16141813d1f893f0e09e825d1f85447e1e285f3077d0a763298a37223a28a409e83770c3e248414e82831f8b3f147fe86770532266a7e2c4b108be1f3c3e885670ede106c7e282fb12b23dbc4f9429d84ba447c8944257853a095c89ac033226e44d42cf815905fa085a89bc033002e020a89acaa905fa084a899c0d3047d44a615090e3006604f42cf80831552084c007801709e601947b78208a23f04f4881511d827a42fc25d8a9308da0ddc88f83772239447e1848ad11ef609747e08f3109c63a4a88ec13d15d140be01e902ea237164c2f35119864e007a836d06d052e089a861c3570af913c627884f30d05415601d81189e2b12ec2148f15218641526ffcdff033e3a025bfc4671eca3ecc259438786a21eec1894383870611f41c3434f869e2dfa889c5cd0b41444630a8682a21f021c1d9510589e2140431a40dd81ae193406e801f02ca08fa881d0b91f1143ee298803b0de943e60d58daea1cf10fc25450c38a5614b421449ed88be11944f650a98796430a826d0251335411e2f581d4a07314ac31a501d9c1e37bc0d58d749d230c9c1e24add897612a2470c9790ab62382377c55b09620bec56e45419bfe069c748441f8122007a17ec4f304110bc625d84288093103420f841b0eca02dc17e80490a8202f437782f09fdb129408b45b78b6e420a1d4c4430751035e08080d6854b0a948414b6596ca38727efc2951ffd3f0e0f982e29f7b3ab470d81a71db13dc61218f7095c30fdc5704ed59daa27641bb8135019e3c3c15090e30066404a76aced513b13e3e1b0901d06bd3dbe23b8f86854304f47b742578c9a0a840698257027a438c07680f11ebf11dc7af4f7f85f63b327afc033047e3d5e02780648ec70f6c17d876309a13cc62368ae91ef62b447854f2587820f1418f840a9dab28c44648ed5027a095c7c78a2b14620ddc7c3847713ea24e41ed82fb0816351276ac4af12ba118c26990990ee228ec5109025133e0a7614e8e97820a3bea749c14d042539be2368bae9cd7079c1664939a09e044a44bc28b050e24e2443d11f110e225a456c28f0f9610c44564e3581fa0a1c7de8df08f431e8432d4dbf9b7e399a6f8c0fd050e3e126dfcd1709ba39523e5c639051e0b347c2873509121f2a5e7c289179e2aaa6aecd0f1c86137471c4cc5815e1b8c63eca211e72048c2448ffc8f8f0aa43e3464781fa0a1c13f86469873360436a8de8984f18ec31c894497bf326463e819f19112dd65ba8e111cde09ac74a4b7596ea38241338df096eb09b41348e6a96cb37ec32a8e22969b0bd420884588bc7164c2f14add88be2b725a4c1c503821a925a3ca9708da3ecc5d74445888a3f7a5a1c20316592cfe21e844b01dd2cd6613841917bd2cb606680ba965738dc6bd81b91c9d2c8e21e844b01e12c56221904c96272aec0b541158926129c08a4b0f82a2053c11e4b0d9c6e390420c8cbc960f331474984191d2d1cfe220873e9603334475184191d81221e143888695fb012c577c03300c92ba654b84bb08da2ebc2988313216a044a573c2b11e4a08e482b44e38202054410485071e15100627184e108021aea2d7c40d0962122a276c6230c4207ec2d784ec95c317047ae4add9efe197256bc21d0426185c10447db8fb61f7400f47ed8fda1fbc00f4ad181a201840774abf88821382443c2850512221a55ec0cb1e611e6e353879a9577053c8994ab9851a446236ac19721510bc617886d4863b0bc418e4aa38996) (ReplayFast.packedGroup 6 0x428c7fe410d91b2426449040c9821a2d0a03ccf8b0192092c7e0891b00920a3c34282bf0ca61af44908d43095a1e5403c40c980921a1415f865304a634ac7c586bc80f30aa44724049819203f403c804912c6091c2438482809301e4164840100f2032407e80491c6a120c46c85570ab625744a586ad09cd100602488dd0d5a1002311d0450741120e14580cb1f0910060f381e1124503260248079122e11cc2678937096e011c2708985078e0fec1f8897d0906263203ccf8b009301240648959048e0a2c065807901fa09fc5e94079933601e44b58a0a8093194c23180c90092258c853875b048e0a2c06584bf059a100477590bf145d1006065828b048e1dc43ba87250ede08a432d8179124d012639080490593092c311404984fe0a1c07e8463059210043bc861f095a0122390c2bf0ca625e412182470e4224da4bcc97913220ac4881499188c624dc06584bf14b60b324bcc2830516440c49b471f8c4a1c7c2b040c9857e194c12980c90d7a34ac494c24b124d09be1f4833e822b0adc11c8bcd0ce607dc13740c98192092c4bc8287057e194c7c384771f820adc11c891b12060454494904f1a76242a4bccf4911c9032612986531322094c7a48fc11f0e11dc4bc897d132a19340648115125226148278d2494b707844724991850e25e615b8d2292d712f47c44721962a2b9a0fdc1fb0e42057a11cc64d056e08e23adc2bf023a225c35e875a9253129c858430b8c660c2c214491d83e20b2a48bc4b71f11238607e8a5a91bf0214091485183e2021c32340dd856e03721bac06f06e91c06380812089b313642de83f90922124c1de84530d3920867a79134903b111c2544815902a279c2ad8908902b155c2aa88f890270ac413c47c3896a0fc455f8fac8f830fc427047b987d2436a3a9d00d0ee9089e31d80cb044d01260248e6f12a91ce628685970e530db42c74227844e1ca47aa8f190ea510061648739080212fa3d0cf7f0f6e1f045108f550ea73bb424084d28df316fc89a4483810e119431d828b0196120c09246ef9f3a1f0a2d7c5c92269032615f80c888bf0a2c1588d42883b172420244018862401a064c2830471031e12581eb0599012623182472129011e0638049027e0ddc03c804715d211cc09f8377152e12dc2708f650a620e1c07780d105e60c2408b88331e1501260238049139a01e606384b7027e0ddc03c8ae90612045c0818083022501e60638f8b0092107402380c7027e237423984b709c201247c58f8900f210040638f8b009207c4064441d848e2552200ca2b023a1ab430582bd12aa0a2c68881eb123a3c8446f4079818e3e2c0248955048e031c09f9011018e04fc25b8f89009201e2064c9f112aa11942aa863b019101e648d899508be28aa024c0c708e612dc09f84e111ba011c329841d00923e2c7c484010d76309c1fc89df09da16bc40a896512ce204c03c45af898a03f433b84c30f9e16bc1b489c489db0a5c49440498dde031c7c5813f096e3e242398049048603c406282470c723e5449b40498dde10740638f8b008e047409f84b71f120af423984e111ba194c35d86050c1617cc2ff86f901960a3c31c80491e4232b469e8d411a7e41b4410881d0a72160c05b84ec8df30a3c68881eb11b11bbe20e80c71f1604fc25b8f89008e047415e847309c2237432986bb112e182c688848783d6249a200c0c7027e12dc20e8473008e194c200445f83e22eba20ec0c711ba1ab422f8473096e04fc27083c7008e121c20e89d912861e8447a465d849223d2243c0c7090e092c7c58623848e2362243c0c711ba1ab4258841d0c46121c32e81f11c6a37c42ab80cb11b119767d3895c890f24dc4cf828b019607c41668f85090e1cda311c0c709b712dc09f8f88883b3e2c063c85122ca45b442887b9083a188c063885113e6187c73789ed0d0a25ac49080fd050e07ac2ad86f8883b188c42884db0c76091c145841d13e5012614582470c76117c2588f930091136e4ac84db22ca214226dd16901a6188c1bb84db22d6415448b44db8c4621440f584db12f223841ef84650dde017432e87531321188e311885104962c248b046239612214431187b992b207940658df113350126065863b098a117c25886590f6e1ee451087250ace012409246238c462c24063885105622354145904d0e4a457a826c0cb0c76089c0fb82788c472c2442881eb22da188c1668735144241344ac516da2a2031a5e8c10504f52c264289165124221448b480c703d611dc069899b050e2f4404382530c9a0adc5848fcf143d136e26d84311be145ae490885122d2117c0f5899b09b70a1c26d51699e92031a82ac25321351076232841c968f2a5c5a384bb20a93e9e06581e51be1031e51b885122ca031c428892103d62f3c4cd44db9be210e426d40c790a23e9c51b9163018e25628b3c1eb12413e9e4288fa722cb092c4904fa7946e194c02386bd10a20a3c1298fa6a2c7092c8b0c24711a91e862c987a0a283018c0ac47a18c7607bc2ab82490f4101261148227010e012243ac875152d42ee0fe8f130425426e25d846d168e1efe3dd80f28ea71efc54b875321753fd632682ad20ad21d626580d30c9a094c3d683471e190c3e296830e8eb70af46a146cf81a6094c079441d83ca136a19ec485070903261458874818f032c8a0407b88ca)))) (q (q (ReplayFast.packedGroup 6 0x12f4392833f01f2289c1b583f30b720e942cb84d784a618ac262850c81f31dd425e8463079e135c2ad811901f2239c3e6433f8e4a1dd43a88229060a39bc54b82f303f61c7c4fc830d08c6043c03f8391067e289c264910301ae18ac341850522323f1a392c72503f50cfe54b82f908da034c1e7831b067e094c86f472584a641b238fca9705f239bc30f846d01a6118c147871f2162118c31c87710eea288479c876f0ea23ff432c848904860484079843700b609ba38fc4630c7239bc30f83050e3e1edc32c824b12051c7e41e828f0c7212f479c8c7d15561a34043897d0b4e27ac082908a8dfb3c6446f465b87ae26a231dc3e907da26b229dc3ed13b111ee1eb89be86873ae4706819d1c810c6682781188453118c11490b1045207ec09e87711e7211ec7ef83190aaa0cb41298653099e277c32685cd01a61b0c15b88f50afa08fc35181ef038a398218cc463027a1dc479c847b1fbe08a44ef87750ea20fa44ec88f50ab601747cf83430632271223dc4bd027a11ec0fd8253027a01fc04080d7106a20cc4b8801f02ca1f1a26bc7510ede11b4457431986323e4a262c1511d2508a609e82291dd610364d88331860a2732114c1fb04a6034c09e87710efa1ddc79c86eb0f4613141988fdf045212f44d883ed03d23c34800805b1e362712114c25301a6035c03f8081081a193458784d708ee3c3452e822889af209406e4331898a1ddc3d1877d0dd607ec09e833104a6034c25e90c112ca0fb478688db00b607bc058900109ad13163b88f3903f6094c06b813d098a3f7c29d440d881a26cc0318f0c8a77034c25e89d9136220d441989df07fa11dc786806100c61be4894801f1e16127c2518f07068e2aba262c1fb097a04f4198847ba18225c2198c25301a6035c03f8081136220d44198330881b26cc41b883906633c34114c061003d07ee7c2840d01f703ec0f0c24708c6032c14584bf1cd503ee23187a1048e0a2c1138613019612fc166863b098a03ec2698eeb03f2120423d8eed0dfa1dbc393874d0cb608a419885130a7605e438f40fb848e0a2c166863b01961dc43ba8a210e4a1dbc8128eed024a08a432d80fb008a078429e81fa881b3e14206813d08c6276476a913787da07e276ac9d908c61dd43b78ed511e9446e3798744a22b10542098208a21b0dac40e83c49f0b04f420689431f0a257423183ed03f21df439e8937218b0a1c48e4a578dd6295c0794f8592863e148a889629f0b0a3c200895d03e23e9446c47c984fe45522b7c3d722a51036267813d08c6194c2068637087218ec85389431f0a07e43b88a211e5a2b9c49b440d827a118c206856f101a24dc66280fd050e09dc091896314423e143e4456f928625c48629025060a28844d887712161103609e84bd08c64304246840d0ade20360658247051612fc8ae456f80ee041425e880f101a07942b789551dd61df43758cc5015e0f5c1f489531f62252a662c085010e41044a9456f901a203c03b8105097a0c147d991031296254c33e83e9010e258c1478cc4881b0414267813d097a118c32984c5128620cc41a80cb2132277c33e9103139a103477587710eca0c647c98ae7138a112418d84a913620e242b75103897a103c5288a96a1bf016c07950c5928627348378970a1630fa40fc50959eaa07e2845c3f31f660bd47d6507986d6422a7d9c40f09920dac1f985b91f653e462648f90a0db07f425e90c10426085c040910c8a831504740506386d62b8282cc4c906d60fcc2dc8efd0b32165c7b5505587ae021c8314f959dd607e47ca8a2ea047021c811441f872e0e341de408d811a107a827c4bd094a043c1d3502782ce076a80fd027203d41362b082ff208b1d0c3c3501f87ae407a81ec087204140b635085a70bc540ae0f4911a8bc707a42f1438586d212bc1c2500186d60fbc37f83a50b4e4002813c437076d1bfe1b583ef1eb90ece37f8a210eba1dc486283b2a01b13242dc8f6aa00f40ac1da4fbf87ae12bc268877114421d5c7ce4fb3a1be456a7d8c3f306d616e4264831f1f8e3dac2cc83071df93dae28683651ed53e9e24084d09f3b0da404390269f2b0fa418289f89f0b0f5c1f489531f0a252a7c9c36b07e641e22b7c4530892110c25e84cb021e12a41b6838b1eee15bc1ad4f8586d61e0a20dc4bd08360be47bfc93107413d4622580d11ea13d960ad85a703ad3d6e19284589e07094c0764eff888640b276ac5571f6138d629686f49a7b3b544dc4d3b89da44544a24d2b834633ea241c4831a55349602d83429a47193481e491d84fe2472684c73b1eaa436a656c3e703f1120e2418d1a984f1ccc38b48e7850e239a5e9c5551f7d2f362118fb31eb52ebe02389069687416439d440188c61cd439d8f391eaa100244bc28f112d25fe143828f12fd2c2616082c51a1d2afe0428f0494b70b0c696499182a209d24bcc19f1a11245e2678046915b0ac477f47cb80aa05aa210c52d0a5610823afc75f0e06047a3cac52d0b391d6e35185c913891c8627c859c89cf14142ce44878096007a241c2c71a7101e64be91371309012603c82c9090601e4024848711b23c8448b88e4890f120c03c8049051e07ac16687cb115a1cd4065855b18fa252c781808712a5120e03c8049021a092c0248079021a0a3c0f082cd0f961cd439d843101963ce47aa89590803) (q (ReplayFast.packedGroup 6 0xa0c78e46fd8c0a17e41d146a18562415a346c5bf131118ce5108f390d161a342448a6c8bc7021c1eb8abd04ee11fc2dac77109a916ce17b82f3074d10e612282cc87631a3421a83b0886f3c140e586fe87cf0dac7484387895a28b207bc63d01ed0cf60f78f050dfe0fbc8008085039638bc03b8faa861b1a042d9822484ef1d5c51080870453049409184371de1089e1eb8a24844b13241b583f3103a3eb20fdc2a9204e3db20fbc28703db1df40f0c73d0f9104860f284d6822b11dc52e40dd8072404a03dc4771fca03ca03cc4cf027a0374231865300f203f40f0828700f61b0c09081f7095e134c3b88a210e5e3cb406281ed04a6193415b81150d4608fc74181c50e3d07b623184af09a61dc4510902501fa0a1c3bc891d12b9048614380fd024212bc7948779147607c449482cc8243118c5098121141d01ee0f0828701fa118c32984cf03da16fc0fb84af09a61dc4510872f204a3cb4062843708721bf423184af09a61dc45108123010a1dd43a8876f0ee6159c3bc83e31f7e254c7cb894b03f6255403d82fb22ae0b320fdce6f1ee2426a0fbc28701fa07dc4a885b51216281c12581eb095a1de416641f78196091c6f881eb121507b60f0828701fa118c0f684af09a63ca43b8877514421d447df90251e5a048c5138963018a02142e082531f2e27e484d8a2f0f22249a0f6c0fd08c6284c1c386391fbe3ca413b87cd01a6094c3ea84ad010a28047aa8a070b8207e484d83c71e01078607e84630ca6133c0fd87710eee288479c87a3204a07b43618d3d03c207dc4a18fbf0c9a0adc3ad41f792760fb432682b711d61a8c2ab81ef1ea507b623181fb0ee2288481287750ea203f40f689bd12863efc37c85b5138a23d425189cd0f061e444d841ed88c607ec3b88f3903c33f7c4ef4079899e04f406e84630ca601e4361822704520c3425784d30eee1e8c0f0864d056e3d2447286a3133e155c0f685a707c617920f0c1f7133e078449b41f788c612bc26987770f4619f415886a104f2169c0fb822512ba0f8c2f1430d930a283c7a481e112a108a62318229095e134c3be873d061a2dfc4d3899f051e07c41f3430d861a42640f08a3a861b0f8c8538463095e134c3b9875512c62574147833d212508a64c28b7f070d089e32984cf0d86118c0fd8d3d0eee1e8c11389bd0a7625c433e82b12059089e1868b7f12e101e609e80dd045201e411380d304a61be47a484930946129c2da8995130a239477587750efa1d44375879112fa3c343c1811900b6263403b90608b6b094c06988752135089e03c846322a2203449b422588c6091c145822680f3118c32984cf0d7a08942da8b7f130a269c4ca84af07c618e414790931dd6122424287710ee61dd47df90c918fa1d543a8898d010a17047cb898507c601e44be91591dc916d61c38463095e134c3be873d03ca135c4b184cf051e3e9408644d7848e0a2c166438792a242645094225844a12ec737846d152e2a4c319872701a6094c079909b070e0d1c0308b890f5a193c25d846d04a6034c07987bb01ae39bc319840f09ae13142da8f17003e18342c5806e8e4f118c737861f0f4224dc2318e6f0c3e1e8425d846d081e089486090b512a2258c85384af07c60a3c84986731fed08a6393813d04511c9e09e8971027a2dfc186c9df2132250a114d15112e107ee26984af137903e6208908881bb0c3407c822903f604f406e865304a6133c36182870e4d1d360d28dee8e4f0adc0fa8e991d061c7e1638e48861b03e411481fb027a194c267830d1dd61dc439780dd01fa0a1c37ec27f0229195e2de907887cf0b3412588e481bb04f40fd80f9099e034c3268253161e3d2425e8653104608e4253811900fe020406e430d861a3d2423183e7132a03f43e68a1906d616f43c1907913e2021444890b087cf0a1c4ca430d81a619341298b0f01ae132c25e840f08da2a5c54980f3061a1ed4833426f83ca02ba090cfdf07da42543ea40f981f208a40fd826f02421bf43be873d0ca60cfc51d90c5134d048614784630c721c943b88a211e723ff42448121086e1a342d38c7d010a2aac3ba87510ca6094c19f87270e3e195c4cf836b078a0f9c69290328e4f3ce4555871f0aaa267a392ceeb03f20fb4515471f851e3ce463e8aab010a195c782897c84df03e40fd82290ca6133c09e86bd04de118c37e87711442194c19f89a701fa0a1c09187cd010a410451346fd9dd628ba19fc253067e3e0c0fe908689874214109426f88c609bc858828f0c721dc479c8c7d1ffa2aac34680850ce6169c83c8657067f04147b4426f88c618e4147826f09a63bac0fc848108fe27c41eb84c314321f541b586fd1ff509be14784630c721dc43ba8f3918fa1dbc7fe8aab0d1a021424485a720f209bc19f861f1f06195e043898c867f0ff42d386530cb2195c12185510c1a1664069893922823c32137c7cd13d503e60fd822901f22a5c17c8e6f0c3e0c14236846304de0cfc38f8cad14751c7e23683051cde187c54b82f904de1dd451d83e720a50e9612990bb152d0cfe23683051cde187c54b82f913f209be231826f03f20fa41f689f484df118c31c828f01a61dc43ba8a211e721dbc3a88ffd0cb21224121824b024203cc21b805b04de240a07cc22903f6118c38f8f9504520c147378a9705e607ec38f89f90a62) (ReplayFast.packedGroup 6 0x3c1437f81cf03a208fa08fc13d0efa1bac3b88a2100b2047403c84cf12de40944a0811f0c9a172415b86ff0d4623cc4d783e90d8641e4042876e823f047403c896f067a277202cc05907ae047c775853a823f016411383d707d20fb408f81f7023a01641eb898c823f04f408e89671352270c182857308f63ccc23c8a21204a24f412d903b0f41016608f80590f2a0a1c0fc84311e5a1eee51087350f911e5608f81f700b1171e12d8b0e80b3016409e89c48adf3d84410411f823a263402cc11f00b20cc6143875280b31d4c08e805920f61ee44be83051329016611383310506047c1458641099611e408e84bd0ee21df43db85c70dd6169c35386a5093e128c25389371046207c4cf80d304b608fc0f88f070a9a01642b78f61065601dc2b883071fe20e9a08fc753027a047c83d840d8f72103208fc22706620a0c3d6829101fa021c3208479027a12f43b88a210f6e171c08f85a7018a1a94551849f0946129c78387bb0642250c12d8b0f0f2a3d8433683070a5603cc1a4839e8f770a0c148813d12861904265847904b608fc079804f0a9a0caa3d6c11d027a25c23cac5710ad63d82198c13d023a0cc43bc879520f61eb4513842f81fa19dc21781f88f5b261c18287b912ed1e5608e813d06621de43b8877d0e7a1e543e487a1867a271a3cac11d06622632244cf39144212223bcc779052a0a1c4e3477992ce0a3c4c74331827a089c3bc907b0f2a0cc414a8287084a273a3cac77920f604f4113811d066210944cb828f12d10496092812308623e9a3bcc13d0ee2288413b877911c20a1c4ef47798ee209dc141877d0dd61dd43a88a21010e089c23c813d023a12f43bc80d30c8a096c587823b047e1e847db866b0aa203cc107805b009e21a482a80ad134210c403b8fa31e2e018c3ca47a1823a089c09e877104ee1de412d86450506034c11f8b0f0efa1bac04384cf0d7e05943d087ad0f291ede3ab8a2120791e863b88277010e1e823d6c479097a0ff43a480f300b6018c0568f0b20c91e863be86eb0f42239c0f5907e8f431df4375876f11b51e564bf89648ef3225c2768972861b13540fc847d0619171e0438a210eae09dc14186a30b4e4082113c079044e01e451287530b8e04f403c828713b51dbe02e81e301611d7e147875b87ae1d4e13b87710661138e08284e28e5f225c443472588c627b238fc47715a117961ec90348bc71e541d042a58c821aac15245c7823a170e03c89a28b7b405c35143b388c20fa404383b2874b10944f8433d81fa3ce4510867714e503de06580f68663021c1eb875b03f2120423e842d02464024887430d8862170a112c48109a90476112830d023a01e409e83a4861b04741128079027a0c341988f490b7a169c3208479097a0414265867d01f2178c0f383ed067a425c0fc8eeb090211f4218853b0b87021c3af83b4867b0fb42d386410ee21df43bb87570e7a1e8c2f28551067a211c4a9828b059a171c2e18243229d0cf60438a590679178e4ae8a2301960a2c04383d7067a049423e900a8b7b1904350453b8ef20c1450c433f884a28aa198c079027a0474112830d020a12f419889c50b9219f47c8840f139a12b43208d231286032c19f43318a76190433e80870b7a169c19e833108fa401a2dec64120ae0a0c19887b50ee10cfe33e84cb20ae0a0c7c88447221a3eb404283c7067d0e961868641070f1724350433fa1ea135219ec08707ae1d6c26a82830ee21a9451087570b4e407a186c67d0996041425e84cf0d862f1451c89db12be0fb42f180cb05161dc451087b5024a289404285c92219089608e813d00f23f2425e81050cfa089451289db07ae0e1c14586f912bd08962de8224823b04f403c830d023a0cf44ef8a3b03e20cfc3978962867f032c1458425145e116c25f82cd048a249a19eca3d023b133c35f811d074a0cf47b38425067e11e425e80c904c21314860807700fe020438f8f750dc61dc47758725145611841f681f113e22afc057471f92ba203c0f2895507da007c77580d114ae1df219fca19211e254a19ec479097a27644e2853b06621dc43be87771eea1bac3d1894301a6191412d8fb70cd61494154823f11ea059c19e857886633bac198833e874b28e41f685e30ee23dd41d2895e8bc73bac86d8a2d060a27da2dacf750b6904763dd8f670f4204743b88305067e0a3c3ad847f0edd0cfe29d90db13610c3609e80790f6e0cfc4318865147a0c342f18a2687670c6c1d945e3947a11e43d6864504b61c7a19fc7c70ea604f408284bd00f2217c42e8a251f660cfc2f147c7827a01e43dd8753827a1d4a3ddc9db07ae0a3c1c3c75b0f6a0e1c3b8830521b627da186c105097a0dac1f9830d0f750e961d2833e8f7740342b685990b8218323dbc13d099e1af43a9c72f0f591c7e06983d70ea628bc256871f0eb51d4e54b830505f203cc4fc805b08c20c6c3a990da8f6b0f5c13b47ad820a12f421285e38bc6277c5178963095a3bac065828b0ee21d6c5108a27208604922f1c11d0bc61dc4775884b109a28647d887b913e1178e5108f391eea250c662828f0913048c09284890865047608e87a10ee23bac4aa909d0bc51e867ba894307ae0a3c13b47798f7227aa3b7c08707ae2af486d894a8eb70f5c26a82770ee11cbe12d84bd1f0643040fe862f01021c9e0ac82128e3f))) (q (q (ReplayFast.packedGroup 6 0x14d46838cff125222bc0418377194e2fce389802f08322cfa431c1c710c52fae0b9853d008a43ca39fc0450e7d24a64948bef17d6069c5f94bfb99ba33a40d38ce2927724ec5fcc1b91a552fd629e873e97db00dc82e4b9b973633740db8cfa973706940d08ce2971317f42d04b438d9a051a589c6030b4124a64948d05034a34d2494c1bd12510ace15989c7938e2c4c0d8819b19f52c4e5f7819917d5271e1598cf517da069468745018a02168a159c9c716261ac40cc82b2967f446c0614b13938e33d466e81ab19f5271e86987cf8f9e271c68281991a69271e0d9819d19f51f3e67a8d17034e343a369c419005e1b4a21cc1eb08711d6614786328df704fc4e344338f9e1bec33b84331e5908a63ac86fb04511e3e23a900481631bac39e82cd0162090c02d8f088ccf11e432086a70f1e199a31cc4630c72121423e9092961f091c68482cc961304d406780931e1d16f67f485bc95a311e413080f295230f347ce46318c623dca53ec0af09a926fe0678815038e3f8a479c135137d23c646e80bd0d75238e23a8fce919f11d41b1423782a2053c11b44c38a2a130a2a3c44d088211542238547069615e240ac1351e1d1cfe0af90ef0abd1ac667a8d0f033e337a34ac079008d1a263c7860c8aff0aec04986a50946129c1e284550265150e5518838854304f4150446785160a1c49a4445819637c205ec0bd11ba1ac435681f4817b237435686b1017a10160f281e303d223c218ec209081902f605e82fd827e044a05ec695027e11cc07788dd099602f434982fd029a00e453e8ad085fb132c09f8695167e12dc46e80bd0d2601bc7c5847301de033c34c80d11fba1ab435489c7080a0bf42be913107ea0c72202c08107e22c4c18ec09503ad0bf609f89c71f161a542398fdd01de034446e80bd0d6212dc7c480cf09962cfc349806f01da090c06286ad0d520bf420280951fca29e401d831c85fb12dc26783f508ce168422282fd102a15fa222c4450a8621da222c68902d613ec10484448a8723cc6f888e2888b1a240b584ef09f6107631a821a85fb35fc5848e5c824f0a1c14588ce817b04fc34a84730e7e41447ee8f8b096e3e2446e86ad0d52271c08b84a70d4a02f485a803b0072020409383610839049e7e9854304360bf42bb40bd827e1a5425b8117094e040c23980ef01a23e2c46e86ad0d52132c2718127017a187c10d814d14fa111205ecf8b027e11cc07780d1096e045c27180ed1a1632a468a8d1916d602dc1088025017a337c379818b0e1221724c5c4cb13151a5625b813f022e040c09f81130d2a018c7e580828f4b03443d24815808e205234ac13f022604fc46e847300662bf403280d100a2013c2658a910d2a1162584c1a31bcd1c86277872095d344147f746958d2e1a540ed431d91ba132c5748ad10d322afa093c31d024e2b42574cad1029e074a568c4b7027e03445398f80957f053c0eb4abd872e1682539c0cd1ea10aae1558f3694db15e42bb864517351b5653690ab0daa3782536cd771b2a06746b442a181a609747c382a121c6110c7af4a5b9d02366c0b78dd494b300241044a579d82195475a4a25830e05ec6ad4a1981d2038422c47c1896a1f024f6cb430595012609f804893131e74286478f8f1e19e44c449d1823a25aa354c6a911b9273e15d8fe2938f11cc7b149bf819e26ce1308f46932f01e4024498f85563f8a4c3c2a31fc525fe75d89799b3625de0d18e0e885f10bc19e877092e741cc35249698b3214324b3c2ef20d50b0e52d82c316123482351c6410d45259628e89648a4f149c18a496588321ecc36cc6d90c4d1b4e30980b70da524f667589791a7109b648e8d2d04ce09b467d493b9a6a067c6824929835233ea48ec26704d633f2473c1b91a2d0516890814491bf26ac1e989c0915f003c0038064912f2fe45fd81bd034e2fd2448c4191b6502fe01780be910f00b40188cd490eb21d40168031198d21d6658802f1b1d218e0258fe30129217628b8144909705bc0a248479d8a350426e8eca89bf11bc26f483788ee293400f806106b9050e0a190ea86132ba41848f3090670ad47f14825816e106430986d2817f02fc88d8302904302dc05e447188e23e3c205481f97860ce4751481d80360034041480d8032002c041447188ea11c4205480186e20f12343c3e300fa0ed4057d0cf015d06060c08686854f04ec06786ab0c820a9a175c2a305d51f36288853d0676176c2b047c78a2a051c3dec2ff0f6f1d0c38842b399c6065c67d410b8566042c77d40f9899a03fc07c47ad8f423cec55547a188c607e2186c7571e720c323cac4b709bd1dbe23c866a8d0f337c670818f19cd060634381850302349a343cd150312343231dc54d20b510d61f787bc876b12bc1f184d4861b0edc1da84350d0d08961eb87b70ee2089418641258ee204922e3c67d0d3914ee011851106fe130e19c82fe891318ec4d583eb13a11036261821687cf16a463a422781fa0a1c09141f7851e122208fc11f027a3bac206411f80b21dc4510811f0f5a089c320813d204a14ec1f380d304b607dc23c8a5d04b6034c320836b097a172415b9135012208fc33c867b02ce03cc2868065006600dc1d3862f0a4619b21f3c77114421eb4812813d1285024604883e68a77200423dc0d30c8a171a113c7710f5a04f419e89de83ef) (ReplayFast.packedGroup 6 0xbac1b484771316118c1eb81f90f5a1df43ff81e50e7a031c05882870fe10da6175825701f220d420882f508ee43744c587fb10aa092c0f58bce85d7095c07c883502460bac23b90dd1012458c3fd81eb05da11143f342ed899a033c7f182bb05d90bae12b883510920bac407430d88d2109a175c2eb0e763d541eb87a085d7091c142915c816303fc0678fe3026a04b41418085016109661428d2084af048c42f40f98246217c28384f504b2048c07c86c3054a216431a825705e620fc42685551d9e3b7c20c8cd6854b12ec5494259898e099420884b7017a096407f829c84b302f407c88350246212412c87e910ae216c55587d51e32238212cc0bd106a048c4248259107621843f5831b07a210bc2d487d30eba021c1db4259817a20d442482a50fc21fc455585a90fa21f4c3a8875d0f460962152c83501f202f4091825710920a94424801b002a02542aa813f010e31c2152c84115561f4c3ea875d1e321bec1e3902281f30a9405e8123054e217c25b850704ca140c34180f9099e003400e801b002a211402387ec854f0ffc37d42a5907e214c1528849106a048c23090a90ee21d5c79c8369079e0c6c42f910f15561fbc4e78864854b21144248123106a214c1e782a504fe21241e78461024607e43ba877d0ea21cf4175830d03be0a9c1659129050a202c7cf87f2861b16fc00d801503b2273c04a42eb85061f22153c60b0c023462152c2650d7a09fc25e82f308222ca47078ead053a34e4087904f188e180c0cd8e428527383c721819d1d7509661ec84650aaa0c6c2f2422988b61d8a0f7cd2d123a347a098c6410d5642b2092ca6b112d048e091826304ca00742838125043e082400684f50e4d048e09283d502462124179882d07ae04c43ef80cf0a8619dc31e8293152e20a422d8a44827711e400680150cc215cc03280f4826320b41eb82910ea5049623c83d502460994424801b002a0494416880301a626842688543102e1f7c04a8677225608a408f8826824b098c23c800d002a04c435a8125027607bc069825900ca03ca0f7c4fd002a1fcc0b581ee827704ec17541ef87aa2024424800d003a006c00a80950fb607bc14a82a5102107be04383d7191e32043da817b02ea452a092c1310d6a098c1ea8849001a007400d801505060a7c40483d703de115c0678f3d0fb6049440241ef82620a7c1ea880905062124006801d0036005455188110cee07bc032874907fa201c4238229895e0da41eb84c101fa021c1148fbf0856122a0f7c3d704c611e4006801d0036005407a813b0fb60494402857314f104c61ea81311a562022098c26308f22124006801d003600546918d2b12ba1fcc1ec81ef0d461f6c153813b019e40a4098881100b602142d4830d22951a8e3a98225052a169c40886ab0d4534ae00684f5134205644344d2385062124006801d0036005414f895d07b21d4c423c2a30fb51eee006801d003600543f643d582463cac41a412391e60f5407e82871092021c3dd812287ab21241ea87e70d161fa400a801b001a007426389a10fb60a1415f82650a0613f437d80bd078e1fc42e582bd0b52211a345c6b311b90f5669583d50fdd10be144868a87ab0f544328aa3018a3cb451087711dd60bcc54b884c87ab0a1c424842f07aa348c42c4d2b9a4a133413285030a0e219434189a1101e3ee43ea8f551a5612ac07c4d2b90920f5c26a4d25819e2a8a691c849079e0f1c3a4883e8d1719dc2d4868a9a4303f47774d1985e60bdc25e839e9a2f041415e4bfb85e6141c12e8a97081924ee49d8bfa89a3191426680db169902be05784d09a1b1ccc38d4d0b8c223d62684c51306721eca2f2c5e51f45341e33b8ffd1e76431a1d8c1f1051a0ec47cc4d0589520e247fb4d03894a0e7a26cc6ad09b133fe25d8cfd826a42ba3acc7591e6533e619e8fba87633ce43ab85a907b20ec240ac0cf10291bb686e88f08c771bb431d4cf18f4a0192677c4930b1d0ece678818919b5049604383b30f6a049266ac6430ad219ba175c1f305d514962928cd4898700a426145b18b62163a675ca251719335632086a320ea1a7a174c1f305d12fe629286350af713ec2bd45e98a4617a42ce4219a2221a0c30d82188e7f145419985d505fe41142ae434f87220d3a312c53d02fa1cfa026c04d0c4a069c5fc859117f63c4c6974cc788b208c41d74cb18a7a32c25a1c5390ac22d0c3c24cc58a7a05fc658c56121de3c42656c03b14a23fda412c14900d6010436245198a322092654c76b0b59329e132820898fb2c548744c758c161b0a060c17f0181051e019806d15fa072c43186ff0105030629e8339005214643e381470b2643c2026c59117f22fec49480390c4a069c0ce8d0f229a167c6998d3719560134690820b1a3a02dc690802f0832146469c82dd18ea1ecc060874498eb0ccc69889658c1607d2026cd37083219544b2832d067201345b64965805e2592368c78d0ab9013669b865500ca013402789b31cde33bc0be89188c4b16445fc8cdd0da20cb463a8cff1252329c8a68d03005e18923d9c02f0f6531d65fc8f1319b91b465fc8cdd0b221b44681914d12511b4663a8b6917f233747898cff067200a42c88ca7125218967898cff0a32167c68384190f661d1436886270c4a19543098cf9041633da63acbf919ba00d42c891450a66)) (q (ReplayFast.packedGroup 6 0x53424e840f0892123c21e834f158e04cc2438a5f150645148a38f130a5e14cc56c866d15a60e9c56d8ae30caa10641bf8a0482672a0c53a834f158e009c54d84a1093a103c2238449089610f48a291471e2614cc56c8ad315c619b420c8655123205f455a81c5078a070450b8133010e22f21a7c027153608445718a831e26082c56983b715890c462ff859a835b00dc71a415b8a2e05cc29e85608297148c2fd8578804f009c0ad81f515ca056c300814a82c30ce41e8402782b6009c56382db1519052e2bf8aca828b12842478118804f2b2c0a280270b7a2a32013cacb004e2ad40e08acf0582128424f827b0896070c0998a75088e12740e283c515be11245a4814b10d6227445381890b522b6457286071141052e0438778804f052c20780270a42146c28b8ad315b62b6418b83530622297a013c14b004e071c0adc1451595009e5658027028b06ac560402782de056c0138ad3006229d40a28adf0392052a013c02714be0d3c386876d029605bc2078161035a290c1a983511fe62b64824838f0a7a2b8c56d86550abe173c2ee8adf03922b020d6c1ad02950d3e0a580370623290c0d6c097014629d40e38ac082c3009c52f816f15aa06b401b8160835b2b5452f870d0eda1274207848f035a2b6429e834f065a188c188434f8ac2158c2e685db0baa195456d8adf15c6099e2958730835b103c1a98161814a290a013c70d0eda1c2c36f816f081e00ec0d68ad502c22b641a9852714860cb4013804300bd06b601d840f069e0e4456c90fb062214f4571832d0caa158a0b0c40f062e2b6c01d853d0bb615842af832d0caa4124571415b82b6103c0b0414b881e052c0b0c5210a36147c28b8ad315b62b8c56c831714be06b456085fd15d2198c572414b82961c44383815b909600b4541414b959e08840b7840f02961c3c382815b1fce058456c84e9109600c40138ad306a6290a0adc16f081e0004021884b10ba290c2908ad906a62b4a0a5cacb159e088422482430896056c11f816f0942127c209841504f60824562815d04ce13ac0a545bd85c22b92243c0330822105403684868b6315fc55681a7153515fe0dc819f15b5150e21e90e689db14fc8838c270b5913460cc8c40899b13342688c05034e306a268c1bd03523782266cc231bd2069471e448b8c16102a23ec24b048e219a234ceeb117d11961f483ed13cd11762078adc888b377476f817f17ad10ee22e8f7c885f26ac4d78079113110ae1f283ed13c910a62148c531d9a0df4768442988523b641bd8c6088530de41bf8c58884f0f7c5e343ff93620bec4e643e789ba102a1eacb3518390c0619c830087a300a43e343b78a3a1b4a1d8c67b0b6108a625782288557006c15543698b1217a2198c25d09890c6e28e87b285db2a5402441fb957e07ea172c3e520550aae00c9068853b0a3c276416782ce08fa14dc4bd09761bd2131c47308f21b0a12bc03b062e0e6c85b905c83f307e412b8ef9031e06345c8425783f22e2c6dd81911b8907e60fc825702ee05e45da425783f22e840bf8e3083f305d40be817b175104ee196832a81630aec2e480930b7a15fc347897280930124058800d0036020c87140b183f204f44b54049906a095c429813b009202c212bc8350276265c05841f188220a72062c20f085102c6058882309b6214c062885f0162212400d801504c6025412b81f10b4e212411287ee83e30f5c3f788230556219414d81f1106a0a3c3a941f183e607c2155c6410d4e171a14dc3d705061d4a056c77d0dd602b212bc4cf080e005400d80951092095c27a85030b360f5c54e8ca084c7098c14d81f884c720d442f80c51a4a07e442483d710ca211425784d50efa1cf4155880f051a10e43fe41f183b613f400a82e502d5031642f81f9018a047409dc2ed0fdd0316176884904ae005400d82ed012a21240fc8a7113420314091813b102229c44d083d70ea631dc112828f0b52200c35a895c8277031400a801b05da025453889a110920f5c27e816b18d21d4c14b828b044220e41318c6c818b005400d82ed012a29c41798c6f08f200340628aa3169a0cc40f8813b0fc231c419c806516b9031600a801b05da025453889a1003a00343ed81f9018a048c00a801b012a29bc42484c10fe218f419881f10fc20c6c230843b0eca1d743b890e108fa1e02198c7f11092140c27e87e90b960f9a176c2af03f10a860268d5484af021c3dd41f98162208a0f8c3fd0e9104be3008d4e824719f426582f70822041482f411582b20492058c0b10246045414f82a0822b099400e850704122fea07cce0b1bd606ac6b940c79c0a37940d58d6c816302c412b80f9106a2124063812f010e089c38187d7155607c408a885483e3021c11387030fae2aac09f8fcb008e02f4509412f818e07c409787ee83e307c409c87ee83e302c442940c7818e20d442481f110a221620f8c80f018e2164091883501f2095c058824710920ec40f8885308de0bb20f8c7e7017a1fc2058c0c704ae03e441a81231092003400e801b002a118c05883d708ee0bb40fc87710efa1cf41b483310fd21f6c0f8824705990da614387b48663003400e801b002a0a0c1428fe30fb502c6063825701f220d4424847714ba118c1eb81f90f5a1df442d81f101620cc43f842eb84fe0b3a063c25701f220d4424841105ea) (ReplayFast.packedGroup 6 0x366a0b1c8dd02c51c0686986d482eb3a8c5e18dd501823ad20b1c175055e058a174c32d080505d60b18881020a2ca484082e90e3605d41548e9913221ccc12d84791f6e268466a856d1ed905d63808e4305d21c6c3b7847904c23a0466a817522ce23ba0bac175031a37548928bc28edf079445e42e9827a0ba238dc7011c86078c4394701820a2c9c594908103e6230c38d8e9913221c0406987330c8a096c23c8fb713421dba399c8bd051e1f5a38dc5cd04ca071c0e481c1193e3afc7078dd500d6161c29f81950e361ccc04385ac8edf09ec7d0856d06c91c064ce89d7052e24fa365c51510a1157631786f482c71e040b14281966215720f0c81f1d6902c607f80b082c7224c3d988dd03c21c040b188410cea19143b78fb701a6096c74c89d5050207947214281838217f4707823d1d76083c0d18d9a82c71f9432086850b9a16fc8418ebf02c6390c0f587f90ff61e6a0b1c28303be071c0e082cb193e383c6ea8735008a01ac2c3853f144216ac3cc87970d960a040b1902503291f96415882d0f351c0644f88b50e0221047db857310e622ac0f583df1c86182475647018fca1f9c3cd41e18e02078445088bd0fae205c0f58baf123d1f5e506804714690786380889f118a230444782891ffe07843eb47019186228407e9129117a234c0f2870091a7253c0238956917b26dc02389d29083210444f82bd1a763a62450c983008e266244ec1a1188d22660e28dd49127224c0fa84051c85225e2d08eba912722040a08d38910316844408eba9107071452d48819462164c505486f8a222fd2435c4191d85219e44a8fb9110921862798f26849321ac124887e8c9f013469a450189e614020b3c64f02cd216e4ec8593137903de14b80f690af2e8c04b8c8a8a3300bc28c48558caa38ea3d3c2470f4d1f4e676817119c11bbe3e9839e8cb31bbc32c46898d4e1a221b9c6d306e51ca6340872886031454180480b8baa448a3e6c17f0f9919fe17a880a840b19fc10242678bd6099a155c00f055521460bf8b428d131b4c344445188a229ca219c51717d50a5614a84328e7329341b1449786ca125c39c44ed875a13b22dec2bb0b79212e264864f1eb5202e27a85071015212617a82f70f8d16f62de8f78908f2564790899a90830af43978e98846f0adc89a8237100520ee14589628c97192c41cc8030d4120a61b289888f3b190c31f83650f39209e32282550cd9108620784210d8d208e308859c902f0a3c67c48118c7e43da407c28d051e2202405c69f05ee424402447ab87c60f5c4a6466b8cd61eac33743f1896a0fc47ea42ad8c9a19f415685e4901332ac69784191a6d13462688e42900f0e241ca84a8900b039469c473f8a721cfa401c5c900923d3a3ffc895050a2212380c28b01961c02292c4cb1f6e11ec4d082b70a4a1dba3f9c3710b1d1fbe8128f4507691926324823a8fd70f7c52747e99e4a101a3f0c5d51c751e9e23187a68edf096c322876e8fb707a453e47d38b2e25a23e8c5290a6619b23e3c3c500911ed632086a48f6704f469c47a7a26e3d047354781826a34e22d4c5a912491d967e68b7a8ec705cc6e0475d97c633340d48cb88ea72f0c6cd818b1d691d366238ebb0e1706a47074707892a09f2063c0c70e16067c383470b8e1636422bdc4f30af51d260cf8de28e4f1344721874d185101d6248849500e91c3e71b8c1d034a378a268c4d11c1e06c460c470d8d3e0752385c0c7033235f2383ce05032e38e2382c7050e0e067c0d58cf48e0f337c0cc8cdc8e0b338c36fccfb032e343a36ad01d0daa3f0c72146d5a14206646c246d385ea0bdc1de804889631b5425886d3033206cc6b846d39b02069c6b244b18daa42ac0dc8c38887712c421d46ab9aae35640cc8d5a8d471a8c6db81971b791a8e0d5819f1b691a7e2e08049092d13062608a8e8d1f42943478c4503363832347c1b10332305a268c19b0332311a266c4cd15da29940d28ac2899b133456681b114c113360cd819914d106d626681b50d1e066c268468f836a38240d88c12836b06cc0da819d181118f60b5804f1dfd0e0e1ee82fb0705188e20c8c308767188c1d98cec8c47188c693816f19cd188e0b9817d19c116a649185551205138e1098ad7022e0044271426d87da0f8c48441ef83de09b42d4826919ed046e27784f902350816102861c88cf0a3484f42b5819e04d407740ad815a41ea06dc46711060a14449408f81b60ad404745e98bd202840548b5c8bd32dac04f8c6a8bcb1a942fa869e8bc712e47c845c788d611622bbc5290aed16f633c867b1e9e046a2d4c26d1a3913a62748b8c8aff118c22d8a2c8af3002403245278a22160c80c855e89d313a46e6451f8c160d7a28dc287051624da275c5e30b4113a60c58d5a87a3098433643b791a6245414b886e874f2a1c5a0841916650c3e2078447087a38d4187803706c504ce8228560804f04cc5608acb074e009c54d90d303662b6a1d3c13315822b2c0d88a5e86a7112c21e80f28267009c54d84a1091e04cc1a7c59f023104ce571802715361284247813315b2453408c41339506009c54d834f158e3c4c56984190266290c0128447089610f42a8833906c203bc16d835314be434c56d820b0a322b121a9c40f093a123c03b807d13c60e843d383a6869f04cc225843d048603ca099c0271536))))) (q (q (q (ReplayFast.packedGroup 6 0xc4e1898b5501322d82189c09d01462f620ddc06508f21e92029c053012906860548d30831b2c9458b84191509056e0b2871a8297052c5de818d1cf1052e0c8818f176104ce0d78eae8207013c01981028063148401882ff208a056a084c5390a7e373204bc2f50f8d019e1968312808702a404e8c94807b044408784a880070c6c01e80430bda1624391803d0636010c2f68b271652366c001888300ce2f0c0e28dd502e63ad429185470f522acc1ac866101c61162033cd9b02e22262001cd9b008600f418d80031c1e22740e28dd51b36072c64f83691d6a14f41e287b71e21010e001831b007a3aec0218eb500ce1342034c1bb188d019e28883771c1e05242c289771b36019c2cf8f131d823a8c17781c51baa14f41d5406792ee366c1bb8067178607146ea853d1e263a8c2cf8ec1038a37547078147193e3c4438887430e263342033c9771b360ddc0e28dd500ce3ab43e687870e86130c7898ea280cf0ddc1c881611d45010e75d84d11d7645344bc403d80060ddc75f8067007a43545e180431d6a01a46ea817f012e311c0b08ea3071e1e0204bc53917860ddc1cb839b1d5a3a8c40f85d50a2a04cc26140698636019c01e90d51786434c62380970e65010e033803d21aa2f0c75f800306ee45346238f1300d2008c7518cd105de383c0a485870212375429f804302961c4488b817b1d0208441058ec11cda14741be414b82920bbc3a186c90e2602dc29d8ec0821300f4033831b229a311c0e1814b193d00f60338ebf0006366c0848eb5007a375470781a1188e0e5c1cd83c51d5a3a8c3a385d506661e340ad43c58a2e0ddc1cb839b1d5a3a8c01883c4807b3afc0848eb51b36145c033831b00060ddc70781a1188e0e5c1cd8ead1d4600c419982ff0e821dac01e41099b36019c75f831b00060ddc2fe85230806375470781a1188e0e5c1cd839d1d5a3a8c29a8bc30a8e3eb40848ab714b6051c0ee8c9f05aa0eb427282d08a6b1484018817100860cd43de9100829717f45938b29012e026c5e18ead1a720d5c0a5913d2186039c06f854505b63e82201c5230bfa2c9c59481c30a92327c70781a1188e0e5c756809f1786151c89380d314d90b4648783ed121904260fa814705a20772033cebf0636000c1bb8ebb0b06019c70781490352068c6238d9b007245342cf814d1502451475a8ec11e2613bc28785391d460bbc201810907563752084cebb1d7e3ad42e7804f038601940b58c9f03821bfc1298fb701a63a040848a571f5e231a201cebb1d7e3ad42e783770a6a37542018045028e327a29ac04f00ca3ebc49143ab82fa3a0410583ab19a1100e2e785832202100c38844658b5a10ae3cb84038efe1652033cebf1d76160c0018377178625fc70781490352311c8a68eb50a2214e47898ea3103e019c01489670326167c7408ec10416184c73640679786019c75143ab9cda0df638986130ed1057e29e85610f0a1e1c366874302be000417f431b85260c6c86a86d486ab012c032431b9c862f0c149831b00060e5c0b1c0a3188d019e40f84c3208a1c2a01ec80b0e65000e0b1803d0006019c8698d9a80cf1c04033803301062e2475a806d1c1e0d541be85ed0b410df628b8ead193e3afc2ea83ad1dee1e643c4837d03122014740437d8a72158419688ae86ab2c4c3804067a1a6366c1be8eb50a2e1d4c1aa8ead17860cdc5938b2900ce0d7c01d852d05361c647fb40678676133c033876f085617b47518ebf0a7215843c3874307c6130a1becb89066d0d5658983378daa00e4721808300da327c04e8bc2863702a47564003807a000c019897f0b3e020c7898ec1115e3a8c1968cd108320c6c0178b3e846308c422c410381c601941a48355198d0226019913880cf0f8c2324003807a058c5e1897f0526453475a806702fe064c2cf8f131baa3a047608ea304160bbc01481c31c1e39b46688c9f029201ac05b8d090082000a033cbc3099e3aec19b832d229a3ad428880390106383c0368c9f00820df46ea853d198a3c442e680c10e2a1c5c75186e10eda158c03385db1d59019e29a80390536020c0818067099e101c1d5808900f2045a1becebb229a3ad4288859f1e263b0475181c51d7e1c2c3c387430636334219bc3371d46453475a85110072020c707806d0b0a327c1be809f1d590df620584030b9a17dc1be83ab1d7e1e1429c8ca88e37035c00f470b8b9e44221bec5cd0c1217dc75a8ebf0672442201ec37d1d4639c401e870b0a5a0562385cebb06fa3a8c6238f130e350df6738837d09a2435475d44d18e16311a1bec4d106fa1d3458982f917120d7a399c1c3193d0df61be84d08a77083c73643c586660bfa1bec53b0f262fb4751853b188e0df43c986031d5a1ccc2fe8eb50bda058c19983d713c20f143f38e0e8f270df429d8c4702c6133c75d87931d5a17dc201871b078b00d4032805100960f143f2c49112611ece07281128f270f1c75d87930c1a026c0e58c9e8f2706ec8a38d9a86fb058c267840b1d5a225c623816306fa119229dcc470f6614ec75d8bc30c061e0229dc5cd1786029475686090bee3afc75a8bc30fca160c288837f0a761d1c3c9859480d301a470747e78342366a3d9cbc3188e1ecc0b147e59d4606ec19b8d9a8f67133c2058781814a3ab23b7c52d20291cce1be837b1d762fb4751471b8376) (q (ReplayFast.packedGroup 6 0x140c27a86b90b3a056448a42f5909a140c27a82f50b3a142c03b807d06fa2112285c84d05ea216428184f50b3a12b404b885f009207a41f6907b0eee1e8c2858d1907de20fc5e985a7109202143ed450b83d2140c27a859d0a0e025c31a800d0036020c54e8c611846317c2f382dd0caa30d217ac68500920bcc00682f700360bd43c186af0106211441f807d20f90fe61fc894e88cf01dc089441189620e86170893a85eb012417a8f9310c90df625e85b283e3399c72181238372361204bc09705e6012417b850309ea048c25e85b307420fcc2ce4123812e140c27a85a315020492057c479171e43a204bc261103a025c25e8049099226840068a8109c5025e024881d097a132420884f5021e025c3698d190b82208a04bc049099226841798a9712e6207423c87c1027a098420882f7007a19cc08784bd00ee142c1e383f3072e25dc091846703e2025c04287bb106a0df40578647103502be1be80af0c8e2062057c45b095a02ba233c13d05e62a5c40987df10a627443ee87e30fe2116c25684668fbf20b408f87de86fb07a41be4293923a0a4c6f781a71ccd048e130804908f21f0426489a10a0e0074107820902461afc7da8f9b229125de00e8ad702461afc48a47c1827e1f024b9c00d003a142c045881492d3082410b44d5913a13524b3c85307c621124abc04907e6253e2e086d2929b0db4308839e928f2a5c25d840f0996041433e8cad023125163e8864a8557032425e82ab209643023e8c62f0fa208721edc3db1fad209e10e9147104d24fe44e8f2891ff077c47f8908924706cc0ce8e071c1a19546f9491d852606640d98e24922b25fc48a8daf034e35d248ac19f03723892487cc8d192e195464e464987b20f4c4d645d18c92394c72e85d11cbd192632485db0baa398a324c6491ca9242654585d90bbe3b6a47fc5d70bc23b5a1e4c65b0791226e44d8079137523ae0d38c7891cf06645ee8419181923860d881a5196e10646f148d391a606ac47348d399be06cc67447bf88da1efa3decb9b17d21ef2463cb2d106d11fe1f58e5a81ef11fc07b45598ab227da462c10115ad230603c8884917b370c743817f176522ae25d8a931e61229e2ed8e3a8c8711d43214847946e211c46141db95fa076a07ac44108aa03d2450c36b223d1f5e3eb88c4913b12bc2568a06911f26644478047130521ce439889d16ce0644673489f9186282c0238a32913b21cc0c2818316e122662bc80f28b9716242e54579802215e204bc4f5012d225e076803504391f6e1f687da8cb70fa432d489387ae270a10ac15104290c767c680ed1126004456b914509e60c72449c0f108ee0194004803515ad19262e78e568c87190c7ec45e3881e178a100c2010c9122061f1888088fb295c74040c59e260312137c3cd04dd092623e82488f930a1c3e445278a72149a3cbd1470f2d1dbe1cd876e8cff142c33f479d88921e72271cf8909c507ee42481fa8a4f173c29346ab8c863e82351c6a30d55022e049804901151a06340827a9107265c4d24839914e01e44ee4469884a3d54234464b8c8220e4314864a85730ae47f14881895e01f405743cf928e0f3c4a6430b89720c2a2e4c5c91f89208615890bc8dc70094410426f810e09dc371807d04dd1cbe0f58fa8847b1914069825b04790a76397829c90ff277c4b888a51e42250a439cb6b1a2a062c66f429d853a44b44a24297914a0a5c4a1429d853a2ae443f4857851a0a3c442484194023f2c4f547fb809a2dca1e5c6c90ff508c627783ca845f08bc118440b872e102a1e4c3c9136d0f2e27c85a287930f241ed83cb13510c06014830090630f341f189c09007380c65c84191c191fee7528bbb06723a6a3fcc7fb0ff2200a415c19b1879207e25e8f7e900b03fc68b47fb8ff62f62401cc8b013638e23fdcc1b014230f23fcc0a7013232523f3cbe31876106462247cd9836029471c43c993560f244e043599eee0d623e3d0fd07d210dc47f47bd97362fba3dbc3e311d51ea668685ac8297052c71d8e2d03262e8a272c04309ca2e8a3cbc52902b2001436791308f270d5c01a8f568a2f343440543138626145a3c6cc99033a3212272c4e51c711e1e70290d918791e06196840a8eff026c646476980a21342399c05d13611c6e24a8d028e3345148a385330cd11c560c9817f1b8115de0be8e808a9315242bb40978a0e0bdc40180968e2700cc7ab47119be639ec0d18d868e171c2c6758dc08e171c2c0b88a251b0d1c2e5bd816f17611c0609e81168ac70ce4018453b8a76158c73c816f1b251b866cb81a31c151b263648e9d06762ee2364c333066a2ef2330c3df07c623f22b0c5611d5d184e5bd8bbf03462e5a2b1c5630a7514d629a8ea68b8f171c6c98b7b0326361a2e3c5c7030e06245de45c79cf2062c5d845959c0236340d18e948ac705f40b98d868a8b0b6c08944e98a8a13a208dcfc50382046c0b545619b26068c70345458a8a05cc0bf8b7a8a8f31ec0d18c848a8b364c5de81711b9914fe20785c68a7737346ad81891b8114d670281a31b2114860d18db68a2f215c60d44e5813e322a268c0e701be11621bac11106ea00f2201c0a9014630f2021c043177602845b04057805e0de439f4053812a014c02b43c58892127c34e43ab817208221bec1e510610d662a790708637374c6e484191969) (ReplayFast.packedGroup 6 0x26ae1708165135624a24d6ceaf177e064c73d49ab896e24ec374814f0072155408b47138e263d5c01a8124934b07cc2d0416583e6168416e82e1134a434c0a7839d010216cc7c4801102ca2b5a4d2c2e102250e9e1d38c11037a38721d3c1a7034a316a0c6c18d034e0e9a2b0ce211d6e067c6d6448b891615823e1c501207117160cc8c2089d7306425ac1a718c10fc625a83f10f860dac2e284ea8013005c00480829343069c6ab499d833e384a4ccc999034e067c6ce49999ad606e47084991806603b2358c93b0d62180449e481796d2067c5b34735851a0b3439a873b1e723d548518f348fff0a3c7ba8735087118c62ea86308fb7016c3ed451b8a361ffa10ac215102d046e0e2811a8f8308443e048c7829e231a4c4c1510c2e142a08dc14f02351b4e22786d282b7053c0ad497b8a5e14a4306497592f6011c4ba42bf857e2372383c4930e0d0afe34282bf0df604fc2ff860b012e3e2c26d8809057a344469f81b31a5908b6250880501a603bc078803300ca08b43d2498789ee053428285a30961260e01389830332069c57d498395d6067458f497f80c2400c00f497996c2069c5af441d8a1210724bbc1250c022fda4b9cf131efd259e20c909c8e231c444b38d67037237ea4b3c19f034e36224abcf130961253e8a684b08b6316c454f8aad03662a922d8c5b1035606e457d45b1963e06bc57544278b62009c58f81a315490ffe4d889bd07fe23d43998426923b3c042bc83728fd701743f549099212395247fc91d129e23fc5bc494f835e06cc5bd491d97562e040d58bbe921306e46be48ff83722e8a018c631066600c45c1478384c21e0a473cead11c3311c0528bc291a7161c0358194918f01b402a801e917b2bdc57c84a883fb07f4129821291271af465948658c8a0bd242fce510666396a42cca0707c60f3450a485587c6281a426cbe1013631920ebc1d703b112661f1849889132154426848890ab0f8c1f28a30909b213442986ff07da26e2429c8491125213651889b70dfe2122350c5590d4121261f683d91381158e5cf8db91c3e158c70b41d78456075a422c6010bfa3eda41fc6110a5a168a41bc0bb003d20d629787308ba3174447f85dd121120b631f853e9037327c756809b188d18c628a83330a724132316c62d1f1628c2316ca2b097618c47e08cfd147201e44644331989e0ce462a414382a205341308212828328c425b8f2b0282206c0a14141946218b40238a0f02820cc40408112866312dc0a08117094e044c239833104ba1144078462d9e5628e22f1c52b0a150bb623c825b01a603cc78f86410996103c25d8e6f0f7e0bb43d2862d00b2155442585570bc520a67f7821c903b2324479881b9192261c47886c2903302042d942eb83ca0baa2b7c7d1040215ba40bc63f0cd9204e13f88169023009c4088199032e2a92408caeb033e2a7a404c09705391ff61af83fd0d851fc670a833917391f7e3ef81b103322d3a3f6cbc3173e06945ad47e396b6314c601816118b91f7e5a881a517291f7673d86551d5d1e763ee879d1cb91f760cc81b31c390f5634783d5161a1f9c0cd8cb90832380a1eac8e111ce0f521bec37d0fba069c1a188551c591f766f68ddf0caa379a3edc8bd02f6064c6eb47c18a66451407647bb87523e1a3cec1a71bcd1e6e7538d91035e38e2155c8d31a6a338c0d78d0e801b00341554791801a231a046c00d011915be006856e8237003408d4359801a0d620adc00d02b51e0e00688108ec7003441445bd801a16f2377c00d0ddd125e00684968da700343ce463f801a18fa047c00d011d16de00685b68ccf00343334451801a1142184c00d061119fe00688368ce7003482c45e7801a3daa2d9c00d207d16a6006879a8aeb00347a64559801a3dda2abc00d1ec115560068f0a86cb00341b2450d801a3bd2285c00d0a19007e006801e8a0f16a42ab85588a0706645b2437d9cba0df471944e789ee139a27acb771aae05ec6b34171837205c45db816f172505c60c381711b8d122e2458da9033e3872245c1b9034e35ba235c46b03121d8a235cd5b02fa361a1fcced31bb205f474443ef9d4a06f462a413387de364c0998e3a87df0fbc0d581b91cb90fbe6d481b31afd0f3e0d38de285ef0f8c1e742f588f219b20dbce271976106470b40d9801a0364774406980d2366c5fe81bd1b5d01a60db80691d7506de0dc81b718c10bce01680c285db11ac5208bcd068e14fa152c2ed054a0f341eb8a0885db0f641f283ed13f50a9650d83e313f909e66f38c110362381a09cc04d1a9904860a88278822b05345fb4097896e04e4857404980fa0f8c059401d897e048200dc49320ed005610e821714b20562006c2a5002a01241fc84f5001a140c00d80150a0613d42ce82ec8037166c40e8114802b0fbc04b82f509ea0034281801b108a00542cd86c3153a020c8a1401587de2114426809710be141c27a863500920bcc00682f7003a006c00a867f15c217043f6883f0da61a5417d8d490bfe122c4048d470366344a27ec13502250fbe4ab850309ea167404b82f50d86012427e84f510b234641f785750aaa142c42f45559dba3ad40d38e1e85eb0bd4429450b8aaa20fa1bec6551cc90bd617a884d012e217c0248957108a259c83d87750ea20df41fb883f0f221ff21bec94f00910bd617a8097001a))) (q (q (ReplayFast.packedGroup 6 0x1804128821d04262b5c295818113120d94082858d007a117463e89388a0f434c30085970b320e741cd8a531272141623c878289ff203c4ad43b7876e13fc1eb88d489ff0a34145887a89f70f8c05986e70eee0ed227acdab1ac605fc5c244b38cb6237a24cc7b711dd0cc61af849900fa0cc45be449d828e07720b9c765031605cc5c6444f90ee021c488443f9abe36a40bf8b80852320e44eb416f852205bc0d481bd1be505be60381a702dd0a466fd8c35034a39ea06dc43f01b6228c148894082c33abc0b08e9e889714846e744499b1e18c46cb443f81b625ba211cca3192e069c64344159dc6195476e44139c6e2e8c71d81611b790b9e436808711f50b8e173807105c50f46129806d132203b41a9c04b003d090625081458f4a1552045c08b0942123c380408b881e0d3c791849d091e09040a280390116167c457808306ee0e7c4b28b3715122fcc5a5408b81160d4a120c52f07a10606209840f0c02060431a418d8b3e085a045c40f069e3c8c0a290d30b3e009c0c68145091e128408b82db03ea082c01c842321a6127c207834f1e46053424e84150892112c21f88c72026071c0458241073e1794305829d165d10fe1a7848f028a128408b80e50416009c8a690d3081e3c8c21f8b33150e2c1459e8a7f14aa02dc21b443f828a082c013859f081e0d3c79181a7164a2c0c5428519162d10de177802f060220943a044238942127c13e434f9e260d3a208c40f004e260c18b841087a30cbc0a2434f87a21284247834e87a3108c0a280270942111c247843d229a0d841ad90d5022e3d0c1e8813d18ea2c9c0d38b4488470514869898287a3112421e83d0883f009c208c41114ce06645314411834a066c57543f1a28a2d5213cc279034a066c71d41ef83de438a1d9c70f033606c470143698e1e066460642df85be3052170cc110b8a30fa16fcc250332310a16cc5050b450b5e2eb8ea885a70dec318429f9c0a20ac71c41ef934a434c14f81ef05be1b5214fd0d30e0909b61eb88b283df434c0f7821c84cf386c0db885884bf009c0cc8af283df14ac2d185890b1607bc882840f0976097c03881690072099c08b849b1fed099e16c901303b1097e29585a303de44142c5858d21a6103c434803d127907be2c5858d0b421ad40c081ef007a434c49e41ef887e113c434914d0cdd060621e8449164e009c3378199033e17f48698a9e82d307bc12f8181082217fc0388bf705c208c41cd84ff0bf2031c357826704da42fc16c827500fe020451f8203003e110422181690a9d09b65fb823107360e7427f84fb09f220442d2868316ae108c08780810b661104221854f00aa013c2f441ef882206042fc86b505c214ac0388bf70c6a1f0c284861712720b4c16f80810b6609d40f788e505ae1ac212fc0710822060417088110b4a097c295826d0b4612ec308425f80e2097a136c52b0b2e262412e821284bf2fdc08782b2830301c45fb841105c216841cb80c707363fbc2c5872104da099c12f8ae909660c1421186b91de6110422190cd083e1a9407c82d905a628c40c090fc84bf1044170807117ee20442d2826d0b4214ac1d0825f021e0204171829f09c503e62f085d501f20da471f43a184da208a1b4c19f1b050b8610e82df05bb01c415942d7a19a21cc0bc804f0d4509c6139827116ad09b61ce85a0830f020403f801e82e314cc8a2416f9cf606a4617415597262e340d38b86828300bc318407183e60e840a0815504da01c416b82e105ba01340b783b30afa1ef40b8814706d207720b8c70b102e1f4c0c3817084db28c43e3826c82ab0b840268141074201c40f982e105ba0fc41ec83ed07d6055447e84371219055616e82e103e601c41d083c702de1c8428384f502aa198c10e857d85c21fea283c07105c20b742ca83b38ff60eca27ac3b31e2643541af43f184da16840b7cd2919e613d4283816f228e33a20a0c2e1009a07cc0a086b7074201c417082dd10820fac1e3857d0fd2240c27a83b30b42434c1f8484187420f1c170900e8fd30f641f283eb108109b61368a3107ca241a1d0c2e107421fa43fdc52f0f2d1fa617083a103e61ef455e85488f2f0eac0ac463d977a2ec40be8b8c8b2b07cc3908f3e8a933404698819f19c9151e62d8c3502fa30021d0c3a105c20b743e0889702b213cc03882d70f76151c29a81168a8f0b8416e87c1112e056429484f300e20b5c3dd8b15042e0bd485c831c8a6b041408089688283133c0a044f589ea34a2283cd2919e605ec5b944f599e605f46a843ab8072044a18ec3ab063905c666d817b16cd05964cc859482632f7c2a381b911d503d6388870b02e226ac27a817b034e357a038c1f305c20b740e281c302ca141c07a8131024a264404180711e4a1fa415284098a6a10240d381b91ad9102670c819f1b4904c60e180f50a0e05940e281f305c204c417082dd0f82225c0ac84ef02ca1022098c7fb12520134639809f007204e404180710fd103d60b282e11276071431e81310a0e05940f982e105ba3c4c2a487c1112e056427780f508131c4c7b7912481eb070c0e280f51dfe29dc8188b490812006a31ec50703e60b8416e89af0d721f0423c88970f2e056443282f509de18f24d7c165074126ae5bb81a7170123ae4758bde8a0f07cc35b82e113563f2c2be8165099e0504283804d1aa1) (ReplayFast.packedGroup 6 0x68c27483ad0fed02460ba860b0df60ca4052809106da0ec2048c4bd00fe26fc0ba860b0df60ca4303832f014a01742ac84090122004440c80b9152e006c77e8b49012a04c455480e5062b0d7c17340b9814a05d430586fb06520244080801110320cbc2138559097a01fc4df84cb0bea01740f9838b195a1a4c2ab85b9012a077436b8a1901720872048c32f084e156403f8081137e132c30586fb0c0e17d400f80d101221174282831508ee1ce218ac38b00fe0204265831508da03bc029863b007a144e34981dc8a0b007c4bf87a508da0c5222ec01f0122102421384bd137e132c1cf801b0cfe12942f28b49038e04c417387a501ce045a173c1f305ce107625983f184fe26341eb899a85cf13a436482e686b31ca4350432982ea01740f986bc82eb02942ca41419d5a327c04f8bc281c305d475d40a580ba18042fe85ed0c06029419783f1115a03841bb8597073a0e6c529808101d2435c2e685b70ab2070434e83590aae0c841948065083a11740a08cb2883b3ab475f8ea310ea14121f8c0a5076e0cbc0f9805d0302180c2f685fd0c0217341f8859707360e741c6837704a226fc03f8081083a03244b5810501ca14040a78abb0bcd140686b8501110e11747568ebf1d4614163a986308a03224c0a0cdb11b46369c27a814088bb067c2b143f1937e0fc420ec2bd053a367c4ce8e9887e3094408285a30b16163434081c707821174133c317078a1f0c42c826707e2067c58043f1912622446d143c59b4e3ab40cf8e1a81d3054420e40e18c0217b41e28251101a00242d185010b161634104803d04360c243e140a58c02432c30085fd0bda180c0c081130f66239c07080e904a21734789808b02b200141d787ed014a318c62c8c531806317419d86ca814b06940528e1a876f180c30084730f2903d6388832f02dd017602e815301ea09842e382611bfd062e70f818b173d0bf60dc819f02a6122c0c58b9c80bb1a2c02e40af865e0fc202ec3b70c0e182402e8d9b1d5a0cbc8a288e080bb0edc02e86070c1203d40578da705fa0c621dbc05d01ea0edc28982fd884a077c13f891b12422364472845b1f921cd449340afa28a0cbc78980f5084a1e5c24c826105fa1414057890b0cc230ca289c1f311e90ede2af83b70a260c622afc32f228a15ea289c6530b9a361c1db8d931b3619942fa86011b32365c6ca85130a72160c293855f0f0a1b343b585ad075a31ec0e181c71ab63634146815c82ff070c0bf443f838626ac0bfc48b087e05fc4d0405d80ba163c13080f50b8f1804388458f81ea01741308d8a80bb03d4197914500ba1e5a2bdc2610af50dee1bd80a517710dee052837b17822d8c20c8a068af730bc5d880af014a39da02ec4991e26109402e82610a0b154c34681f303be0bf405783ff00fa282c5098a0712a2116c39a405d89323c4c13082fd00b9126678984bd023225cc301904e80bb2d4c0ef80af1866017404f89f30d0e27a21dbcd910c16366a18cc1f311de0f5c1f4849911da418c47442319016343446941a38dc2158200ac2430302005409240f5848603d43598181002a245207ac243002a090c0c08125048608c40048ad7048626fc2128319046209440c08105076e07040e381c9002a0494098821d0426109c08890fb04e63fdc019903301ea0bf448a860b0c0e10241e1848b05ce1b24199833b13562e640d18bc8876f090c2628479063209440c086810c7e14142fa860b0c0e19b42ba83b7228a037c2a7c42712ee1e943218aee876f090c26285a9046206040f99033119e153c0e180150786059420483c90582171c1db4015802a0cbc2a9814d030215ec30385f10a0a163c24b89308af70cbc8a28015030215ec2f4cad108ae0bd22bdc5530d1a07cc10788f30af60af42c4c707218115ee496851f853a302a17ec5730a3e1e3a00ad145065e3c4c18c818103e60bf44df903309c6291c0f9818104620c64789832f228a056417e89bf09c62a5c01084b90c0e2fe42bd8015218242e47de87ed0852071c50381b7013e327c0d38ca4897312e42fa82d3074e13ac0de81a5173a029470c44eb89d62d646288c57066a064c480842f048e2342275c1a7181a303c5a783790666064c47c42d385a630ec5aa8c43187a310461f8379032618c2169c4eb03523abc75b89ad1d3e0b4c75344eb9c0a02945cb44e38c12182c03d84b98e9a0e9c25c87ed0592064c49244b9874e10bc27581bd034a1fc224bc49119dd0c663cb8181127508c60c08231063212e4197862903e612f44df808100fe131410984e30b52043c24b829d057a059224bc69f097a080c24b800d0da62aec2c444b9824a3c4c8a283a3015f182430580ae863308c4153818103e612e40928f1306321f0225cc251065e02e45548213081e12e452985e9020a32b22f4d11515522b5c25c8a530202294205cc6150c6a11b418282130b8a082405c88988b8b19f42d9c6bd1229165619789148b1315a43b3457d87463c4c09245218c12182c3344231830208c40928f13228a03b418cc4bd0631141e35e806884630cbc10e4181830208c430085fd21961c6405742318302180c11884bd218204644b988c4846326fc30088dd0302180c8658f1321aa14bc54b90330b4605643e18fc7000a001c04a881b0fda099c0d28c59013e2f6a0c0c4c50a0e08c400490d30bfa)) (q (ReplayFast.packedGroup 6 0x4341e4885901360b0408d81bd1d8e21ac669411b9892312c5f28c4d06f22fca04dc09b109a188c61b410d823606f40868c3282373b4c6ec83f917e904360de83ef17fe05f45fa40f19e260e8c3058fb481c3038402b801303e603c4283862f04c20872078c0e10c02432a070c0f1002617f429586011f6a03c430180130a5a17f400085ed0b3213bc374816b093a0d7c300805703e6173407083c50cc21402084c29713bd03c60788057000207cc0b28109053a09842e240f1843a004c02b862f01e104260b28bd1053903c60f985b2813706f4648809b1d11032673b877f185d02e675c8c450352383202bc0570df50176860812080af182c46e400183e60af426d805d030207cc15e82650392071c009850f0b9a02e43058607021a3c4c0008057008a39e473e8df31cee08c464640579bf63a347458c9104623a22022c1a71bf237dc6418dfd1bea14e42c183ad06f21192000c1f30026071c0e4805d030202e40868533227e022c78986bd0ca6181c30582bd04ca070428784f70b9a00040ab8056800301d40008db71c0e3214022817d10dd000603a858500023a942118eb10212234c1d687a8800316140648c7f192a326c649817d06f22fd40008630819318940358dcb1ba2145c0ca40759b9e32643128eae80af3c4c32982bd01e20e9c06490c100ea007c01f811b034e06f46068c15181e015c5ee411b874e046c0d28c890136386208dc54717ea3002078c2171e262a6415e828304e6080c1b9811b097a044437480f100ca406a078c4751ff203c208dcff71f12046c0b98245114a047c4ea4173910a01644ac411b9242244c3ad8878821b07cc00981c7039201740c080b90d7a18bc10e40b9821a182405c86690a66245205cc4f709e613bc32889150a66055c15e854101922454789808b1616201410b82730542046c05c807509c61da400f411b82223412086c97b1229024664b8c7f12f20304649405d84c2004c048852d00ba166454b8009076e14bc30185fd0c0207240e381c109ee07cc2e68267078a3e5c1b980330a021984070d0d702e613d40cf818a812301740f982bd03920704009850f01c23c4c2cf914d04160bc413084db0b9a1af4048810d05220a840728445060a06dc7688bd50672046a0dbc1a7036e28b2148c2a101ca1114148830599ae3b3c76e85191ce50a462ad811b034e385c5cf80c11b71046e7708ddb10a22f52086c9270236043443c411b923e21dc46b908f123103860f989150c161bec13086bc8173201408c405d83e60af400a820b0b1100564bb90ca802700540ac8005228a3c4c0a680070c1618242fb8013014a01740f980b9115a16f408d80e1017a044c0bac8a513b601e44ea40e1817a03840aac27f0226266c0a0c5c3112902e600a8f13000e182c1e3801300ba07cc0ef88dd137e044c54b8499017205043eb8151947a01e446641418282227c2bf889d0b6a1cd443c824b1195050644f8113024f23044af40b98522227c4a1889d0b6a2292048cebb1cda3b04751851919a10056003860b002901a61ff827f1336146c09340318172332200ac0a5002601a2003c013014a049478991450746005407a821105e200c42148a07036e001c0e281cb0be21f8c0d28140800f029400981251e2600c40f9805d002a03d48a28151041602444df8553000e0484402827c82a316fc30681510aa61a720a8c44308a60d747e84121857a147a018c6fb0bea02440528013024a3c4c00a80f5042200c409082830c0e45141af82f1074601740f981df137e227c093c4d50efa1cf416683fe824326fc00340b99d4e3a6c28c8eaa800f02940098125002a03d40ac8007000a0944045809503ba1b5c0b5854b143224a2048c0a50026049400a80f5041608440a681f30122071c04982750242302a018c0a5002604948a28f130c0e0d7c2fa801501ea082c10883a3029a01740f9803104ea302c05c80910126048614e8121094616e42ab41218bca1fcc2ac40b9814a004c092801501ea082c13a8f1304220bc48a281f310b210740104031824a451407a8211006102467f583c309460dc422983250c3a142a018c1c705063c4c303835f05e20e8c0f989bf00621f947f5403183be21641e482cd0e763d54775889e80430dec3f34013814a0cbc0ba85f50c16181c37d8329099626fc009880d0dd2024405c81c1038e1a4c21384090262048401084970fe63fdc6568033062900861978427101a0084019891d024d008619786fb101a102409880090b9a05447cb8373202a008404f81550c26122c4d582fd0372067c33080311c290546213812786ea24ea090c4a50aaa0f04019803b062902e60ba85f50c161bec1948013101a04842ac80b9094e1792090c6e9137e13e433d816b0bca114c7e390ff03b902e60ba85f50c161bec1948013101a024437489bf0996181c19780a503e6156421384090bca128c2ab85b921fe04c40ee86d70172048404f8612824300cc03284d108ee0d6c7bd86f48173203437d841d08ee0d6c1b1803b0dea134445540918562041434086a0802705d430586fb065217d40528013056204841ac401380fe02044df81750c161bec19486070bea0cbc052805d03e602440098151029e1424204821b0c6a0c1403280b90cae071c0b2812709d20bf421f41278fea049c3ec40b9829e004c04a841d0262) (ReplayFast.packedGroup 6 0xc34046804d074601fc4bf404d809a35346a98caf019e351a048c09104fe223c1f183d71301008644790d109a9001e06481f3002a182c00380e104a2022c37d86bd0042451401a871300ca15e4279804b03ba0adc34b82090f4a03ac10b40e196fe4544000408d811a0dca010c1f3002a182c064825101160384197803900422dfc06b81470d7a13c415384b71fed051e00a814d00723c4c0f9911d0472006c06e8373083a088c0a3827f130a25f43f588e4811f03fc0474021937e000400a80e10192182c003825101163c4c0ab8165004204c20b2c4bd1fda0e7a0abc00122a21ab40f980150c160324128808b1e26077c08881311dfa1074111814704fe146c0b9899b13462c3c4be41478e6623d2098c32f09de00e437480dd1fee05ac28940e1802a3c4c0f9860b0c0e032400381530746044c07080010d5a26fc01090c102aa10bc198807481c3154c06481f30c160382003c60b002a07cc299859f000e154c070c6f90df61af2064c6a70002191400a8f1304aa038406487130237034c56840e18c0e182c7ed817106bd032635380010c0e005402ec25510ca083c11e401583e6173400a805702ae17d430586010c0e1024213848b00ba194c35384790002087c069825b08f61914388866d04a23d9c04f813101921b3c019891d0a9e06ec2ba832d0b02038429c83ad0b5a1e643c4872b0aca09341f8846a81c315840d181a7037235ca064c09f02623d9c23d8479081207040b289bf01b61b3c019891d01920f3404383d7116903263bc88b307c622e202ec0150236017406480db810201fc0ad40c9802a017404f81570bea015c0f981dd056e1af204fc2530386071c0a383a90d9d017608d825102ae1804303848b0c1610242fa8057002a07cc009800109de13cc27b80c90a620e2c1cc830700ba059404f80e1067626fc74b821b0412004440c851b085d027e098809f03b9017600984f30002055c30084270d260ac4254810100b9032600984ef02ae1804305840901b604c40bf809fa24a027c064417f8236036c82081570c0204c4305801b0c0e004c29b84f709de00041bb8251091610242fa8057002a17340ee869705760ac404084bd00fe0e7c228845d094a00445968117041a1c440bf832b065a060443a853b089210cc225418183e6055c30080570c0e122c30584090bea0fc418c818902fa35841d689c482ff055c30084270c161024303805708b2134423b82e681b7055c3008607002614dc30f860b0236006c1858001091610242fa8057002a07cc0ef81c7028e03840b285e506be0cec221845708a618dc7d689bf1d2e414407980db083a10bc12187250cb1046e0ab86010c0e122c305840900ae0054374818b002613bc0b58181028e404c070803b06760d7c08d84e905fa05fa0c0c18b002a1ba400984ef02d607cc0ab80570d7a0024300860b081217d409881dd05622b5c04f81810191062e0f9815700ae1af44df86010c1610242fa80d304a608e432682b7094608fc0b28621038604c41e0803f00d301a403a4157922a055c0c580130a5608720c5c25102ae08741098617122a14ac42280d3002a18d42078a9709763e341cd810f107d055e12989150bda0054009800109e6166429588ad02ad0606072893a82af002402e412d822218445ab8374823723f41f188f881c3051c064c613135606e40cf8b9c812320c403ac89b136d01a6034826d116901a61478287010e0a2c4c089fb14060ab43d5403f8d4e0f8c1e688b90d2a2872010c021022612f400085bf002613cc004803f0c0214bc456805d8412086a01fc00100ba1254010803f097a1ba487f801309de05ac2df80e103e607741588068806300c473440698c9e107409c40218236181c300800100ba124c25e811100d2008202ec493092216fc1de83c108a6071c2f24021802614dc73789bf000216fc27b866701c207cc010805d038e05bc5e88c0b0242036a010c0e5041600840188c2c80bb26fc07080010b7e004c28784f303e617340648121081a04b40ee8075056208242bc805d089e0242096c1c116922f4430c40698026046c30086070a6e39bc00085bf09ee199c0344121849201e434a9163136d01a608884bd137e038408d86070c02124c24880010b7e004c27781f302422f442f28453077a10740349125115e218c0ee4121822212f44df80e10236181c3008491091e000426581f3038e0ac434b8feb083a01a401a80e719e101a61d381df00d2088c12184eb004612e208dc0010b7e004c4bd81112195038605e8000819f106442c405d8c7a1c543ed809f084500860108858800326fc000403f819e04b40e38fe0800307cc02b803f0026038429980010a5e1af473785291e26046c090827500ba082c2a041219d32334475189671d81017602e82c1023e3b4466c8ee3082a10644e5411f834e389c70f8655036d046e14e8e9900bb3b240d38e12807f004c277800101c214cc294803f1f6a17d413082f508ae017424e85e8821b00bc5f9873f1d7903c673f8e7517e6330204dceb31d3a2fcc665405da24a2b4201fc4790ca6004c07085290a6614bc78980570002143c0f985cd01e2055c13084251f6a0bd429085f508a60d6c02e85e909223d5c03283bd007e012c04d80c9021a3aac61e8ea71d3633241bf8bf2821b0f2442c831b160e088417b84fe8137)))) (q (q (ReplayFast.packedGroup 6 0x2c847b28dcf1eae1e4c081832d06a23abc73d8e9f0a2a442c3c5872d027e02d410f824e81ab0ddc0b0409982a638f404c80d5028a2efa06ac1551cf603ac0718e3d01aa169c58f8b2102ca3abc0bc8dcf009e075c1d74165807e453404c4155807e026471e818f02dd026606a8c991c7a026462040d5807e03545df8155036a00fc06a8bbf02aa070c6e7817b1cf61514015415582aa00e40c881771d5e373c02a913101ae231a06ac03f02ca054c71e806d029a03b406a816fa29a3aba06ac035019a012c0328477163e2c840c781791cf6373c0e680e5075e0354117831f21d905960a981b482af0e4401d901282ab054c71e403f82a600fc71e4153805601c475d4147883210da0a2c19103063abc8a68d94827f00d489284ef02b104c601e870482432ac40cf8b26821b1e3464540f78d6a1a9c43f86b30d4e211c35380f7119a269c4b18259084a28ba07bc0f710ce11a43ea40f7821a109407b410d88b612b4794908d126d03de4aa8f21132903d606887a501e503c613082f48003000425840ef800603bc71281bd183103be0d284b481db00cc036835281c338e43f08e3e81b720ec46640cf840a142a064c1b118b9030e72881b118a502fe2cc85b6817337940d38e38816b12c40da832f229a14cc04840af83322e72052c09f0f3a06cc0d385db1bc9027e04f85df114d027e75285dd1c71026e71e8eaf0bae3ada048c37d0122248c28187dc81230d0c0d981991c45023e6f281a5183d022e13c82e080eb0b4487e83d9146101a642988491461017650383e30099015e12d8864809b16d424080f6808b041425e8762804b00940148be6807f077c25840318096013c0e9402b800e07d2010c02111ba1bec47880570bfe00bc015813f08e612dc2638113022e2c8c58a80ed13220512017c14d096100ae01580210dda04fc23980bd096e131c08b822d022500ae01580bd09b63e2c404402b827e008447886ed0df623742f9805708e612dc26381170226128401580ef0206076a015c13f096e045c253811311ba1bec2ff805708a20eac6bc4021827e12dc08b811304c226cc26284a71322114200bc79b121206cc0d58da4802b19244e183eb1351004e40c811280130ecc1b440078002005429780a516fe001c86986011f16005a003c0150002180c86a90d30c02239a000c057000e17d42f885bf00023edc2fb81c90396071400a8f1303e617340048f4b04a61eec4df802102e900267078ebb1d6a3a8c6ea8c9f1f7a14441998cb104a615da003c015000e00240098f130e9a3a8c2cf914d05e23b041298cd108fa10647da8a2c8027005478980130a66000434285290012001c2e68e0f1d823ad475f8ea30b0e14e4668802f0b5610643cc86f10185002600380090056038400b8111054100ae00a800701c20944004808b029a07cc0ef89bf002e0cbc2cf8039229a25ec7da802102ea045c25385551fee1c7c1f989db114a23d44d886e51389008613f88951336268c03c82a0802f26fc0f981130aa6005c0aa8174802f0054346847904c21c64367800080132374003c60b000e002475b8e0b0352310c00a859f1d7a182c7548f131d420de45f98cce8013182c37d8015005600e42cf80210c0e182c0a681f30b9a002400080d7011e023401f804d01ba0cbc2878f130062005c022404d81b6017435e40319e260bc4197850f01ba21644018017006100fe12a86bc806303c4018890f075a26d41258904806300c464983ad10ca27fa018c0311996319c29c880b06660a02018cbf3021a3aca00bc0171d4a3aac0188cc91d36082c01784191cee030c32a86f70ce2189a00bc04d075a094c43283e3143a011c45c4009802a00ac1288f130b3e0cbc28780770042181c305808b029a054c0f981df0b9a1a1434489bf007e002400b81310222193a026cc9906f2324a00bc37702ca026c07880450a7203941af86c9085e0b3c39b871d037e160c21585aa8013008401580150b3e182c0a68689007e26fc34280e1065e143c27984ef00ee181c789815303be1734121821704120c740088017016a0024088816b06ee3bf404d809503ba0a0c022804d02fa0c6416587370e3a06fc2c1852709da243a026c31b1b9202fc65a40459d5633245f98e9a807f26fc3058015029a1a24789859f05e200e430381f30df2035c15b809f04a6124c253801b011a045c01f80451ced00fe305868910b22c1c01f8069193a324c20c8c66808b3a947558cc91d36195420c8a2c80570084303860b002a3c4c54b875d0f0e3c4c1d180450056013405c807500fa281a03ac419100606a474f404d9e2614cc10880f5228a0b4a022c75d1e26310461d8c3f0a220de4199802f140e0bfc3f387450a66083c37980af0dc630aa010c60b000f001c37d804d002a3c4c303860b06be451429984f3006a07cc06480e1029a1af423b804512660c3402d81df137e19fc0728aaf042e024410482390aa601dc010827f00ea229434a89da808b013400a8f130c0e182c1af91450a66143c0f980c901c21734008801701ae03944df8477126602540678377024201147428cc317e63a3a090c12104fe0b244d1412182e619744ed40cf81ae00240b781550242276a026c0151e26181c305835f228a13cc01a80c901c20534026801701ae04043c8820b0639013600a8035029a404478991450a66) (q (ReplayFast.packedGroup 6 0x2ec78a41c58222043c1cb85ff1116071418b834d084107161cb85ff09ba0712083c0bd0ede041c0df839707cd072e2ff81a88393434c671802b0dbd071e2ac817682470ce471b406980d2048c6e641c588e206320a9c10702a5045e71c8e3b066638da083c107022d070e2e985cf1c75070671b83cf1c9d06fe1af83cb017906f619c80bc83770c7c05e4167856e096c069816708f219342b741b991c602f20dbc46f0179042626f80bc80e301c4084401580e200520bac07102e906be03887fc835301c420241a780e2216a0d1c07104c5067e0388238833701c4573419580e220ba0c9c07111dd00ae038802a832301c44a1418f80e223b20c6c0710d85062e03889c4830701c44ec418180e227520bfc071139905f603889da82f701c44de417980e223d20bbc0710d7905ce03886ba82e301c435f416f80e21b020b6c07113bd05ae038888882d301c4452416580e227220b1c07112e10586038896c8177262405d415f8fbe05765aa8ba303362e5a000c00700023c4c5fb415b8bf21b52000cf13073600020aac0710919054e1af80bc8297050c074414780e21b0c39340e989ee0534074411d86d63d7405e411783c217fc1e540bd817a22c44e78116817b02f44fa811d13e6051c08b8145132e27da0a2c1430b51047608b86a9054e133c08e8975028e045c26c89eb050e0a9c13789e8823b008408e80bd13e904760a38145023902f605e8117021625f405e814b012e27ca0a5c155028e052c142815282ab23cc05ec8b1022e055405e89f282ab045c0aa8641028e052c145875b13d6056c1c3897c82b741bc1d24155828e052c14581538f4e27da0a5c14b1295045e08b89f88297045c4fc80bd029601c406982b90c9a173441e88b1010e27ac2e485af0d86098c24f867b0cf2096c42587d10a15052e15c89f307da052c3be8eeb0f4222c44f9883d13e20bb44fb414b828e0ae438188b1044e3d244be413784fe34e208ec15313ed045e0108147023a045a010c0710041045e4be811713ea052c0a381e704fe04dc6874117822e001c0aa4117828e0afc08b89f682ab01c40a58685028e23cc78f8261057a0b0a0a5c14703ca052c0388147004204720a5c13512fa051c40988b0828f01c44d8411d93e6047477587711e72288408b82af029627dc7b3894a823b045c08e8cff11e627ba08ec10513e6051c5a38f7b023a22c20a3c9f3028e045c7b389ee822f27cc0aa89f301fe3f8c09a8283028a045c4be84ab1a0d05564cb88b082a73d9c4f981430b5227e44798425028e3bac3b88a211e72252c0a5cee71161051e4548949009a274442a41458ca6051c0a2898f129505164f9814513f20a34123840122b9051608581451161051e45889f7028b265c4f9413d81ae04d440a83d109f904de03881f4826301c43618002820f17e42fd8106824701a46de81851ab5048630d86150435047e0b18e42820f3a8c5e183351d59040e2aa883681df041428640ed8c82251205bccbd161a02dc1078e2881d708441058e411bc238a465e80b7028d038e27b82d8819b033407940d980e20a3c0718a35008e283406c867481c70a1c1478883132e0a3c14582831e96258206cc1e5051e036408e8a3681b301c435e802b1a3501ee0388bf70a66084439386c30cc601c404587270d7e06d4391867b10c21c840ac8005228a3c4c1bb823702d607e403d84050e1e104c3ef83391205026e0f880d90136366a06cc0d921f1035606c8e66818b052c06a879d032602ba038c13d04ba01c417140bf834a37aa038c29900e1026e0d7803881231c8c2c5858d099a107c2544071813601c486990e280e301c40b486d480e301c4434809b03de0244865839b071a0e5c07182d505b61ebc01e80c5098a02fc10c40e380e224f2062c397073621a43d788288137026c038891501c6026c8a680eb02220b6c16a80710a8203b410786691e260314077811f000503be01c84151c4a3b247718cd91da209a420c899281db038c04d80eb05b60632075c09b00e20a82057c0eb015e2eaa075c1a703662e52071c1b500e203ba04dc09b0525035606a81a7033238ca06cc1b3024503566ef81b31bf502d6434813081330dbc3a540918242009a044c22b0466084a034ce471c7605b46c9403980d2054c71e80391d6e3aec2f980b5080901a605a802102a638f40f480391d6e054c71e8ea7014232640548bbf1a6a07440728e7b02a638f47538d35014e310475d80a1193200bc0548bbf01da012c05a80391d6e2c7c5908e95058a01a42f78eaf031e170487f84b3020e073c19684b11b9e088429e815d0e2e1db42b2820f012101a603483bb007a1a4435f403f8202007a01cc1531c7a00e4753803f0b4e029c05080a903ca310464c8bbf228e026430786fb091100e60448bbf02a638f404e8c990146310401f80391b9e3c4c8a680d501b900e60448bbf02a638f40518c41013a3264036803f00720564277815b0f95022604480b59d76026e09e82dc813300d40a6806d01ba2bf437f90ed054604dc06c408981c6373c05a804b02a606d401f80350132169c1aa8089065a0d44757809b1d3e14540af837701b9038e01f814d02a606d405a80ed009600d471e8099163e2c847ab810308ee03341a48e7b075e11640e682351d2a09d45ba82c511b502d60a981b5007e00d471e8099163e) (ReplayFast.packedGroup 6 0x2f61b180bc82630d6c05e412d86ba02f2095c3f7017904a61a380bc824715cc05e41218ad602f208fc34b017904462b880bc821b0d5c05e406180c202f2031c0630179041e19180bc81db0c8405e40eb88ea02f206ec255104d033e003870c8193008406481711462060c51c88c91476426403c80d912ba350c31682a911ee267a064c8c9084a28ac51884ad08b603244ae908d147503260c18171005611e43678fb701a60954322815501921164355834b0cd503265888aff058e2c9a062c5cd0319030e1fd80bc8173063405c8195103a05c4518847904c2030c0768160818710940b2819520de059c4ae40b9831a030c51881710172098423c814301d9030e0b880c188f6059a05cc95d103a267c05bc259067d027e04f8038811f1e7401c8e3b033a381a013c29f011e06c40cc8c0e802b451c223834f004e121c1df80bd016e07940cc8015163102de250849f15e22bcc19988bc80530d7c05e80b7017200a45d340b986660cec5d240b786be02dc05e40a98006030c19c80a8816f394c5d483351c9902d673080c91d6902a65d681b116b5029e06390cd0666045c3a48d7a814709fc001409d86be06f2044c0b9154101fe1fa80bc80e701cc0c0407588ee02f2039c27f133501b62ba863f019d01ae897855480d312c42c5858d10221694254405f89622fdc2c5858d102202d2027c4dd0555005e19c83350266181400b403b965606cc01d404182e2026a01dcb2b03563682014ce4b0672394a001c02b0006013c0208317081e1dbc1cd803b0b42261c02f802904ae17e48a686d48053013c0018041073600a202fc52d053611341918555107d014e1b080bc808301040df80030a46014c001804f00d601a45768aeb00be343a035c003009e2924525805f16d901a605481a116362c6402fc10f0741014e00185f91c863ab40548bc28083000c02783970052013c55e8002805317fc19b4003805201a402784b100da45344ab807f017a38dc01c8e3b0a222e8c02980dd039e0ddc1fd8e3f0112130c00181af0a721d1c32986d0805301a46f0810d00d62e8c020814912ae38dc02784b1229a38ec039802901d60312014c04f00d22e8c02089571c6e00a4258914d00fe017a039cba31c6e00a41778e3b0db61b743628743016e0c02036c4b100d201cc7898e3b1b7a00e403680c11c6d01ce258914d009d01a601c806d0962014c027809d021a055c8a6806880a712c4027914d1e2606fa027c15d023e057408380a7036a013c1c9807501460c4c5fb89c7099a01ec0b881310122218432080730252068c02983b91432262c29a40a3878e13746ae80a317dd029e0da80a70b41041e57580a314cd029e0ae804f0bfe047a03ac38f0bf617fc0534069835206fc03a8bc30bfe01a401c4075837e027400185ff00720674086807501ba12c203ac3fd00ea02f205dc3fd0179029e1fe81e10179028634881708113070c71f85dd1d6101fe5d181231c7501d670383391c0501b65d18069833a2e5a027c04f08061f32027cba31776029c5aa40438bfe05c200fc177090500463da8170800b0014007c02b129d00160e480050bf2003c291810f0056004457583a0802300142fc81a8801f131c2658170800b00ac8698005098e13245538aed163a06140d481e50bfe064c0c783d716350016002802b001e06a46f0400f8022008400740118bfe00ac0a9801f09c9003e0e4802b006600440078f5715fa29ea008c0e50989003e088810f0bfe039c008861121a6039406f8213043a14ac00789891f9e190c0e34011888e103c18b835a801f14ac088810f0c2204b44c484a30642190c7838176800b072400780e7001e00ac002801115fa29ec00880210ede02f4015840b0352045a008c00f0056434c0e480110bfe13741a4888b102213440c6864102e1004601590d3000a01a40e48111021e0044021806d063e44ec1ad839b009d01b601590d3000a01a400880c7004201d2027c30f0d8d010e26384c900ea2c6a008c02b21a60044553819715d9004600781c90222043c869801117960d6c4998447064204b4308812101ca052c2f1821c802317ac007802b000a0724088810f07360c3c0d6852d068e1844008402d8cbe1a5c0bb401183aa039406f8021098a134434b882d02ed003e00281c90222043c0158107005a003c0088043037e0d8c797839b061e14b4226832321fe184409590470b3500462ff888b0021003e00781c8805b0724083802b15da11dc083801109ca06fc00fc06d073600ec04140118222043c1cb85ff09ba3e3c2108316800b0724088810f0056007c5768aeb1c7618440168107001e001422a8fe506c60e6c2968310801f11dc08340058392041c088810f0c22053c0278005001e0044191873906c211642ff84dd0a5a156431f816e809f1b3c1d7402da1a600ac6bb81c9197a00b45758aed01ca013c716818901ce037c42e83af0e12087c379872d05e6093c20b86531271007e0e5802b21a6031c0e4801f009e04d407380331eae044408790d301422b24044839b00fe10d40cb809518f50226027802100663d5c01590d301760d6c18f86d7054a43fc2f5808903b102ee187883e803f053c0e48111021e041c05d83c70152010c0df8a49149601b402a839b0076007a05dc1c9020e00ac86981c5018d007e12b83170a5a184400f84550642))) (q (q (ReplayFast.packedGroup 6 0x104420f8025090e04da027c0450076148c0b3814f02a6164425e800f0aa2000c0668099020203fc027811d1f5a0fac1938187004d013e04a804b00aa0754051828302d2062c1ec82770f3d01164a781b48077001c02280070526001c0ad90d30e4d003e027800f000201a401d894f01a101a625e86d50526434c054404f801e001a022c03b096200048a680d08087010c036400f829a003c092804f0a46042c08a802b083e1334022404f805606d2007c00f0056148c0a78115009e03541c6839d07360fac001802f01de055c034854302aa058c8a384470259053600181e900562bd457980c701120534294810b022a01120b7c1b7026105062e685ca803b050400e41238b9a1e0200ac5cd002902de09180b6824b1734092416b8b9a101a008c5cd0021046608c80b680af015c05b406d80da0072039c26500e5059e2e6877a808b011400e416596fe00720a2c145016d000600080b682c709c400e40f7816e099407b415b82b602da0b0c1fd0039057e132851a82bb173441a41598b9a1c8a0abcbd10039054e2e68730829f1734273400d801a00720a4c9470039051e1c3801c827f228405b41398d020072099c821003904562e687208217173443041058b9a069a06bc6ef016d033e06780b681ab17347ac40d18dfa02da066c5cd1a15030e4c7801c8177042c00e40b5816e19cc00e40af83f60072054d0c10039028637c80b681373e0c00e409183360072047cf49003901ee132861880cb2f1400e404f86ca0072021c569016d01062b680b6807717e405b403584f60072018c27d003900be082801c804717340b940178b9a05c2004c2a90039000e0158017036a00840158017005e1c9c1c784bd022a051c021864108f200c40488003006a04ca001c0170056000c0af8023001100c6320802f002e00ac03d813901e100be1c7802b002e02ec2ff85990bf61b5405a91450151005e0aa83970056055c2588391209e005c0108081005e0e244c18293007a00ec0a480a100621a4c0c381d501ae04fa01dc02b0075005e010801700560e5c01780410f9e0074051817504c211e456880cd01a2061a020c39519f900c60158031100e1a6c89740178042041400b83970056260c0aa8806802f005c040802b072e19f40a48293007702ec2f9912f00c9005e0828397072200ac001808f11fe16ec2d8803b100e19f40578017054e02dc0f4804f01a9005e04d8017008102be01580bb01860102047d14d00060e5c1c8802b015e023c8a881530382053c19c80c30291055e1cb802b0f9d00260da800906ee1c9c2ff818d00f6194c34783d50a3a1b641814153836a0e440f48199036602dc70a814f81760ce41498605011d05260b882928283132c33e803c817f02fc16f41398a46056c02f859c81b7217c730407180e2215c06d40e1827203842f085d91d6104f6322864d02ed04ae09580b682770d04216834481df03bc00e40f384a6034c0798ad10f61038e6f28e391c5603bc0714125829a139c092413981c20b5c752401180220632091c123025602e209bc3eb0259014e8198052825f138404e83eb036d0426325801c81f73d9c00e40ed80560aca074ce97003902762a48d011a620acc09c81a521aa2fc48a6809d073604bc2d0409d9a962dbc04e8d4481c709ac00e40838ba2183c05b4019824602da005c01900160534071808302490376061810880c706dc06184e0803b0074010899a80930a9c05b401d899e058c06e801d01d223cc024806281d320cc06e84cf003a058c0248894803b03a400e80ad027a0502074c01d00b6058c26782531f0e044c03a80770f720fa43be86eb0166077c00f82c309061a4c0cf40ad84a6131200ec05b099e058c00e8935132e03ec43e83e3102a33fc09a8085125e119c05640dd899e058c00e80dd126e058c07480ab1e0604d44c98997111903a620b80e9027a050478140dd81ba03b207dc87d019224aa076c479099e23cc367806281bb133c0248162819702dc0918118819312f467e40ab88da1b3a046c5c1016d018e0b5801d10f9012621284791336007449b89951e3e1b3c775805b0ee61df42b386eb00c6079406e808d00922612046c61f095a116c02c841b07e600ac03d406388f21b3c13086450fa2035c0a1803300ee016c0f280dd015602cc3148087078e0fb44c680b70d3e023200ec01d11e62254145899b01960074212899508b612fc21c88e4803b266c00e8cff134603ec44a401d80c6032c145899b134615fc00e4063933622542bf8135102a42cc04280c91309001e00380b680af034c56880630c8a096c23c87d102aa116407a813700ae03b42ba815900bd04de09185690275046609581bb026102f625d8118817303ac0dd80bc816f02dc09a80b72166008405c8171026e2c2405b4137804228c42038d4f07c604da05cc0b7057602e209bc3d713f903260f2888081733f8c05bc183004228c446480c9133e04dc05c80b712b902e605c8137919203244cf80211462063451c8079026d03260108a31119203240a4818d14722f1403c845f12b90526064867d004228c4464814912ba3fd42d382250b5e288a0a4c0c90c82008451888c905161d6c1c38a228173008406480b90a4904ce24d8240814b164405240db81b605b2057c0af0005026625e8098804b097c58c402380460092032c32d00c9) (ReplayFast.packedGroup 6 0x1e9c001403b8006000408240378706000a01ac001205d00ce1728002806300048898002805f079c001402d8b26000a014c001140d008e1ee8002803f0f84001401d87ca000a00cc0c50005005e00088428027005c001400d80022542005c0011421001e001800107da0f940108a0a80070004003800d00ea0fa40018815026a008404e809305d1001e0018007001a01d401180210016028c0158921017605dc397400b8002002a006c00100060ad4005c135022600cc8098814800f23cc001c0070042230c000800b0006008400980fd1416227c51b84251e420cf414a8677145225643a787610982191408d8a1f00b6003417d83df087604ec30f855101e1004e0008021113e002c51b800301f625643ff8920801700040108145113d001e00080030032001c0a2800b03ca0074508800f08c61884184889d140e134c3be873d0026135c0478950803b07940a283b500fa1df427d873d00b61f24047801d12be0a2c21c8924803b0514010807920a20242009c00104b202844a84007803a00640018029076a1dc4003847902861094130801f01f625544b187590ebe07dc2d38953010a079403e84fb00b62b4481980b708ae200411487d10026187c10a401f876a1dd43a887710eae28841f184af01fa0a1c7948f2d152243244b18a27145e10c408d800d00b60f6a003c0210006006406c8029076a1dc4257801d003e05440938f290c6607dc04d8161005e169c0428533000e02ba00fc021022601dc01681df03d6007c12988d8805b0ed43be873d059a40dc27d4029800200a42128843001e0c22014c00100060064012828f003a281c47b8029000200840bb800f12a200260048d428053000407d8950804b0004509401d8002006400e8029004a284a014c001084a284c84c8a10803b0064001828b076a1df439e843907c601344934019803a00640a28003004e0ed43be888500e21cf421c8878804f000445b401d8032051400180fb003a000400380fb084a22740a181e504fe27b45758461001a015a00ec289119900660008155003a0a0c013840f152e39bc25d846d0c56213c00c80ad01a6094c05587bf00ce04a48a2845902c2084c03d80ce8033000c0af81490031009e000801d0506232c2318003113a134c3be873d004e0bac121824b005a057c001827f03ca034c1008029081900b649c8007096100a6000820f205e00ac5868870804f007414180e900310076000801d000622dc0f683b4803b000446584630006007444e84d30ee21df479c873d004e23347fe84850002000c231889d09a61df439e86eb0ee61d5445b88bf07c6079403e82cd01660e04123805b05f6221403a86ce804f023c442824722b90076017840f152e3dec05e82f9001e01dc1f183b50ee61d5477283670c7200740a840258002423c02e402380420602001c02100060602006c47902560032001c00302d100660178019050604e200cc001000e00840bb86d521ca0a4a001c021003205b40a281750005006600c8f2900360f8c02681650321006e000817a80330004257817a801b000406981bb0992006400680b90c8a096c3e280370a7e1572009c041008500460238168801f00045088079116d003607580ca800b00045054003800e0aca000c02b001e0124008800103ca06041eb83e90316000c007808d02390006001800f000200140148011152e052c00d801301ce009408c800d07ae016445d400d8006003c0008005005200940088049152e052c00d801301ce046401181811186287c04386470019009600780010022000c0028a970296004c40f810f097a012408b83e907a601cc05a8a1e8047000c00280290092012c028806107d20f4c06d813f143d004e54b814b0006001401480131a2a344c1998060803704d400d881480230324008401b8096004a008c015001e0124001809d00022a5c0a58011155e00141bb80291c722bcc57a8e4b1cb6391406f80e501ce207c65f808117e6396401680f50206061c00681ff04fe03dc0ba4011801e0124000800500060a0c0088fe300e202740a2817503ca00a471c80e5058238ba008c4bd001e012400080050006027405680d3002200540148af315ea396c07280e7027a207c899823b01ea0e342a68187040e035a008c011002b078c0f281788023000c044400f800607a4007801107d60222008c00f12ae000c002800f0106027c0f4801b0e36022425880a507b2399c00a844108a606ec008827f03150046002803500621a64107820b0cda008a007c00f000607a4002839b005200cc1ce814f022a004436a80a70b4a204406390cd01f2005408381bb02821a44037803f16ad0056002800302de04c407580c48023003c00181e9000a0e6c0148033071a0e740a7815902ba055400a806b1299003e0f480050006003c0138bf7011605742ea80bf01c1003e001857c800b00ac002803b001e12f400181e9002211fc06e401183d2000c7218e5b07da01ca002c005083e4534408400580760154022852302ce035425e8003000a00441f5806300be3c4c3d7401181aa0db425e8003004e00f40974005808a00ec25e8055019a04042918167022a042c0a7815303d2003c00180170022001407182b7194d001601d8025001e000c1f68073000a1fe2012c03b00aa01140a78025009d015626384cb002d0096001843d088e)) (q (ReplayFast.packedGroup 4 0x4483d87770f461df437587730eaa1094018803b0962005403e8033006a02cc01b855100b6014a008c00f084a05fa006c00d02d9003e00b84cf001e00440068019026605b200bc00302fa011c00b400f800605f400b80470036005c00781908037000c0be8017122e004400680190b9205b200bc16900220034058816c8023000c00d8017099e00440be401b812e005e0c0800303160ed43b987550081003e3f78002801b003409a8021000e006c00780750042001c34280d3004a191401380131f6e044401480171676116408f80f280532ce40868ad0804f008409080131f6d00960068021026a05d2007c6850042001c007400d8d0a0084006401b830205a40268190802f00040dc8042801f0004018803b00263b62006c013006200ec6aa40038006006a005c02b1b7d002601d802d0005001632081468007000c0028009001600f4142828d0516009405d8026801300242128028801311e400480250c82005c002800311e6098401387d104b20422004c0050006001c02688f3004d001601080048007001c0068021000a000c00580090f5a009415c800f01d900260108003003200140618065001e009c06c800880070084002842501f623cc013803f01820092000c0010246000a021c003000205aa020c385000500fe000893e807b) (ReplayFast.packedGroup 2 0x188009002a00040028003001500060028001001d00160028021006200540048007008600ac72a40038046000a002c003001a00ac007802f00fe00c40168e670072004c00c827f0009003e018802b001a000c00e802f005a3952006c02b001e003435481810006003c1308479003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25526 : (runProg 6 (evenMask 217) (s25526,get4 s25526 0) p25526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h76 h78 h84 h85 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4474,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1284 90),(R (R Z5821 u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2092,Z6955,Z2092,Z2092⟩,⟨Z2881,(R (R Z7597 u85 85) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z291 78),Z5253,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z6156,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2301 45),Z7087,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),(R (R Z7740 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5387 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1755,(R Z6492 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R (R Z7326 u16 16) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩,⟨⟨Z1000,Z5725,Z1000,Z1000⟩,⟨Z1965,Z6789,Z1965,Z1965⟩,⟨Z2681,Z7430,Z2681,Z2681⟩,Z3771⟩⟩,⟨⟨⟨Z35,(R (R Z4547 u62 62) u126 126),Z35,Z35⟩,⟨Z1365,Z5847,Z1365,Z1365⟩,⟨Z2202,Z6977,Z2202,Z2202⟩,⟨Z2949,(R Z7627 u85 85),Z2949,Z2949⟩⟩,⟨⟨(R u8 Z363 8),Z5273,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1605,Z6304,Z1605,Z1605⟩,⟨(R u109 Z2324 109),Z7159,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,(R Z7779 u94 94),Z3261,Z3261⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5410 u62 62) u84 84) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),(R Z6588 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3555⟩,⟨⟨(R u22 Z1101 22),Z5749,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1991,Z6819,Z1991,Z1991⟩,⟨(R (R Z2784 u86 86) u126 126),Z7470,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1412,Z5976,Z1412,Z1412⟩,⟨(R u107 Z2228 107),(R Z7005 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3031 107),(R Z7658 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5304,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1626,(R Z6402 u85 85),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7248 u74 74) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3315,(R (R Z7796 u64 64) u94 94),Z3315,Z3315⟩⟩,⟨⟨(R u78 Z819 78),Z5669,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1860,Z6694,Z1860,Z1860⟩,⟨(R u49 Z2591 49),(R Z7374 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3632⟩,⟨⟨(R u87 Z1179 87),Z5769,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2046,(R Z6854 u94 94),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R Z7522 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3863⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4728,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R Z6052 u85 85),(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u43 Z2247 43),(R Z7033 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3087,(R Z7681 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z597 76),(R Z5368 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1671,(R Z6440 u85 85),Z1671,Z1671⟩,⟨Z2483,(R Z7297 u16 16),Z2483,Z2483⟩,⟨Z3388,(R Z7850 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z960,Z5706,Z960,Z960⟩,⟨Z1887,(R Z6739 u94 94),Z1887,Z1887⟩,⟨Z2651,Z7408,Z2651,Z2651⟩,Z3707⟩,⟨⟨(R u22 Z1212 22),Z5789,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2063,(R Z6907 u74 74),Z2063,Z2063⟩,⟨Z2859,(R (R Z7569 u85 85) u94 94),Z2859,Z2859⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1306,Z5828,Z1306,Z1306⟩,⟨(R Z2100 u72 72),(R (R Z6962 u85 85) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,(R (R Z7601 u85 85) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R Z326 u23 23),Z5258,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1576,(R (R Z6230 u64 64) u74 74),Z1576,Z1576⟩,⟨(R u45 Z2311 45),(R Z7103 u85 85),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3234 u64 64),Z7755,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z5393 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,Z6538,Z1772,Z1772⟩,⟨(R u113 Z2519 113),(R (R (R Z7331 u16 16) u64 64) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3493⟩,⟨⟨Z1004,Z5733,Z1004,Z1004⟩,⟨Z1973,Z6794,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z7449,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1385,(R (R Z5855 u62 62) u126 126),Z1385,Z1385⟩,⟨(R Z2206 u74 74),(R Z6981 u64 64),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u90 Z2976 90),(R Z7634 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u8 Z372 8),Z5279,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u87 Z1609 87),Z6320,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2328 109),(R (R Z7176 u16 16) u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3296,(R Z7784 u94 94),Z3296,Z3296⟩⟩,⟨⟨Z752,Z5653,Z752,Z752⟩,⟨(R u107 Z1830 107),(R (R Z6600 u64 64) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z7358 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3578⟩,⟨⟨(R u22 Z1105 22),Z5754,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1995,Z6824,Z1995,Z1995⟩,⟨Z2795,Z7479,Z2795,Z2795⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4668 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1422,(R Z5994 u94 94),Z1422,Z1422⟩,⟨(R u107 Z2233 107),Z7009,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3041 107),(R Z7666 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z5308 u62 62) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6412 u85 85),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7259 u74 74) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3319,(R Z7814 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5674,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1870,(R Z6708 u64 64),Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩,⟨⟨(R u87 Z1183 87),Z5775,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2050,Z6865,Z2050,Z2050⟩,⟨(R u87 Z2833 87),(R Z7532 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5197 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1468,(R Z6068 u94 94),Z1468,Z1468⟩,⟨(R u107 Z2270 107),(R Z7054 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3100,(R Z7699 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z610 76),(R Z5373 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1675 u94 94),Z6456,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2490 49),(R Z7303 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3397⟩,⟨⟨(R u87 Z981 87),Z5711,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1892 45),(R (R Z6766 u16 16) u85 85),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R (R Z7414 u85 85) u94 94),Z2659,Z2659⟩,Z3721⟩,⟨⟨(R u22 (R u8 Z1217 8) 22),(R (R Z5794 u62 62) u126 126),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2067 8),(R Z6917 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2867,(R Z7574 u85 85),Z2867,Z2867⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1348 90),(R (R Z5835 u62 62) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6966 u85 85),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2898 49),(R Z7608 u85 85),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u87 Z345 87),Z5264,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1584,(R Z6246 u16 16),Z1584,Z1584⟩,⟨(R u109 Z2315 109),Z7133,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3239,(R Z7765 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u78 Z712 78),(R Z5400 u84 84),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1779,(R Z6566 u64 64),Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R Z7335 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨Z1008,Z5738,Z1008,Z1008⟩,⟨Z1982,Z6801,Z1982,Z1982⟩,⟨Z2734,(R Z7455 u94 94),Z2734,Z2734⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4576,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1395,(R (R Z5864 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u43 Z2214 43),Z6994,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2988 90),Z7647,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5283 u62 62) u126 126),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u87 Z1613 87),(R Z6346 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2334 45),(R (R Z7193 u74 74) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3300,(R Z7788 u94 94),Z3300,Z3300⟩⟩,⟨⟨Z775,Z5658,Z775,Z775⟩,⟨Z1843,(R Z6628 u64 64),Z1843,Z1843⟩,⟨(R u113 Z2556 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3601⟩,⟨⟨(R u22 Z1109 22),(R (R Z5759 u62 62) u126 126),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2017,(R Z6839 u94 94),Z2017,Z2017⟩,⟨Z2815,(R Z7487 u64 64),Z2815,Z2815⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4703 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1440 90),Z6007,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2237 107),Z7018,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3047,(R Z7672 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5354 u84 84),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1656,(R Z6420 u85 85),Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R (R (R Z7264 u64 64) u74 74) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3324,(R Z7829 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5685 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,Z6719,Z1876,Z1876⟩,⟨Z2628,(R Z7388 u16 16),Z2628,Z2628⟩,Z3654⟩,⟨⟨(R u87 Z1194 87),Z5779,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,Z6872,Z2055,Z2055⟩,⟨Z2843,(R Z7536 u94 94),Z2843,Z2843⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5202 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1504,(R Z6108 u16 16),Z1504,Z1504⟩,⟨(R u107 Z2274 107),(R Z7063 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3104,Z7719,Z3104,Z3104⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z5378 u84 84),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6466,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7315 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3415⟩,⟨⟨Z992,(R (R Z5715 u62 62) u126 126),Z992,Z992⟩,⟨(R u109 Z1930 109),(R Z6774 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2668,(R Z7419 u85 85),Z2668,Z2668⟩,Z3758⟩,⟨⟨(R u8 Z1221 8),(R (R Z5805 u62 62) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2077,(R Z6926 u16 16),Z2077,Z2077⟩,⟨Z2873,(R Z7584 u85 85),Z2873,Z2873⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4532,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R Z1357 u74 74) 90),(R (R Z5841 u62 62) u126 126),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨Z2175,(R (R Z6970 u64 64) u85 85),Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R Z7619 u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z356 8),Z5268,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1600 87),Z6296,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2320 109),(R Z7141 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,(R (R Z7775 u64 64) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u94 94),(R Z5405 u84 84),(R (R u78 (R Z722 u74 74) 78) u94 94),(R (R u78 (R Z722 u74 74) 78) u94 94)⟩,⟨Z1784,(R Z6578 u94 94),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z7341 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3519⟩,⟨⟨(R u22 Z1097 22),Z5744,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1987,(R Z6811 u85 85),Z1987,Z1987⟩,⟨Z2772,(R Z7459 u94 94),Z2772,Z2772⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4588,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1408,(R (R Z5869 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u43 Z2224 43),(R Z7001 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),(R Z7654 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z446 65),Z5293,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1617,Z6364,Z1617,Z1617⟩,⟨(R u109 Z2360 109),(R (R (R Z7218 u74 74) u85 85) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3311 u126 126),(R Z7792 u94 94),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R u78 Z807 78),Z5662,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1853,(R Z6670 u64 64),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3616⟩,⟨⟨(R u22 Z1113 22),Z5764,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2029,(R Z6849 u94 94),Z2029,Z2029⟩,⟨Z2819,(R (R Z7500 u64 64) u85 85),Z2819,Z2819⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4716 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1446,Z6032,Z1446,Z1446⟩,⟨(R u107 Z2241 107),(R Z7026 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3075 u64 64),Z7676,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1661,(R Z6430 u85 85),Z1661,Z1661⟩,⟨Z2479,(R (R Z7289 u64 64) u74 74),Z2479,Z2479⟩,⟨Z3333,(R Z7839 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5700 u62 62) u126 126),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1883,Z6727,Z1883,Z1883⟩,⟨Z2647,Z7399,Z2647,Z2647⟩,Z3682⟩,⟨⟨(R u87 (R Z1198 u85 85) 87),(R (R Z5784 u62 62) u126 126),(R u87 (R Z1198 u85 85) 87),(R u87 (R Z1198 u85 85) 87)⟩,⟨(R u8 Z2059 8),(R Z6892 u94 94),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2850,Z7553,Z2850,Z2850⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1515 u94 94),Z6124,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7069 u85 85),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u109 Z3143 109),(R Z7736 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z618,(R Z5382 u84 84),Z618,Z618⟩,⟨Z1731,Z6476,Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R (R Z7322 u16 16) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩,⟨⟨Z996,Z5720,Z996,Z996⟩,⟨Z1955,Z6781,Z1955,Z1955⟩,⟨(R Z2677 u84 84),Z7426,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3762⟩,⟨⟨(R Z1276 u26 26),(R (R Z5816 u62 62) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2083,(R Z6937 u94 94),Z2083,Z2083⟩,⟨Z2877,(R Z7592 u85 85),Z2877,Z2877⟩,(R Z4294 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4476,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1286 90),Z5822,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2097 u72 72),(R Z6958 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2882,(R (R Z7598 u85 85) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z5255,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1572,(R (R Z6182 u74 74) u85 85),Z1572,Z1572⟩,⟨(R u45 Z2306 45),(R Z7097 u85 85),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3153 u126 126),(R Z7747 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1756,(R Z6498 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z7327 u16 16) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩,⟨⟨Z1001,Z5727,Z1001,Z1001⟩,⟨Z1966,Z6790,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z7431,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4548 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1368,(R (R Z5848 u62 62) u126 126),Z1368,Z1368⟩,⟨(R Z2203 u74 74),Z6978,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2960,(R Z7628 u85 85),Z2960,Z2960⟩⟩,⟨⟨(R u8 Z365 8),Z5274,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u87 Z1606 87),Z6312,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2325 109),Z7163,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3262,(R (R Z7781 u64 64) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5413 u62 62) u84 84) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),(R Z6592 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z7354 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3559⟩,⟨⟨(R u22 Z1102 22),(R (R Z5750 u62 62) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1992,(R Z6820 u94 94),Z1992,Z1992⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7473 u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4642 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1413,(R Z5978 u85 85),Z1413,Z1413⟩,⟨(R u107 Z2229 107),(R Z7006 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3033 107),(R (R Z7659 u64 64) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R Z5305 u62 62) u126 126),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1627,(R Z6404 u85 85),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7253 u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3316 u126 126),Z7799,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z5670 u62 62) u126 126),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1862,Z6696,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩,⟨⟨(R u87 Z1180 87),Z5770,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2047,(R (R Z6855 u64 64) u94 94),Z2047,Z2047⟩,⟨(R u87 Z2828 87),Z7525,(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3864⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4730 u62 62) u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u76 Z1458 76),Z6054,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2248 43),(R Z7035 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3089,Z7682,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z599 76),(R Z5370 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1672 u94 94),(R Z6442 u85 85),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2484,(R (R Z7298 u16 16) u94 94),Z2484,Z2484⟩,⟨Z3392,(R Z7851 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z5707 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1888,(R (R Z6755 u74 74) u94 94),Z1888,Z1888⟩,⟨Z2652,(R Z7410 u64 64),Z2652,Z2652⟩,Z3708⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),Z5790,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2064 8),(R (R Z6908 u74 74) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2864 u64 64),(R Z7571 u85 85),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4504,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1335 90),(R (R Z5830 u62 62) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2101 u72 72),(R Z6963 u85 85),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2886,(R (R Z7602 u85 85) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u87 Z340 87),Z5261,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1578,(R Z6236 u16 16),Z1578,Z1578⟩,⟨(R u45 Z2312 45),(R Z7109 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),Z7759,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1774,Z6540,Z1774,Z1774⟩,⟨(R u113 Z2520 113),(R Z7332 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3495⟩,⟨⟨Z1005,Z5734,Z1005,Z1005⟩,⟨Z1976,Z6796,Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R Z7452 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1391,(R (R Z5858 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u43 Z2210 43),(R Z6983 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u90 Z2982 90),Z7637,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5280,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1610,Z6332,Z1610,Z1610⟩,⟨Z2329,(R (R (R Z7179 u16 16) u74 74) u94 94),Z2329,Z2329⟩,⟨Z3297,(R Z7785 u94 94),Z3297,Z3297⟩⟩,⟨⟨Z758,Z5655,Z758,Z758⟩,⟨Z1833,Z6612,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3583⟩,⟨⟨(R u22 Z1106 22),Z5756,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1996,Z6825,Z1996,Z1996⟩,⟨(R Z2809 u23 23),(R Z7482 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4686 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1431,(R Z5996 u94 94),Z1431,Z1431⟩,⟨(R u107 Z2234 107),Z7012,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),Z7667,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z5310 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6414 u85 85) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7260 u74 74) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3320,(R Z7816 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5678 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1873,(R Z6710 u64 64),Z1873,Z1873⟩,⟨(R u113 Z2616 113),(R Z7383 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3644⟩,⟨⟨(R u87 Z1184 87),Z5776,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2051,Z6869,Z2051,Z2051⟩,⟨Z2834,(R Z7533 u94 94),Z2834,Z2834⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5198 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1471,Z6072,Z1471,Z1471⟩,⟨(R u107 Z2271 107),(R Z7056 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3101,(R Z7701 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z611 76),(R Z5374 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1676,(R Z6458 u94 94),Z1676,Z1676⟩,⟨(R u49 Z2496 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3399⟩,⟨⟨(R Z986 u84 84),Z5712,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1918 109),(R Z6767 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,(R Z7415 u85 85),Z2662,Z2662⟩,Z3722⟩,⟨⟨(R u8 Z1218 8),(R (R Z5800 u62 62) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2068 8),(R (R Z6919 u16 16) u85 85),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2868,(R Z7575 u85 85),Z2868,Z2868⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4513,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R Z5837 u62 62) u126 126),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6967 u85 85),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7611 u64 64) u85 85),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z346 87),Z5265,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1585,(R (R Z6260 u16 16) u94 94),Z1585,Z1585⟩,⟨(R u109 Z2316 109),(R Z7138 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3241,(R Z7769 u94 94),Z3241,Z3241⟩⟩,⟨⟨(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R (R Z5401 u62 62) u84 84) u126 126),(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R u78 (R Z718 u74 74) 78) u94 94)⟩,⟨Z1780,(R Z6568 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R Z7336 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨Z1009,Z5740,Z1009,Z1009⟩,⟨Z1983,Z6802,Z1983,Z1983⟩,⟨(R u22 Z2750 22),(R Z7456 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4582 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1397,(R (R Z5866 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u43 Z2221 43),Z6995,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u90 Z2992 90),Z7648,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5285,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1614,(R Z6348 u64 64),Z1614,Z1614⟩,⟨(R u109 Z2356 109),(R (R Z7201 u64 64) u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3307,(R Z7789 u94 94),Z3307,Z3307⟩⟩,⟨⟨Z776,Z5659,Z776,Z776⟩,⟨Z1849,Z6638,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨(R u22 Z1110 22),Z5760,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2018,Z6842,Z2018,Z2018⟩,⟨Z2816,(R Z7488 u64 64),Z2816,Z2816⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4704 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 (R u76 Z1442 76) 90),Z6012,(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u107 Z2238 107),(R Z7021 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3052,Z7673,Z3052,Z3052⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5356 u84 84),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1658,(R Z6422 u85 85),Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7268 u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3326,Z7833,Z3326,Z3326⟩⟩,⟨⟨Z883,(R (R Z5691 u62 62) u126 126),Z883,Z883⟩,⟨Z1879,Z6721,Z1879,Z1879⟩,⟨Z2637,(R Z7393 u16 16),Z2637,Z2637⟩,Z3656⟩,⟨⟨(R u87 (R Z1195 u85 85) 87),Z5780,(R u87 (R Z1195 u85 85) 87),(R u87 (R Z1195 u85 85) 87)⟩,⟨(R u8 Z2056 8),(R Z6873 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2844,(R Z7537 u94 94),Z2844,Z2844⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5203 u84 84),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1505,Z6112,Z1505,Z1505⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7064 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3105,(R Z7726 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z5379 u84 84),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6470,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7316 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨Z993,Z5716,Z993,Z993⟩,⟨(R u109 Z1931 109),(R Z6775 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,(R Z7420 u85 85),Z2671,Z2671⟩,Z3759⟩,⟨⟨(R u87 Z1236 87),(R (R Z5809 u62 62) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2078,(R Z6928 u16 16),Z2078,Z2078⟩,⟨Z2874,(R (R Z7588 u85 85) u94 94),Z2874,Z2874⟩,(R Z4268 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z5843,(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨Z2176,(R Z6973 u94 94),Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R (R Z7622 u64 64) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z357 8),Z5269,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1601,(R Z6298 u85 85),Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R Z7142 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3252,(R Z7776 u94 94),Z3252,Z3252⟩⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R (R Z5406 u62 62) u84 84) u126 126),(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R u78 (R Z723 u74 74) 78) u94 94)⟩,⟨(R u43 Z1789 43),(R Z6580 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3525⟩,⟨⟨(R u22 Z1098 22),(R (R Z5745 u62 62) u126 126),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1988,(R Z6812 u85 85),Z1988,Z1988⟩,⟨(R Z2781 u126 126),(R (R Z7460 u64 64) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4612,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1409,(R (R Z5871 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u43 Z2225 43),(R Z7002 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),(R Z7655 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z5296 u62 62) u126 126),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u87 Z1618 87),(R Z6368 u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z7226 u64 64) u74 74) u85 85),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3312 u126 126),(R (R Z7793 u64 64) u94 94),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨(R u76 Z809 76),Z5664,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1856,(R Z6672 u64 64),Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z7370 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3618⟩,⟨⟨(R u22 Z1114 22),Z5765,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2038,(R Z6850 u94 94),Z2038,Z2038⟩,⟨(R u87 Z2820 87),Z7502,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4720,Z141,Z141⟩,⟨(R u76 Z1449 76),(R Z6040 u16 16),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u43 Z2243 43),Z7027,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3077 u64 64),(R Z7677 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z5363 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1668,(R Z6434 u85 85),Z1668,Z1668⟩,⟨Z2480,(R Z7293 u16 16),Z2480,Z2480⟩,⟨Z3351,Z7843,Z3351,Z3351⟩⟩,⟨⟨Z936,Z5701,Z936,Z936⟩,⟨Z1884,(R Z6730 u64 64),Z1884,Z1884⟩,⟨Z2648,(R Z7402 u94 94),Z2648,Z2648⟩,Z3683⟩,⟨⟨(R u87 Z1199 87),(R (R Z5786 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,(R Z6900 u64 64),Z2060,Z2060⟩,⟨Z2852,(R Z7563 u64 64),Z2852,Z2852⟩,Z4206⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z5207 u84 84),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R Z1516 u85 85) u94 94),Z6132,(R (R Z1516 u85 85) u94 94),(R (R Z1516 u85 85) u94 94)⟩,⟨(R u45 Z2298 45),(R Z7073 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3145 109),(R Z7737 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z631 45),(R Z5383 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,Z6478,Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R (R (R Z7323 u16 16) u85 85) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩,⟨⟨Z997,Z5722,Z997,Z997⟩,⟨Z1956,(R Z6784 u94 94),Z1956,Z1956⟩,⟨(R Z2678 u84 84),Z7427,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3763⟩,⟨⟨(R Z1279 u26 26),Z5818,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2086,Z6942,Z2086,Z2086⟩,⟨Z2878,(R Z7593 u85 85),Z2878,Z2878⟩,(R Z4296 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4480,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1287 90),Z5825,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2098 u72 72),(R Z6959 u85 85),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2883,(R (R Z7599 u85 85) u94 94),Z2883,Z2883⟩⟩,⟨⟨Z300,(R (R Z5256 u62 62) u126 126),Z300,Z300⟩,⟨Z1573,(R (R Z6198 u74 74) u94 94),Z1573,Z1573⟩,⟨(R u45 Z2309 45),(R (R Z7098 u85 85) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3211,Z7750,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5390 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1768,Z6518,Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R (R Z7328 u16 16) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩,⟨⟨Z1002,(R (R Z5730 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1967,(R Z6792 u64 64),Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R Z7433 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4556,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,(R (R Z5850 u62 62) u126 126),Z1369,Z1369⟩,⟨(R Z2204 u74 74),Z6979,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7629 u64 64) u85 85),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z5275 u62 62) u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u87 Z1607 87),(R Z6314 u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2326 109),(R Z7169 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R Z7782 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5415 u62 62) u84 84) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1827 107),(R Z6594 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z7355 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨(R u22 Z1103 22),Z5751,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1993,Z6822,Z1993,Z1993⟩,⟨(R (R Z2786 u86 86) u126 126),Z7475,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4644 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1418,Z5984,Z1418,Z1418⟩,⟨(R u107 Z2230 107),(R Z7007 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3035 107),Z7661,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z512,Z5306,Z512,Z512⟩,⟨Z1630,(R Z6406 u85 85),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7257 u74 74) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3317,Z7805,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5671,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,(R Z6698 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z7377 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3637⟩,⟨⟨(R u87 Z1181 87),(R (R Z5772 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2048,Z6857,Z2048,Z2048⟩,⟨(R u87 Z2829 87),Z7526,(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4732 u62 62) u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1466,Z6056,Z1466,Z1466⟩,⟨(R u43 Z2250 43),(R Z7043 u74 74),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3091,Z7683,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1673 u94 94),(R (R Z6446 u64 64) u85 85),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2485,(R Z7301 u16 16),Z2485,Z2485⟩,Z3394⟩,⟨⟨(R u87 Z979 87),Z5708,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1889,(R Z6758 u74 74),Z1889,Z1889⟩,⟨Z2653,(R Z7411 u85 85),Z2653,Z2653⟩,Z3716⟩,⟨⟨(R u22 (R u8 Z1215 8) 22),Z5791,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2065 8),(R Z6909 u74 74),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2865 u64 64),(R Z7572 u85 85),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4506 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1337 90),Z5831,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6964 u85 85),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2887,(R (R Z7603 u85 85) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u87 Z342 87),Z5262,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1579,(R (R Z6242 u16 16) u85 85),Z1579,Z1579⟩,⟨(R u109 Z2313 109),(R Z7128 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3236 u64 64),Z7763,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z5398 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1775,Z6552,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R Z7333 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨Z1006,(R (R Z5736 u62 62) u126 126),Z1006,Z1006⟩,⟨Z1979,(R Z6797 u94 94),Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R Z7453 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1393,(R (R Z5860 u62 62) u126 126),Z1393,Z1393⟩,⟨(R u43 Z2212 43),Z6986,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2986,(R Z7643 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5281,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1611,Z6334,Z1611,Z1611⟩,⟨(R u45 Z2330 45),(R (R Z7180 u16 16) u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3298,(R (R Z7786 u64 64) u94 94),Z3298,Z3298⟩⟩,⟨⟨Z772,Z5656,Z772,Z772⟩,⟨Z1837,Z6616,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3585⟩,⟨⟨(R u22 Z1107 22),Z5757,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2006,(R Z6828 u64 64),Z2006,Z2006⟩,⟨(R Z2810 u23 23),Z7483,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4688 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1436 u12 12) u26 26),Z6005,(R (R Z1436 u12 12) u26 26),(R (R Z1436 u12 12) u26 26)⟩,⟨(R u107 Z2235 107),Z7014,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3044 107),Z7668,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5312 u62 62) u126 126),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6416 u85 85) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7261 u74 74) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3322,(R Z7822 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5680,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1874,(R Z6712 u64 64),Z1874,Z1874⟩,⟨(R u113 Z2617 113),(R Z7384 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩,⟨⟨(R u87 Z1191 87),(R (R Z5777 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2053 8),Z6870,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2840,(R Z7534 u94 94),Z2840,Z2840⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5199 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1477,(R Z6100 u64 64),Z1477,Z1477⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7058 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3102,(R (R Z7704 u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z5375 u84 84),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R Z1677 u94 94),(R Z6460 u94 94),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2505 49),(R Z7310 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3412⟩,⟨⟨Z990,Z5713,Z990,Z990⟩,⟨(R u109 Z1924 109),(R (R Z6770 u16 16) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2665,(R Z7417 u85 85),Z2665,Z2665⟩,Z3735⟩,⟨⟨Z1219,Z5802,Z1219,Z1219⟩,⟨(R u8 Z2069 8),(R Z6920 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2870,(R Z7576 u85 85),Z2870,Z2870⟩,(R (R Z4246 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5838,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6968 u85 85),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7614 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z5266 u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1588,(R Z6280 u16 16),Z1588,Z1588⟩,⟨(R u109 Z2317 109),(R Z7139 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3242,(R Z7772 u94 94),Z3242,Z3242⟩⟩,⟨⟨(R u78 (R Z719 u74 74) 78),(R Z5402 u84 84),(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1781,(R Z6572 u94 94),Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R Z7338 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩,⟨⟨(R Z1068 u23 23),(R (R Z5741 u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1984,(R Z6806 u85 85),Z1984,Z1984⟩,⟨(R Z2755 u62 62),(R Z7457 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4584 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1401,Z5867,Z1401,Z1401⟩,⟨(R u43 Z2222 43),Z6997,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2993 u126 126),(R Z7652 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z406,Z5287,Z406,Z406⟩,⟨(R u87 Z1615 87),(R Z6350 u85 85),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2357 109),(R (R Z7206 u74 74) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3308,(R (R Z7790 u64 64) u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z5660,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1850,Z6648,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨(R u22 Z1111 22),Z5761,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2020,Z6843,Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R Z7489 u85 85),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1443 90),Z6014,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2239 107),Z7022,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,Z7674,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z551 107),(R Z5358 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1659,(R Z6426 u85 85),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7277 u64 64) u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,Z7834,Z3327,Z3327⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z5696 u62 62) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1881,(R Z6722 u94 94),Z1881,Z1881⟩,⟨Z2645,(R (R Z7394 u16 16) u64 64),Z2645,Z2645⟩,Z3672⟩,⟨⟨(R u87 (R Z1196 u85 85) 87),(R (R Z5781 u62 62) u126 126),(R u87 (R Z1196 u85 85) 87),(R u87 (R Z1196 u85 85) 87)⟩,⟨Z2057,(R Z6880 u64 64),Z2057,Z2057⟩,⟨Z2846,(R (R Z7538 u64 64) u94 94),Z2846,Z2846⟩,Z3885⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z5204 u84 84),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1513 u85 85) u94 94),(R Z6118 u85 85),(R (R Z1513 u85 85) u94 94),(R (R Z1513 u85 85) u94 94)⟩,⟨(R u107 Z2276 107),(R Z7065 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3119 45),(R Z7734 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 Z616 76),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6472,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7320 u16 16) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3418⟩,⟨⟨Z994,Z5717,Z994,Z994⟩,⟨Z1939,Z6779,Z1939,Z1939⟩,⟨Z2675,(R (R Z7422 u64 64) u85 85),Z2675,Z2675⟩,Z3760⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R Z5812 u62 62) u126 126),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2080,(R Z6933 u85 85),Z2080,Z2080⟩,⟨Z2875,(R Z7590 u85 85),Z2875,Z2875⟩,(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4545 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z5844,(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2177,Z6975,Z2177,Z2177⟩,⟨Z2942,(R Z7623 u85 85),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z359 8),Z5270,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1602,(R Z6300 u85 85),Z1602,Z1602⟩,⟨(R u109 Z2322 109),(R Z7143 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3258,(R Z7777 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z724,(R Z5407 u84 84),Z724,Z724⟩,⟨Z1807,(R Z6584 u94 94),Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R (R Z7344 u16 16) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3528⟩,⟨⟨(R u22 Z1099 22),Z5746,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1989,(R Z6814 u85 85),Z1989,Z1989⟩,⟨(R (R Z2782 u86 86) u126 126),Z7464,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4614 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1410,(R (R Z5872 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2226 107),(R Z7003 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3018 43),(R Z7656 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z5300,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1621,Z6384,Z1621,Z1621⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7229 u74 74) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3313 u126 126),(R Z7794 u94 94),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z5665,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1858,Z6674,Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z7372 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩,⟨⟨(R u22 Z1115 22),(R (R Z5766 u62 62) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2043,(R Z6851 u94 94),Z2043,Z2043⟩,⟨Z2821,(R Z7503 u94 94),Z2821,Z2821⟩,Z3861⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4722 u62 62) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 (R u76 Z1451 76) 90),Z6044,(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u43 Z2244 43),(R Z7030 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3078 u64 64),Z7678,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z5366 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1669,(R Z6436 u85 85),Z1669,Z1669⟩,⟨Z2481,(R (R Z7294 u16 16) u85 85),Z2481,Z2481⟩,⟨Z3352,(R Z7845 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z5703 u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1885,(R Z6732 u16 16),Z1885,Z1885⟩,⟨Z2649,Z7406,Z2649,Z2649⟩,Z3684⟩,⟨⟨(R u87 (R Z1200 u85 85) 87),Z5787,(R u87 (R Z1200 u85 85) 87),(R u87 (R Z1200 u85 85) 87)⟩,⟨Z2061,(R (R Z6904 u74 74) u85 85),Z2061,Z2061⟩,⟨Z2853,(R Z7566 u64 64),Z2853,Z2853⟩,Z4208⟩⟩,⟨⟨⟨(R u22 (R u8 Z263 8) 22),Z5247,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1517 u85 85) u94 94),(R Z6136 u94 94),(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨(R u45 Z2299 45),Z7078,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3147 109),(R Z7738 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5385 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1749,Z6480,Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R (R Z7324 u16 16) u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩,⟨⟨Z998,(R (R Z5723 u62 62) u126 126),Z998,Z998⟩,⟨Z1959,Z6787,Z1959,Z1959⟩,⟨(R Z2679 u84 84),Z7428,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3764⟩,⟨⟨(R u90 Z1281 90),Z5819,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2087,(R Z6945 u64 64),Z2087,Z2087⟩,⟨Z2879,(R Z7594 u85 85),Z2879,Z2879⟩,(R (R (R Z4308 u62 62) u84 84) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4484,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1296,(R (R Z5826 u62 62) u126 126),Z1296,Z1296⟩,⟨(R Z2099 u72 72),(R Z6961 u85 85),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2884,(R (R Z7600 u85 85) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u8 Z309 8),Z5257,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1575,(R Z6218 u74 74),Z1575,Z1575⟩,⟨(R u45 Z2310 45),(R Z7102 u85 85),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3232 u64 64),Z7754,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5392 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1769,(R Z6536 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2518 113),(R (R Z7330 u16 16) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩,⟨⟨Z1003,Z5732,Z1003,Z1003⟩,⟨Z1969,(R Z6793 u85 85),Z1969,Z1969⟩,⟨(R u49 Z2694 49),(R Z7444 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1383,(R (R Z5852 u62 62) u126 126),Z1383,Z1383⟩,⟨(R Z2205 u74 74),Z6980,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7632 u64 64) u85 85),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u8 Z369 8),Z5276,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1608,(R Z6316 u94 94),Z1608,Z1608⟩,⟨(R u109 Z2327 109),(R (R (R Z7175 u16 16) u74 74) u85 85),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3295,(R Z7783 u94 94),Z3295,Z3295⟩⟩,⟨⟨Z750,(R (R (R Z5417 u62 62) u84 84) u126 126),Z750,Z750⟩,⟨(R u107 Z1828 107),(R (R Z6598 u64 64) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z7357 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R u22 Z1104 22),(R (R Z5752 u62 62) u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1994,Z6823,Z1994,Z1994⟩,⟨Z2787,(R Z7478 u64 64),Z2787,Z2787⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4666 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1420,Z5992,Z1420,Z1420⟩,⟨(R u107 Z2232 107),(R (R Z7008 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3037 107),Z7663,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z525 43),Z5307,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1636,(R Z6410 u85 85),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7258 u74 74) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3318,Z7813,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5672,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R Z6700 u64 64),Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R Z7379 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3639⟩,⟨⟨(R u87 Z1182 87),Z5773,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2049,Z6863,Z2049,Z2049⟩,⟨(R u87 Z2831 87),Z7527,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3868⟩⟩,⟨⟨⟨Z194,(R Z5196 u84 84),Z194,Z194⟩,⟨Z1467,(R Z6066 u94 94),Z1467,Z1467⟩,⟨(R u107 Z2269 107),(R (R Z7044 u74 74) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3099,(R Z7684 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z609 76),(R Z5372 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1674 u94 94),(R (R Z6448 u64 64) u85 85),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2486,(R Z7302 u16 16),Z2486,Z2486⟩,Z3395⟩,⟨⟨(R u87 Z980 87),Z5710,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1890,(R Z6764 u16 16),Z1890,Z1890⟩,⟨Z2654,(R Z7413 u85 85),Z2654,Z2654⟩,Z3719⟩,⟨⟨(R u22 Z1216 22),Z5792,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2066,(R Z6910 u74 74),Z2066,Z2066⟩,⟨(R Z2866 u64 64),(R Z7573 u85 85),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4508 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1342 90),(R (R Z5833 u62 62) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6965 u85 85),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,(R (R (R Z7604 u64 64) u85 85) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u87 Z343 87),Z5263,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1582,(R (R Z6244 u16 16) u85 85),Z1582,Z1582⟩,⟨(R u109 Z2314 109),Z7129,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3238,Z7764,Z3238,Z3238⟩⟩,⟨⟨(R u78 Z699 78),(R Z5399 u84 84),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1778,Z6556,Z1778,Z1778⟩,⟨Z2522,(R (R Z7334 u16 16) u94 94),Z2522,Z2522⟩,Z3498⟩,⟨⟨Z1007,Z5737,Z1007,Z1007⟩,⟨Z1981,Z6800,Z1981,Z1981⟩,⟨(R Z2731 u85 85),(R Z7454 u94 94),(R Z2731 u85 85),(R Z2731 u85 85)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1394,(R (R Z5862 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u43 Z2213 43),(R Z6992 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2987 90),Z7646,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5282,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u87 Z1612 87),Z6336,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2331 45),(R (R Z7184 u16 16) u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3299,(R Z7787 u94 94),Z3299,Z3299⟩⟩,⟨⟨Z773,Z5657,Z773,Z773⟩,⟨Z1840,(R Z6626 u64 64),Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨(R u22 Z1108 22),Z5758,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2015,Z6833,Z2015,Z2015⟩,⟨(R Z2813 u23 23),(R Z7485 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4701 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1437 u12 12) u26 26),Z6006,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u107 Z2236 107),Z7016,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3045 107),Z7669,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5352 u84 84),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6418 u85 85),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2435,(R (R Z7262 u74 74) u94 94),Z2435,Z2435⟩,⟨Z3323,(R Z7826 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5682,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,(R Z6718 u85 85),Z1875,Z1875⟩,⟨Z2626,(R (R Z7387 u16 16) u64 64),Z2626,Z2626⟩,Z3652⟩,⟨⟨(R u87 Z1193 87),Z5778,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,Z6871,Z2054,Z2054⟩,⟨Z2841,(R Z7535 u94 94),Z2841,Z2841⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5201 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1489,(R Z6105 u16 16),Z1489,Z1489⟩,⟨(R u107 Z2273 107),(R Z7061 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3103,Z7708,Z3103,Z3103⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z5377 u84 84),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6464,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3413⟩,⟨⟨Z991,Z5714,Z991,Z991⟩,⟨(R u109 Z1925 109),(R Z6773 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,(R Z7418 u85 85),Z2666,Z2666⟩,Z3756⟩,⟨⟨(R u8 Z1220 8),Z5804,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2076,(R (R Z6923 u16 16) u94 94),Z2076,Z2076⟩,⟨Z2871,(R (R Z7577 u64 64) u85 85),Z2871,Z2871⟩,(R (R Z4248 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4516,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),Z5840,(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2155,(R Z6969 u85 85),Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R (R Z7617 u64 64) u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z354 8),Z5267,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1591,(R (R Z6292 u16 16) u64 64),Z1591,Z1591⟩,⟨(R u109 Z2319 109),(R Z7140 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3244,(R Z7774 u94 94),Z3244,Z3244⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),(R Z5403 u84 84),(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,⟨Z1782,(R Z6574 u94 94),Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z7339 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩,⟨⟨(R u22 Z1096 22),Z5742,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1985,(R (R Z6809 u85 85) u94 94),Z1985,Z1985⟩,⟨Z2763,(R Z7458 u94 94),Z2763,Z2763⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4586,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1407,(R (R Z5868 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u43 Z2223 43),Z6999,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,(R Z7653 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5290 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1616 87),Z6356,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7215 u74 74) u85 85),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3309,(R Z7791 u94 94),Z3309,Z3309⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z5661 u62 62) u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1851,(R Z6650 u64 64),Z1851,Z1851⟩,⟨Z2574,(R (R Z7368 u16 16) u94 94),Z2574,Z2574⟩,Z3615⟩,⟨⟨(R u22 Z1112 22),Z5763,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2021,Z6844,Z2021,Z2021⟩,⟨Z2818,(R (R Z7492 u85 85) u94 94),Z2818,Z2818⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4712,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1445 76),(R Z6028 u64 64),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u107 Z2240 107),Z7023,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3073 u64 64),Z7675,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z5360 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1660,(R Z6428 u85 85),Z1660,Z1660⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7286 u64 64) u74 74),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3328,Z7837,Z3328,Z3328⟩⟩,⟨⟨(R u90 Z929 90),Z5699,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1882,Z6725,Z1882,Z1882⟩,⟨Z2646,(R Z7398 u85 85),Z2646,Z2646⟩,Z3680⟩,⟨⟨(R u87 (R Z1197 u85 85) 87),Z5782,(R u87 (R Z1197 u85 85) 87),(R u87 (R Z1197 u85 85) 87)⟩,⟨(R u8 Z2058 8),(R Z6883 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2847,Z7552,Z2847,Z2847⟩,Z3886⟩⟩,⟨⟨⟨Z247,(R Z5205 u84 84),Z247,Z247⟩,⟨(R (R Z1514 u85 85) u94 94),(R Z6120 u85 85),(R (R Z1514 u85 85) u94 94),(R (R Z1514 u85 85) u94 94)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7067 u16 16) u64 64),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u45 Z3121 45),(R Z7735 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z5381 u84 84),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6474,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7321 u16 16) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3420⟩,⟨⟨Z995,Z5718,Z995,Z995⟩,⟨Z1943,(R Z6780 u85 85),Z1943,Z1943⟩,⟨(R Z2676 u84 84),(R Z7425 u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3761⟩,⟨⟨Z1254,(R (R Z5814 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2081,Z6934,Z2081,Z2081⟩,⟨Z2876,(R Z7591 u85 85),Z2876,Z2876⟩,(R Z4286 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4546 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1360,(R (R Z5845 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2178,Z6976,Z2178,Z2178⟩,⟨Z2946,(R (R Z7626 u64 64) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z360 8),Z5272,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1603 87),Z6302,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2323 109),(R (R Z7144 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,(R Z7778 u94 94),Z3260,Z3260⟩⟩,⟨⟨(R Z746 u16 16),(R Z5409 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R Z6586 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R Z7345 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3553⟩,⟨⟨(R u22 Z1100 22),(R (R Z5748 u62 62) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1990,(R (R Z6817 u64 64) u85 85),Z1990,Z1990⟩,⟨(R Z2783 u86 86),(R Z7467 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3826⟩⟩,⟨⟨⟨Z88,(R (R Z4616 u62 62) u126 126),Z88,Z88⟩,⟨Z1411,Z5972,Z1411,Z1411⟩,⟨(R u107 Z2227 107),(R Z7004 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3028 107),(R Z7657 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z5301 u62 62) u126 126),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1625,(R Z6400 u64 64),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7232 u74 74),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3314 u126 126),(R (R Z7795 u64 64) u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5667,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1859,(R Z6688 u64 64),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z7373 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩,⟨⟨(R u22 Z1121 22),Z5768,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z2044,(R Z6852 u94 94),Z2044,Z2044⟩,⟨(R u87 Z2822 87),Z7507,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3862⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4724 u62 62) u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u90 Z1452 90),(R Z6050 u85 85),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2245 43),Z7032,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3079,Z7679,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z596 76),(R Z5367 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1670,(R Z6438 u85 85),Z1670,Z1670⟩,⟨Z2482,(R Z7295 u16 16),Z2482,Z2482⟩,⟨Z3357,(R Z7848 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5705 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1886,(R Z6735 u85 85),Z1886,Z1886⟩,⟨Z2650,Z7407,Z2650,Z2650⟩,Z3688⟩,⟨⟨Z1201,(R (R Z5788 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u8 Z2062 8),(R Z6905 u74 74),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2856,(R Z7568 u85 85),Z2856,Z2856⟩,Z4216⟩⟩,⟨⟨⟨(R u78 Z282 78),Z5248,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u22 Z1521 22),Z6154,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2300 45),(R Z7086 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),(R Z7739 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5386 u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1754,(R Z6490 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R (R Z7325 u16 16) u85 85),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩,⟨⟨Z999,Z5724,Z999,Z999⟩,⟨Z1962,Z6788,Z1962,Z1962⟩,⟨(R Z2680 u84 84),Z7429,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3765⟩,⟨⟨(R u90 Z1283 90),Z5820,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2089,Z6953,Z2089,Z2089⟩,⟨Z2880,(R (R Z7596 u64 64) u85 85),Z2880,Z2880⟩,(R Z4312 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25526 ok25526)
