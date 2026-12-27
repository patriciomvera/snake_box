import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s18121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565330604086) (lf 57349) (lf 57349)) (lf 132503030833321) (lf 16980386013) (lf 3522833)) (node (node (lf 11543879818) (lf 139654083887216) (lf 11543879818) (lf 11543879818)) (lf 12953575583) (lf 9076870068535266164902) (lf 3473761)) (node (node (lf 1269787) (lf 9933258772) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 140203773485263) (lf 105563317338136)) (node (node (lf 26940786647049) (lf 12617809956) (lf 26940786647049) (lf 26940786647049)) (lf 12544182333624451366932) (lf 17114783975) (lf 9150449838557864919070))) (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 93696104703966975552176150) (lf 123709890896033) (lf 3522847)) (node (node (lf 149538950201352) (lf 9371900858127027437632) (lf 149538950201352) (lf 149538950201352)) (lf 175926222979120) (lf 136905372803273) (lf 3482023)) (node (node (lf 10551960982613777367054) (lf 96766418944048) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 100949364644900102929432590) (lf 111225344864161882050265136) (lf 9371846792941266337816)) (node (node (lf 128104984289445) (lf 1062952877964492848) (lf 128104984289445) (lf 128104984289445)) (lf 1777863) (lf 136905574121688) (lf 94569274638376))) (node (node (node (lf 11208417415) (lf 139654889193596) (lf 11208417415) (lf 11208417415)) (lf 66524279136281) (lf 133056612319460) (lf 3162419)) (node (node (lf 116558434312338) (lf 1826956) (lf 116558434312338) (lf 116558434312338)) (lf 125358554259588) (lf 15906726059) (lf 3506557)) (node (node (lf 123158188531864) (lf 9529917454) (lf 123158188531864) (lf 123158188531864)) (lf 1712209) (lf 1085497268139327664) (lf 94568603549726)) (node (node (lf 26941055131685) (lf 15570796648) (lf 26941055131685) (lf 26941055131685)) (lf 8120967257) (lf 208915598884972) (lf 7379517376979811090472))) (node (node (node (lf 900812293645844612) (lf 123158724870216) (lf 900812293645844612) (lf 900812293645844612)) (lf 1126004373065187482) (lf 16443547813) (lf 3457357)) (node (node (lf 31337759301641) (lf 936825697434468360) (lf 31337759301641) (lf 31337759301641)) (lf 99135754527527676485861384) (lf 139104396091565) (lf 9297870665461944008728)) (node (node (lf 126456052383911) (lf 16375873652) (lf 126456052383911) (lf 126456052383911)) (lf 7584096337) (lf 139104664461525) (lf 113260301500446)) (node (lf 8707709976289488486564) (lf 614427) (lf 140204310388927) (lf 138550008840236)))) (node (node (node (node (lf 1106053) (lf 131953610063926) (lf 1106053) (lf 1106053)) (lf 131953275011240) (lf 778319) (lf 3490073)) (node (node (lf 5301854223) (lf 9371846809433940754486) (lf 5301854223) (lf 5301854223)) (lf 140200686117023) (lf 62129453998121) (lf 3162467)) (node (node (lf 10671579283) (lf 765702106002047012) (lf 10671579283) (lf 10671579283)) (lf 13893197963) (lf 1144046262788374734) (lf 123155503644696)) (node (node (lf 57727112224777) (lf 96768163708966) (lf 57727112224777) (lf 57727112224777)) (lf 9003002018649834406084) (lf 66528306077753) (lf 8265042151815214858270))) (node (node (node (lf 11074183301) (lf 131955623329876) (lf 11074183301) (lf 11074183301)) (lf 135802505322663) (lf 1013431976714698912) (lf 3326245)) (node (node (lf 3422724115) (lf 9298113886230101524552) (lf 3422724115) (lf 3422724115)) (lf 869299194305052832) (lf 9150666052579048063176) (lf 3408249)) (node (node (lf 8191210140627843104918) (lf 129751768203320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 131405666967751) (lf 132507192107217) (lf 9371900836136794882072)) (node (node (lf 1044931881915957412) (lf 114361826410552) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 2023635) (lf 17114833147) (lf 123156577386536))) (node (node (node (lf 1677795333) (lf 123157516910646) (lf 1677795333) (lf 1677795333)) (lf 66524279021593) (lf 7315693637) (lf 3375425)) (node (node (lf 2080579607) (lf 122608164405296) (lf 2080579607) (lf 2080579607)) (lf 13893181639) (lf 15772246187) (lf 3408255)) (node (node (lf 125905692598437) (lf 10738630676) (lf 125905692598437) (lf 125905692598437)) (lf 62128917192783) (lf 9224480056519836713138) (lf 105563719991326)) (node (node (lf 97318390292645) (lf 114362363281476) (lf 97318390292645) (lf 97318390292645)) (lf 8120901657) (lf 1139548161054703804) (lf 8855301938875533361192))) (node (node (node (lf 2885804043) (lf 139651399532616) (lf 2885804043) (lf 2885804043)) (lf 12953559213) (lf 7449944167) (lf 3539279)) (node (node (lf 10330573028832560988168) (lf 90169080578056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 114912455614601) (lf 1135039063399415980) (lf 9371702677753190219800)) (node (node (lf 1384489) (lf 8560036937906308562980) (lf 1384489) (lf 1384489)) (lf 132506252353737) (lf 1135041812513980628) (lf 136350046027806)) (node (lf 8707709976289488437388) (lf 1810635) (lf 1148553160883421374) (lf 138550008840236)))) (node (node (node (node (lf 1204359) (lf 109964048269376) (lf 1204359) (lf 1204359)) (lf 12282388627) (lf 1827023) (lf 3440925)) (node (node (lf 113259295359110) (lf 9371900852629469298742) (lf 113259295359110) (lf 113259295359110)) (lf 140200551833759) (lf 136905372803303) (lf 3211625)) (node (node (lf 19059130388) (lf 1062939681409040420) (lf 19059130388) (lf 19059130388)) (lf 182524299526212) (lf 62129856946281) (lf 139648178307096)) (node (node (lf 57728185999369) (lf 12617826342) (lf 57728185999369) (lf 57728185999369)) (lf 9003002017000365523092) (lf 13872496543862660726840) (lf 9298086841542593069086))) (node (node (node (lf 2617319431) (lf 136354475212896) (lf 2617319431) (lf 2617319431)) (lf 1107986125593821334) (lf 876647) (lf 3326247)) (node (node (lf 1220629) (lf 9372026966613175435342) (lf 1220629) (lf 1220629)) (lf 106115489988768) (lf 9150666052579047833768) (lf 3506553)) (node (node (lf 123705863954585) (lf 12751831102) (lf 123705863954585) (lf 123705863954585)) (lf 113813078204559) (lf 132507191877809) (lf 9372026936926361485336)) (node (node (lf 163830185680906) (lf 13959299128) (lf 163830185680906) (lf 163830185680906)) (lf 1630359) (lf 17114816755) (lf 105564391079976))) (node (node (node (lf 40134926082057) (lf 139650191573046) (lf 40134926082057) (lf 40134926082057)) (lf 16845889725) (lf 15906709733) (lf 3506497)) (node (node (lf 10671562903) (lf 1728568) (lf 10671562903) (lf 10671562903)) (lf 13893165191) (lf 8389533805) (lf 6198817661073102192664)) (node (node (lf 125355601207428) (lf 9932570644) (lf 125355601207428) (lf 125355601207428)) (lf 7583965257) (lf 68727597867093) (lf 123155906297886)) (node (lf 95119232770189) (lf 14564368537) (lf 1139544861982818492) (lf 9371900844932887904296))) (node (node (node (lf 13624254603) (lf 139651802185806) (lf 13624254603) (lf 13624254603)) (lf 138551351550124) (lf 16040927463) (lf 3473749)) (node (node (lf 88520954912905) (lf 96766150443016) (lf 88520954912905) (lf 88520954912905)) (lf 128107668971721) (lf 69826572574823) (lf 109961363914776)) (node (node (lf 57727112241189) (lf 846773497975144484) (lf 57727112241189) (lf 57727112241189)) (lf 131956429430984) (lf 8121147447) (lf 7822239229252087496734)) (node (lf 62126769446957) (lf 1826971) (lf 3293443) (lf 1638472)))) (node (node (node (node (lf 4630814725) (lf 136352327729216) (lf 4630814725) (lf 4630814725)) (lf 1499191) (lf 1585320401457315920) (lf 3359007)) (node (node (lf 5435940873) (lf 9298276005921082507318) (lf 5435940873) (lf 5435940873)) (lf 1441187619047669808) (lf 136905372803301) (lf 3342703)) (node (node (lf 1302559) (lf 93467884060714) (lf 1302559) (lf 1302559)) (lf 1695823) (lf 62129722695761) (lf 9297978751853001097240)) (node (node (lf 97318121824393) (lf 12617859114) (lf 97318121824393) (lf 97318121824393)) (lf 974919) (lf 136905708437736) (lf 9371900839435329765406))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 35737953558553) (lf 1990885) (lf 3326251)) (node (node (lf 117108257235091) (lf 9298276029010826690656) (lf 117108257235091) (lf 117108257235091)) (lf 125908377182341) (lf 7449960491) (lf 3391869)) (node (node (lf 123156108132504) (lf 15838838892) (lf 123156108132504) (lf 123156108132504)) (lf 8191291231262545068174) (lf 132506789224625) (lf 7822176178857304195102)) (node (node (lf 11611234443) (lf 16375513144) (lf 11611234443) (lf 11611234443)) (lf 5973385289) (lf 2056427) (lf 131952670539816))) (node (node (node (lf 110511187370117) (lf 131954281152576) (lf 110511187370117) (lf 110511187370117)) (lf 12819194011) (lf 16443613413) (lf 3424585)) (node (node (lf 10671546503) (lf 1827004) (lf 10671546503) (lf 10671546503)) (lf 57729259970569) (lf 139104396091627) (lf 7379409281792660979736)) (node (node (lf 1324114368224616454) (lf 134153036365940) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 925777) (lf 139104664576213) (lf 139648580960286)) (node (lf 130304007577765) (lf 16711885001) (lf 14093884496544365527102) (lf 105564659515436))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 69823350956063) (lf 16040911047) (lf 3318163)) (node (node (lf 972865490711134356) (lf 107761266884616) (lf 972865490711134356) (lf 972865490711134356)) (lf 8560226109437932765320) (lf 132507192090831) (lf 136349643374616)) (node (node (lf 31338833174537) (lf 936838887815708708) (lf 31338833174537) (lf 31338833174537)) (lf 1728659) (lf 16712130791) (lf 7379562407478526738462)) (node (lf 7583703081) (lf 1663131) (lf 3375377) (lf 1966192))))) (node (node (node (node (node (lf 90117) (lf 113261912113206) (lf 90117) (lf 90117)) (lf 132504104607917) (lf 16980353237) (lf 3375385)) (node (node (lf 94567463469188) (lf 138555109113976) (lf 94567463469188) (lf 94567463469188)) (lf 17114341567) (lf 1908841) (lf 3490145)) (node (node (lf 253979) (lf 10738565176) (lf 253979) (lf 253979)) (lf 647243) (lf 140203773452495) (lf 109961363914776)) (node (node (lf 57727649128485) (lf 792724797640802342) (lf 57727649128485) (lf 57727649128485)) (lf 12544308436063486623764) (lf 17114783927) (lf 9298023791147809767454))) (node (node (node (lf 10000375941) (lf 116562057658446) (lf 10000375941) (lf 10000375941)) (lf 93696104730989123407757334) (lf 123709622460577) (lf 3178789)) (node (node (lf 149538950479886) (lf 8855446067257749012544) (lf 149538950479886) (lf 149538950479886)) (lf 106115691421857) (lf 136905372803241) (lf 3178869)) (node (node (lf 88521357615247) (lf 103365905317936) (lf 88521357615247) (lf 88521357615247)) (lf 100949364644899552838074382) (lf 13577312605488242360368) (lf 9371873814539030609944)) (node (node (lf 128104447385737) (lf 12617908272) (lf 128104447385737) (lf 128104447385737)) (lf 2023641) (lf 8523849851) (lf 1376296))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (lf 35737953443865) (lf 7315726437) (lf 3359031)) (node (node (lf 116558232961156) (lf 14966439950) (lf 116558232961156) (lf 116558232961156)) (lf 5302198343) (lf 16846282987) (lf 3539325)) (node (node (lf 1315106069726691365) (lf 12617629710) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 5436465225) (lf 7852679219) (lf 94568603549726)) (node (node (lf 59926672416811) (lf 15839232108) (lf 59926672416811) (lf 59926672416811)) (lf 6510288921) (lf 208915598835820) (lf 7822239234749645635624))) (node (node (node (lf 7379454317793297612932) (lf 131954818023496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1126004373065121946) (lf 15369543845) (lf 3490125)) (node (node (lf 10330428896601853558792) (lf 9396355080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 128106595147973) (lf 139104127590573) (lf 9371657641756916432920)) (node (node (lf 126455112851590) (lf 6494001601647080685604) (lf 126455112851590) (lf 126455112851590)) (lf 123709085573321) (lf 1135043461982863588) (lf 116558836432926)) (node (lf 8707655931444491223180) (lf 1007643) (lf 1148555360443678942) (lf 139649520484396)))) (node (node (node (node (lf 1138821) (lf 136351656640566) (lf 1138821) (lf 1138821)) (lf 131954281685164) (lf 1040479) (lf 3522841)) (node (node (lf 9961593097067773902854) (lf 7822347328837284118582) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12819292319) (lf 66527500509225) (lf 3309923)) (node (node (lf 1302683) (lf 792723703766319140) (lf 1302683) (lf 1302683)) (lf 128656686538890) (lf 1144046262788341966) (lf 131951596797976)) (node (node (lf 31339370061833) (lf 936839987327336486) (lf 31339370061833) (lf 31339370061833)) (lf 8117540287063797563540) (lf 13872496543863466164312) (lf 9150485867354883948574))) (node (node (node (lf 13221666949) (lf 138552693194836) (lf 13221666949) (lf 13221666949)) (lf 855784546461073558) (lf 1013431976446263456) (lf 3162407)) (node (node (lf 10403094675) (lf 9371900862525073948744) (lf 10403094675) (lf 10403094675)) (lf 106115624304816) (lf 9150666052579048063144) (lf 3424633)) (node (node (lf 8191210140627843104910) (lf 1146936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 114912858267791) (lf 132507192107185) (lf 9298167903037351002136)) (node (node (lf 1044928033423917192) (lf 1540152) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1728663) (lf 16980599027) (lf 131952670539816))) (node (node (node (lf 2751668233) (lf 131953610063926) (lf 2751668233) (lf 2751668233)) (lf 12819341491) (lf 7315693605) (lf 3408193)) (node (node (lf 3691192343) (lf 14161412144) (lf 3691192343) (lf 3691192343)) (lf 15503794375) (lf 9224444023324234301610) (lf 3473791)) (node (node (lf 94569275629700) (lf 96766955749396) (lf 94569275629700) (lf 94569275629700)) (lf 6510223439) (lf 2007157) (lf 109961766567966)) (node (node (lf 103915728511147) (lf 134153572876356) (lf 103915728511147) (lf 103915728511147)) (lf 15101272277) (lf 1139548161054572732) (lf 9371846801737359360040))) (node (node (node (lf 9597722763) (lf 116562057658446) (lf 9597722763) (lf 9597722763)) (lf 16980123837) (lf 7047274535) (lf 3375445)) (node (node (lf 10330573028832560971784) (lf 747672308692598792) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 128107132035269) (lf 1135037413930598572) (lf 1245208)) (node (node (lf 26940786663461) (lf 91270471270436) (lf 26940786663461) (lf 26940786663461)) (lf 123159329751240) (lf 1135043461982748884) (lf 138549069316126)) (node (lf 1450033) (lf 2056413) (lf 9408965512754617893054) (lf 9371954890327439704108)))) (node (node (node (node (lf 1204363) (lf 113262583201856) (lf 1204363) (lf 1204363)) (lf 16308953267) (lf 2089183) (lf 3473693)) (node (node (lf 113260302033034) (lf 9150593966940080570422) (lf 113260302033034) (lf 113260302033034)) (lf 1144019871287656606) (lf 132506789404841) (lf 3228009)) (node (node (lf 19059130388) (lf 11007000612) (lf 19059130388) (lf 19059130388)) (lf 182526178623562) (lf 62129856946257) (lf 7379517368183718068248)) (node (node (lf 97318121824421) (lf 846773498377797674) (lf 97318121824421) (lf 97318121824421)) (lf 729159) (lf 13872496542763149099064) (lf 8855392005370522796062))) (node (node (node (lf 2617368583) (lf 138553498501216) (lf 2617368583) (lf 2617368583)) (lf 1107989974220062870) (lf 1594336947366314084) (lf 3162411)) (node (node (lf 5704425491) (lf 9298167936022699835476) (lf 5704425491) (lf 5704425491)) (lf 1613893) (lf 9150666052578913616040) (lf 3187075)) (node (node (lf 123708011454623) (lf 13154484292) (lf 123708011454623) (lf 123708011454623)) (lf 131405532717199) (lf 132507057856721) (lf 9372080980121890029592)) (node (node (lf 163834346438699) (lf 15570108472) (lf 163834346438699) (lf 163834346438699)) (lf 2023575) (lf 17114816747) (lf 109962437656616))) (node (node (node (lf 92919001325703) (lf 109964048269376) (lf 92919001325703) (lf 92919001325703)) (lf 12685041835) (lf 16443580645) (lf 3522881)) (node (node (lf 10268893319) (lf 1826872) (lf 10268893319) (lf 10268893319)) (lf 1035941177416278150) (lf 68727060930605) (lf 86871619387416)) (node (node (lf 125355869642884) (lf 12617678868) (lf 125355869642884) (lf 125355869642884)) (lf 663625) (lf 66528306045013) (lf 131951999451166)) (node (lf 130304812884139) (lf 15101272265) (lf 2089087) (lf 9371954888128416448552))) (node (node (node (lf 10403045515) (lf 123159530176596) (lf 10403045515) (lf 10403045515)) (lf 1564735) (lf 16577798375) (lf 3490133)) (node (node (lf 119307817394313) (lf 103363220275208) (lf 119307817394313) (lf 119307817394313)) (lf 128107132035209) (lf 69826572574799) (lf 116558433779736)) (node (node (lf 31339370061863) (lf 7674638258362913259556) (lf 31339370061863) (lf 31339370061863)) (lf 696403) (lf 8523800631) (lf 8264961087021922041886)) (node (lf 7583703085) (lf 1728715) (lf 3350935) (lf 1687630)))) (node (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (lf 31339772796967) (lf 1585320401457315920) (lf 3408159)) (node (node (lf 5436219407) (lf 9372080996614564446262) (lf 5436219407) (lf 5436219407)) (lf 175926223028280) (lf 132506789388457) (lf 3375473)) (node (node (lf 10551960965571011592206) (lf 103365502664746) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100949364644900102929465414) (lf 62129722695729) (lf 9371765728147973521432)) (node (node (lf 128104984289447) (lf 936845484885475376) (lf 128104984289447) (lf 128104984289447)) (lf 581655) (lf 136905708437720) (lf 9150593953745941037086))) (node (node (node (lf 10134610055) (lf 139654083887216) (lf 10134610055) (lf 10134610055)) (lf 66524816023607) (lf 1925351) (lf 3178801)) (node (node (lf 117108257235077) (lf 9372063005305799114848) (lf 117108257235077) (lf 117108257235077)) (lf 125358554284229) (lf 16040960235) (lf 3416479)) (node (node (lf 1008911880453079192) (lf 792711603501269006) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8781650092566125297806) (lf 1085498367919587536) (lf 8264898036627138740254)) (node (node (lf 15772000427) (lf 12752224318) (lf 15772000427) (lf 15772000427)) (lf 8120901717) (lf 2072701) (lf 136350717116456))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (lf 16845889707) (lf 15906676933) (lf 3457353)) (node (node (lf 12282224791) (lf 15570985064) (lf 12282224791) (lf 12282224791)) (lf 99135754527527676485877828) (lf 139104127639725) (lf 7822131139562495524888)) (node (node (lf 127005875314855) (lf 1540256) (lf 127005875314855) (lf 127005875314855)) (lf 62128917192777) (lf 139104933028069) (lf 100066161770526)) (node (lf 130304007577741) (lf 14564270233) (lf 14093884494345342271550) (lf 113261241024556))) (node (node (node (lf 94567463469188) (lf 139653010145376) (lf 94567463469188) (lf 94567463469188)) (lf 69823216672799) (lf 16040911015) (lf 3375457)) (node (node (lf 972861642219094152) (lf 134149546344456) (lf 972861642219094152) (lf 972861642219094152)) (lf 8560262138234951729288) (lf 140203907735783) (lf 138548666662936)) (node (node (lf 57728185999399) (lf 1044925280483213348) (lf 57728185999399) (lf 57728185999399)) (lf 1744981) (lf 16712130743) (lf 7600923336363444011038)) (node (lf 7583834161) (lf 2056347) (lf 3408145) (lf 2031736))))) (node (node (node (node (node (lf 90119) (lf 116560447045686) (lf 90119) (lf 90119)) (lf 132504104607913) (lf 138553499295956) (lf 3408153)) (node (node (lf 11543879812) (lf 139654620758136) (lf 11543879812) (lf 11543879812)) (lf 106115691372703) (lf 66528037642313) (lf 3514795)) (node (node (lf 221203) (lf 12617777292) (lf 221203) (lf 221203)) (lf 614411) (lf 1144046262788374758) (lf 113259898847256)) (node (node (lf 31338833158153) (lf 7674638259462424887334) (lf 31338833158153) (lf 31338833158153)) (lf 134705007206549) (lf 16577781943) (lf 9371810767442782191646))) (node (node (node (lf 11074117765) (lf 138552290541646) (lf 11074117765) (lf 11074117765)) (lf 100617327796375) (lf 1013431976714764496) (lf 3195173)) (node (node (lf 1225023082331226120) (lf 9372081002112122585152) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 106115691323553) (lf 132506789159081) (lf 3252619)) (node (node (lf 105014166282383) (lf 1062946278478807088) (lf 105014166282383) (lf 105014166282383)) (lf 131405666967755) (lf 13577312604388730732592) (lf 8265096191712208519192)) (node (node (lf 128104984289417) (lf 129754184122416) (lf 128104984289417) (lf 128104984289417)) (lf 1777815) (lf 8523833459) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 113261912113206) (lf 1122313) (lf 1122313)) (lf 66524816023593) (lf 7852597349) (lf 3162431)) (node (node (lf 116558434312324) (lf 14161182740) (lf 116558434312324) (lf 116558434312324)) (lf 6912811079) (lf 16040943819) (lf 3359103)) (node (node (lf 10773348923201055662084) (lf 87970862792724) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 663631) (lf 16577896691) (lf 1294366)) (node (node (lf 59926403964965) (lf 15973449838) (lf 59926403964965) (lf 59926403964965)) (lf 8120901705) (lf 139104664527037) (lf 9371765736944066543656))) (node (node (node (lf 900812294652502150) (lf 136352864600136) (lf 900812294652502150) (lf 900812294652502150)) (lf 1126003272882405530) (lf 9003074085041038983332) (lf 3359055)) (node (node (lf 10330573011789929414664) (lf 87970057486344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 110514274869385) (lf 1135039063399416036) (lf 92369177608216)) (node (node (lf 1035927981128999046) (lf 747687701855387684) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 132505178595529) (lf 1135043461982863572) (lf 123155906297886)) (node (lf 8707709976289488486540) (lf 1827037) (lf 1148555360443547838) (lf 100067101294636)))) (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (lf 131954281685160) (lf 778271) (lf 3375389)) (node (node (lf 113810124955787) (lf 9298086854736732602422) (lf 113810124955787) (lf 113810124955787)) (lf 17114325175) (lf 108807751488355205487820840) (lf 3342691)) (node (node (lf 1269907) (lf 90169349177380) (lf 1269907) (lf 1269907)) (lf 7315529797) (lf 1144045712696983758) (lf 136349643374616)) (node (node (lf 57728186064937) (lf 1044926379994841126) (lf 57728186064937) (lf 57728186064937)) (lf 9003002018649834406036) (lf 13872496543863466164280) (lf 9298059819944828796958))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (lf 1107989974220161190) (lf 843877) (lf 3211559)) (node (node (lf 12013707411) (lf 9372026963314640552008) (lf 12013707411) (lf 12013707411)) (lf 106115624304800) (lf 8855486620552901755048) (lf 3449251)) (node (node (lf 8191210140077751713934) (lf 129754989690988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 131405666967695) (lf 132507192074449) (lf 9371954879332323426328)) (node (node (lf 1044931881915957384) (lf 12751192120) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 2023647) (lf 16980599019) (lf 138549740404776))) (node (node (node (lf 4899151881) (lf 136351656640566) (lf 4899151881) (lf 4899151881)) (lf 12819341483) (lf 7852564549) (lf 3440961)) (node (node (lf 3691241495) (lf 14966718512) (lf 3691241495) (lf 3691241495)) (lf 13490512007) (lf 1941613) (lf 3506559)) (node (node (lf 125355869667493) (lf 882786895388934164) (lf 125355869667493) (lf 125355869667493)) (lf 7583965263) (lf 68727597867123) (lf 113260301500446)) (node (node (lf 97318390292621) (lf 127557308317776) (lf 97318390292621) (lf 97318390292621)) (lf 14564368585) (lf 1139548160517701820) (lf 7822347321140702724136))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (lf 16980091053) (lf 7449927719) (lf 3391829)) (node (node (lf 88520954929301) (lf 91268592222216) (lf 88520954929301) (lf 88520954929301)) (lf 114912455598217) (lf 1135039063399366828) (lf 100065759117336)) (node (node (lf 31338833174565) (lf 846770199440212004) (lf 31338833174565) (lf 31338833174565)) (lf 131955422773448) (lf 2023543) (lf 139648580960286)) (node (lf 35737416605737) (lf 1810587) (lf 3195139) (lf 1490998)))) (node (node (node (node (lf 80273610948740) (lf 123158187999296) (lf 80273610948740) (lf 80273610948740)) (lf 16308920467) (lf 1826975) (lf 3490077)) (node (node (lf 113260302033030) (lf 9298167919530025418806) (lf 113260302033030) (lf 113260302033030)) (lf 1581121) (lf 136904835915977) (lf 3342697)) (node (node (lf 2326554) (lf 11141218342) (lf 2326554) (lf 2326554)) (lf 182526178574404) (lf 62129856946225) (lf 7822239225953552613400)) (node (node (lf 92919941079177) (lf 936842186350592042) (lf 92919941079177) (lf 92919941079177)) (lf 974937) (lf 136905775554793) (lf 9150539910550412492830))) (node (node (node (lf 9597689991) (lf 139653010145376) (lf 9597689991) (lf 9597689991)) (lf 9076653868811560468630) (lf 1892581) (lf 3195179)) (node (node (lf 5704458261) (lf 9371954912317672259668) (lf 5704458261) (lf 5704458261)) (lf 5704851525) (lf 7449976939) (lf 3219847)) (node (node (lf 123708011454617) (lf 15570403432) (lf 123708011454617) (lf 123708011454617)) (lf 131405532684431) (lf 132507057856689) (lf 92369580261406)) (node (node (lf 1342130966025822218) (lf 15838576696) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 9076798002143725928598) (lf 2089211) (lf 113260972589096))) (node (node (node (lf 110511187370119) (lf 113262583201856) (lf 110511187370119) (lf 110511187370119)) (lf 12684976283) (lf 15638241477) (lf 3547567)) (node (node (lf 12282175639) (lf 127558315638888) (lf 12282175639) (lf 12282175639)) (lf 1646665) (lf 7584194605) (lf 86871619387416)) (node (node (lf 1368103) (lf 134150351650836) (lf 1368103) (lf 1368103)) (lf 7584096337) (lf 13724936103172250681444) (lf 136350046027806)) (node (lf 130303739125901) (lf 16711950553) (lf 14093884496544902529118) (lf 9298239969427482083368))) (node (node (node (lf 11476787339) (lf 138552693194836) (lf 11476787339) (lf 11476787339)) (lf 35738356211743) (lf 15638257863) (lf 3539285)) (node (node (lf 720660063086346376) (lf 9127264264) (lf 720660063086346376) (lf 720660063086346376)) (lf 8560262142083443769540) (lf 13503521126143666995278) (lf 123155503644696)) (node (node (lf 26940786663433) (lf 8560081973902582349860) (lf 26940786663433) (lf 26940786663433)) (lf 1745107) (lf 16712130803) (lf 9297978755151535980574)) (node (lf 4362477609) (lf 2056403) (lf 3547567) (lf 1736788)))) (node (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 34638441930791) (lf 193520556818520) (lf 3473695)) (node (node (lf 5436219401) (lf 9150485886046581620800) (lf 5436219401) (lf 5436219401)) (lf 175926223028272) (lf 136904835899561) (lf 3408241)) (node (node (lf 10551960982613777399830) (lf 1062942979943923754) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 100948774286038799349235726) (lf 62129722499121) (lf 9150449835259330035736)) (node (node (lf 128104447402121) (lf 1044931877552980016) (lf 128104447402121) (lf 128104447402121)) (lf 974871) (lf 1121531563521933528) (lf 9298167906335885885470))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 31339772715033) (lf 1990887) (lf 3211569)) (node (node (lf 83572884127876) (lf 9372081028500401651824) (lf 83572884127876) (lf 83572884127876)) (lf 116561655931012) (lf 16846266603) (lf 3441021)) (node (node (lf 123158188531870) (lf 103363622928398) (lf 123158188531870) (lf 123158188531870)) (lf 8781650092566125265038) (lf 1085498367919587504) (lf 9297915704756752678942)) (node (node (lf 128654404575370) (lf 13154877508) (lf 128654404575370) (lf 128654404575370)) (lf 5973385241) (lf 1711436586065756268) (lf 138549740404776))) (node (node (node (lf 756688309476966532) (lf 138551351017536) (lf 756688309476966532) (lf 756688309476966532)) (lf 855787295240175770) (lf 15906676901) (lf 3375437)) (node (node (lf 12282159239) (lf 16376291444) (lf 12282159239) (lf 12282159239)) (lf 99135164195684672269221896) (lf 139104396091621) (lf 8264852997332330070040)) (node (node (lf 127005875298439) (lf 13154648132) (lf 127005875298439) (lf 127005875298439)) (lf 6510223433) (lf 139104933028053) (lf 105563719991326)) (node (lf 130303739076749) (lf 16711884953) (lf 115457101795695841518534718) (lf 123156845821996))) (node (node (node (lf 9463480452) (lf 136355548954736) (lf 9463480452) (lf 9463480452)) (lf 1432179870104207390) (lf 16577781927) (lf 3408225)) (node (node (lf 972865490711134344) (lf 9530605582) (lf 972865490711134344) (lf 972865490711134344)) (lf 8560262142083443769480) (lf 132507192058063) (lf 139648178307096)) (node (node (lf 57727112241161) (lf 11006312484) (lf 57727112241161) (lf 57727112241161)) (lf 64327135043605) (lf 17114783987) (lf 7822284265248361283614)) (node (lf 11216124835161333661736) (lf 9224371956932425629850) (lf 3457297) (lf 2064508))))) (node (node (node (node (node (lf 1161938600137375748) (lf 123157516910646) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 105564995944616) (lf 794719) (lf 3424537)) (node (node (lf 1171471) (lf 139654889193596) (lf 1171471) (lf 1171471)) (lf 140200686117047) (lf 66528037642281) (lf 3539297)) (node (node (lf 221195) (lf 1310860) (lf 221195) (lf 221195)) (lf 15772278987) (lf 1080995317913796814) (lf 116558433779736)) (node (node (lf 57728185999397) (lf 8560081975002093977638) (lf 57728185999397) (lf 57728185999397)) (lf 134704470204565) (lf 2039929) (lf 7822320294045380313118))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 105015642742935) (lf 1013431976714764448) (lf 3227941)) (node (node (lf 149538950479880) (lf 7822347338732888768584) (lf 149538950479880) (lf 149538950479880)) (lf 106115557105825) (lf 136904835670185) (lf 3375481)) (node (node (lf 8191075032088930599054) (lf 11812306992) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 114912858300559) (lf 132507192107241) (lf 9298113859841822457880)) (node (node (lf 792726454291169416) (lf 12617924658) (lf 792726454291169416) (lf 792726454291169416)) (lf 1728711) (lf 8523833451) (lf 105564391079976))) (node (node (node (lf 1677795335) (lf 116560447045686) (lf 1677795335) (lf 1677795335)) (lf 66524816023577) (lf 7047258149) (lf 3350935)) (node (node (lf 1237015) (lf 122608164323366) (lf 1237015) (lf 1237015)) (lf 4899528711) (lf 16040943787) (lf 3383707)) (node (node (lf 95119098552453) (lf 882793497827508244) (lf 95119098552453) (lf 95119098552453)) (lf 5436465225) (lf 16443662515) (lf 100066161770526)) (node (node (lf 59926672416805) (lf 16376103028) (lf 59926672416805) (lf 59926672416805)) (lf 5973286937) (lf 1139548161054703836) (lf 8265006128515753967656))) (node (node (node (lf 900812294652502148) (lf 138551887888456) (lf 900812294652502148) (lf 900812294652502148)) (lf 1126004372394033306) (lf 1892455) (lf 3457359)) (node (node (lf 10330573028832560988180) (lf 738665109437841416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 128107132035271) (lf 1080994218402152620) (lf 9297915701458217795608)) (node (node (lf 126456052375686) (lf 7674593222366639472676) (lf 126456052375686) (lf 126456052375686)) (lf 132506252353743) (lf 1117027414004498644) (lf 131951999451166)) (node (lf 8707709974640019669132) (lf 1810643) (lf 1148555359906676926) (lf 136350985551916)))) (node (node (node (node (lf 1138823) (lf 139650191573046) (lf 1138823) (lf 1138823)) (lf 168232929878034) (lf 1843423) (lf 3391773)) (node (node (lf 86871016292486) (lf 8265096208204882935862) (lf 86871016292486) (lf 86871016292486)) (lf 17114325151) (lf 108807456308923179341512744) (lf 3178857)) (node (node (lf 1269899) (lf 103365100011556) (lf 1269899) (lf 1269899)) (lf 1495254455284219972) (lf 1974385) (lf 138548666662936)) (node (node (lf 57727649128457) (lf 11140530214) (lf 57727649128457) (lf 57727649128457)) (lf 9002984002601856041108) (lf 13872496543863466033208) (lf 9371846796239801221150))) (node (node (node (lf 7231862348606289805445) (lf 131956428636256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1107989974220161174) (lf 876645) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 9372081006510169096264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115624206496) (lf 9150634525732254580904) (lf 3473785)) (node (node (lf 106113677910169) (lf 1540236) (lf 106113677910169) (lf 106113677910169)) (lf 131405532717255) (lf 132507192074417) (lf 9298239960631389061144)) (node (node (lf 1044931881915941000) (lf 13153894456) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 2023623) (lf 2072827) (lf 100066832859176))) (node (node (node (lf 4899282953) (lf 138550679928886) (lf 4899282953) (lf 4899282953)) (lf 12819341467) (lf 6778560549) (lf 3473729)) (node (node (lf 10268893331) (lf 14966816824) (lf 10268893331) (lf 10268893331)) (lf 15503843527) (lf 7584194667) (lf 3539327)) (node (node (lf 1026915284316102788) (lf 1098959680723943444) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 6510223433) (lf 66528306159701) (lf 116558836432926)) (node (node (lf 130304007577771) (lf 134155988795496) (lf 130304007577771) (lf 130304007577771)) (lf 16711885013) (lf 9335178535360133824700) (lf 9298113868637915480104))) (node (node (node (lf 11476770955) (lf 138552290541646) (lf 11476770955) (lf 11476770955)) (lf 139101174472877) (lf 6912794663) (lf 3424597)) (node (node (lf 88520954929289) (lf 792708304966385672) (lf 88520954929289) (lf 88520954929289)) (lf 128106595131529) (lf 1957999) (lf 105563317338136)) (node (node (lf 22542605918217) (lf 792723698129174564) (lf 22542605918217) (lf 22542605918217)) (lf 131956429430990) (lf 8523817079) (lf 7379517371482252951582)) (node (lf 4362477613) (lf 2056415) (lf 3252619) (lf 1572928)))) (node (node (node (node (lf 2483101701) (lf 131954281152576) (lf 2483101701) (lf 2483101701)) (lf 133053122240658) (lf 1843297) (lf 3522845)) (node (node (lf 3288457225) (lf 9371954895824997842998) (lf 3288457225) (lf 3288457225)) (lf 35738356228145) (lf 128108608430249) (lf 3162479)) (node (node (lf 2326548) (lf 792727002301202474) (lf 2326548) (lf 2326548)) (lf 182526178623556) (lf 62129856913457) (lf 8264961083723387158552)) (node (node (lf 128104447402149) (lf 1062952877561839658) (lf 128104447402149) (lf 128104447402149)) (lf 729111) (lf 1121531563521933528) (lf 9298113863140357341214))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 35737953558569) (lf 1925349) (lf 3244331)) (node (node (lf 5704425477) (lf 9372026976508780085344) (lf 5704425477) (lf 5704425477)) (lf 125908377215173) (lf 7315742763) (lf 3375485)) (node (node (lf 105563922088088) (lf 1099008060846669932) (lf 105563922088088) (lf 105563922088088)) (lf 8781650092566125297862) (lf 132507057660081) (lf 6715371534432717832222)) (node (node (lf 1342130966025822218) (lf 15972810808) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 6510288981) (lf 2056435) (lf 123156577386536))) (node (node (node (lf 92919001325701) (lf 116561118134336) (lf 92919001325701) (lf 92919001325701)) (lf 12819259563) (lf 15638241445) (lf 3408201)) (node (node (lf 10671546515) (lf 1728700) (lf 10671546515) (lf 10671546515)) (lf 40136939708425) (lf 8389500973) (lf 6715326495137909162008)) (node (node (lf 1324087979945549830) (lf 1310776) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 794705) (lf 139104933028083) (lf 138549069316126)) (node (lf 97318390243469) (lf 15101272217) (lf 14093884496544902398014) (lf 1409068))) (node (node (node (lf 13624270987) (lf 139652204838996) (lf 13624270987) (lf 13624270987)) (lf 69823350956087) (lf 15638257831) (lf 3359063)) (node (node (lf 7969714099905612644488) (lf 12617580552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7969930299079227113608) (lf 140203907735787) (lf 131951596797976)) (node (node (lf 57727649128487) (lf 96768029491236) (lf 57727649128487) (lf 57727649128487)) (lf 1990867) (lf 17114800375) (lf 9371765731446508404766)) (node (lf 62126769446953) (lf 2056395) (lf 3211535) (lf 1835104)))) (node (node (node (node (lf 11074084997) (lf 131954818023496) (lf 11074084997) (lf 11074084997)) (lf 93696104730989123407855638) (lf 193520556818512) (lf 3490079)) (node (node (lf 149536802717704) (lf 7822347334334842257472) (lf 149536802717704) (lf 149536802717704)) (lf 1441187619047669808) (lf 128108474212521) (lf 3457393)) (node (node (lf 10551960982613777399822) (lf 11409653802) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100949364644900102929465358) (lf 13577312605488510992432) (lf 8265042148516679974936)) (node (node (lf 97318121808009) (lf 11811618864) (lf 97318121808009) (lf 97318121808009)) (lf 103367511432038938879508502) (lf 136905708339416) (lf 9371954882630858309662))) (node (node (node (lf 13355835527) (lf 139654620758136) (lf 13355835527) (lf 13355835527)) (lf 66524279136297) (lf 1990891) (lf 3244337)) (node (node (lf 954846693886673028) (lf 122608164077576) (lf 954846693886673028) (lf 954846693886673028)) (lf 125357748953220) (lf 15906726091) (lf 3473789)) (node (node (lf 1008911880453079192) (lf 936826793187803150) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8781650092016033906830) (lf 1085498367919390896) (lf 9371702681051725103134)) (node (node (lf 1417261) (lf 13960183888) (lf 1417261) (lf 1417261)) (lf 6510288969) (lf 208915598884980) (lf 139649252048936))) (node (node (node (lf 900803497552822404) (lf 116561655005256) (lf 900803497552822404) (lf 900803497552822404)) (lf 1126004373065187498) (lf 16443547845) (lf 3391821)) (node (node (lf 1253401) (lf 76974941208584) (lf 1253401) (lf 1253401)) (lf 99135754527527676485877768) (lf 132507057823917) (lf 8855148807692109463576)) (node (node (lf 100066833784966) (lf 15839002732) (lf 100066833784966) (lf 100066833784966)) (lf 7583965257) (lf 136905641205973) (lf 109961766567966)) (node (lf 6936768500368374268044) (lf 1007691) (lf 140204578889919) (lf 131952938975276))) (node (node (node (lf 94567463469188) (lf 138554572243056) (lf 94567463469188) (lf 94567463469188)) (lf 12953575607) (lf 15503777959) (lf 3440993)) (node (node (lf 972865490711117960) (lf 1098959682335047700) (lf 972865490711117960) (lf 972865490711117960)) (lf 8560262142083443753096) (lf 140203907735759) (lf 100065759117336)) (node (node (lf 31339370061861) (lf 1062952877159186468) (lf 31339370061861) (lf 31339370061861)) (lf 12544308436063486623812) (lf 16577880247) (lf 8855301933377975222302)) (node (lf 106114751766697) (lf 15101305045) (lf 3490065) (lf 2080894))))))
set_option maxRecDepth 524288 in
private def p18121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdcc05a8afc960b105406d810b02592a9620385a31549292e13f840f149508b635d86a8845708ac1d9822c9607185434286c08cdb168c2b783730776154433649ef93de0472580c58315cb104c5724aff87d60fb41304afd8aa20e0a54dc41515352bee1468a4a95f30f242a88ab294bf047452f829e95ef0cb40494a5d94ba0a72336c3830cda19cc35d86850d521b24360858b0baa14442de4af594061aa2579c56f150d2bc61b982b506fd190e36386428cef1aa42c7439f8d8e19dc1cf4aef8afa16042204a9d87c62a72576c40f06d20f4c21246538caa194a575c6cb0ccf1a843334ae993ae2b9e1f0811495cb16a42f24ae3809a03a246fc04d11bd2b8605a80e684bf103413d825e95bf0f0420e4aa58bae2a9420e49e5882a0a3c4f24add878a12142c84adb86ee0ff256cc47709592b5e2bd859a95ab126456a8440958709ac5614ad589b216b42e34ad1882a2b4212fc5a304be2762569c3bf06ba106a568c28113c90e36201838c94830dd45204acf88320324343811d0c4319543104acd878610640738acb8cfe2b263568606958f15e42ba844084bf097c54e4a6194c20472562c5a315292b0e2d785ca955b1944342868308392a5613b8a951541297652e86c487f7104c144812907f6179230ccaad0c312b062d985b108812aa61bb85b10a91187e30f8aa905392afe1ba838c957b0dd41c44abb8d0a1a0a55cc60f0c09295e08180c914ae0472033c9f301cd0196032800900cd2ade20085ca94e7126453946a588e211443524ab5810224ba558c5770826155c2ad85a915612ace05a8a0186e62802558c5e3155f13dc27d844094ff102c53f4aad8d8e19ea53fc41d0cf61b1c30c86c514fd29c61ee8a709533103c54c4a85877a0dcc5424aab85361a0c554c6850ca12a9e1ec84a10b3d2a9633d8aa38d8e1b12550c40b0ae609dc2eb4a9f8cf6277254ec40b0ae609ec2eb4a9b8516036c4f24a8184f22a0254cc3cf07fe109a54bc5d7152b1b14363864905352a4e2b98277150d29de2078a7695230b2417e49f993f216fa547c6bb0d712a3633986850d8216fa170c2e1151719b432bc6bb0cad19be356866e95130dcc1db8383140a2772543c40b0b46296c2eb86b90d761b22542c38301ce2a0e33686bb0c092a0620585a314b61ae435d861b0d9229fe08e839d0bad29f62da857714f7104c14185e494f319b435d861a94ef0f545334a0194020e0a53ac4710bc527e64fc86b894e715dc2098491088216cc27b85e294e3035407c4a6f87c616fa536c5570ab61102535c6850c3d29a64fd81128c1f1aec3074a678802109a532c6830d0a1ac2531c27513d2298614d8a5f8c322976363864894b7168c2df4a59820627a452bc11314ab1864363860c94a703444f24a51879e166a00cc0190289293e03784ec88fb11fc23e83b4949b131c2824a4b8b6a29262c185e4948f008c0414a458d6218263428608948701bc03d4a3b88a212aa042c4770c810206040800b0109288e1ec83b48c6b11ec2638a2302cd18ae22f8562885f12e40da442d88ee066c5184143806610bc0ac842d0862050c51d81b4885f18ac31686b30d6a188c31a8143085e06d232dc3a10746196a0dac069036929061ff838c947f15ec1ec84a70b3928f603a81bc947718cc311463d8c4a18f40fe4a3986fa1fd251bc3cd0769282e015838701851a9629384ac8b4300ac50545998b320e8c2d046938d4a1a4a51ac10f021a0052320c03d02cd182e31b85ef143917b62f680068beb1acc32045d18bea182a2e4c5c907d61742519c043076928c601e81628c7b1ad431e468d8d6618aa317c02d08c605422f7c5ef0c5d17ce21985f30d1928be01f833508f20b4a25fc4e5097b12f425f83fc945b07f431586b30c750576220801502ba110400a858501ba08ca515c1931456053c512c435086e2892515c0090016058c21d81bc945313040de4a27805a118c15f46338d6618ca512c1631447003c0de4a21805a118c0a746278d4a189a50fc07509db131c0de44e989d210dc2764a1d806605622fcc5f913971b1c30c409588b6171a049c093001e025247dc8fb05b2272a50dc031143311ac0ac4a178952068422881e691f723d42c488fa942b15bc2c8829f0d561ab4326465b881e108c2f183f7066d12ce350865a896312cc21a84b0942707ec37b4a11881e0dd41e583b4941f103c1ea8426941b01bc0e6807a8b73131c28342ff8b7216dc22042f985fe0e8417c4a0b870e117c16044c3898a130c1fe4a0987b603ea503c3db01f9281633e8a038d7619b2500c11113ff19bc356861093fb044420d89fb8c1e27e635d867c8bbf0c0c188433d88260ed42ef83fc86730f4c1b182c906720cf417e830708e21294282433d881e0d8c164833c86730b242078363067127de2da85e68a1716bc2e745098a1610ec28449f581d227ce30c86c70c0527c61ee80fc93df175c12fc61f0d0a1b3207fc4c907f903d607f83a501e9097612f83fb04b9042606b8109025927b622984a893d707ec1ac80a293d3103408189de93cf136c271844093cb042c09449e3875e0e8c02d82fa93c30f24120858e93bf09d44ec49dd880e0edc20e49db8e1a216c11c884c93b3033408e49d786ae0c424eac40706c201c220cc35700e30f0c20c406d80da01c41fe49d38052054a4e8c0ad042d) (ReplayFast.packedGroup 6 0x2d43504bf9842615a25fbc3d515ad2fd60818ab3877a2aca4f9c9f313b12fce012807a97e309fc1554bef88a217225f6c4510b312fae1358ab494d302d40818a6908312fa61f4842497c72f8c2e44b1584922c525f3c06f03792f9654e867a97c714d42cc4be180420b025efc2050555029634386010149186630c89dc97bb0ecc0964bdb809a121452245b38bca17a433c859f0b6616c4238845308812f6656085e297af132403c81bc97ab15bc2c74bd3886e06f25e8c4590acd2f3e2da8260894f129c2cf45038302267a038c04b00e11406281850108812f3655f8abd0b8e02ec5e5c45b057d2f062f185e509de09cc5e0832093b3040c4ec4bc9820604725e3c2d307692f161bf8b59062d2f0e2ef8b5906fd2f063348621023d0c7630689cb0cca0c7408d4b0b961614541894bbf88a627b45dec43d0ac52eee22f82ba9773034c0304bb78c021b0a5dac0d501f92ece16483368cb319642e34b518c1e2a3c5a84bb187be0c4a5d7c6970caa2b325d6c10302252eae1ee8ba517530ecc07c4ba787ba2b52556c2c315592e961ee8ba38946167a5abc3b7069e0ad45ab4ba1894616625aecb5d07052e7e2bb859e973b16a45cdc5770bc52e66109854887630e841d880fa972f0f7407d46818cce1a0218ec39b06392e56164836e972712ec273409f808a027a5c8c0cb04822982170c2b505c20e02094c3b302512e3e15980b1071512060ad858509012e36043812c97170c4c5c4c6610c252e1e253849d057d2e161478b7e9707017c5c0c01101792dfe2da85e496fb0e742c74b7b875e167a5bcc3e106212a0e54180e296ef0f7c2ea4a9d93962a8c54e89d88d5b0f2c3564b758b4615bc2ea4a4596d229145244b73821604b25b8c01301792a2e545837e96df2da452289e096db15bc2eb4b2f8a962cba199c4c306660c2a524c24114912dae58386590b952da6065824101d12d9e2b78aa496cb008415e408380d6020a5b1c3d508552d861ea842496bf0324081811a8b7b168c2de4a05940a0dfa5aeca0316b719f420e4b598cc219c25abc381140619f420d4b558ade2d4e2d185d696a32c3c2df4a858d7a16fa2b5c45f057d15962b584390ac919de1de855107062a14501839d0ced2d3e181831c969b11ec0b34a1b8b52179a345c0b514c20ad450d4007800e1a2a56fc5830bc92b4e22a82be959b2b342c54463805a118c0a94acd87320b6a556c3030635295e01582be94372a0c1c04a1785920bd2038c23d00e127f62a585bc8d770074010838a8d6b0374359c03907691ab61ff84248d57285c258438986ea0e22350c40715991a662038aac881b103452b4685880e27f2227c40715a5006622780188813101c56f417d82fa286a08fc40d023d0c76204831c87070dcc1c1437f86e60dfa20fc407083d175e20585d68237103408d4121881a04822ecc40b0bb1175620585d48bbb102c2ee432388120c8a190c40906410c6e204831a863f102418f45ff8d0a17fa30ac6850c2917b635a85ec8c4b1ad431246618d4219822fec6a10bf91a5e35686aa8cbf1aec32f46478c8e1a6234ac6470d2910ce35984328d131acc34b46458d661912219c68908651a2e34584329697033408ec40d0239106e203841a8bb7102c2ed49e18ae227824efc40d13bd29d62098a74964f0f745934a678826299a4fbc41313ed15261bb8548815f0de40574429881e10a2213c40f084d1096207842487230dd41c8438b86ea0e2a1c7c375071d10ae207842a8677104419d433788220cda19fc411067d17ae20985ea8bc7104c2f145e78826179a4f8c0d513e1049e20a812682531054094412b882a04aa2f2c4130bc917a620985e8960b0a2c5824ae18b522b82580c287160128ae0e48a2a821310540844ad58b361664583857515a904b620a812c936b13444da4b4985960ed2038c0cb0786101c0748acb00e12d1e1ec8b458942165a53ac58114e92d0e20882c907692d0614580db045d2cfe081825e8cc71a143314b3d8ce61b0232bc54b0b310b7616185df05ba195c32f4b3b88ae12b259cc0d501f51066203841895fb0f2457e4b3781a2279220ec40708392cd60748a450b212cce0988a9a94a7103c0988a5296631034064811c93eb0f1c02889f4965f02c455f4b2d8c920a7232cc5ad0b56110232ac6ad0cb1136626e84d88c0f181c356864d0535185e32a861689b3136422046c788022bb2362c6c708161b142eb4b2b881e299a594ca650b2129fe53f8397072a27ba593c57b0b3d2c9611f8a498ae21642148c415052229221c0c37307010e261c482b709cd2c8e2078137084d2c8605a8a84963f013c05347db81121f6a52fc40d14bd2c76307864a963712ec577438d879e0e3258cc3dd0b352c5e058813d14e119e62bb859a8be30ad416d4007800e19e42f84acf820610345674b15809603a24ecc40d04f6276257dc41315f52c4e30785fa8ce71a1433946018caa1802332c6c70cc92c4620080eb881e04c41eb842681c703ac1cb80e2955315dc5588597155229ca587c3e302252c36564864c871b0dd41c64b0b868a028a584c1f505411a7e350869e960f15e4248859695c3104c2bb85e4871b15741c64a61877a2b82341c6830d0a194415046b9881a2982116c58f045a1ae24f7c40b13dd2bd61e48373016a15441c18af50b1d2a5e2058a9695fb)) (q (ReplayFast.packedGroup 6 0x6e41314caf88c20542164c4110592141a656c28313ed31762b2894e9883080c155452b8a5614f22dec55109ae16f25d4c28305552e5617d8b9505f1281615a89c888370d3c15a8a0508352a2e2308562942b10dc62049b9879203a42c88045090606b21c4c3cd07111a6e35d80f68a4b1a6c29249af8012002c04748cf87a60d8c548469d84f2233c1cb8a148d371a6c34e8aa30cbe2ec42eb48cf8ade09e414f8a5f0c920f8c362485d89a2170a42bc3c9119d033e42e855110ad02be06780ae92a30e8c5d4437d98ba053423085c685ef26e44a8837d135d0b0617e82f708aa0b022c9c0350b1b006c03042db95160b6a1cac58d072a164a655c5830afa085a638c57118e12c561e48b1485c30ee41704b6f87922dba522c3c914890cce1f48332934307044d04a49879229225b4c3c916d12a060818a809953168c550491580de2452653c3d50cf119b6205866c955f03445574c978796325a636c3d718d904a60998128994b10045b04ca38476298a650c5a304f229fa568c61f023d2b0609a8c4a955f04bc5684a378b0215f45608aaf0bcd141e1ba8a36865f0cbc2834c9f87fa0cce03b8332993b0f2c1ff8abc99370e7408e425984b20ff264cc5af0b9931362c180d50769285e1238c4c86cb0d9450b4c9787fe0e2a64ac009017916ce1ea85770b651f6e20884150fb61d02649c1031901075603781d4992300dc02e4c8f88ae3236012814e991711dc0b0420f8a86083a0b2c19d02c92cd6179806082cb11dc01b8164919f032459a48c989e62092463c47b02c122fe46488bf118e233a400c27904f62002644c4770881321e01b816291ab00dc0af48c782e6231a45fc1691192233c0c5818d117e2354642c037190711dc0b14c818b4629fa637c03118dd31fe0cc803708f6058a63ec4b9036d31ee28b8c7988d2123a019c03318df11b40ac4a1980662862552c573076e2a9262bc6950c61313e23d8a3098770f5c2134c2f87ba167a5f7c01702892f1651382bf004206ba5d7c2ed144d2c062a3821695cb006c62b44bb89761392532c3cf0806157455e46cb89fa0b3c19b468187722f122eac45108b2165a1c9c03d18a10d261e28485175d0c6e1a484f3072617541ca839908361a0418d43938d961b343338abb06360e4c20d449d893a1672498c02108aa0bbc15f491583a22fca425c1cf18851ee622d845f0b911ede3dc84850f650e9613583a5055514ae27f836b0a810e96617826b15ca16042be8c6f17de31e429583a513ce07fc4e0826b0b92152c2d485cd08022b942b68ae116021edc3fc84870ff51ede3dc884b0f761edc5328915043a24c2031c01d00c50e9661d826b18860e9261dcc6f0b522b9413584370afa2c0461d452b8b522b9413584370afa179c580852b0406313a63cc5a918de09ac63c85cd010207346214c7989c6020263bc0cb17f5313e2e68c43187730ec6274c6f84d62b942d485e718de2bba617c26b0b52179c6178c6f8976131c62185cc985f2b9457785a915ca0e8c04a85e7160219042c08c6f02c231440cc8009002209ac1568ae507660e8c57083a5185e030c1f680fb025a04e205fc009002202fa532c3c106aa2992091c12300e6023a63ac1cf055531ce0ff82aa909b1804343484b909a1ebc243884a98e308fc5944c6f84d60aaa636c13516552c6e230814c874b09ac57283a30b52179c57083a50b9a025458d4c6b980a186a04ac4030ac2025455e4c698c0a319e307811698cb27ec08a4b298782121c594841c98c7004c0614c6180da008c03d4c5f8fda09043754c5d88ba0532320c47b0c810236046801498b702044834c59804e315e035807c95d319f432f860f15d12b2e037807c86bb0f0c1ae804d08362b2c5b44c5586d6314e2a0832d0a7900b6014802d071531460b3858108f617aa5f2cbe508392cbe34b8ac9165d1fa626884d50fd1313e12e8261021e06f2626c3c901cd312e1e583ff084d2f6e1e48bda965f0f244f08b2f01cd312622c8562988b2af46228abe988f042c09c40ad957e2af40568c45805602f2621c3eb07da098a011c023004e0e2a53dc5b514f504ae085812a8c3318645a54c41887e159a61fc573154930f6140812a9877085c00981bc98730cb41b74c3781961a8261ac06f1867006c03e4ae795ce0c4a618c4e10b9930be20083a497a3043410b43fb819603243ad43a595ca16a42be85cb17a21732033c0b5077a040c03341298252109c1d183a507f504a61f683eb051204a4616c2890bc930ae440848510d130a605a89489643032c5904c2782062cc2612c4e10b91308e1e983690855139e21f84e6978b0ad45e249618aca2582033c0cd00ce2d2a610c4d70b81246e48789230382246a4cbc1c1038e265a4d0c1c51341307e0148c1d88c2054a178c0c900ce2cc2173c2f105ce0ed2239c47508e60ed2170c35105c11c7e1db83bd07721c7a5f7c45317dd306e0e080189833032c0734c17856a0e0260acb3d14b529962c78a650835304e2b785710e3530461e48697159216441ce80e680d301a40d84c0f86ce10a20eac1d514512f4e0378bd2981b06ec2204c0b909a15444274c0986c2107a603c2750d320a6a602c60f0229196624c85330cb12a3657e85a30aa22a32601c57b154d300612480c58096038a060c0c5001a03025ffc26b17e12ff614082aa97f7) (ReplayFast.packedGroup 6 0x26844c9496d92e225fc0e1896c9ad308f44d54d67935626040b689908b6314bc2d84589938e16244e0405985060e9202ac05500b232c600a8c3b946a32c227cc4f9176528be1ee857701a210540988c3b07ce0fac1f683b5173628bc0934d65826210aa253c3dd094d358e29685b09ac304940494c3d826630f2667c401199d2b9e69f86c10c2a198c5734d5f8af608ba6aec0d5045d356e53889f1003a030a6acc0d5045e355e1ee8ad7164e114c5fc4569886a11dc2b4859c9aab04e41564d53818603ea6a8c26f18812d9e1e08b668d331a6414e469d8a96296a122c2450d39333e6678ca49a9b168c6a64d4f8086058a667c5a90aee333c55885c68b6329cc2d88b9a81cf032c12080e69a9b08e454a4d3b8b5e09b42e64b2d84f217645964d2987fe1aec65f4d0983fa18fc2f780328c17182c0da4cbb88ee28c264fc4b70369314617582ba88570f5c2154c1981aa0f6c5a444af85de12ba5eec00f001601825ecc00f00160172318c6310c7206de0ac8005036d2f1e11c8c18977313fc5778bd8895f11542574ae3878e2b8a5bbc28907492c2e09a8c3a95072a0c60b4aeb9482327405882b31a12045a55bc0f9177203d251dc8f705b226f250fc3d907aa0dc24bdc0110026024221dc43b147525be307867d083d243e13482b0909b0d5c1cc884d014504b6147810b16fe27dc1d98a1f025923762b7857110a1236e00f88d188ae05421bcc37906ea030a3dbc8db11a2162446e448b99761edc24588628d370f4405d869a8cd3002c048439b8cd2243a1c9cc9f17b90b7e1cb839b05bd0366628839301b204b2070c3c70736038416f46c58b4609e4081861f053a0e74362492d816234a2491c5790aea11045368d3a86770cdc19d82d1011d233e4b7897b02ee2592334c92d038e248a2eec47d178d16ce2d48ab6844715cc111439986ae107a191c05b119d0c8614685b2863f0c8418f839916ed0c0e090811f07360e741f083e306462bac2ee411b86060d140448103023619a430d861d0cbe17f45854d4b8b6a178a6a4c4030aba2b0a52ec27714ba32a26a3c275019a3516081861e9a8715dc5d24a3d898228f2178c0b505e100861c58abf01f633d4010856a9a830a1c2c18b7e997b08ac21e857f1979103605a840c86670fe419940af821a02ba5ccc57f1731305e1dc8c16965f09045974c6186ea31825e6c40317991a2e1de868a85bb0d0c16e4b7b879e157456b43a187422dea69ec47b149934560668d3c9a1f01d46874669811219a418f4c9b9a2a1a1a458ca9d1a810d2e1a588b089db13b413346c58d8a19222ecc9cb154617642ed83e31935350633d841e82bb084c0ae4d3f8b4617022aac37906ee085a14fc237053d10ce2198554980f0f0c11c8c0681d3012c0744d3d8ae627ba074c23d01d134ee24c85989087210c3804d39848e1c4269bc0f1035923ee47d89ce815f08440574d3580aa2822699c4d30b812ca602280fa860b080c5d44007860a001a2f9c249165115362a685f28d9710443658adb88820bfc56d4d318b060a1c2f44d2f859e0ed2696c0b50705337e55f8391079a289a51bca370bc929d613c883a93db29d466f89ed0b8d34ae0f8829c8297191c31840298052052a34ec1f7090e1a72694c54b1481349e2ac8b9898df05d46374d2587d61792691c45b08b22af2334c6690c42046a690cd1f022a2e245d84d1f89ae347608a8b030b81346e2a5838e9a330a7458ecb1d0229297e13a80cd14bd1a8e0fb87ac886710cc35145f98bf2047a68bc60f1a213456329829c9a2707bc14e4d1182060452687c03d011d3436011807c8c3f187c08e4d0b981e13fc1b383e907d60cdc1d785e2955b0d0c5564d0986062e241884d0783f602245684d05848e1baa5bec39716f918ae1c5862b157d0c3e2e083df061d340e58181149a030f04632841c863b0224181831d02292b361a88acc97172e2c08a4cff816a1baa67ec2790ffd334e11d82470dfd0dfe15a837e959b0ad42428acc86ff0eec1bf42cd81a60b32338c66b0ce22a8c3308cd30bad2d262c28b4899f707ec4174a4383a2290a67cc583051a17a267bc45b05752b361e28acc99eb035402d8a0899e70d9c35645f186a217c2678c3d306c61092566c37f0ce2280c25986a9159933be13c86fc899313241854ce383f60a822efc3450bbd0c56671831499db15443fa4a4187962902421c241108533ae1e58023197d33a622d845105e9339e0fd883899cb193414f45f98bf2028a607c4ff06ce303c32d842499c70acc2a58c9c99c315c411d858e99bf11442544cdd819a1ae266dc27904ea225a3eec82f03e21f722f5c279106916062c085ea99b300946574bbd886a2ef219fc167059e11ec19f443b886a10ea66bc473095133560358cd099a70f7c1884cd1806a023a667c5290bc523e602788f8999b09044274ccb8052054242bc04b10ad332617984b082a700a40a94cc780d6023a662c5850afe279a661c2d1076933065138c9c82bf057c0b0804108f932fe1e58a410ad6325a65ec163008208ba283c4d503e62492166c2cd0a0d139e21c84e682bb08440ae4a458096121c5224cbb8a1e121c3db4ad385d62b4a65cc24110a132de26084e4887710ec272443f886e10fc2b14cb588ba3122659c729056a1c8256fc28715bd117621c843f09c9054e22e81529963))) (q (q (ReplayFast.packedGroup 6 0x2ce41bc80ed07f90c261528125027a04dc1eb8d61082233ac63183fd067a0c24047433d807600fc32d833d01db0c9c2124073854a08340d081a5041635840928137027a0f5c03980fb075600ec091808f00d601d403b81e708a212ec25f4073854a049409b813d07ae08340d081a5041626bc6b080ed00d601d4039807703ce114425d8379097d03b61528125026e03b409e83d71ac2023c01f8011041626bc20880c306f228441ff847304b61094208832706c6096403e86aa99d70fd41d483e7054a049409b813d07ae178c631caf7084912fe09e8137082212fc21083ff066e0cec1d88c318016318a25fc3fd0b5e12fa25dc45115ee109420084ba84b715ec2bb829284b3096c12c4bcf82162f3a60ec2bb177635c2280c50117390dfe2a8837e979b07cc0514b9980d60cb46c34b8b8a6230e25aec3b716b9039e1e480e6955b01d45564b1b81aa360a510c3bd1b0126761e58d28930f070c64f49758aee307227cc3bd1a59132618384f887e716dc4ba433387e60cca03cc0790991260e1e88bcc92eb15fc6934969880230c235fc3ff19d50f7e2bc8477185d0c4e18983e107be3472189c313171619841f186bf0b81259605a871092c716dc5cc48cf963628820bdc963133a233c0b9817b12e9258e4b1898302fe061c4c3496392ca258c0c68968933b05ac0b8899c82df23d40b7897c9b47112c5f7477d8f061df42a887809a3f168c68f49cf890a273a6d0c40119d910a620084290c8e0f5c09b4d8587662e125aec0b516b904ae6c2812a8b8715442e1422d8ade08b452d4c3f8aa224da30dc3bd0c36280c61f8d2c9b3f040c08f4d9d8aee352a6cdc0b5022d195e25186569b3309cc5e44d97816a2f1a6cacaa3195130f60858c3c983f26644d181c31385262664b8c1f1939106e1db841a82f3062c0bc89889b2710041ea8b22987f152c6534b8d84ee30fa213c133084d236e0d188da92530fd41f783b4923328c4119490d921a24640e28928820304540508101171936460ce80fc98d7100c55e4c6584d609a427446478802109231cc6470c7130761ea859697c30aac1588aad824a3342334c0c3001219a24f6c03517ba02423dcc921121a070448c46b5879e1ee2358c17f13111abe551860f161e2a82333c6671559182610589268b5316a44f644f38d6a1aec02e44b389e626da16fc04d090a0d7c56e86af0d6212cc30482de933b05b44ce444d9a5a3604219c44d08652e8e2bd834c970715ec5d14b738afe084c1174b5998ca0e62590c39913f727ec08b4a9f8bb22a7a4d0c23b13410d361ea8ba2863f0d3413c830389e60c7c044830295cf13441ac8ae68cef091c33b466d816a19b252ac0c11291046e064811a8bbf0e045ac85de85eb0f54576836909422a9c1ff8599075e0bd2519c0870bf117fe2ff8b6501e9277e0168c1c85e3091c17842fd820631ac4ef42f585ea0bf422f8be08bbb28cc2ee42db87720ad41a182c305b5282611c8b2093b31ab45208c9d00562b4a08ec103175a295408e499b8206261663589d892e70bcc1b840ff81fe099a4b3c19d190923be2bc84910b3d23ae475899b131605ac4bc48eb91d625cc0b9896691d705b40bf89848b430ecc4f1805b0b422822473c8ef11d605ac4734b6b803a2e0a56ac27f05592ae620183cf0aba2b52530cab914c126361d985a9025a042c1478b730bce099c27f897b1955260e4c68183130517fe01582bc8533029c2ff829885e3040c1de82f081d30f0c06580e88f7329942ae84030f722daa6c7c13315352b8e6348ae29b1b04dc6254d8b86d21ab2607cc0f09fe315e1f58b9a943b11ac2478c571439362634484f49adb0f4455e40838036020a56cc1bf08c5083e007807a8337066c56c40a98152083a602c46b1ad92fa62e2843f09d52ece0df8080965f022408181ef014630142fd42df85be2b8a33bc0b50ced2886510838e8d9f032c59745d984f21762310cc65083d0c7e31086cf0c3a199c04484f3063d0f4e1e9836317d22eca6c3c03d012136160a0813d01a22dca033c2750472019a23ac375079e0ed4119859f08ea128c5184d838b0608ca30fc1f50f45175e081861f053a0e74324864b1546183c58785d69b0302d41c04d7f88060e342ae8a650b8e00ac5e54acf84f22b3a5bfc57716fd0c5630986170cc21b0c2e085c307be0c526bec11507c6308250bc24716fa285a542c66f07c62a126bdc2a1161a038a6bcc00f00f935de05a811096272c4c08b4b2b82662caa6bac577170935ce20183fc9943040c6504b039606296a681c3d7080210942ae8a65071a02ec569859896a7040c13c81150c1a272c5518bc9073a2d4a1a2cd0314b50c76081834506391316262830a99cb2b2467245ff8bfe19426b8c4550b2d0bf61ec82fc9adf0cb42844ccb88c2332a692c5771a4a283a0dbc46d097206da290c4d10a4106d63468633143a10c40da4d6d82b2315c2464d6b8ade176a2c0c161118e1602676c4e11a7531361478ae0950715445794a5f848602d40288a8294472aac20c49a18206297a4cbc23b1529264e3af82b50ec5216e42d876a92ff01dc048485b8aa21d8a359c41318990ba606986b2819f033c42d403985d200e4169497199da1ff235cc2790206168c54b839d0d712386026835311c1215e243824910ad12ae25684ab0af6288a4b6c96d132e) (ReplayFast.packedGroup 6 0xb40398caf19bd0e9e1e58cb51a460f4a07bc3d70262034407b4077807e0e9c1fe807712fd19ae48d81df0f4119a601288d082f708dc334416582ca05ea334c2430dfd198e3de87bf0f5e1b946a687b08cb70f446304503811e047a26ec1650f41083e26e8a65158e00ac5a38bca82db002410741658cb6140c0b2816d133e05ac4c7416d82da1ac232dc97d12ee062c0b988e902ca25aa30ac50312fa25dc0c588e88a07140c47a817f11e1140e0c285028bf309ac64c45f7819213e433582ab139636622d5c70d09421c0a2acc4030b5615642e545ed820603245308d768bc313e453c8c2686a30dd46b9431787ba23bc53689231631030e0088009018502f61a882b5062d023e04780bc8b87030461444558806118c4ef8c6a8723100c1c841c18382247a05ec4551216071448b407b8fb6230a009c013001a01ea00ec0f1003a02f22c4c913038e24e22a4c1f30fc112c623b8c87096114d61438b1a8a5f08f4405452383fe1ea2052c361014a2752258c0d513e2281c258452183fe1e8a25fc6c10c2a045a17dc45305f5054621c81508977034c69a449d8b6a28da249c97b0cd1022e04585ed0bed0f6e55883da890315ec58c40f5972e03d4068813c88e719f41cc4455811e2492228c6150cc62de408a4423837a043e5eb810f07f90fd624f89e287270ea41c943db87b215dc5a243d3993a295c52043b186ce2d8a1d5c9ff182d0de61478bce86bf00d4196833d80ea02420c4c4470312051219dc5570a910cd64b7811686632b9447b432b87963112193c0091701056e0ad82328647002c5b842f795163302160c47d0469096e12d8ad6857b11542298abc852707ec3fc42659ace1e8212dc4530b3d09661e5862a84a30f4431542298abe1272113c31d1119086e2cf8c2f07aa04ea0e1c1f50f59052e2ee8232827f1154628412382ee2862090c21b0f49047e0d4817b0f4103760ca8c86813f111c0b8846b091d00ce2368033029613d2047c08f1222070448e408f8386071c4844073944e332c55e405f982a03b201dc1251ac21044152809f15ee0c9c01d82930b6a352c1d4805f02460ff4210813c80bf0494152813d006a00f409282a500760a4c04f8af71a960ea42da8d61064e01cc20883670842082c106825904b500ee6b0809f064e0cac208805f02421084211803b06ee15fc1fe83b501ba048a01dc125054a35842088073013e0cac193811f0b0e017c090842106c60d9c106813f0076023c1fe85650f6d023e04789af024600f401a8227026d00ee04789af06ea0ff4091803d006a00ec09b8a110afe089e13281aa827f01cc092809f15ee358419582a502420d9c10684810416108469d813f07e6279a09fc05f013e04842108125054a35841b3820b04da172c69d84e3041a108c08f8587011e26bc09b80d501862ce42b381990afe151c1184121824a0a9409e405f9ac2027c09282a500be0484106405f80be01cc092809f15ee35841958481054a0bfc0a4820b02430d9c09e405f9ac2027c195807300be04840d58227045224a2090c125013e0a94211813c80bf027c09289af054a358401a805f01e604946b082a5135e027c01a805f00b603c41fa83eb023e161c19586b30b5e094409e8367197e0af42b2812080bf04fc1b1805e82430a9408f8abd024a01cc0f580f100b60bdc160812085ef161c40880cf139e2162132c3d7033e289c5458b39193a030a12dc1ab03b205242658aee823f04941528073026e04f41eb825b0ff503b61dc8af0813f0a94092813701da01cc09282a503d609cc043826505262c9c06a8819027a10a435683d705ee0c8c45088a5077615440818a01023e02c430e80fb0bfa027a191c81b16aa1b345358d9e85ef1e143c1877d15e509960768073024a26bc6b08411054a04f42148ceb1a161ab41eb820d084a096c17b82bd07d20fac13285e3066a0ed407780cf0aca204447d881885ef0f6c02d8a9084cb0ebc2f0833684b7096c2cf40ed81da01cc09289af054a35840f58273010e04dc09e84291a161ab41068323057a099412d8c2e84cb099419882f706be27244e68485056a1e52198c2f70f161e1c3c689eb09a22edc2e1426584ca207a17bc10315a10996132879306a62812132c353020617e2076c125054a04dc09282a5052601cc6b081eb04e62c9c06a813d08521ab41eb842507ce0fa41f583ed01da03ec556826507a62d0c277856d053a192455185db0ffd099666a8035135e07ac5b28061033209941008565052609cc17b824b053a08c4324864f075e1fec551869f066e13bc6b5888118560c261ac852285ef04843fd82c18b120bda132c265049624ba132c27104c903b61528125027a1ab404789af018501de20883a706620ff2039c2a51ac2049403985350a7214bc0768137027a1ab41e983d7084a0fa419b80770675048643a87630d8a21da03bc08f135e01dc0618bdd076103b6214813c80ef128c249849b0aca01dc19d830701d901de03a807705fe132c076cbb90882258c14940738906049404789af054a35840f58273010e082c10681a500e60944136824f026e04f41eb80ed07d210841ff80c3076203ec19b82c1018e13bc15e83090ff204844c989c88243048430e869f0a421ff2184c35906a6218a047c0110026023a076c2a5024a04f409b83d7135e358420883090526)) (q (ReplayFast.packedGroup 6 0xa543a2810319fa29fc54f85a70b4a13c41c080b1027a03e2301c3b70e8a175e5f287ec825704ac3fb4377810e0dda2a1c29504ee20043a3412b93ba1a1c3008785052a04aa1d0c57b01aa1882111c6eb04461fdc5348744863729a43ac42238dd6022418d821f0b76088c14a891b0fd90c6e37e82950636246c407431b816a08e406586a1106907b60f68698820f02d463485aa820b040c13c83a081170f841f18107020a0c6c045446f88de150a293c6e30a4e1e3a2a1c72d0dc6217438d446f88de225c534877688df019c11c879f18ee1dda229c2790bad087e10f87fc874320443eb421f843e0e840448453107611bc3a982930d8911be599880905262972229cae7089b02243ff4433876a11f46a7440b8eb20b866a3880e843f02241d0821f0ffa0b8457387f885c320ec37e857b07aa02d40fd84330962152c3df8a3f0b3a21a4241804d05c1087e044837308a6199445e872f1012102c10f422388160dcc10fc0cb077a15cc2d58603073e09dc11c8643044611bc504821f0a8618145018aa3089a2a82332c4530df6114c044884103f6203426ec2770b5608e4672439b84ee0e6a229c08908a62024332883a88a7137422946659a9a284c52e44538112114c40744b195662a1427c44538dfa02d41de896e8867090c0258d7a87430dec14a83a107ba10cc2bd8b270902114c06a8bf9168208c409e84b088670224332843310710e064ee867d14060edc1c044338cd2022433288330d161e121c0ca8908660e02345c277101919a6044866501122102332c7ff09ba20246548a5d0d9a2aec4ee8cfa89bb07ec52e87ec874302241d08295028213741bd80c1129202d438744dd852a050454d866506f603044a480b509ba32843844665852a050430cc37b018225944a443a181120e8228fc2770b1a040c03386190e5510166a68b3f0a3e101230dc73d046e1dd2303c2371529174613b86ec870730541c145b18e66149c45745ab877a365a2c6c27707361b82293c0cb04721a2a226c5a70899137e2bd8d5889bb0dec2e186d4880b1b7437186e1171a1b5a1d0c7ed0fee0e844ee80cb0cf61c446ca870e87430e84388870f0e1209dc55243a184720e6c5fd827710f50e6e05a83bd0c0d0d0e1368c2485870b0c1a18665169d0dde58989ea861309b4105408981121fea174c23714c50a7e0f6829e85b709d40818810849f080426f41e38a962d720a6c1410f290486147810b04cd022618482db049e15dc0448c2e8133006c5ee807c8113303c6b1857707ba0a541d085b51736128453983770b62149c24c8ccf01262dfc6a18afb118e053465385470242093404c8cd9073624842da81f5011102660df841303c60e6c04c82e90b190e6e2da8089046e1d6c0a1c31d1089026604985b50286022447381f5013224ea044c7350f6a1ecc0818088828724fc4bc898b132a23ac0a14121873606e409088db137e23dc04c8942824307a403e801b080a269c6b381211321101647989a9013224f2127c309049e0b6a1cdc1e10cd20792127c37b0b6a2e6c2bb84ff09f613dc5bf8d4308262e146178499154e0f7414a8317027a256c127840515b60c2c0058c31156d0536138814d0b561374527839a8b5707844b684dc85b70c2449285d1181e0f546538b9f0a96120c2d582db0e0917465bf82730c3602d41de857705ea0d34653854b09f219d42e88bc70aee2e1457d89758e6e297c3b7461b8c36309a293c5330a4e315c5b04925924a0dec0608295023204ec61486ea924b2bec6ba869f86f6030414a813b0daa02d44a282390eb5193e4fc841c8a3f0edc1de86dc86131fe4184851e85cf0b9c2ee45d58baa2492184c3dd03f62dfc13985770b6a178c14e864f0d3e13bc2bb859f09060c22492c4010ab6171a258cd9109610e861ee8577082603445178d6501d60f9c1da82e707412176081885c8a3f24944ba86f712ea0f5414a8d75026e299c6928a0f04e60fac5cd84ef14261bec28f829c92eb0a541bd80b51aea04dc52a496f84722f1c5868ce2924b2494375492983f6351a492c0b5052a05041bd8a5490bb09d430c478382061c5c13a86ed0c321bd228fc4d10c96193c547869f10ba1e0c28f46078472181c5e3492384e62dfa26fc4df0936150248ec8051237050454d491982622cda48bcafb03f620b4488c27902063462095c9eb04e6021c09548b5851e04aa447c88f1a9a22d2485c0770769063e0c78b24921320b44cd880491f7040c5ac48e99596078207ec0d301f923463668abb0731208e3a7831d1045230e0818d1e914b00246bc48a183763222446c26912b50c4e268835906250fe61fb83f904c10d1e547860f1af9022604482c3068e2f02394cb3f0e5121d614282aa903f268c15289ba8c430f742ce80fb12ce08ca008c2310c4200440b1481183de346207ac05b01e91e163c28c088fb7105c08c8b1717591ef61438b7e8f6f2e94582828b123118861ee88ef174a18823d8c98d170918860b18c870012354a2f9c3610c410e7658a839d0be51ebe21a8bf90b311eb612489aa8f5304541f18d328f4b08e413b8a22825b09a409647959b0a27923c9c5b507251e2e4f98b688727042c20a828f170a0e4c4fb478583f6326a3c1c54b090625d23bec1e903be348c65b46b187fe0f2c5df82bd07a51aae464884080e7095403c83fc805b) (q (ReplayFast.packedGroup 6 0x1bb211ac0f90fee08d43d286fa846b03e43fb822391a232a2095c12b07ba03444138357073219f4343860f0c02088c03bcb21016201dc4024223873219ec5518ca9105504ae2e9829502822a6c09583990cf62a8c4028ca90f4a1c9a095c12b1165086e1cc8b2116b2084433e80b107c60acc5478d1b0b7d0846574839882032aac1cc40f980a2041c07c8101071a10541ba85af0216100c1fe830114ca0acc05889d71712045a080cc4d106903d62bd830880ef0a2c08040578466084423e843303da157c17f8077070a03d407d80570bb903e6028810701f20d5c6ba83cf07322c8433e80b10c1e197c547811507c20f8c18882b3071e152c2df884082032ca4080420f8c921abc32541ed8af629420bdc7a50fd904ae4478724820f35d441640f7871a15742018375082a042c2d780f70b96171c13684bd041e0e2207ccd75106903de2d78d7e817f0f3c2ae8678811b0efc378406798ce192a028c7fb01f20234028844d00ce02fc1bd80f7194a0d9c0088da10fae0b6c0a140f7817e0dec17e80f716a6213a008cca5164e14cc20083170b5a173429c8ba31b42004412987d701020df404740bf86f602fc3638ca508021d7c4c9834106ce0ee43b08bc30a962e9a05fc37b0ed602fc3ad80f79746355c00840bf95260ddc2a58ba10e69019e22680f9011a014403387f713ba022668b867c80cf0dec14a806702d20224051c011042204f46ad401187ba23bc06a857b0021022630187f680cf1cd414a8ba51742152c09e89510162019a031c34d174215b42a58a8680bf2cfc403405181f20234044837b052a014402f8d9302760304031857b154e1c7c0518279185202fc2a58ba106861f5c37281ed0e1102fe384841b0e05028e14a8d930276018c2bd8aa706f60304051854b0b32126415d86d506f602d44c9894681471b5405a806795121d92031c37b01820a5409d869f18521e0c1db8be50dfd017e07b829509462e842a5805f0af6086c30c405f80be1c44033885080bf1b8c504877680a303e40468089014603dc028829f0da6277433e80b518cd014604480f9011a028c07b81070af601441ea82f50b36152c02f827915021784387405f80c61b8402f86d880c713e433786bd14b61e3452f873c80a315ec0288279081a1bd2028c29502760dec3ce86dd0e7602d42588243128a152c05f8b470f12018c02888e4820f022407c808d014603dc0bd82f5020e09e4206812b0e320ba4373412b967e1bb2083c1070b1a2b146a682370da1041e4ba86d681ef03dc095810681ef03dc2bd83d505ea166c2a5822317ea1c42111c6e30e7e297c3c741078fa61e7c39682430bd903de1818235020603dc17a822304ea041c66e42358f3e1ddc17a852684471c6c3e28a5f1111028e04680f90112028c111823507020a7e6508acf0df508d65d187f68447022407c808d0146088c20b823506a61d1a111c08901f2023414f80a3814604ae18d8710814704ac14a813706f62e842a583e701460bd45dd822306f625742588cb287cf0a5409b8957052e102a1c0c08d0e890d4e6508acf0e310c0e20b846e853f03e4046817b17420d342a5856d0a862a1c1c08bf514121dd20bdc17b046a1dcc2068716846b0224202851e82f709dc13c877282572e8c3cf85eb014503de66d80a38f3e1034396408d811203e4051808d01ee1ffc095817b13ba1a1c32981270c3e0a720bdcb110fed04ae07b84a3174a15b4093812b13ba19ec3438aa30ca6176c68984ef0fae1384100853c82572c4407b8ba10a96049c5d2856d094616844308353056a19c4076412784ee1fb207bc3dd11de03442bd87b6811b028c07c837b011a034409880eb07da049c6b283671846124c07b8bab13d903160fa821e811b028c09580c480af015c046412b86f60a2c26f40c581121ffc3fb87fd13ba19ec5518ca90fd9028e07c8089025605ec0628ca506ce0d041ea84010d8e36843eb829f0af62c1411a80870a9607bc05185fb140603b4381429f8fae0c0c38183b9056a114432886ff0e0a09dc14f8bc30cae1b92181c37b0e4232cc39189650772177a11acb070cb2165a10fc353163d05ee07c812b07aa1054044837b018a05ec2bd80db05162c145d1821f06d22bb425083e70b2e2d245a18a31046a2fe421b84590a1a14ea10fc37b183a019438186e5056a23e20bdc0c501f204ac1ea8089043e0e0417a870f052a168c181854b0b361bfc331856d04ee05ec54b438185ea0e021d5cb03022d0e061c0870e87370eac08b43818cae0c0a1bbc5a30c0d0c0e5498a5b0e261b0433980ec843f031404486fc818b04ac0628bf70a9613e433a86171b35031605a80c50a9613e433a8617022d031607c812b01120bd410f80f905ea2e8405a839b022e1844564866f182e1f0412180c4844716c444d421f816a045c3088ac90cde16ac60b888882571bac05a83bd0fee27ec20e4107847208dc37440f98ff2087c07c8089020e1ffc65285af068210043a28279060604143f98d3b04da0d8c26685cb0fe2152c3404107843e03e40448b11020e04ac588837b018233fc462840107aa103c2d7810b044615ec06d830992162c12111c37b01820a5437681fb016a252c184895282571bac14984dc820f2c444b28b110dfa041c4078377160903e63fc82230256087c3fb83dd0b7602243ff860301aa) (ReplayFast.packedGroup 6 0x1acc06a84791aba084c31580bb0466010c51a83fd09860cba051c697182224b41ca405780ae02bc41c80af0df600e412388410ade0b7c35680a306c6208205cc3ff0796013a057c3130ff1028e28486ab136d018e231898880af0ffc14a8793026d01463dc85371219013e1ac8ce30c9619443078451171e045a01fc0b9015d00e600487fa805b10442c28d2e805722ec449879b167e22e2008c5610a150026028803f0056103c1ea80bf00ae00441ba83ff0d5a2bb41b380f5009e15ec5c180d5164e0b9c118802d142223bc29c80f9046600e4004800f00fa095c12586150cd5013e07a855d0a961ab41b380a3009e2a040818985044d013e05180f50aba152c356834107fe2bb403180c504ee2a4c30d878d0e7a013c0fa8298818b1dbc3ba8737009e296c0fa8bb7014d018e07a855d0146150c031875681470f5435687ff0b6a2e6c2968b9e8023015c1ea80a31706120417a854b01d600445408103022a0c7430985fd01ee32941b387cd018a229a07bc7cf018a22a2008c0eb00ae028c240854b05ea0f545c187390f0e07d410f85fb151e296c008879681d7028c17a83d5170603ac08181150c2617f407b8d0b104503de3e880c5115503ae57d87988147028c2e989090e9d028e3a782fd063a2244685888a80af0f5414a8d8d1b26028c02b857b17060bd42cd854b0e9e09e407b405781460a546c68d9301d6015c2a58a811055015e2e980571055028e14a8d8d105a03fc14a83d516460fac6c68d0b12462e6c27782f501461bca07fc2951b1a1d3a07bca810e4e1f3c45480c9184e090c4fa40578d72015c38a8ba104861f0a075c7710db635343cb40bf805600fc07580bf01ee04ac07f854b0aba07b454088390a962a042ae857b01aa28441ea81f10d46114c59680b111920b4408e41f18a962a041ff8ce708a602c464b8b3919ea1aec2b541ed864220ec2ae83210626210208ec3ff192e03ec35d82e500c103fe05f857b01d600ac09580d514220ffc1ea8a41193a167405d82bd05c60afa07bc753023a0c4c240855d0ead031e17f80ff088102fe01580eb007e04ac0f680f71252031c05f81fb1222340c44d40bf817e2032063c929018e07ec36282e0818f040c2bb8b7f0b6a178c356827303f6341c6a280c714220ca440141ed8ea60c4c6818756827b129c1b6412b81d600ac01f811d852a3632075c03f00a203ac41489170e9d03ae01f80510e9e03ac07bc2fd101103ae0fd8d471009028e0818b310c3a217c333886a80af015c3948726805704740158ab9023a00ac028803f01d603dc2bd8ba5052a028a07bc763104e03ac57d8707159e21da075c7f701d61d8c07b884704ea21da07bc3dd0aee2b845ce8d4309ee13ec5368aa907b6165c12586a50b9100ae08e803f00a200ac0f6838d016202fc09e812b03e229d407b41f1871a052e05881f082571d4c1c680b1025504f60f680bf071a02c43a8813d116e114c0a587dc827b07b43a880bf071a02c40a5813d0296040c3f585eb163a34aa0a5c3cf080615742bd859d057a29941c683f304da142c52b849513cd00ae01f811d00a207b4111802b071a02c40a5880903e32eb4307867d1811052e1c680b114b100ae14f876700561d1a095c355066900ae1c680b10b5e2994015855d08060f3c09581f703e21cd43a1826d170e173c2ce8d2302950a7e05f875884471d941c680b114b2201a0f6c87311f61d8a0a5c4db158d04f63ee8452823b00fc0288295027a0a7c0f68afb04460aec0a58a7101620a543ed860f0cfa10741cb811d04f2210215dcafb19421ffa111c03f0e8907b6413875115f620cc11181ec853f00fc3a282fd0fd909d61ab88b0841f083c43c423984ba2f4413142238a962a0441a420f909205ee59f887a82971bec567888681ef2eb408e860f072e2d6a075c7630e0e301c42340578472298a01fc051007e03dc3fa403f80a2015c01f40e386ea13ca02bc7f507fe03ac3fe87f507fe0dd402b83d5082a038c5b08aed06ce05ec2bd80db0516052a0bdc3ff15da083c0bd854b15261bb20bdc3ff07aa05ea107cd4d0fd905ee1e982bd0b31041e4bd810881f30ffc5b0836715da165424882d3142103d64ec859881c7015c3fa83ff06ea0f5420a80f501c61c2c0fd80f881eb1fd41ff837507aa105407a80e38af6036c14580e281eb03d402b40f994ba1bb207acd4d15ce2022071c0f51abe02b42af82ff08fa08ca02bcd7500ae20b40988a9881a304c462540579aea015c37e40778c1e2a3c537811480af041c6ba807707fe2d841b38aed01a202c464b886910e20acc02b40d187fe2bb406880f901c6090c4288ba30f7d038e63480e281f3012c02687cb17462222068c869019608e457140779aea01dc443406780ce0a8203bcd750626220202bc04d078e0b7201fc0f900a200fc2d7805707ba03440bd807706ea100c53282b301ea084440340f58216105407a407782f6015c41383990d0e180433e860f06ae03441ee807682f71fd41c680b102562ae4149412b84ee083c14e405781ee015c14a891c80af03dc41387a50e0d00fe08580f9082a014414a812b06ea0f3c3fb817b01a2088c13a880d0af60a2c582822f076a00fc02b4275879e08de1cc8211164219f415980b1151e1a741c7422384461ff211ac4ef099505ee11a829502822a6c07c87f702f6))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc34b83c117aa152c080829303de1f5c08280f70806084451c8b20820b00e4063867f0d2e0f045ea87fd12e20f4411b41018d06031a05fc039017e049c08040f784da138428540eb810601ac5f981a680cf050c02786eb0ffe019c0758295001222d404380c70d0e18044f5880881d7031c3438653007208ec67187f880cf0a3c03387b1143609b427f8b8506f2041c6554067821616d414780d9166e1fb406386870ca619fc34b8039078215c411d8ce10b220a842a58971090607ac1e8861f1a6e0e3c02bc2b30421013e3fb8009801203ac033803901ee013c3fa810504da07ec13c8057048a0c7c2b785d308021bac0d583590fe21214566854b0a161334292418986ce10a207bc7f901d6019c0048da1020903d618e87f281d7050c07a80eb00cd03d607b803901ea08ec033811900120a544048da108521f5c1a08367165e200a07ac0f501ef2bec004804f110221dc36380f710d103d60c483d70012191c3fc806706ce03d20c4c29500ce046409b895680cf1d140048b11009e1fd4375818903f6019a0c4c7f903120024363804f0fea1c0c6d087d703de019a0c4c009009e1fd407bc2b500ef1b1c20085af1b4202044998bbb19ee171a004c00900ee2d4c3fe40d1877615441c140778ffa002403b80d116661d12068c5a3009e00e44cb88050e8e2a0c1398a5280ef00e402787f50776154467f838280af0bc401c400980ee015c004884119ce342c05cc31d104901de02b800900ee2bec6a3880c80ef210402bc0090ffe2bec17e80570626202202bcd0b01e9002602b80b900121d5c0688ce700ed03461478795093a1e4c210807703de070c12787d680ef246403386fa8013015c05c80770e8a00e42a8804f0012034203bc0f7007215441dd8afb00ee1aa467086ec8173210405c8057009e00e400485510eb20346098896080cf00e412380b500cd02e602b884101ee1bf202bc04f0fe901460608c5c809f00e40c48051009e2bec06881fb017209e4122831f00ae06ae08187a30fe60d6402d8a330671015e0688189007215bc05c831f00a2013c06a805707e616bc1e583ff06ea1fc43f983c5090a00b4082826d13ce142c2a585610b1611043538307037608d42ec40b981721d120c4c04f02872bec3ff404f809e0344075c1fb1a8e1fb2027c3cb07fe00e405c80eb009e034602b80d10d8e1fe2068c7f900ae16bc02883cb07fe0dd42078cf31b42260c3eb84550cb601ce2d7892f1226171449c81c500e6247a05cc0d100a31bac05c805082573034131405180a21fe205cc039048e02e2028c0391a0a015c14a805080f32dac4ce402387960ffc011807d06461afa028c3cb07fe10946798d8d06ea103c08585af1b420ff404087d708aa01e4028412188da13d208ec85b0ed1045e2bd825a805300a446740ff8b6a048200bc017031103e62ba833a81ef19dc01c40d7804e2b4a063c409007100262c38008818b15ec23a40af887a15a2056c07517c1028e27385c8812311645f4405780ae312a036c3130dbd015e3fe806d16a6031402b406d815e1ffa02ec06d1a19015e3fe80af00ae04ac02e854b148202c407f8cfd0e890176057803900ae04ac07c805d079208b467e876c80bb02bc02b812b01f233bc3694057807234141ff805d0656035c1e580ad193a050c058810b015e103c1ba80f7022e09cc15b80c707fe017419580af028602c401c80f704e6042464e8117056e015c1e580ad023a0da408583ff081e0a5404884c90d960fdc1fc833304ce09c40e981cb0a7a120c25280a30cc61934584411d8e222b1437f411787fe050c1e583231a1a015c08b828b160a1bac5b5809106ce23843f840f78072319c07b411787960ffc0a1805d193a295c15e8435144e2dac01c8327016202bc14a811702ce06ac33181f5054219345648c010ba21c42063c963018d01760a180b1007202bc2a5805d075634e202ec039015e050c058854b16a203dc13986a9070e161c21f8bbd0796015c1ca848300ba2c1408e8039028602c45a886a90c0a285c05780390de21bf41e2822c80bb00e4058854b16a21aa41ca84830c960a840f580f704e6181450b83870646042c1ff83cb081e304c2c783c503da0d941858adb1a46118429e805d06d20be202ec32707fe0f2c35d805d003a042432081a883db1c4c562872081ef1b2432580f68287042c1ff80390b0e015c2078c97148209642a58bbd087e117c2db85470a8a2b6c0f6814304e6099c67980788287050c14d41ed9682334a0a1c0770c9504ae01c82471a722d4c36a411d86ca024208bc03919a60a6c3248aa316aa1ffa07fc039053619243258aa30c1e2d5408981030ed903e601c829b0c9219344e58aa30d2e2d545be8bc90ed902461918107192a0242063c0c70b0a0b0207bc29b16aa34e2057c0571a1602bc57d80f58072328c0a140af815e03160988744815f16d41ff82950726363202bc0c510fe02bc062805702621d4c5a9883a815f00e406280af1012328c02b81310ea5031602b8131018a0c4c3b583ff01ea33c4443831f10dd03d602b8131018a0c4c3b586ad068207ec01c888704f2114c14e80b10c9a325c52082b30a960d2443340eb84761d6a062c05702620c4c05781fb00721d5c4d0880c815f00e402b8587015d02fe11d87ec815f16d41ff83cb081e0dd467c828d0b06) (ReplayFast.packedGroup 6 0x28344cc83710a622714234807f0b2601844a180370c16264203fc01b141a26640cc8201132201fc305810483a714e44b9410182d2006c521899902022704090c18d1355040625b82f3045a0dc41b58593006e143c2968319128626444e289870c72048206ec357137d00ce4d1801b13862ebc4de84491486266460f803305aa0bcc11189c11286146c4c38a1d0c6e2644349848f08ce0372019c01b148626644d189c306e20dac18c81d3128600cc4c389c10a7a18dc27e85ef01ba0402019c50f034608b4296803700662712116c01b1669089e21a81628447270c4e084431346146c012806b00fe07444cc84b7043e26445cc89c50a7a31ec234836f0d1e0c646c4421f88d6123c34a8630842331541b841fb930206c447b41f78a2231e20f8c50f0a7214c44e089c505b231e20f7cb8b18fe250c4c88171036a188c00c417f82fe26aa0e9c01f006a314c0d18060839711c40d18b3a8367061c4d541b1830a26aa0d3c20d1ace14820c4c9c3133212dc0b481bf034a067c0cc89c103ce2644572846b0c16250a034c30d13790016346863300d206c40d98943000a10c425c8159138a313c4c8410580d6250a019c991096a00ca080c123132103de19685b880b7026c04b89bf11ee016c1b840d184020202064c019130101de1b889be80e71e3415a879680db01340fa80f6809b013413580c6809b03dc039806d0fee06fc13887f5016a0ef40268d8f00ee2fdc2a58bf501a101de3fa80b5077a037c060856512aa047408180c9022625243068611054e272c5648105129501360df82710fea02d41de80df018201dc08083fb12920a9c026894b0206044c306861113962b24082cb5f012e039203bc7f5016a037c060856500ee2554605810503de0472082c7f5016a037c060810182662522068c76b07061db203bc88701a22212039c0f700da01cc3fb81bf04e2363c03b8101037e09c462582a70d5a230c040831d124e21bc2a4836710fd01ce07b806d0fee06fc1388c4b02660a9c039804d020604044618985109d040644381a71a2101ce6258133037e018c1e583ff01be01dc080810501620c8c52381ef124e244c42785a300e504161e583ff081e06fc52082590a9616dc63080bf110602fc666892a8203221442886cf0c22344203bc1cb0ed501ce0e384bf0b8101b60368073038603da036c0f703a601b40398077020a01b408080f7118620ca082c12f0ea101de03686f480e70414036c10101ee01cc0e1806d03e201da098c4d5127101de0818d1f0e1d01b60e181bf00da2b0403b850f0fd213a4040893880ef04d40df8aaf0ece308c4c980810bfe24ca036c1bf00ee04c40c484e900da257c26a84d70e5d062638786d50b4604cc61e8c2118460ec404386b70e060b0c38241318fea06fc2b28095026213a4387870d0e161fa42a88081126d04c63fa8c230e1e1c3438185bd167a0dfa04ac1330da901b6099806d0dc101de1e583ff084e1b4a039c0f7012a07dc03981bf0102050c0f9860880e7046403986c700120624098814d00ed04c6004831d113d01ce0df8063010201ca05fcb031a21025607b8009012a02fc0fb813114ed07de0df827103eb06fc55a409581ee025405f414d856a214a04ac14d03ea06fc0048271019e159404a8958826304c43ae41f59896025609880d880e70f2c2d7809506ea100420786c719e601cc1e9410181ee20d4080871103e304d40e9c1bf18b5070e0df8bea834f135c18a40f78fae031c07b81a70ffe1fdc0e9826903860f2c1ff8269081e1ff42d781f083a7074c081825f04d207d405881130c2e1fb4361869d17ed07d60e18a41192e152c1598a5b0d821ab41a0845083a7040c2d180df03ea044c30b86c314b6170413485bb0ff625c426881d30ff107d608180b1016a1fd4520854b0689069e0d387f683df040c0f78a9d0c1a2c3a0f8c05d125d07be13d8d1480bb0dd402e41a7818e069c37541d387fe2bb4011892e834f1f5c09a888c81ef03dc0d380c70fee1f5c13781c307962cac3a241c381be013a0d5c2410eb5069e07b80c7034e1fda095c2ff0255069e0d381ab009b1dac0e982f50099013e02787f4809b037c3af804d03861fd405a839a83db09a45f841ab81be04cc54c81aa834f069c3b4876b0eda072c54687f483970ffc0e58aed03a5072e06f81cb0ebd074e1898766839701340e1c0790046238a068c0b511ba034465c8af4834f04cc06f81a70357170c3fa41a78266312a0c7c0091035056e2bf8213168105360048b110e91050e004881681ef03dc3eb413b87a203541288abf0afe151c11741278012206207bc12701ee1bd45578750824f03dc082c00910290406004881c81ef031c13480f70da604d44ad40f78266256a06cc0090e91031e00487ee817f002437740678b0a056a027c0c1007302d44a9400980120a5401c8067048e037c027813b12ad013e0278009052a019c06f891a809f03dc02787ed00ce031c33f8ac900722da402283c90d2e02fc241867b139627a42da86870ca6091c51182a10e8a09cc0f5818f02161e8c06c81ac81ef0024403804f00ce002417e80df052a05343a8404f809e1fb403387a50ffd02fe2b8823b0b21019e02780c70cfa183c68887450dd6019c02780f70072031c33d8aa3017e0a5c5b683e316b102fe05f8b05010e213207bc039018e)) (q (ReplayFast.packedGroup 6 0x8040a288a2804b266400489c3000201a403789a3183e1f640f280250107313c4a189870c6618ec0fe8097013623dc08089be804b01a40378009183e1f640f289ab0012268c00080250f9206340c5807f9382321447b4025804a268c000853d0a7e07c404f88f680df01a449781d7040d01a64e18999001200044c081c50fb2079c034806b88f622940b14069801226644e18981038a1f640f081e71356083400489c30002229464189c10a76061c03f81450f8d018601e8125198d010613f863480770494687403595f61902018c4771906010c020401b803e00dc1188c1900c1005e01a8c8d001e089a000c001002e00ec00d892f132200c448a81a8806301bc4d189c30062143c28a851d138a26fc23880f71286268c04b8c3311ed00c64d1816900d2250c48a8981006202b447b401b925e00ec60f89a3001226444e1800102d201ac4e0851b0036084447b8ae5128501ae01d806b03c226444d18c1f002e00244e1800102d2068c47b82ab00b603cc1408943138a2bdc122406b8076307c4d180091322270c000816900d6270428d801b042208b447b406b8076307c4d1899113860004035851d137e035c4de808301d6250a041cc1f133205a402d81b511ee188c0d180c880d700240b481fd00d218fc4a18627010601ac47b8da317e6260201dc017000200ce0ff8ab4802f24bc01d89c11386005c4d1851b132200040b480d101ba00cc2a089bf034e24544e189a30a36110c4cc8c1f096e0d3c10f40dd8076005c0d4800081a300ec00b81ad0001006e4e189a30a36002460f8236802f24bc01d80091386000400b819f003628344c08999038a06243ec401782e223dc4e0899102d2260406885110a3227144df822f1716266400b894281a303440a1405b812e268a01dc92f0076268c4e1800101ba143c28a851d138a26fc02d81a302fa23da02dc471134600244e180011302071c3ec81e101ee250c4ad805b028103764c880dd0286068c47b8169122a268c00489c3183e03cc12340dd938626444d18069128600240b48981038e1f640f083310063071c00480f3138a02744df852d006101a60b480691302068c0e940698012071c22581fd0c7e189c5f7801911ee24c44de403b925e01a4287803b13320734105403b8002264406e89c30342260422589ab034a23dc0b481c5007503760d08981034a23dc4e181691286005c11a8998802f071400b4069800206944e180d1028a069a01ac1d717e500c623880f6802f06d43118da2800303744c88069006224bc4d189c102ee1e8401a89c30a36005c0008443006607444df8999049e12dc16a821e806303744c8803500d2270400b8001003e06fc60f814f17a624ba000c9a302ee270c28d80091302071c3d081e9000207f416a863f0b2617bc0918942802f268c0bb846b11ee005c0ac892f02ee1e8401889c30a36110c235802503a232bc4cc85c9138e12dc31887d50a9a30120acc1bf183e02664978bd31919005e4e189a30a36005a034c0dd132200d44d189c303f608ec47b80690f56147428a89bf02b22712034c23b11ee270c4d1824303f61e840f48069137e0bcc04c4069849e0bbc034423b806a268c4e1809d137e002412181fb01e627140bec0971872250a079c51502ad00d64d189c30a1e03cc2c380351382150429e846b088605dc246868f0d1a095c0be88f6806b268c4e180090942090c0fd87a1047623dc128852d137e096c0f4801f013600d44a1425b937e268c127c5930136250a11dc1fb049d03ce28789a3047627042a0853d02ee03cc12bc257006624ba12bc9a302ee270c0048981038e1e840f0835f12860846516812281e7143c11d89c108d6268c0bb801711ee24bc4d189c102ee270c221846b0a82143c10882d5091e245434a8999183e03ca108c9a3012e08444a1401791ee270c22189a31302071c00b87a10c5207a404b86951286123c62c8a3a8477268c4e180090476093c47b82510a5a26fc4e18471095e01a2128c9c31346090c3d0850f001214fc4e282f31a12250c01a8593003e07a2127c2430a1e055c123c9c50a5a091604e89be848706fc0e3892f191e260211dc1fb134508de516817c81bb037449741a78012228a06ec0dd0412075c0d340dd81ba08d60e6808081bb03740b8c1d70101037606e8203138626644c081c504c903764c8898100121e9c40a8171138214e406e4041808212aa079c4b70c6103be07980ef076908c600f8c9082af28b4637403b97de188c346803112b600ec4dd821d02ad08be26381cd17cd06c62168943085e18dc31381b11b4508b60418942844707445274035806a01820acc2f302b107ee0b989aa82cf11ec263816715f614120f8c037033a08b20f7c47b098e0cb43208afb0a19072e0ed8080836f06444d541598a5a072a082c03d067901fe082807e828b02040eb8981039a26640df841711ee0d5c4df81fb1b46188c3198145193e250a0a2c081037e075c4c08da30c521a5431186330d1a112c0e6899918b22e2c4de89c503e206dc1b8899105aa10b40fb89c0813f01f4035809712850006223846b013e1a3c348868d0c4a05640008144800731f4001814483a7025c47b41b38a522e4a082c1d30366270203fc01b141a26640e2844b096e074c4e0807f05aa0bb44de81ef00322714314869503ed01fe0e989c10036) (ReplayFast.packedGroup 6 0x24d201bc03100b6009402883d70c8e001c1a08aeb0b8a00c402d800900a21004012877f07ae103c02085b50c8e001c02e803b04da00da003c34100121fd406c8103024e216408a80690c22184c1b186550cde1984003885280630144200800900822bec13687930062020409b890280a300940c78313028500960208d0b004a04a403980510eaa0c7443640518082342c07a802500c62b043fa80411a1604a409a8c2308560d041dd805100de216c3b089931785018e03187fb00e7009402083d50aee2dfc0398d9c80c701042da802515be0144037858700c616d456f81291a161fd404e85870aca030442d86d300f302d40d5894e80c7312c1e583ff1b1601e415382a3093a10d421c82bd05ee06bc0b08269023d0186004831d10250096012805b0106010202dc919008100960128d8d0fea009402d80410012049c1ea86790a961bbc0048bf50eb9009602d800900a21f6402085b5081e0a44030871d004a00c43fa83cb07fe362c02e889d00f2237a030cd750081016e020805b00fe1fd202dc587001201443ec8041010600961bd80c100c216d400482910062009420086c709c2171c5dd814d12990146020808514fa0214020809900a21fec6568129037e018c56081350fea159421580810a52016c26b8c3e80b7016c3fa40638b6a2b7c0948d0b00c61fd404ec04d063a1c12026c1030099018e65684f714f60ea42da81bf081e018a026caf9009901460428041013204a40288768813309ac04240518082021409481bf1a1629ec65683a90132027456081350fea159408e8c23085602041dd83410a52014426b8936813b04a436a409989ee16d40df840f01be026406f8129037e0dec05a8565023a030404088fe81331fd4031c6ad07fe018c6c580230a6214a4211808e810b01040df827108021e4c041cd0b00d101fe1ff87931b1901ce1518b630a5a167a037c26f0fad01ae153895e80d3002442a831d0eb9018600480b50e01016e1a083bb18460d9c05c8051823a01cc5e18790800f12141e282b5073617c407680bd062202dc05982c5058e154c2a784cf000d01363b58ccd0bd9010620b804c807709b43eb40378416141a01ac0090ef100c642189da804b033c028401b8566197c547830e8033031c000c03100c2000400d80190a1e264447b8009134605d401a8025138900d647b801913460004294824480330064018c0010037072c4974019932223dc00489a302ea00644e28c6f013a18b44df86250036270428b802583ea055a00dc9a302ea006a00cc01911ee268c61c8244803700041b882eb137a24bc0ea80811332077460d89808033250c02d88f6802f13042d78422800b155c051400388b22fb2000c003000a0004111892e800300140008017000628ac4d1819511ee00641588031055500660028001002e065c4e089c3000628ac29e89a30a36050a00bc005000602640e8892e800b000c0008005004a006c00c847b002e2ea45264017802e07a40208bde8033006c01281691302270c00289a3000600044e28035138214f423484b50a2a071c225800903fa20bc31f863b0c4e1a4c3448da3003207dc27a83bf05b900d64d1819d05620aac47b8031812e00ec4a1401b804a26044e180051346071c001800900021f640f4803108f6005c5268167006a00dc00d40179346005c2a081ef128630d40e94031800a00244e189a3138a145440b89c3000a268c4e28515004a05a44c081c70012000429e819d11ee18f46d140259302270c00289a3038e000403487a103d200944d18031138a14543d54025934600c40124069930205fc4d1403385e60192018c47b189e250c64381d2804b14f429f8cbb03e2006e0e98942800b000c11a892e8007270c46c88d70002000c28780050036268c28d89c1032e00c200dc0050006143c4e188d911ae00040c98025138a11ec63f88f70062058c4e0801b036e1e840eb892e804b064c28788d911ae144401889c0800b000c28789990012270c0008981038a00144d181e10a3a146c28a87d9137e27044e28025033a0aac47b805b128602141438d6e804b05fc3d04005800a00cc4c08001000a06644cc89c3038a00243ec81e7028a2052002c999138626040e28001004a1e840f3800500d62712002c0031332270c0028000804b26040348000800b07142888513138226fc0f881b111ed000e0008025000a000c0c9819500c1000e0028169004a270c4cc8009000226040e2844b0066268c00189c500de06bc01b82ab04fe2d32037c19d00c30ac415588f700b6250c030892e800707f431f863b0c4e18cc0014017833a14b412288f6800b005c4cc89a3183e002403789c100fe07f4002863a80ff04844d1406f800201bc03f88d911ae00c203fc017183e268c03789990012270c0008ab503ca020c0f2853d0a7e11dc0f888f71462016c4a1401b837e05b449740178002009403780170f56236446b89ab006227040c888f711aa006c643403188ae00c464540178406005c497406f938626640008981038a01bc4d181e10f4206040c188f712ce2702037c025133226044e181c5000201bc03487aa80df080c3d08069935606140c3807e804b0024000802500d2064c0cb81951346307c47b87d900b607944a1806f17320912037c53d028501a601289c3133200240008981038a1f640f381e10332))) (q (q (ReplayFast.packedGroup 6 0x64d18001132205ac0bb898111b6270203bc8090ade215a033c1f9105d018e27181cf0ace084c12e405d84d22b0c42585c8809f0b2c167836c806f083c3a840278eaa017441e400f878200da006c3d100ce018a005c00f001630ea002c00d000a009a006cd0d0ef9001657f8c43160206e4006807d000a116402740678c5e332c657838b001a2c0457f402787a22bfc013838f0176274422e8004804f019c15c8027009d019e03e800508b6013a031c3d10c5e35b41c78aff017605444e8405584d2011c031841701aa00fc03382ad010a020c1e8841707d60e1407d805506ae01da041c0830275021603880d500c215ec2af83f104660f7c0954067808e09a4031841707a20ab40428269055a011c1e880d500ea00fc20b808307d60f4420b838f01f624c402a835706e2019c4e64085957e020e078800080eb01c4030857b07ca0fbc1f8859d0466098c15e88a080e3084c65e406380c609a4141841700223552033c48b0f7621f4244886480c7018c20b8011027209a456a4063820600dc1e186ff04be1c42030c57b010501764058b3f107d016e5a5880e80af11c42f44051849214ba027c1df03d206ec272401b951e197c5d889fd0162006c1c74049847e26b2023c7f5076e107433e860f1a2200c2022c9ab00ba207a01ec3dd04fe15ec5ff80d5164e045c6a881ff046611dc64184ad018612ea01bc5d70ffd00c60088744802f00443ab401387a2086a008c003018d001647481e880072abc06380030b6a00141448c2d0bce13fc0838cab011d0016001828916fe1bac20c80050cfe2b2434b8b77082e004c4278883002229245c88b690906005c3fa40138dd61064002867f15921a5c33e8a03082e004c57e87f5062620241ae8a4916d2218c2418017808a0f3402b8b948027000c1448b7f0ff50046441835d10cd00166a0800380060a04018826b021616bc130855504c61bac20a80050022013c20180170b99001637584190cfe2b2434b8281021600c413585af04c6001401b80130ff62e4452489e101ce1fd4241854b0162100c36783910a160f3422d81cf178a122a009c26b18ea004a01bc0030fd9004e1358d49006d001637584190d0e1804140810b006209ac2d782630006105408c803d000a018406584190d0e180433f8ac9078602d45c880e510fa22143f38049008e0d845e6808b0d090016140826b021616bc1308d49000a1fd40608217016a004c480403d80060a04018826b021616bc13088090fca0d845e680870212085c58080a2806f018c2e44003850a00c43758003021609ac2d78b0504c601d401e8011868633b42a5840300b5000e142803104d6042c2d782610426098c5828075010e1bac00184190cfa280c06d803700ce00f40dd80110fea02d45ae8a210a960acc03880510ffd01c64f3844116ae0524232849f10c5014620c867d140628841598b5d0a961fec4f384410ade01440a48465093e1fc2008c40313ce0044220403d8dd6000c20a8bd7145206f41a88a150b9100de3fc80370f45000e06d82850af62dec11987f504d62d7443a854b17c617242cc8ad700060f640cd4039807a28c464187ae806f012c0fc80a480631ff43ff80370072143c37584190cfe2b2434b867b1546190c1e187fb0ade2dd40188c5f0fda021461b859117aa032c1ae80e9040a111423489b9091e055434782210bea02a2018cb670a1e04640048219160a09f404386450c7600c420c86870c0200241ab884d0142012c0fe4039806e0a0437584190cfe2b243fd87f9073a00743d187d703fe09a415540378dd6106433f8ac90cfa2a3c01b803900e202163f680e90f4501c634e8ba080730a0420a80db010a2c1201bc03905021bac3fc8361003a1f5c13480370fda01c463987a2806f09a41e783750502042c20a80db0af608cc0ad803708fa026201cc6eb0fea03043fc801d0fae09a401c40858af6031411987f5007a02145ae4099845204aa047c0ff025a0de2042c54b1742320c2cc4083806e08ca037c15f02c20dd4037407f86ae029a03cc00712d101ce00385b280df15e40574051883219fc56486550d2e19f4501867b0786101c1ad848515ba03840284069943e0cda031c1e30fe901865eb83510fe9017610e899080b72d743fa405186e602d4510839f05ae0392012c025083101362c4892680830814157403b924e0704489403786ea0f3c219403589a60d546904031868e11ca012c3470cf90076604867d0c1e2a3c3d44007800e010453e800704d600741348006803b0074020800714f615f46568283026a350458583ed07d62b044a88c3113a213b200ec041000e0094207803106ea1ab462583cb07fe0a9c15185b515be01742f285e7075e15f412c8327003a0d8c1968325067e0e9c35882f707fa09a412a8502803b0c8c1ba836d098a0ff40558c45003a282c17d85628063010400381290fea16d456f80310dd601343fd40318182159408e86d500f21da2003c041004a0144003803107aa16d42bb85d5194a2e6c5bf8401007609b4126824b0102082c0d980f9011e0df4280813c806329dc6ba8136800f014401880410b6a009402d840107ae191c003803513061714207805d007604c40a1403580a21004678806100620f5c2078051080201042da802500b6191c003805d00121e043bf80370ef60d8c2d48035090a) (ReplayFast.packedGroup 6 0x1b0455d8419011a193a005c27f0af600041e78b8311de0354119806102c605b4460400580060004009801f0fae002c002801e80271ef4000801f00461f7c13f857b0026152c1d080b100362eb2009c57b017e0224009402384fe008c2a5814b0741008e00e8001017e1f8a00fc753000200743a0401b8c1e185c33e86c30026135c69f401381aa107420f83bf115a0b241a5400b804a040c3de8d1f0e610016081803480030014000801f17fe09fc02e855b04de16bc00581ff0af6352401e80c1002610041ea8b610bf2167c01984db039e07640ed801a80270014000801f17fe09fc02e855b03fe01c4101857b0b5e29f4446826f0026311c06d8b0504c608cc08281bb039e10b469e844108fe17e42cf83e900d1007e00085af000a29f46a4888d04de1fd400f8c6d080204cc6d085f9158613342a58557004e0a943ff87450bee1bb42b98042803f00140008d490141006e09f825d005e0572009c00500023524446803d027100163fd800104de004c00d840118da103c13f8da10bf22ffc02e81cf03b233140ff806304ba01c41e586ad13ce038c0278a11044a1bac3d1824902de001200dc7f70006223400981390fee09fc000826f0b5e0354023837508060f440f681ff0b9a33140e7823304c60fc42194013803e006c009888d02661d1a009c01b0026000c4034013802600aa00dc023003e004c446801b02661d54000888d0266100467680370ea604cc3ac824117b61d2c678850909661d3201bc0951119006e009888d027200dc4468013027200e4000826f04820124025888d027220bc52285230035012e10184e11aa2267c2e481250a96250404b8b6e809322340098003027100e644680130272000c37a4023803e004c446800116ee0e94152802300e6152c369875504822dbc4cf8097125625044528cc6804722340008b77002604e200fc01f0026202c00085af04de00e42008da10b9620242a586ed02362fd440187f519e2008c62f892a803f1fec009801f0ae200042d78039080201e469d8ac3099a152c02189e10d4e011654e87fe8087033408186fd04f62a744f7865d0dee0d645d84039823200ae09c888c8027007c036888d025e1d14000801f008e100c676826f008e156420181030b5e34ec266802704e60e6433d867d1396197c5a58013101229fc1b08bb0804f0aac0e78238803f0164000400f924e238c04b88fc800b263c476818512d500063fe8005000e00040ff8ba9082e01b2006c05301f9001600f800103fe006c007800d0009004e081805a801f001402383cf0435001600f800500da003c00881390026011a007c00500da09a400081ff05520a041398005004e040c640800f10a1009e3b48b670ed9003e59f87fe800b1fdc00081ff008e0044134890f001e0a0c041813907a20dd42da8413000a05240a38027005600e40868cb100a6034c0d68043008a0ed2013c3d106ea0124013849700710126209810d19620b34022c57d15de06ec11c403984c606ec2098aef0bd200e423d847901de06b201cc26304c204ac2dc82151962034c661402b8826335c25483b300ad009e13181bb04c2104c2208aef042a0b34658400587a2001200fc00103fe07b200dc26917f9000600087a2801f09a4182400184d200040078417149601b2007c88d000204cc09a802707aa29f400f81eb0406003c0258d69101220343a3810306b2134405385fb0c1e04446bb801b0fe9007e1ea800f00560bd4477806502c2012c00f804502e623b2015c01f03f2028c3a9883b167e20e200fc40f133e232c0af816502f223c45ec801f00fa249a013c88d000204cc09a8027040600ac007804b00922024407803910160924243866d11ea26cc3fa8cc90d5901260258135047a23d45ec8048805722340008027040604cc09a808300560144405880914f615b442b874680a308f402588f5009330cc495402b8dda1bec04c86f90dee121c4d9843b1369009e09981351752003c015802700960144022c8f500ca2f6466883691282026c4d84039913201dc3ba402b826a04cc007804b004e028c0fc88370ea61e2c41d4027804e202c124899e804f08f44cf400f8df6023c3764001801e00040138415050a036c030857b0466357c01c8b04804f0004446809d0006019c00180270096201c11e88f511aa0112000c00f000200ac3de806c805700040078833001b29f40434001801e223409c83dd008e000406a827f010a01d2000c88d001e04e402383dd00020a940068d6711aa0062000c8bf00de0002007c00f005600de00188308057003c44687ad004f000c09786f4801f003c015806c801f003c4468027027214d46988c7f003100ae007802704061d1413f80550ff9009e5f8800f813e223401b82a5001e00ac02f808b0091003e01b8203013e009c03f800f0e8d01fe638800f0ea500de04f8037013e0aac1398027111a04e402383d106ea10241e0867f0d2e01fc052880f0e8e324c406407f88121a1c300804707a20dd4466899f02be05e403f40a5847e2c94469817702be263a051c1f91011027e14185b50b02027c53d857d047207246b3409f911a04e404f80a1808e1fda04fc3050506020c1e8800d000902761408c40813308fc37c408f8dfa2cfc369408b906a09ec3a8405f912e1dcc02f8894810f201c0bd8750810709a414185b50015)) (q (ReplayFast.packedGroup 4 0xc3f6400d837e00a2005c1bf0121000663287f900021f5c13587e900d607cc4d24005800a0a9c4834005800201343eb40038022105c00181390002002c13580811209000e002804706ea004413f8003000203541e88b73001a1f8413585af0806173426c8585005a08cc049807b08f900360e1800b80061ff2002c27f0016004420b80051aa9002e001826b0ff900160238005080609ac06a83d100160034010841701e20062006c00104d609fc10482aa8017011c0028403000216bc135827f007e0f4406a837505522ed434d800b001a066451a8233002a098c1d6810e801709fc01182a8800b000c00b8839020617ca001c047003e000c20b800502720092002c01d0016081413f80050b76000406a83d116e60094009846315160e3c04080f102a6274c24d85410a7a2bdc0074013804a09fc005801d040a0014000801301aa2dcc1e885bb1892020401d84c109d628f422d801b001d009613f800b00820072005c001082e02040058139120d002e0008081004a002c00083d1005209fc04085bb0556013401d8253098208ac51284ea804b000462d401d80060072011c0010411007600e801f80021f5a00ec0050ff6340400e81030ecd006e078838e80270204026400b854e24ba002c57b000a29442a58d4100161ffc60185a314b6) (q (ReplayFast.packedGroup 2 0x11c59f86b50ff9001600381f5003d000600387f700121fbc00887450206011c007828314fa007c5d98001195a29ec24e83a3075e0014005852908b633a41c780b10226183c33e844f0fe100161d18001093a007c003800515b2003422b82050a560abc1fa8138801f003c008874502060454022860c801f) (ReplayFast.packedGroup 1 0xc7000200143fb40018062000c000800880071fe400387fb14fa1ffc1b0800311621fb2004c7fb000f040c680400194fa1ffc00080030fda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18121 : (runProg 6 (evenMask 217) (s18121,get4 s18121 0) p18121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h30 h38 h64 h72 h78 h87 h90 h92 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have u14 := (R (R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87) u90 90)
  have u6 := (R u38 (R u14 (R u8 Z262 8) 14) 38)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s18121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5522 u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1240,(R u109 Z2358 109),Z3399⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z5649 u26 26) u90 90),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,(R u93 Z1601 93),Z2626,Z3761⟩,⟨⟨Z618,(R (R (R Z6916 u6 6) u64 64) u128 128),Z618,Z618⟩,Z1890,Z2827,(R (R Z4981 u26 26) u90 90)⟩,⟨⟨Z1001,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1001,Z1001⟩,(R Z2177 u46 46),(R u107 Z3042 107),Z5274⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5557 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1384,Z2476,Z3467⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z5778,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2671,Z3830⟩,⟨⟨(R Z749 u16 16),(R (R Z6972 u6 6) u92 92),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2021,Z2863,Z5028⟩,⟨⟨Z1028,(R Z7656 u30 30),Z1028,Z1028⟩,(R u107 Z2228 107),(R (R Z3104 u92 92) u128 128),(R (R Z5313 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5586 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1423,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3553⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (R Z6100 u6 6) u64 64) u128 128),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R (R Z1782 u97 97) u102 102),(R u113 Z2714 113),Z3878⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R (R Z7136 u64 64) u92 92) u128 128),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,Z2049,(R Z2892 u128 128),(R (R Z5208 u23 23) u87 87)⟩,⟨⟨Z1096,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1096,Z1096⟩,(R u43 Z2248 43),(R (R (R Z3182 u30 30) u46 46) u64 64),Z5354⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5620 u26 26) u90 90),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u93 Z1515 93),(R u113 Z2557 113),Z3675⟩,⟨⟨Z573,(R Z6725 u6 6),Z573,Z573⟩,Z1863,Z2775,Z4935⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u8 Z2069 8),Z2989,(R (R Z5240 u26 26) u90 90)⟩,⟨Z1143,(R u45 Z2310 45),Z3255,(R (R Z5429 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5528 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1250 u72 72) u87 87),(R u45 (R u43 Z2393 43) 45),Z3437⟩,⟨⟨(R u8 Z309 8),Z5679,(R u8 Z309 8),(R u8 Z309 8)⟩,Z1608,Z2647,Z3765⟩,⟨⟨(R u109 Z657 109),(R Z6933 u6 6),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u109 Z1931 109),(R Z2837 u87 87),(R (R Z4986 u26 26) u90 90)⟩,⟨⟨Z1005,(R (R Z7511 u64 64) u128 128),Z1005,Z1005⟩,Z2202,Z3067,Z5280⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5573 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1404,(R Z2485 u128 128),Z3496⟩,⟨⟨(R u1 Z414 1),Z5805,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1672 u92 92),Z2675,Z3859⟩,⟨⟨Z773,(R (R Z6997 u6 6) u92 92),Z773,Z773⟩,Z2028,Z2869,Z5046⟩,⟨⟨(R Z1037 u92 92),(R (R Z7735 u30 30) u92 92),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u107 Z2233 107),(R u109 Z3134 109),(R (R Z5335 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z5593 u26 26) u90 90),(R u8 Z152 8),(R u8 Z152 8)⟩,Z1433,(R u49 Z2528 49),Z3614⟩,⟨⟨(R u43 Z519 43),(R Z6460 u30 30),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z1815 107),(R u113 Z2726 113),Z3882⟩,⟨⟨Z922,(R (R (R Z7187 u16 16) u64 64) u128 128),Z922,Z922⟩,Z2057,Z2942,(R (R Z5225 u23 23) u87 87)⟩,⟨⟨Z1122,(R (R Z7822 u64 64) u128 128),Z1122,Z1122⟩,(R u43 Z2252 43),(R Z3206 u128 128),Z5378⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5624 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u93 Z1547 93),(R u49 Z2576 49),Z3688⟩,⟨⟨(R Z590 u16 16),(R (R Z6792 u64 64) u128 128),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1870,(R Z2784 u102 102),Z4951⟩,⟨⟨Z989,Z7406,Z989,Z989⟩,Z2092,(R Z2997 u90 90),(R (R Z5244 u26 26) u90 90)⟩,⟨Z1147,(R u109 Z2315 109),(R Z3262 u128 128),(R (R Z5441 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5542 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1292 93),(R u109 (R u107 Z2419 107) 109),Z3454⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5697,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1617,Z2659,Z3794⟩,⟨⟨(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R Z6942 u6 6),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46)⟩,(R (R u38 (R Z1965 u6 6) 38) u46 46),Z2841,(R (R Z4990 u26 26) u90 90)⟩,⟨⟨Z1009,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1009,Z1009⟩,Z2206,(R Z3077 u64 64),Z5296⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5578 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1410 u92 92),(R u49 Z2495 49),Z3506⟩,⟨⟨Z459,Z5849,Z459,Z459⟩,(R (R Z1677 u92 92) u128 128),Z2679,Z3863⟩,⟨⟨Z810,(R (R (R Z7015 u6 6) u64 64) u128 128),Z810,Z810⟩,Z2035,Z2876,Z5053⟩,⟨⟨(R (R (R Z1063 u17 17) u23 23) u29 29),(R (R (R Z7758 u64 64) u92 92) u128 128),(R (R (R Z1063 u17 17) u23 23) u29 29),(R (R (R Z1063 u17 17) u23 23) u29 29)⟩,(R u107 Z2239 107),(R u109 Z3143 109),(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z5597 u26 26) u90 90),Z161,Z161⟩,(R u93 Z1496 93),(R u113 Z2549 113),Z3618⟩,⟨⟨(R u107 Z545 107),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u107 Z1828 107),(R u38 Z2748 38),Z4921⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,(R u38 Z2061 38),Z2958,(R (R Z5230 u23 23) u87 87)⟩,⟨Z1127,(R u107 Z2272 107),(R Z3210 u128 128),Z5407⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5637 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1571 u78 78) u90 90),(R u113 Z2602 113),Z3712⟩,⟨⟨Z602,(R (R Z6828 u64 64) u128 128),Z602,Z602⟩,Z1880,Z2792,(R (R Z4970 u23 23) u87 87)⟩,⟨⟨Z993,(R Z7425 u30 30),Z993,Z993⟩,(R (R Z2101 u72 72) u102 102),(R u43 Z3009 43),Z5252⟩,⟨Z1216,(R u109 Z2321 109),Z3325,(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5548 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1360,(R (R Z2456 u46 46) u64 64),Z3460⟩,⟨⟨(R u8 Z360 8),Z5705,(R u8 Z360 8),(R u8 Z360 8)⟩,(R (R Z1646 u16 16) u30 30),Z2665,Z3825⟩,⟨⟨Z724,(R (R Z6961 u6 6) u92 92),Z724,Z724⟩,Z1996,Z2852,Z5000⟩,⟨⟨Z1021,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1021,Z1021⟩,(R u43 Z2222 43),(R (R Z3100 u92 92) u128 128),Z5302⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5582 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1419,(R u113 Z2508 113),Z3525⟩,⟨⟨Z489,Z5866,Z489,Z489⟩,Z1777,(R u49 Z2694 49),Z3874⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R Z7033 u6 6) u64 64) u128 128),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,Z2044,Z2885,Z5202⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u43 Z2244 43),(R u109 (R u93 Z3151 93) 109),(R (R Z5348 u26 26) u90 90)⟩⟩,⟨⟨⟨Z182,(R (R Z5613 u26 26) u90 90),Z182,Z182⟩,(R u93 Z1506 93),(R u113 Z2553 113),Z3654⟩,⟨⟨(R u107 Z556 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1853,Z2762,Z4928⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z7368 u16 16) u30 30),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u38 (R u8 Z2065 8) 38),Z2978,(R (R Z5234 u23 23) u87 87)⟩,⟨Z1134,(R u107 Z2276 107),(R Z3235 u64 64),(R (R Z5421 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5645 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1582,(R u113 Z2613 113),Z3756⟩,⟨⟨(R Z614 u92 92),(R (R Z6868 u64 64) u128 128),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1886,Z2816,(R (R Z4976 u23 23) u87 87)⟩,⟨⟨Z997,(R Z7447 u92 92),Z997,Z997⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3033 107),Z5268⟩,⟨(R u8 Z1220 8),(R u109 Z2326 109),Z3392,(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5525 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1242,(R u109 Z2361 109),Z3432⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5650 u26 26) u90 90),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R u93 Z1602 93),Z2628,Z3762⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (R Z6922 u6 6) u16 16) u92 92),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R u45 (R u38 Z1892 38) 45),Z2830,(R (R Z4982 u26 26) u90 90)⟩,⟨⟨Z1002,(R Z7502 u92 92),Z1002,Z1002⟩,(R Z2178 u46 46),(R u107 Z3044 107),Z5275⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5566 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1385,Z2479,Z3488⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z5779,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,Z1654,Z2672,Z3842⟩,⟨⟨Z752,(R (R Z6973 u6 6) u30 30),Z752,Z752⟩,Z2022,(R Z2865 u64 64),Z5041⟩,⟨⟨Z1031,(R (R (R Z7659 u30 30) u64 64) u128 128),Z1031,Z1031⟩,(R u107 Z2229 107),(R u45 Z3108 45),(R (R (R (R Z5327 u23 23) u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5588 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1430,(R u49 Z2523 49),Z3572⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z6168 u64 64) u128 128),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R u43 Z1789 43),(R u113 Z2718 113),Z3879⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,(R u38 Z2050 38),(R u49 Z2902 49),(R (R Z5209 u26 26) u90 90)⟩,⟨⟨Z1099,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1099,Z1099⟩,(R u43 Z2249 43),(R (R (R Z3184 u30 30) u46 46) u64 64),Z5357⟩⟩,⟨⟨⟨Z191,(R (R Z5621 u26 26) u90 90),Z191,Z191⟩,(R u93 Z1516 93),(R u113 Z2558 113),Z3677⟩,⟨⟨(R Z586 u16 16),(R (R (R Z6730 u6 6) u64 64) u128 128),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1866,Z2778,Z4936⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z7399,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2080,(R Z2994 u90 90),(R (R Z5241 u26 26) u90 90)⟩,⟨Z1144,(R u45 Z2311 45),(R Z3258 u128 128),(R (R Z5430 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5529 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1251 u72 72) u87 87),(R u45 (R u43 Z2394 43) 45),Z3439⟩,⟨⟨(R Z326 u23 23),Z5687,(R Z326 u23 23),(R Z326 u23 23)⟩,(R u93 Z1610 93),Z2648,Z3773⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6934 u6 6),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1939 u97 97) u102 102),(R Z2838 u87 87),(R (R Z4987 u26 26) u90 90)⟩,⟨⟨Z1006,(R Z7525 u92 92),Z1006,Z1006⟩,Z2203,(R Z3073 u64 64),Z5282⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5575 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1407 u92 92),(R Z2486 u128 128),Z3498⟩,⟨⟨(R u65 Z437 65),Z5806,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1673 u92 92) u128 128),Z2676,Z3860⟩,⟨⟨Z774,(R (R (R (R Z7000 u6 6) u64 64) u92 92) u128 128),Z774,Z774⟩,Z2029,Z2870,Z5049⟩,⟨⟨(R Z1039 u92 92),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u107 Z2234 107),(R u109 Z3137 109),(R (R Z5336 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5594 u26 26) u90 90),(R u8 Z158 8),(R u8 Z158 8)⟩,(R u93 Z1493 93),(R u49 Z2529 49),Z3615⟩,⟨⟨(R u43 Z522 43),(R (R Z6490 u64 64) u128 128),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u107 Z1818 107),Z2731,Z3884⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z7237 u64 64) u128 128),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,(R u8 Z2058 8),Z2946,(R (R Z5226 u23 23) u87 87)⟩,⟨⟨Z1123,(R (R Z7832 u64 64) u128 128),Z1123,Z1123⟩,(R u107 Z2269 107),(R Z3207 u128 128),Z5389⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5632 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1549 93),(R u49 Z2579 49),Z3707⟩,⟨⟨(R Z591 u16 16),(R Z6796 u92 92),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1875,(R Z2785 u102 102),(R (R (R (R Z4966 u23 23) u26 26) u87 87) u90 90)⟩,⟨⟨Z990,(R (R Z7410 u64 64) u128 128),Z990,Z990⟩,(R (R Z2097 u72 72) u102 102),(R Z2998 u90 90),(R (R Z5245 u26 26) u90 90)⟩,⟨Z1201,(R u109 Z2316 109),Z3263,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5544 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1293 93),(R u109 (R u107 Z2420 107) 109),Z3455⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5699,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R Z1623 u87 87),Z2661,Z3795⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R Z6945 u6 6) u64 64) u128 128),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,(R (R u38 (R Z1967 u6 6) 38) u46 46),Z2843,Z4993⟩,⟨⟨Z1016,(R Z7569 u30 30),Z1016,Z1016⟩,(R u43 Z2212 43),(R Z3078 u64 64),Z5299⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5579 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1411 u92 92),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3517⟩,⟨⟨(R u14 Z466 14),Z5855,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1731,Z2680,Z3866⟩,⟨⟨Z813,(R (R (R Z7021 u6 6) u64 64) u128 128),Z813,Z813⟩,Z2038,Z2878,Z5056⟩,⟨⟨(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z1064 u17 17) u23 23) u29 29)⟩,(R u107 Z2240 107),(R u109 Z3145 109),(R (R Z5343 u26 26) u90 90)⟩⟩,⟨⟨⟨Z175,(R (R Z5608 u26 26) u90 90),Z175,Z175⟩,(R u93 Z1497 93),(R u113 Z2550 113),Z3619⟩,⟨⟨(R u107 Z547 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1833 u97 97),Z2749,(R (R Z4923 u23 23) u87 87)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,(R u38 (R u8 Z2062 8) 38),Z2960,(R (R Z5231 u23 23) u87 87)⟩,⟨Z1130,(R u107 Z2273 107),Z3211,Z5411⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5638 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1572,(R u113 Z2603 113),Z3713⟩,⟨⟨Z609,(R (R Z6839 u30 30) u92 92),Z609,Z609⟩,Z1882,Z2795,(R (R Z4973 u23 23) u87 87)⟩,⟨⟨Z994,Z7428,Z994,Z994⟩,(R u45 (R u43 Z2103 43) 45),(R u43 Z3018 43),Z5253⟩,⟨(R u8 Z1217 8),(R u109 Z2322 109),Z3328,(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5549 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1362,(R (R Z2457 u16 16) u46 46),Z3462⟩,⟨⟨(R u8 Z363 8),Z5707,(R u8 Z363 8),(R u8 Z363 8)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2667,Z3826⟩,⟨⟨(R Z746 u16 16),(R (R Z6962 u6 6) u30 30),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2017,Z2853,Z5001⟩,⟨⟨Z1022,(R Z7646 u92 92),Z1022,Z1022⟩,(R u43 Z2223 43),(R (R Z3101 u92 92) u128 128),Z5304⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5583 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1420,(R u113 Z2511 113),Z3545⟩,⟨⟨Z500,Z5867,Z500,Z500⟩,(R (R Z1778 u97 97) u102 102),(R u113 Z2708 113),Z3875⟩,⟨⟨(R Z826 u78 78),(R Z7108 u92 92),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2046,(R Z2887 u128 128),Z5203⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u43 Z2245 43),Z3158,(R (R Z5349 u26 26) u90 90)⟩⟩,⟨⟨⟨Z187,(R (R Z5614 u26 26) u90 90),Z187,Z187⟩,(R u93 Z1507 93),(R u113 Z2554 113),Z3656⟩,⟨⟨(R u107 Z557 107),(R (R Z6686 u64 64) u128 128),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1858,Z2769,Z4931⟩,⟨⟨Z971,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z971,Z971⟩,Z2066,Z2983,(R (R Z5235 u26 26) u90 90)⟩,⟨Z1137,(R u107 Z2277 107),(R Z3236 u64 64),(R (R Z5424 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5646 u26 26) u90 90),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1591,(R u113 Z2614 113),Z3758⟩,⟨⟨(R Z615 u92 92),(R (R Z6883 u64 64) u128 128),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1887,Z2818,(R (R Z4977 u23 23) u87 87)⟩,⟨⟨Z998,(R Z7448 u92 92),Z998,Z998⟩,Z2155,(R u107 Z3035 107),Z5270⟩,⟨(R u8 Z1221 8),(R u109 Z2327 109),Z3393,(R (R (R (R Z5518 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5526 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1245,(R (R Z2381 u78 78) u102 102),Z3433⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z5651 u26 26) u90 90),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,Z1604,Z2645,Z3763⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R (R Z6923 u6 6) u16 16) u30 30),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,(R u45 (R u38 Z1899 38) 45),(R Z2835 u87 87),(R (R Z4984 u26 26) u90 90)⟩,⟨⟨Z1003,Z7506,Z1003,Z1003⟩,Z2200,(R u107 Z3045 107),Z5276⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5570 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1400,(R Z2482 u128 128),Z3489⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5788,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z1659,Z2673,Z3854⟩,⟨⟨Z758,(R Z6978 u6 6),Z758,Z758⟩,Z2025,(R Z2866 u64 64),Z5042⟩,⟨⟨Z1034,(R (R Z7684 u64 64) u128 128),Z1034,Z1034⟩,(R u107 Z2230 107),(R u45 Z3117 45),(R (R Z5328 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z5591 u26 26) u90 90),Z141,Z141⟩,Z1431,(R u49 Z2524 49),Z3606⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z6230 u64 64) u128 128),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,(R u43 Z1792 43),(R u113 Z2719 113),Z3880⟩,⟨⟨(R Z906 u17 17),(R (R Z7178 u16 16) u92 92),(R Z906 u17 17),(R Z906 u17 17)⟩,(R u38 (R u8 Z2053 8) 38),(R u113 Z2921 113),(R (R (R (R Z5222 u23 23) u26 26) u87 87) u90 90)⟩,⟨⟨Z1102,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1102,Z1102⟩,(R u43 Z2250 43),Z3202,Z5362⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5622 u26 26) u90 90),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u93 Z1517 93),Z2574,Z3680⟩,⟨⟨(R Z587 u16 16),(R (R Z6769 u16 16) u92 92),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1867,(R Z2781 u102 102),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z986 u81 81),(R Z7401 u92 92),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2081,(R Z2995 u90 90),(R (R Z5242 u26 26) u90 90)⟩,⟨Z1145,(R u109 Z2313 109),(R Z3260 u128 128),(R (R Z5431 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5530 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1252 u72 72) u87 87),(R u45 (R u43 Z2395 43) 45),Z3451⟩,⟨⟨Z341,Z5691,Z341,Z341⟩,(R u93 Z1611 93),Z2650,Z3774⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6936 u6 6) u92 92),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u38 Z1955 38),(R Z2839 u87 87),(R (R Z4988 u26 26) u90 90)⟩,⟨⟨Z1007,(R Z7526 u92 92),Z1007,Z1007⟩,Z2204,(R Z3074 u64 64),Z5283⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5576 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1408 u92 92),(R u49 Z2490 49),Z3500⟩,⟨⟨(R u65 Z440 65),Z5813,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1674 u92 92) u128 128),Z2677,Z3861⟩,⟨⟨Z776,(R (R Z7005 u6 6) u30 30),Z776,Z776⟩,Z2032,Z2872,Z5050⟩,⟨⟨(R Z1040 u92 92),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u107 Z2236 107),(R u109 Z3139 109),(R (R Z5338 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5595 u26 26) u90 90),(R u8 Z159 8),(R u8 Z159 8)⟩,(R u93 Z1494 93),(R u49 Z2530 49),Z3616⟩,⟨⟨(R u43 Z531 43),(R (R Z6492 u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u107 Z1819 107),Z2734,Z3885⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z7250 u92 92),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,(R u8 Z2059 8),Z2947,(R (R Z5228 u23 23) u87 87)⟩,⟨⟨Z1124,(R (R Z7836 u64 64) u128 128),Z1124,Z1124⟩,(R u107 Z2270 107),(R Z3208 u128 128),Z5397⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5635 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u93 Z1554 93),(R u49 Z2588 49),Z3708⟩,⟨⟨Z592,(R (R Z6805 u64 64) u128 128),Z592,Z592⟩,Z1876,(R Z2786 u102 102),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨Z991,(R Z7414 u30 30),Z991,Z991⟩,(R (R Z2098 u72 72) u102 102),Z2999,(R (R Z5246 u26 26) u90 90)⟩,⟨Z1212,(R u109 Z2317 109),Z3319,(R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5546 u23 23) u87 87),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u93 Z1299 93),(R u109 (R u107 Z2421 107) 109),Z3456⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5700,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z1625,Z2662,Z3800⟩,⟨⟨(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R Z6958 u6 6) u64 64) u128 128),(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46)⟩,(R (R u38 (R Z1968 u6 6) 38) u46 46),Z2844,Z4996⟩,⟨⟨Z1018,(R Z7591 u92 92),Z1018,Z1018⟩,(R u43 Z2213 43),Z3080,Z5300⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5580 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1412,(R u113 Z2506 113),Z3519⟩,⟨⟨(R u14 Z472 14),Z5856,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u38 Z1742 38),(R u49 Z2682 49),Z3868⟩,⟨⟨Z822,(R (R (R Z7030 u6 6) u64 64) u128 128),Z822,Z822⟩,Z2041,Z2879,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R u107 Z2241 107),(R u109 (R u93 Z3147 93) 109),(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R (R Z5610 u26 26) u90 90),Z176,Z176⟩,(R u93 Z1500 93),(R u113 Z2551 113),Z3620⟩,⟨⟨(R u107 Z548 107),(R Z6584 u30 30),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1837,(R u38 Z2750 38),(R (R Z4924 u26 26) u90 90)⟩,⟨⟨Z936,(R (R Z7292 u64 64) u128 128),Z936,Z936⟩,(R u38 Z2063 38),(R Z2968 u26 26),(R (R Z5232 u23 23) u87 87)⟩,⟨Z1131,(R u107 Z2274 107),(R Z3232 u64 64),Z5413⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5641 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1578,(R u113 Z2604 113),Z3715⟩,⟨⟨(R Z612 u92 92),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1884,(R Z2810 u23 23),(R (R Z4974 u23 23) u87 87)⟩,⟨⟨Z995,Z7429,Z995,Z995⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3028 107),Z5256⟩,⟨(R u8 Z1218 8),(R u109 Z2323 109),Z3339,(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5550 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1365,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3464⟩,⟨⟨(R u8 Z372 8),Z5758,(R u8 Z372 8),(R u8 Z372 8)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2669,Z3827⟩,⟨⟨(R Z747 u16 16),(R Z6967 u6 6),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2018,Z2856,Z5018⟩,⟨⟨Z1025,(R Z7647 u92 92),Z1025,Z1025⟩,(R u43 Z2224 43),(R Z3102 u92 92),Z5305⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5584 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1421,(R u113 Z2512 113),Z3546⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5871,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R (R Z1779 u97 97) u102 102),(R u113 Z2712 113),Z3876⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z7128 u30 30) u92 92),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,Z2047,(R Z2888 u128 128),Z5206⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u43 Z2246 43),(R (R Z3179 u46 46) u64 64),(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5615 u26 26) u90 90),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u93 Z1513 93),(R u113 Z2555 113),Z3671⟩,⟨⟨(R u107 Z558 107),(R (R Z6710 u64 64) u128 128),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1859,Z2771,Z4932⟩,⟨⟨Z982,(R (R (R Z7382 u16 16) u64 64) u128 128),Z982,Z982⟩,(R u8 Z2067 8),Z2984,(R (R Z5237 u26 26) u90 90)⟩,⟨Z1140,(R u107 Z2278 107),Z3237,(R (R Z5426 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z5647 u26 26) u90 90),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,(R (R Z1593 u23 23) u29 29),(R u113 Z2616 113),Z3759⟩,⟨⟨(R Z616 u92 92),(R (R (R Z6900 u6 6) u64 64) u128 128),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1888,Z2819,(R (R Z4978 u23 23) u87 87)⟩,⟨⟨Z999,(R (R (R Z7452 u64 64) u92 92) u128 128),Z999,Z999⟩,Z2175,(R u107 Z3037 107),Z5271⟩,⟨(R Z1223 u23 23),(R u109 Z2328 109),Z3395,(R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5527 u23 23) u87 87),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R Z1248 u72 72) u87 87),(R u45 (R u43 Z2383 43) 45),Z3434⟩,⟨⟨Z300,(R (R Z5652 u26 26) u90 90),Z300,Z300⟩,Z1605,Z2646,Z3764⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,(R u109 Z1930 109),(R Z2836 u87 87),(R (R Z4985 u26 26) u90 90)⟩,⟨⟨Z1004,Z7507,Z1004,Z1004⟩,Z2201,Z3052,Z5279⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5572 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1403,(R Z2484 u128 128),Z3491⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z5796,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,Z1665,Z2674,Z3858⟩,⟨⟨Z772,(R (R (R Z6981 u6 6) u64 64) u128 128),Z772,Z772⟩,Z2026,Z2867,Z5045⟩,⟨⟨(R Z1036 u92 92),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u107 Z2232 107),(R u45 Z3119 45),(R (R Z5330 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5592 u26 26) u90 90),(R u8 Z146 8),(R u8 Z146 8)⟩,Z1432,(R u49 Z2526 49),Z3613⟩,⟨⟨Z512,(R Z6368 u30 30),Z512,Z512⟩,(R u43 Z1793 43),(R u113 Z2720 113),Z3881⟩,⟨⟨Z921,(R Z7181 u16 16),Z921,Z921⟩,(R u8 Z2056 8),(R u113 Z2928 113),(R (R Z5223 u23 23) u87 87)⟩,⟨⟨Z1108,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1108,Z1108⟩,(R u43 Z2251 43),(R Z3205 u128 128),Z5377⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5623 u26 26) u90 90),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u93 Z1518 93),Z2575,Z3684⟩,⟨⟨(R Z588 u16 16),(R Z6783 u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1869,(R Z2783 u102 102),Z4950⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z7405,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2083,(R Z2996 u90 90),(R (R Z5243 u26 26) u90 90)⟩,⟨Z1146,(R u109 Z2314 109),(R Z3261 u128 128),(R (R Z5440 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5531 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1279 u17 17) u26 26) u29 29),(R u109 (R u107 Z2409 107) 109),Z3452⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5693,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R u93 Z1614 93),Z2651,Z3793⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6937 u6 6) u30 30),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R u38 Z1964 38) u46 46),Z2840,(R (R Z4989 u26 26) u90 90)⟩,⟨⟨Z1008,(R (R (R Z7530 u64 64) u92 92) u128 128),Z1008,Z1008⟩,Z2205,(R Z3075 u64 64),Z5284⟩⟩,⟨⟨⟨Z87,(R (R Z5577 u23 23) u87 87),Z87,Z87⟩,(R Z1409 u92 92),(R u49 Z2491 49),Z3501⟩,⟨⟨Z455,Z5816,Z455,Z455⟩,(R (R Z1676 u92 92) u128 128),Z2678,Z3862⟩,⟨⟨Z809,(R (R (R (R Z7008 u6 6) u30 30) u64 64) u128 128),Z809,Z809⟩,Z2034,Z2873,Z5052⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u107 Z2238 107),(R u109 (R u93 Z3141 93) 109),(R (R Z5340 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5596 u26 26) u90 90),(R u8 Z160 8),(R u8 Z160 8)⟩,(R u93 Z1495 93),(R u49 Z2532 49),Z3617⟩,⟨⟨(R u107 Z542 107),(R (R Z6536 u30 30) u92 92),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u107 Z1827 107),(R u38 Z2737 38),Z3886⟩,⟨⟨(R Z932 u81 81),(R Z7255 u92 92),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u38 Z2060 38),Z2949,(R (R Z5229 u23 23) u87 87)⟩,⟨⟨Z1125,(R (R Z7848 u64 64) u128 128),Z1125,Z1125⟩,(R u107 Z2271 107),Z3209,Z5406⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5636 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1560,(R u49 Z2591 49),Z3710⟩,⟨⟨Z596,(R Z6819 u92 92),Z596,Z596⟩,Z1879,Z2787,(R (R Z4969 u23 23) u87 87)⟩,⟨⟨Z992,(R Z7424 u92 92),Z992,Z992⟩,(R (R Z2099 u72 72) u102 102),(R u43 Z3005 43),Z5249⟩,⟨(R u8 Z1215 8),(R u109 Z2320 109),Z3322,(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5547 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1304 u81 81) u90 90),Z2435,Z3458⟩,⟨⟨(R u8 Z359 8),Z5701,(R u8 Z359 8),(R u8 Z359 8)⟩,Z1630,Z2664,Z3818⟩,⟨⟨(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46),(R Z6959 u6 6),(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46)⟩,(R (R u38 (R Z1969 u6 6) 38) u46 46),Z2847,Z4997⟩,⟨⟨Z1019,(R Z7601 u30 30),Z1019,Z1019⟩,(R u43 Z2214 43),(R Z3099 u128 128),Z5301⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5581 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1418,(R u113 Z2507 113),Z3521⟩,⟨⟨(R u14 Z477 14),Z5865,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1771,(R u49 Z2688 49),Z3873⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z7032 u6 6),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,Z2043,Z2882,Z5196⟩,⟨⟨(R (R Z1067 u17 17) u29 29),(R (R (R Z7767 u64 64) u92 92) u128 128),(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,(R u43 Z2243 43),(R u109 (R u93 Z3150 93) 109),(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨Z181,(R (R Z5611 u26 26) u90 90),Z181,Z181⟩,(R u93 Z1503 93),(R u113 Z2552 113),Z3653⟩,⟨⟨(R u107 Z551 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1841,(R u38 Z2754 38),Z4925⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,(R u38 (R u8 Z2064 8) 38),Z2973,(R (R Z5233 u23 23) u87 87)⟩,⟨Z1133,(R u107 Z2275 107),(R Z3234 u64 64),(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5642 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1579,(R u113 Z2605 113),Z3716⟩,⟨⟨Z613,(R (R (R Z6855 u30 30) u64 64) u128 128),Z613,Z613⟩,Z1885,Z2815,(R (R Z4975 u23 23) u87 87)⟩,⟨⟨Z996,(R (R Z7433 u64 64) u128 128),Z996,Z996⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3031 107),Z5257⟩,⟨Z1219,(R u109 Z2325 109),Z3384,(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5555 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1383,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3465⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z5768,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,(R (R Z1650 u16 16) u64 64),Z2670,Z3829⟩,⟨⟨(R Z748 u16 16),(R (R (R Z6970 u6 6) u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2020,(R Z2862 u64 64),Z5024⟩,⟨⟨Z1027,(R (R (R Z7651 u64 64) u92 92) u128 128),Z1027,Z1027⟩,(R u43 Z2225 43),(R (R Z3103 u92 92) u128 128),Z5306⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5585 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1422,(R u113 Z2515 113),Z3547⟩,⟨⟨(R Z507 u78 78),(R Z5996 u30 30),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1780 u97 97) u102 102),(R u113 Z2713 113),Z3877⟩,⟨⟨(R Z828 u72 72),(R Z7131 u92 92),(R Z828 u72 72),(R Z828 u72 72)⟩,Z2048,(R Z2890 u128 128),Z5207⟩,⟨⟨Z1095,(R (R (R Z7786 u30 30) u64 64) u128 128),Z1095,Z1095⟩,(R u43 Z2247 43),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5619 u26 26) u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u93 Z1514 93),(R u113 Z2556 113),Z3672⟩,⟨⟨Z565,(R (R Z6721 u6 6) u92 92),Z565,Z565⟩,Z1862,Z2773,Z4933⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u8 Z2068 8),Z2986,(R (R Z5238 u26 26) u90 90)⟩,⟨Z1142,(R u45 Z2309 45),Z3250,(R (R Z5427 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5648 u26 26) u90 90),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u93 Z1599 93),(R u113 Z2617 113),Z3760⟩,⟨⟨(R Z617 u92 92),(R Z6915 u6 6),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1889,Z2821,(R (R Z4979 u26 26) u90 90)⟩,⟨⟨Z1000,(R Z7457 u30 30),Z1000,Z1000⟩,(R Z2176 u46 46),(R u107 Z3041 107),Z5273⟩,⟨Z1238,(R u109 Z2356 109),Z3397,(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18121 ok18121)
