import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s36889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 104465013489676) (lf 57349)) (node (lf 7583703087) (lf 131954482479200) (lf 140753863868476) (lf 7583703087)) (node (lf 1744981) (lf 6442975278) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 116009482878988) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 900812293645844612) (lf 13086474264) (lf 882783596854083598) (lf 900812293645844612)) (node (lf 66524279136297) (lf 1080966172666970136) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728715) (lf 8855355989767643299894) (lf 1728715) (lf 1728715)) (node (lf 8523800679) (lf 950360687853895722) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1144021519011135528) (lf 8781713118765142343716) (lf 1269787)) (node (lf 112713432342661) (lf 837769590141796382) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 9372026955618059157562) (lf 7449944167) (lf 7449944167)) (node (lf 1153060609606975724) (lf 1062965523690389572) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 57728185999369) (lf 112163272884288) (lf 1044931877553012784) (lf 57728185999369)) (node (lf 59928820162629) (lf 8855256902879259574312) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 9372026963314640552008) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408153) (lf 7674674271766769500168) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1071953475719790604) (lf 1089541)) (node (lf 11289920815357025861650) (lf 102258473943064) (lf 8781695128555888640080) (lf 11289920815357025861650)) (node (lf 974931) (lf 1080976068271767598) (lf 974931) (lf 974931)) (node (lf 141303419347121) (lf 122608700391436) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 43432789794823) (lf 112161125400600) (lf 8707655917696434176020) (lf 43432789794823)) (node (lf 11585104749883086422042) (lf 109957605818392) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778271) (lf 1135007169977778230) (lf 778271) (lf 778271)) (node (lf 66528306077785) (lf 122608298623024) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 352291) (lf 138551552344110) (lf 8707800042780114944038) (lf 352291)) (node (lf 15503794375) (lf 1135009369000722462) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 1117004865827602496) (lf 66527500755017) (lf 66527500755017)) (node (lf 9445881521099733975230) (lf 792708304429219848) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8560118005452542083208) (lf 136352529055808) (lf 1153035865627951152) (lf 8560118005452542083208)) (node (lf 129756332400836) (lf 92365419708456) (lf 129756332400836) (lf 129756332400836)) (node (lf 139104127590605) (lf 9150666036628746534988) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260711) (lf 8707745983091911983112) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3457393) (lf 129749620326412) (lf 1105927)) (node (lf 16443023509) (lf 1080956277062172696) (lf 16443023509) (lf 16443023509)) (node (lf 1826967) (lf 1117024657037197358) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 122605076447246) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 138546786885656) (lf 8560054952304818077732) (lf 3422724115)) (node (lf 140200551866551) (lf 1135020364117164056) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876131) (lf 1144016568389730362) (lf 1876131) (lf 1876131)) (node (lf 9445854497302812360888) (lf 122607492366386) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88859811084653856798556166) (lf 1135014320695902262) (lf 855785095679115306) (lf 88859811084653856798556166)) (node (lf 99135164195684672269221896) (lf 927853678659469342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 138546787385408) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 7231862342004387381256) (lf 3219847) (lf 3219847))) (node (node (lf 4093992997) (lf 1080973869248479299) (lf 140750240546872) (lf 4093992997)) (node (lf 8781650092016033906830) (lf 9298086847040151207976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324271) (lf 1135023662652194900) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506487) (lf 1044913185854963724) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 1099008059235991564) (lf 22541666164743)) (node (lf 101717107957927) (lf 100059853537304) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 954863182198341686) (lf 14564368585) (lf 14564368585)) (node (lf 16980549875) (lf 1044951123033391140) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 10939531294) (lf 104464610983972) (lf 1237015)) (node (lf 614467) (lf 1144052852273938456) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 927843784262795322) (lf 7852630117) (lf 7852630117)) (node (lf 17114816755) (lf 127557509644348) (lf 17114816755) (lf 17114816755))) (node (node (lf 57727112241189) (lf 1080966172666970147) (lf 1153029268155433002) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 1135039055815114782) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 927851480844189768) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293449) (lf 855777396815904776) (lf 3293449) (lf 3293449))) (node (node (lf 11068532865974057386020) (lf 1117004870861127756) (lf 1044942872669356092) (lf 11068532865974057386020)) (node (lf 132505178595533) (lf 1080963973643681838) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262788374734) (lf 116007603634184) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3260741) (lf 936838887815544844) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1062942977795899404) (lf 1106053)) (node (lf 4362477609) (lf 138546787385411) (lf 1044949475510779984) (lf 4362477609)) (node (lf 102762974726248130400632852) (lf 139646432968750) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 116009885581324) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2885804043) (lf 13086605336) (lf 8707908115977032499214) (lf 2885804043)) (node (lf 66524816023577) (lf 109955995140120) (lf 66524816023577) (lf 66524816023577)) (node (lf 1663131) (lf 7822347328837284118582) (lf 1663131) (lf 1663131)) (node (lf 16712130803) (lf 950367284923760682) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269907) (lf 107214866432046) (lf 6789194543922755797030) (lf 1269907)) (node (lf 117111747289221) (lf 100062001020958) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 918844280247222336) (lf 7449927719) (lf 7449927719)) (node (lf 140754468897004) (lf 1062977069569114216) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 92919941079177) (lf 116559171977280) (lf 140749300006960) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 837761893963087912) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 7822347340931912024140) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522841) (lf 882780298319200264) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 101159096745996) (lf 4630585349)) (node (lf 16308986035) (lf 116553869934616) (lf 8781713156148537688168) (lf 16308986035)) (node (lf 974871) (lf 1080977167783411758) (lf 974871) (lf 974871)) (node (lf 132506789224625) (lf 127558314950668) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13892706439) (lf 113262784528408) (lf 1062930883168141332) (lf 13892706439)) (node (lf 102816351084699) (lf 1144024264971190296) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 9372026953419035902006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466033208) (lf 1004417077924724784) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1400995) (lf 100059853537315) (lf 1153051258119880742) (lf 1400995)) (node (lf 15503777927) (lf 116553870213150) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 113256140750912) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304359002361) (lf 936823494652559368) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3959808043) (lf 138551552344128) (lf 8781713125362212110384) (lf 3959808043)) (node (lf 61028197556239) (lf 1144006672785080360) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399416012) (lf 8855392031758801862734) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3195179) (lf 8781587002582412951560) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 129755123646476) (lf 2617368583)) (node (lf 134152365310100) (lf 102258474074136) (lf 134152365310100) (lf 134152365310100)) (node (lf 9076798002143725928598) (lf 837769590544482358) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 950352989795991572) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46730922074131) (lf 139651063988248) (lf 6567833613938326896676) (lf 46730922074131)) (node (lf 17047216314) (lf 1117009263874179096) (lf 17047216314) (lf 17047216314)) (node (lf 1892515) (lf 8855337977568157040698) (lf 1892515) (lf 1892515)) (node (lf 9445854496202495295672) (lf 116011228921912) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 127005875314855) (lf 102259078201402) (lf 882798990016872490) (lf 127005875314855)) (node (lf 110514274869385) (lf 1135019264605519902) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 1144046255204073536) (lf 132506789388489) (lf 132506789388489)) (node (lf 3285391) (lf 1153011673687425032) (lf 3285391) (lf 3285391))) (node (node (lf 7315365931) (lf 1135017068199903304) (lf 8781532985775163473976) (lf 7315365931)) (node (lf 62127843434573) (lf 1080956277062631464) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 9298276022413756923988) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195197) (lf 765693303332175884) (lf 3195197) (lf 3195197)))) (node (node (node (lf 9740061028098481635332) (lf 3416479) (lf 738668408241160206) (lf 9740061028098481635332)) (node (lf 105015642841255) (lf 954863182198259736) (lf 105015642841255) (lf 105015642841255)) (node (lf 761939) (lf 1135007169977516086) (lf 761939) (lf 761939)) (node (lf 16712114405) (lf 140751649669156) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080563207) (lf 136352529055774) (lf 1062939679261163556) (lf 2080563207)) (node (lf 1613893) (lf 92363272028190) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 9371873833230728282170) (lf 6778560549) (lf 6778560549)) (node (lf 16846250171) (lf 130856044576828) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338833174537) (lf 1116999922454822970) (lf 8707908131370195288106) (lf 31338833174537)) (node (lf 5302231115) (lf 92363272077352) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 9371873840927309676616) (lf 7449976939) (lf 7449976939)) (node (lf 3244301) (lf 8707628889501600137224) (lf 3244301) (lf 3244301))) (node (node (lf 26941189349391) (lf 113262784675918) (lf 140750642249788) (lf 26941189349391)) (node (lf 16174948559) (lf 102258876825646) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 1004393985495842824) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424585) (lf 140748494503948) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 801737494051029004) (lf 1138823)) (node (lf 16174686377) (lf 1117024657037197379) (lf 8560226106682844512324) (lf 16174686377)) (node (lf 134704470204565) (lf 109957605818414) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 116010422517772) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624500363) (lf 102265520603160) (lf 6494019607249497178132) (lf 13624500363)) (node (lf 136901614297257) (lf 6442975256) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 9371873831031705026614) (lf 6510321741) (lf 6510321741)) (node (lf 17114783987) (lf 1098994318964588586) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269909) (lf 109964249595950) (lf 1153018272770555942) (lf 1269909)) (node (lf 8412670170696942895236) (lf 1144014369366392862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1080973869248479296) (lf 15638257863) (lf 15638257863)) (node (lf 1720444884563640414) (lf 1071986467847127148) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101716705222821) (lf 6442999872) (lf 140750240481328) (lf 101716705222821)) (node (lf 114912724082885) (lf 8855274917277769089064) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 8855392030659290234956) (lf 8389501005) (lf 8389501005)) (node (lf 3473695) (lf 1071931485487333384) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 1044936275599491084) (lf 4630683653)) (node (lf 12416606357) (lf 92362064068632) (lf 12416606357) (lf 12416606357)) (node (lf 1777863) (lf 1080980466318344238) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 134154579509260) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1450127) (lf 116561319460888) (lf 747687702123823140) (lf 1450127)) (node (lf 1126004372998078618) (lf 1080976068271767576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 900822184887844922) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 1062972119417978928) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10773348921001831055364) (lf 900819991971561526) (lf 855780697632538666) (lf 10773348921001831055364)) (node (lf 57729796874311) (lf 918844280247222302) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820840) (lf 1144027563506122816) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 1157564759124410608) (lf 6272532570977943535624) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 128655344099490) (lf 927851485340483656) (lf 140749434224690) (lf 128655344099490)) (node (lf 100949364644900102929465358) (lf 9150485872852442087464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929871) (lf 1080977167783559246) (lf 62129856929871) (lf 62129856929871)) (node (lf 3162419) (lf 1153051256106614792) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 140750642249740) (lf 13355786375)) (node (lf 31339772698647) (lf 113254932529176) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 837769592691966006) (lf 8120901717) (lf 8120901717)) (node (lf 68727329300565) (lf 1004399484933111844) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1243039678052057092) (lf 107214597963806) (lf 7674638258362913259556) (lf 1243039678052057092)) (node (lf 1441187618913452080) (lf 136347495694360) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990851) (lf 7600977394952135344186) (lf 1990851) (lf 1990851)) (node (lf 8523833459) (lf 1071979319209607224) (lf 8523833459) (lf 8523833459))) (node (node (lf 1035927981128999074) (lf 918836589504331834) (lf 1071950177185005610) (lf 1035927981128999074)) (node (lf 119310502109321) (lf 116554675683358) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 7600977402648716738632) (lf 128108474212521) (lf 128108474212521)) (node (lf 3350935) (lf 747672308961034248) (lf 3350935) (lf 3350935))) (node (node (lf 7315267621) (lf 1144024269602144328) (lf 1153035866164822072) (lf 7315267621)) (node (lf 53331750395977) (lf 9298275998224501112872) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 1135039055815114848) (lf 140203907735783) (lf 140203907735783)) (node (lf 3440961) (lf 1062930883167813644) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152083657170950) (lf 3383707) (lf 7674593210272011567118) (lf 9740205152083657170950)) (node (lf 9076653869361651925142) (lf 1135007169977434136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679963) (lf 7822320307239519846454) (lf 679963) (lf 679963)) (node (lf 16980549845) (lf 1004399485067329574) (lf 16980549845) (lf 16980549845))) (node (node (lf 100065692762246) (lf 819747494782369827) (lf 140750240383012) (lf 100065692762246)) (node (lf 46734143692805) (lf 1080956277062172702) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 9298113878533520130106) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050675347516) (lf 17180549180) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 26940786647049) (lf 1144016568389681187) (lf 801737494722134064) (lf 26940786647049)) (node (lf 15772262603) (lf 1080956277062221864) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 9298113886230101524552) (lf 16846266603) (lf 16846266603)) (node (lf 3244303) (lf 855780695350837256) (lf 3244303) (lf 3244303))) (node (node (lf 61026184060943) (lf 116561319559252) (lf 140751447654460) (lf 61026184060943)) (node (lf 16174948553) (lf 954865381221548078) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 116007604027400) (lf 62129856913457) (lf 62129856913457)) (node (lf 3457357) (lf 91263491948556) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 882802288551657484) (lf 1335435)) (node (lf 63225878470707) (lf 1144046259834699888) (lf 1153049061109858372) (lf 63225878470707)) (node (lf 1098995421161226388) (lf 1144024264971190318) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347177) (lf 14965768204) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 13086752792) (lf 1153014973027663892) (lf 1171471)) (node (lf 33539064487979) (lf 139646432968728) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369933) (lf 9298113876334496874550) (lf 8389369933) (lf 8389369933)) (node (lf 16577781943) (lf 950360688256548912) (lf 16577781943) (lf 16577781943))) (node (node (lf 1288081172555055118) (lf 13087014958) (lf 1062940778772791334) (lf 1288081172555055118)) (node (lf 4899528711) (lf 954865381221548062) (lf 4899528711) (lf 4899528711)) (node (lf 16577781927) (lf 927853678659469376) (lf 16577781927) (lf 16577781927)) (node (lf 141304358887615) (lf 140753462091886) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128105521160357) (lf 131948912074816) (lf 1153029268558086192) (lf 128105521160357)) (node (lf 1062963875027697860) (lf 900812289283194920) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127639757) (lf 1080976068271931468) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309861) (lf 1044939576282251272) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 12751175692) (lf 11074183301)) (node (lf 16443138197) (lf 900812289282998296) (lf 16443138197) (lf 16443138197)) (node (lf 2023635) (lf 131948912312366) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 950356287928270862) (lf 1990771) (lf 1990771))) (node (node (lf 1712265) (lf 13087014936) (lf 6789167521225479897124) (lf 1712265)) (node (lf 68723839311931) (lf 954876376337989656) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 102261024358458) (lf 1892581) (lf 1892581)) (node (lf 136905641238713) (lf 1099000916437008432) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368103) (lf 954870335600754742) (lf 8707655929791062081578) (lf 1368103)) (node (lf 57730333745221) (lf 1080973869248479262) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205353373736) (lf 1135023662652096576) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304157634800) (lf 6125057697579801018376) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 3288686629) (lf 954873085252239432) (lf 1062950674377441336) (lf 3288686629)) (node (lf 8781650092566125297862) (lf 8855355982071061905448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 9372062995410194464846) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309875) (lf 765690004797243404) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 1062977062656868364) (lf 11208417415)) (node (lf 11437512781245968695318) (lf 136347495284760) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510288921) (lf 9371783759039157452854) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250566740) (lf 116011228758052) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1220741) (lf 109964249595934) (lf 828752495416639524) (lf 1220741)) (node (lf 1441187618913452080) (lf 1135039055815114776) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 9150503897146556252218) (lf 7315726437) (lf 7315726437)) (node (lf 17114833147) (lf 116011630624828) (lf 17114833147) (lf 17114833147))) (node (node (lf 1384489) (lf 102261024309283) (lf 1062953977073467434) (lf 1384489)) (node (lf 128107132035209) (lf 136347495694366) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 9150503904843137646664) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178761) (lf 1153012773199069192) (lf 3178761) (lf 3178761))) (node (node (lf 4093943821) (lf 112156629106723) (lf 129755123646524) (lf 4093943821)) (node (lf 12396716465226540220488) (lf 900819985864507438) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203773452495) (lf 1144052852273938528) (lf 140203773452495) (lf 140203773452495)) (node (lf 3547567) (lf 828752495148040204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111943) (lf 3506559) (lf 792711603769704462) (lf 110512261111943)) (node (lf 35737953558569) (lf 918836583665713176) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 9298059833138968330294) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817079) (lf 1062965521677123622) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573011789929414664) (lf 900812289282998307) (lf 8560226089090658467876) (lf 10330573011789929414664)) (node (lf 97926681115941660810297348) (lf 109955994992670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1135009369001033786) (lf 16443547845) (lf 16443547845)) (node (lf 141304224768245) (lf 129757338910828) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 57727112224777) (lf 109962102112320) (lf 8707691961886615994416) (lf 57727112224777)) (node (lf 15772246155) (lf 7527091329569755938856) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1135017065582428232) (lf 16040943819) (lf 16040943819)) (node (lf 3195157) (lf 8707655911099364409352) (lf 3195157) (lf 3195157))) (node (node (lf 61026049777679) (lf 1135023667417153620) (lf 1071986461069115452) (lf 61026049777679)) (node (lf 1745107) (lf 109955995140142) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 936823495659749384) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490127) (lf 792726996127137804) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 882798990016725004) (lf 155655)) (node (lf 35737416622121) (lf 136352529055840) (lf 936856487383924804) (lf 35737416622121)) (node (lf 64327135043605) (lf 131948912050222) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 122606552645644) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1138699) (lf 92369915805720) (lf 1062927584633257998) (lf 1138699)) (node (lf 66524279136281) (lf 1116994970222805016) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056403) (lf 9150503894947532996662) (lf 2056403) (lf 2056403)) (node (lf 8523800631) (lf 116009885728810) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595987) (lf 100059182383139) (lf 1153051257985663012) (lf 2080595987)) (node (lf 117111478853765) (lf 100059853537310) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 9298276008120105762874) (lf 7047274567) (lf 7047274567)) (node (lf 140754468946164) (lf 1062965524495695952) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 89462576903014139050622984) (lf 113254932676643) (lf 1062946276330930224) (lf 89462576903014139050622984)) (node (lf 44535388872717) (lf 9150404808059149271080) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 9298276015816687157320) (lf 1941613) (lf 1941613)) (node (lf 3424537) (lf 8560117987306438590472) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3195235) (lf 1098975073886666764) (lf 872488965)) (node (lf 12550856883) (lf 4295213080) (lf 8781713142954398154832) (lf 12550856883)) (node (lf 778263) (lf 1135019264605519918) (lf 778263) (lf 778263)) (node (lf 132507057660081) (lf 116012436029452) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 43433863667727) (lf 112155286855704) (lf 104463537242132) (lf 43433863667727)) (node (lf 105015911276715) (lf 1080973869248479256) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 1144014369366736950) (lf 1827023) (lf 1827023)) (node (lf 66528306077753) (lf 950367285326413872) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 139651063988270) (lf 8707908129171172032550) (lf 417827)) (node (lf 13490512007) (lf 1144016568389681182) (lf 13490512007) (lf 13490512007)) (node (lf 57731273269289) (lf 1135019264605519936) (lf 57731273269289) (lf 57731273269289)) (node (lf 9445881521099197104318) (lf 828737101985054728) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8560118009301034123400) (lf 138546787123235) (lf 8707908134668730171440) (lf 8560118009301034123400)) (node (lf 1695823) (lf 1080956277062369320) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 9298239989218691383372) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309863) (lf 8781532959386884407304) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 130849266171916) (lf 1006706695)) (node (lf 101167016476820) (lf 1116985074618007576) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023623) (lf 1135039055815114798) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 122608298344462) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 138549404860440) (lf 8707628904894762926116) (lf 10134659219)) (node (lf 12819316918) (lf 1144027563506122776) (lf 12819316918) (lf 12819316918)) (node (lf 1925351) (lf 7600959380553625829434) (lf 1925351) (lf 1925351)) (node (lf 9445854497302812229816) (lf 1062965522482430002) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88859811120682653817520134) (lf 1144021519950659638) (lf 8560118005998136262698) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 954875276826345502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915945) (lf 139646433230912) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227907) (lf 7674584199774221926408) (lf 3227907) (lf 3227907))) (node (node (lf 2885984269) (lf 1080973874818842696) (lf 7674728341350577111096) (lf 2885984269)) (node (lf 1712209) (lf 8855392010868080934952) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 9150666041026793046100) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359035) (lf 1062927584632881164) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 140753326931980) (lf 22541666164741)) (node (lf 105015777091751) (lf 900819985864507416) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 100062001102902) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028069) (lf 1044957720103157796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2080579607) (lf 13087014942) (lf 882795691481989156) (lf 2080579607)) (node (lf 1614019) (lf 92362064068638) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8855364999165921312826) (lf 7315693637) (lf 7315693637)) (node (lf 17114816747) (lf 127558314950716) (lf 17114816747) (lf 17114816747))) (node (node (lf 31339370061863) (lf 1080966172667043898) (lf 8560226092389193351210) (lf 31339370061863)) (node (lf 8560262142083443769480) (lf 1144046255204073502) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579047833768) (lf 8855365006862502707272) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326217) (lf 7231889363602151653384) (lf 3326217) (lf 3326217))) (node (node (lf 11068532865974057385996) (lf 1135019269370642508) (lf 1062957271447273532) (lf 11068532865974057385996)) (node (lf 14027448525) (lf 1116992771199516718) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788341966) (lf 122604673400840) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3293509) (lf 1044925280483049484) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1071950177184858124) (lf 1138821)) (node (lf 7583703081) (lf 138551552344160) (lf 1062963874020294736) (lf 7583703081)) (node (lf 134704738771141) (lf 918844280247222318) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 122606955347980) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403045515) (lf 100066497314840) (lf 8781713106670514438158) (lf 10403045515)) (node (lf 66524279021593) (lf 112155286831128) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056347) (lf 8855364996966898057270) (lf 2056347) (lf 2056347)) (node (lf 17114800375) (lf 1004417077522071594) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269899) (lf 13086752814) (lf 792724797909237798) (lf 1269899)) (node (lf 8412670172896167502018) (lf 1080963973643681822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 927851479636181056) (lf 6912794663) (lf 6912794663)) (node (lf 2089087) (lf 1062977070374420584) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402149) (lf 116561319460928) (lf 882809992380973104) (lf 128104447402149)) (node (lf 100344827885064449117683724) (lf 7527109343968265453608) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389533805) (lf 927853679867445324) (lf 8389533805) (lf 8389533805)) (node (lf 3359007) (lf 936823494652952584) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 104465953128460) (lf 1409392645)) (node (lf 133603213631667) (lf 6442696728) (lf 1153051262549065832) (lf 133603213631667)) (node (lf 103367511432038938879508502) (lf 1117005965339246638) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419117745) (lf 129756532932620) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113259295359110) (lf 116553869975576) (lf 140747420958740) (lf 113259295359110)) (node (lf 138001260109995) (lf 927853678659469336) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457348696) (lf 9298276005921082507318) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543862660726840) (lf 1044951123838697520) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1466531) (lf 100066497396790) (lf 6567833617236861780010) (lf 1466531)) (node (lf 1646665) (lf 6442975262) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 1080977167783411776) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304359002353) (lf 1044909887320064008) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 90068884532267569981440010) (lf 139648916504640) (lf 9003074054247129382960) (lf 90068884532267569981440010)) (node (lf 61028197523471) (lf 7527172394363048755240) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598604) (lf 9150539936938691559502) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3309867) (lf 9002947931467330224136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3228021) (lf 936856480001851404) (lf 4765048839)) (node (lf 134152767963284) (lf 4295344152) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777753) (lf 7379535399074901999670) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 1004393987374891044) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46730922074117) (lf 107213658325022) (lf 6789194542823244169252) (lf 46730922074117)) (node (lf 17047216310) (lf 1135023662652096536) (lf 17047216310) (lf 17047216310)) (node (lf 1990891) (lf 9150485882748046737466) (lf 1990891) (lf 1990891)) (node (lf 2056315) (lf 122608298688568) (lf 2056315) (lf 2056315))) (node (node (lf 127004935774343) (lf 107214866481210) (lf 936842186350624810) (lf 127004935774343)) (node (lf 128107132035269) (lf 954876376337989662) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 1135043453861691456) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293443) (lf 6272640657369000624136) (lf 3293443) (lf 3293443))) (node (node (lf 7315218445) (lf 1135017070347386952) (lf 1153029269094957112) (lf 7315218445)) (node (lf 53331750412361) (lf 1116985074618466344) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361574202983892762670) (lf 9372062998708729348180) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3350935) (lf 792714901499052044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3506557) (lf 8707601871202370748430) (lf 9740205143286557491204)) (node (lf 105015642742935) (lf 100062001020952) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1144014369366474806) (lf 761931) (lf 761931)) (node (lf 16712114389) (lf 140752454975524) (lf 16712114389) (lf 16712114389))) (node (node (lf 3691241495) (lf 138549404860446) (lf 1071946878650122276) (lf 3691241495)) (node (lf 46734412161093) (lf 900812289282998302) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 954865382027067450) (lf 15906709733) (lf 15906709733)) (node (lf 2072701) (lf 130856849883196) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999399) (lf 1135009369000722467) (lf 1153049059365027882) (lf 57728185999399)) (node (lf 7181279307) (lf 900812289283047464) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 954873078608461896) (lf 7449960491) (lf 7449960491)) (node (lf 3293453) (lf 1153014972222357512) (lf 3293453) (lf 3293453))) (node (node (lf 61026184060971) (lf 1117005970372755534) (lf 1044949469739221052) (lf 61026184060971)) (node (lf 132505178579145) (lf 900822184887795758) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 950352988990685192) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539273) (lf 792724797103849484) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 828759092217905164) (lf 1335431)) (node (lf 16107577512) (lf 1117024662070427760) (lf 8707800059272789360708) (lf 16107577512)) (node (lf 1098997070630109380) (lf 1080973869248479278) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419363537) (lf 116010825220108) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 909820593553129611) (lf 102259078152216) (lf 765693304540315668) (lf 909820593553129611)) (node (lf 16711622825) (lf 131948912050200) (lf 16711622825) (lf 16711622825)) (node (lf 8389402717) (lf 954863183003811894) (lf 8389402717) (lf 8389402717)) (node (lf 16577880247) (lf 140752455024682) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261716) (lf 112163272884270) (lf 8560118003799113007142) (lf 1261716)) (node (lf 8412670172895966150788) (lf 102258876825630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1117002666804314176) (lf 15638257831) (lf 15638257831)) (node (lf 14093884496544902529118) (lf 1099008065611399276) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 97318121808009) (lf 13087014976) (lf 7674728336952530599984) (lf 97318121808009)) (node (lf 130306155323595) (lf 9150422822457658785832) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630630988) (lf 9150539935839179931724) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490079) (lf 140746615652360) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 1062950674377408524) (lf 10000343173)) (node (lf 16443187379) (lf 819747494782369816) (lf 16443187379) (lf 16443187379)) (node (lf 2023641) (lf 1117009263874179118) (lf 2023641) (lf 2023641)) (node (lf 9445818464107209818288) (lf 17181597708) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1712271) (lf 6442737688) (lf 8560036937906308562980) (lf 1712271)) (node (lf 1126004372998013082) (lf 1117004865827602456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 918836583665762362) (lf 942181) (lf 942181)) (node (lf 141303956300009) (lf 1071972721602969648) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11342749829) (lf 918834390481076278) (lf 7231916403891613597738) (lf 11342749829)) (node (lf 57729259986953) (lf 927851479636181022) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 116554675683392) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304291885304) (lf 639585917903945736) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 128654337392778) (lf 927851487487967304) (lf 8707746006181656166450) (lf 128654337392778)) (node (lf 100949364644900102929432590) (lf 9298059825442386935848) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929839) (lf 1135020364117311566) (lf 62129856929839) (lf 62129856929839)) (node (lf 3195187) (lf 1153055654153191432) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134610055) (lf 3342711) (lf 1044949469739221004) (lf 10134610055)) (node (lf 65424767508519) (lf 116553870065688) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385241) (lf 8855274924974350483510) (lf 5973385241) (lf 5973385241)) (node (lf 13724936103172250681444) (lf 1004403882979688484) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243039678253408260) (lf 107214866432030) (lf 8560081973902582349860) (lf 1243039678253408260)) (node (lf 175926223011896) (lf 138546787385368) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 7822338323837052616762) (lf 1990819) (lf 1990819)) (node (lf 8523833451) (lf 140752455139384) (lf 8523833451) (lf 8523833451))) (node (node (lf 1035920284480454790) (lf 918841538850160698) (lf 1098971775351881770) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 1080980466318344222) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 7822338331533634011208) (lf 136905372803273) (lf 136905372803273)) (node (lf 3449251) (lf 7674593206973476683784) (lf 3449251) (lf 3449251))) (node (node (lf 4094042125) (lf 927853686511222860) (lf 1153051259327840312) (lf 4094042125)) (node (lf 62127843418185) (lf 9372080988917983051816) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 1144046255204073568) (lf 132507192058063) (lf 132507192058063)) (node (lf 3473729) (lf 747687700647411724) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152083657170948) (lf 3408255) (lf 8707610878401625505806) (lf 9740205152083657170948)) (node (lf 9076626847213796245654) (lf 1144014369366392856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 900819987475267638) (lf 1007691) (lf 1007691)) (node (lf 16443547861) (lf 116009617293350) (lf 16443547861) (lf 16443547861))) (node (node (lf 13745439023113) (lf 819747502097350696) (lf 7674728330355460833316) (lf 13745439023113)) (node (lf 55531042086981) (lf 1134999473395925022) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 9371900854828492554298) (lf 16443613413) (lf 16443613413)) (node (lf 14020088513050675216444) (lf 17181597756) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727649128485) (lf 1144016570873266234) (lf 828759092486406192) (lf 57727649128485)) (node (lf 13758980235) (lf 1134999473395974184) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 9371900862525073948744) (lf 15906726091) (lf 15906726091)) (node (lf 3293455) (lf 7231916385199915925512) (lf 3293455) (lf 3293455))) (node (node (lf 25841409253391) (lf 1080980471888609364) (lf 1062977062656868412) (lf 25841409253391)) (node (lf 1080978823360118984) (lf 102261024309294) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856716849) (lf 122604673794056) (lf 62129856716849) (lf 62129856716849)) (node (lf 3359055) (lf 936839987327189004) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 936845484885409804) (lf 1597579)) (node (lf 11289668611578869858322) (lf 1135043458626453624) (lf 1153051260133146692) (lf 11289668611578869858322)) (node (lf 729159) (lf 927853678659469358) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 14161526796) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 25840603750411) (lf 109962102112280) (lf 792714902304587796) (lf 25840603750411)) (node (lf 11584825526706189451290) (lf 918844280247222296) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 794719) (lf 9371900852629469298742) (lf 794719) (lf 794719)) (node (lf 2039929) (lf 1004403883784994864) (lf 2039929) (lf 2039929))) (node (node (lf 1288081172555022350) (lf 131954482479150) (lf 140748628918310) (lf 1288081172555022350)) (node (lf 6912860231) (lf 102261024309278) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 954875276826345536) (lf 15503777959) (lf 15503777959)) (node (lf 140204578824383) (lf 140753864745076) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104447385737) (lf 131954482479168) (lf 8560226095687728234544) (lf 128104447385737)) (node (lf 114362968260804) (lf 918826688061112360) (lf 114362968260804) (lf 114362968260804)) (node (lf 139104396091621) (lf 1117004865827766348) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162407) (lf 1062953974791766024) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 107756703416332) (lf 13221666949)) (node (lf 12416491669) (lf 918826688060915736) (lf 12416491669) (lf 12416491669)) (node (lf 1728663) (lf 136347495694382) (lf 1728663) (lf 1728663)) (node (lf 8255348851) (lf 1004399483456716814) (lf 8255348851) (lf 8255348851))) (node (node (lf 14027202697) (lf 131952334995480) (lf 765702100633337892) (lf 14027202697)) (node (lf 8389107771) (lf 113256140750872) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 1080966172667019322) (lf 1925349) (lf 1925349)) (node (lf 141303956185305) (lf 140751649767472) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 30239724216359) (lf 107214598307894) (lf 9002803834970951778346) (lf 30239724216359)) (node (lf 57729259970569) (lf 1117002666804314142) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 1144030862041055296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 6493992579054663139336) (lf 3162371) (lf 3162371))) (node (node (lf 4094042155) (lf 109962102308936) (lf 140749836877880) (lf 4094042155)) (node (lf 8191291231262545068174) (lf 9150503887250951602216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 9372081009808703979598) (lf 69826572574767) (lf 69826572574767)) (node (lf 3326259) (lf 792711602964119564) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1099005860212703244) (lf 13356032135)) (node (lf 93696104703966975552176150) (lf 138546786975768) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901705) (lf 900819985864589366) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028083) (lf 122608298524708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408773) (lf 112163272884254) (lf 8560118002699601379364) (lf 14295408773)) (node (lf 1597507) (lf 1144046255204073496) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 9298077849736501100602) (lf 7852597349) (lf 7852597349)) (node (lf 16980599027) (lf 122608700391484) (lf 16980599027) (lf 16980599027))) (node (node (lf 26940786663461) (lf 102265520914490) (lf 7674728333653995716650) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 138546787385374) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 9298077857433082495048) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211529) (lf 6494019600652427411464) (lf 3211529) (lf 3211529))) (node (node (lf 7315365925) (lf 112156629106755) (lf 134153170223164) (lf 7315365925)) (node (lf 12396716473473078771788) (lf 927841584031383598) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9372026984762366017742) (lf 9298276037806919712880) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3178821) (lf 90163980304396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342520453) (lf 3539327) (lf 7674638246268285353998) (lf 11342520453)) (node (lf 35737953558553) (lf 927843783054671896) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 9371846809433940754486) (lf 1827019) (lf 1827019)) (node (lf 8121147447) (lf 950356289807319082) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560988180) (lf 900827139132686376) (lf 8707800041680603316260) (lf 10330573028832560988180)) (node (lf 97926681115943859833552900) (lf 116553870065694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 1144016568389992506) (lf 16443547813) (lf 16443547813)) (node (lf 141304224768237) (lf 130856850538606) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 31339370061833) (lf 109955995164736) (lf 104465416290352) (lf 31339370061833)) (node (lf 8634004080183119200394) (lf 7600878305864728363048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 1144024264971386952) (lf 16040943787) (lf 16040943787)) (node (lf 3277077) (lf 1153018270757289992) (lf 3277077) (lf 3277077))) (node (node (lf 1450033) (lf 1144030864524427348) (lf 1099008059235991612) (lf 1450033)) (node (lf 1728707) (lf 112155286831150) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 1004417075240370184) (lf 62129454063665) (lf 62129454063665)) (node (lf 3211601) (lf 801734195516096524) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155659) (lf 3473749) (lf 936842186350477324) (lf 155659)) (node (lf 62125695688745) (lf 138546787385379) (lf 1044942878441013316) (lf 62125695688745)) (node (lf 102762974726248130400632900) (lf 136347495432238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 116009617113100) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1006739467) (lf 107213658325016) (lf 1071934784022216718) (lf 1006739467)) (node (lf 35737953443865) (lf 1135009369000722456) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 9298077847537477845046) (lf 1728667) (lf 1728667)) (node (lf 7986798647) (lf 122606955495466) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595979) (lf 107214597963822) (lf 765703200144965670) (lf 2080595979)) (node (lf 125907571875973) (lf 900819985864507422) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 9372062984415078187066) (lf 7047274535) (lf 7047274535)) (node (lf 140754468946156) (lf 1062972121565462608) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 97318121824421) (lf 113254932701248) (lf 1071953475719888944) (lf 97318121824421)) (node (lf 59928820162573) (lf 9297978760649094119464) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930661) (lf 9372062992111659581512) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473689) (lf 8707691939896383438856) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 140749299908620) (lf 1409359877)) (node (lf 12282388627) (lf 109955994861592) (lf 1153051260938453072) (lf 12282388627)) (node (lf 974919) (lf 954876376337989678) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 122609505796108) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9961593105863866925062) (lf 112163272884248) (lf 882786895388966932) (lf 9961593105863866925062)) (node (lf 105015911211163) (lf 1117002666804314136) (lf 105015911211163) (lf 105015911211163)) (node (lf 2089183) (lf 9150666024534118629430) (lf 2089183) (lf 2089183)) (node (lf 13872496543863466164312) (lf 1004410480854859824) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351843) (lf 837769597188259894) (lf 1153049059096592422) (lf 1351843)) (node (lf 15503843527) (lf 109955995140126) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 1144026463994478656) (lf 66528037642341) (lf 66528037642341)) (node (lf 9445881518900173848766) (lf 74770817318920) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8560118009301034107016) (lf 138549404860480) (lf 8781695110963702595632) (lf 8560118009301034107016)) (node (lf 61028331806735) (lf 1116985074618204200) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416036) (lf 9298276018015710412876) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326247) (lf 8560226073697495678984) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 134148203708428) (lf 2617319431)) (node (lf 134152768077988) (lf 1134999473395925016) (lf 134152768077988) (lf 134152768077988)) (node (lf 1630359) (lf 1144050653250650158) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 1062965520066510862) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 138551552344088) (lf 8781415881189735350308) (lf 7748434236364146507923)) (node (lf 139650796044470) (lf 116554675683352) (lf 139650796044470) (lf 139650796044470)) (node (lf 1990887) (lf 7822320309438543102010) (lf 1990887) (lf 1990887)) (node (lf 9187586568371679461560) (lf 116010825252920) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88859811120685952352403462) (lf 102258876825635) (lf 8707691958588081111082) (lf 88859811120685952352403462)) (node (lf 99135754527527676485861384) (lf 112156629106718) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 1117024657037197376) (lf 128108608430249) (lf 128108608430249)) (node (lf 3252619) (lf 8560027915313891016712) (lf 3252619) (lf 3252619))) (node (node (lf 7315218469) (lf 1117002669690388552) (lf 8560172056890246201400) (lf 7315218469)) (node (lf 44535523156041) (lf 9150539916047970631720) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291503) (lf 9298239993616737894484) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391803) (lf 1071934784021839884) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852209157) (lf 3375485) (lf 140753863868428) (lf 40133852209157)) (node (lf 101717107859607) (lf 918834384642424856) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1080963973643763766) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028053) (lf 1062965521542905892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3691192343) (lf 131952334995486) (lf 936838887815741476) (lf 3691192343)) (node (lf 1630403) (lf 819747494782369822) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 9150512904345811009594) (lf 7852564549) (lf 7852564549)) (node (lf 17114816699) (lf 129756532932668) (lf 17114816699) (lf 17114816699))) (node (node (lf 26940786663433) (lf 1080971125435793466) (lf 8707800044979138199594) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 1144052852273938462) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052578913616040) (lf 9150512912042392404040) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178765) (lf 7674611221371986198536) (lf 3178765) (lf 3178765))) (node (node (lf 11068532865974057336844) (lf 1144026468625399884) (lf 1071964470836232252) (lf 11068532865974057336844)) (node (lf 132505178595529) (lf 1135007169977434158) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 950349690455752712) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3342661) (lf 1062939679260966924) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1098971775351734284) (lf 1204357)) (node (lf 7583834161) (lf 139651063988320) (lf 140751448555600) (lf 7583834161)) (node (lf 119311307415701) (lf 927851479636181038) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 116010288283660) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11476787339) (lf 107214597963800) (lf 6272631656766815633428) (lf 11476787339)) (node (lf 12416639145) (lf 113254932676632) (lf 12416639145) (lf 12416639145)) (node (lf 1126021966727823514) (lf 9150512902146787754038) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16712130791) (lf 1044951123436044330) (lf 16712130791) (lf 16712130791))) (node (node (lf 1532059) (lf 109955994992675) (lf 8560081975002093977638) (lf 1532059)) (node (lf 7822338331541218279556) (lf 1116992771199516702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 954873077803057216) (lf 16040927463) (lf 16040927463)) (node (lf 1720444884832141406) (lf 1099005866588143720) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 97318121824393) (lf 6442975267) (lf 1062953977476120624) (lf 97318121824393)) (node (lf 100344827939109294114947084) (lf 7822257249148155150376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 8855365009061525962828) (lf 7584194637) (lf 7584194637)) (node (lf 3408159) (lf 1044909887320457224) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 882806686598234124) (lf 2483134469)) (node (lf 8929061901273685835922) (lf 131948911771672) (lf 1153055660595642472) (lf 8929061901273685835922)) (node (lf 1777875) (lf 1135020364117164078) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014928) (lf 129757338238988) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1171593) (lf 116559171977240) (lf 6494001601647080685604) (lf 1171593)) (node (lf 855786745484361882) (lf 954875276826345496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457348688) (lf 9372062982216054931510) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 13872496542763149099064) (lf 1044957720908464176) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351717) (lf 100060054945846) (lf 6789194546121779052586) (lf 1351717)) (node (lf 57729259987013) (lf 131948912050206) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1117005965339246656) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304358969585) (lf 1062924286097981448) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 129205167022219) (lf 139651063988288) (lf 1153051258790969392) (lf 129205167022219)) (node (lf 100949364644900102929465414) (lf 7600959370658021179432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399366860) (lf 9298113889528636407886) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391789) (lf 1153035862943596552) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 1044942872669356044) (lf 10134560903)) (node (lf 1499191) (lf 109955994992664) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 7527109351664846848054) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 950352990869733412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243006692703223812) (lf 13086605342) (lf 792723698397610020) (lf 1243006692703223812)) (node (lf 35738222010417) (lf 1144030862041055256) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 9298059835337991585850) (lf 1925315) (lf 1925315)) (node (lf 8523849851) (lf 1044957721445335096) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875298439) (lf 900822190994817082) (lf 1044928579018129450) (lf 127005875298439)) (node (lf 114912455598217) (lf 113256140750878) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 1144050653250650176) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 6494001586253917896712) (lf 3318163) (lf 3318163))) (node (node (lf 4094042149) (lf 1144024264971190307) (lf 8560226100085774745656) (lf 4094042149)) (node (lf 62127843434569) (lf 1134999473396383784) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 9372081013107238862932) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375425) (lf 81367887151116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 1153011674090078222) (lf 9740205152082650513412)) (node (lf 7010591510958326464662) (lf 1080963973643681816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 7527172402059630149686) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 950352991003951142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 138551552344094) (lf 140748494700580) (lf 12282159251)) (node (lf 55530505183301) (lf 954855485616750622) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443580645) (lf 8855392020763685584954) (lf 16443580645) (lf 16443580645)) (node (lf 68727329366077) (lf 134154579509308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112241161) (lf 1135009371618508858) (lf 1153051258388316202) (lf 57727112241161)) (node (lf 5167996939) (lf 927833887449923624) (lf 5167996939) (lf 5167996939)) (node (lf 109412288176133265261412394) (lf 8855392028460266979400) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162383) (lf 6789194527430081380360) (lf 3162383) (lf 3162383))) (node (node (lf 26941189316623) (lf 1135020368882270286) (lf 1062963868517138492) (lf 26941189316623)) (node (lf 14027432137) (lf 918836583665713198) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946225) (lf 950356287525617672) (lf 62129856946225) (lf 62129856946225)) (node (lf 3375437) (lf 801731996492808204) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 96761050169356) (lf 1597575)) (node (lf 1466419) (lf 1135039060579942512) (lf 1153035866970128452) (lf 1466419)) (node (lf 972894631594852500) (lf 1117002666804314158) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363505) (lf 122607894986764) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5167489035) (lf 107214866432024) (lf 855777397621211156) (lf 5167489035)) (node (lf 136351858475176) (lf 136347495432216) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241820749) (lf 8855392018564662329398) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 950357389721616432) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960965571011592206) (lf 113262784528430) (lf 882796790993616934) (lf 10551960965571011592206)) (node (lf 1630279) (lf 900822184887795742) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1135017065582231616) (lf 16577847527) (lf 16577847527)) (node (lf 141304358985975) (lf 140753327775852) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 128104984289445) (lf 131948912050211) (lf 8560172052492199690288) (lf 128104984289445)) (node (lf 130305886871749) (lf 9297996775047603634216) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 9298113888429124780108) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522847) (lf 882809989696618504) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 1071957873766367244) (lf 11074084997)) (node (lf 12013838485) (lf 837761893560287256) (lf 12013838485) (lf 12013838485)) (node (lf 1777815) (lf 1135023662652096558) (lf 1777815) (lf 1777815)) (node (lf 9445818464106941382832) (lf 17181696012) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14027202703) (lf 10939531288) (lf 8707610890496253411364) (lf 14027202703)) (node (lf 1126002723126591642) (lf 1135019264605519896) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942183) (lf 927843783054721082) (lf 942183) (lf 942183)) (node (lf 141303956283625) (lf 1071979318672736304) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15369314469) (lf 918841538581725238) (lf 7674638261661448142890) (lf 15369314469)) (node (lf 57729796874309) (lf 954873077803057182) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 1080980466318344256) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304291885296) (lf 7674485120582419595272) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1053944578863022218) (lf 954873077803057187) (lf 882806686598266936) (lf 1053944578863022218)) (node (lf 100949364644899552838074382) (lf 7600977385056530694184) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856897103) (lf 1144027563506270286) (lf 62129856897103) (lf 62129856897103)) (node (lf 3227955) (lf 738668406630367244) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 1062963868517138444) (lf 11208351879)) (node (lf 11437233557518980268054) (lf 6442827800) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6510288969) (lf 9150422830154240180278) (lf 6510288969) (lf 6510288969)) (node (lf 13724918087124272316500) (lf 116009483075620) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220755) (lf 13086752798) (lf 8707655926492527198244) (lf 1220755)) (node (lf 175926223011888) (lf 139646433230872) (lf 175926223011888) (lf 175926223011888)) (node (lf 8929278100447367282850) (lf 918836585008037946) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8523833403) (lf 14161526844) (lf 8523833403) (lf 8523833403))) (node (node (lf 8486322021408760414342) (lf 927848738104918074) (lf 140748897353770) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 1135023662652096542) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803241) (lf 918844281589432392) (lf 136905372803241) (lf 136905372803241)) (node (lf 3514795) (lf 8560036922513145774088) (lf 3514795) (lf 3514795))) (node (node (lf 7315365937) (lf 954875282128011340) (lf 107764890763324) (lf 7315365937)) (node (lf 62128917192781) (lf 837769590141796398) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 1135043453861691488) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506497) (lf 765702099425329164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342520455) (lf 3441023) (lf 765690006005432334) (lf 11342520455)) (node (lf 9076653869361651826838) (lf 102258876825624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 614427) (lf 8855337975369133785142) (lf 614427) (lf 614427)) (node (lf 9298276040563618513108) (lf 122606687060006) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 819747495654899752) (lf 8560172045895129923620) (lf 31337759285257)) (node (lf 46734412128261) (lf 100059182383134) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 1080966172667281466) (lf 15906676933) (lf 15906676933)) (node (lf 14020088513050138345532) (lf 17180647484) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31338833158153) (lf 1144016568389754938) (lf 7674674293757002055728) (lf 31338833158153)) (node (lf 15772278987) (lf 6863008542915004121128) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 1080973869248675912) (lf 15906726059) (lf 15906726059)) (node (lf 3326223) (lf 7674638242969750470664) (lf 3326223) (lf 3326223))) (node (node (lf 61026049810471) (lf 1117009266760155220) (lf 1071984262045827132) (lf 61026049810471)) (node (lf 696403) (lf 1116994970222805038) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 936823494854443016) (lf 62129722695761) (lf 62129722695761)) (node (lf 3440975) (lf 1044926379994693644) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1044931877552914444) (lf 1597587)) (node (lf 11289920815357227327522) (lf 1144050657881211000) (lf 1153055658179723332) (lf 11289920815357227327522)) (node (lf 974937) (lf 954875276826345518) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 14966833164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 43432789794827) (lf 109964249595928) (lf 855780696156143636) (lf 43432789794827)) (node (lf 11585104750433446281258) (lf 927851479636181016) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 778319) (lf 1080963973644025910) (lf 778319) (lf 778319)) (node (lf 66528440393833) (lf 116010288382000) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 303139) (lf 136352529055790) (lf 8707745999584586399782) (lf 303139)) (node (lf 98531217785703672605851654) (lf 1080966172666970142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 112156629106752) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 140204310388927) (lf 738665108095467528) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128105521225897) (lf 136347495432227) (lf 8707800048277673082928) (lf 128105521225897)) (node (lf 129756332400842) (lf 927833887450071080) (lf 129756332400842) (lf 129756332400842)) (node (lf 132507057823949) (lf 1135019264605683788) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211559) (lf 140750240153608) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 114354578489356) (lf 13221798021)) (node (lf 16443187365) (lf 954855485616750616) (lf 16443187365) (lf 16443187365)) (node (lf 1827015) (lf 138546787385390) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 1004403881503293454) (lf 7852679219) (lf 7852679219))) (node (node (lf 1712305) (lf 131954482479128) (lf 855777398694952996) (lf 1712305)) (node (lf 8389140541) (lf 1080977167783411736) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1116994970222854202) (lf 1990885) (lf 1990885)) (node (lf 141303956185273) (lf 140752455073840) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 30239724199943) (lf 1080963973643681827) (lf 1153018273038991402) (lf 30239724199943)) (node (lf 57729796874249) (lf 1135017065582231582) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 131948912312384) (lf 132506789404873) (lf 132506789404873)) (node (lf 3187075) (lf 6789140484234552836104) (lf 3187075) (lf 3187075))) (node (node (lf 3288686605) (lf 109964249792584) (lf 882809992917844024) (lf 3288686605)) (node (lf 8781650092566125297806) (lf 9298077839840896450600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 1080980466318442580) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359031) (lf 828740400519954444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 140753058463756) (lf 7305658333200028598407)) (node (lf 11437512781245968597014) (lf 139646432821272) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 5973286937) (lf 918834384642506806) (lf 5973286937) (lf 5973286937)) (node (lf 16712114419) (lf 950373881590972452) (lf 16712114419) (lf 16712114419))) (node (node (lf 1745045) (lf 113262784528414) (lf 8707691955289546227748) (lf 1745045)) (node (lf 565315) (lf 1135043453861691416) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 9371864826031473524794) (lf 7047258181) (lf 7047258181)) (node (lf 16980599019) (lf 116012436029500) (lf 16980599019) (lf 16980599019))) (node (node (lf 31338833174565) (lf 102261024383034) (lf 8560172049193664806954) (lf 31338833174565)) (node (lf 7969930299079227113608) (lf 139646433230878) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 9371864833728054919240) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227913) (lf 6789167505832317108232) (lf 3227913) (lf 3227913))) (node (node (lf 7315169293) (lf 112163273048140) (lf 17181425724) (lf 7315169293)) (node (lf 12396716473473078755400) (lf 954863182198259758) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788374758) (lf 9372063014101892137072) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3195205) (lf 104464610787340) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490004101) (lf 107213658325027) (lf 8707655914397899292686) (lf 13490004101)) (node (lf 66524816023607) (lf 954865381221548056) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056415) (lf 7822338321638029361206) (lf 2056415) (lf 2056415)) (node (lf 8523800691) (lf 1004399485335765034) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560988168) (lf 918841537642201128) (lf 1153035864822644772) (lf 10330573028832560988168)) (node (lf 117111747322053) (lf 6442827806) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 9150666026733141884986) (lf 15369543845) (lf 15369543845)) (node (lf 139105067245805) (lf 17181696190) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57728186064937) (lf 109964249595968) (lf 882802288551755824) (lf 57728186064937)) (node (lf 1679437) (lf 7822239234749645635624) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 9150666034429723279432) (lf 16846250155) (lf 16846250155)) (node (lf 3293461) (lf 7674647250169005228040) (lf 3293461) (lf 3293461))) (node (node (lf 3288719401) (lf 1144030866671910996) (lf 140753326932028) (lf 3288719401)) (node (lf 1990867) (lf 113254932676654) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 1044957718224109576) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3244369) (lf 828755793682972684) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 1044928579017981964) (lf 77978150488493595035746308)) (node (lf 62126769446959) (lf 138549404860512) (lf 1062957276950528068) (lf 62126769446959)) (node (lf 102762089264516544363790356) (lf 138546787123246) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 122606686879756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885787659) (lf 3087294488) (lf 140747018305550) (lf 2885787659)) (node (lf 66524816023593) (lf 1144016568389681176) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056395) (lf 9371864823832450269238) (lf 2056395) (lf 2056395)) (node (lf 113039213253971786519593014) (lf 122608298573866) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 3959676955) (lf 102265520603182) (lf 7231889380094826070054) (lf 3959676955)) (node (lf 125908377247941) (lf 954863182198259742) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 9372080998813587701818) (lf 7449927751) (lf 7449927751)) (node (lf 139105000128748) (lf 140751650029648) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 101716168335525) (lf 113262784528448) (lf 1098975073886765104) (lf 101716168335525)) (node (lf 59928551661581) (lf 9371765736944066543656) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 9372081006510169096264) (lf 7584194661) (lf 7584194661)) (node (lf 3490073) (lf 104462731935752) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 1044932977064558604) (lf 2483101701)) (node (lf 16308953267) (lf 112155286552600) (lf 1153055658985029712) (lf 16308953267)) (node (lf 581655) (lf 113256140750894) (lf 581655) (lf 581655)) (node (lf 141303419314353) (lf 127557509644300) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13892706443) (lf 113260637044760) (lf 936830091722719252) (lf 13892706443)) (node (lf 138001528610987) (lf 1135017065582231576) (lf 138001528610987) (lf 138001528610987)) (node (lf 12986944728738600517712) (lf 9298239977124063477814) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466164280) (lf 950373882396278832) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1368227) (lf 878304194132918326) (lf 8781713119864653971494) (lf 1368227)) (node (lf 13893165191) (lf 112155286831134) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 954876376337989696) (lf 66528037642313) (lf 66528037642313)) (node (lf 9408965512754617893054) (lf 882780298318807048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400875) (lf 138546787147840) (lf 1153049059767681072) (lf 1400875)) (node (lf 43435743043599) (lf 1134999473396121640) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994218402152652) (lf 9372081008709192351820) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3457321) (lf 8707800026287440527368) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 17180360716) (lf 4764803079)) (node (lf 134152768077972) (lf 100059182383128) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023575) (lf 1144052852273938478) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 1071979316391034894) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 139648916504600) (lf 1153014974101405732) (lf 1220629)) (node (lf 139650796044470) (lf 1080980466318344216) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892547) (lf 900822186498523194) (lf 1892547) (lf 1892547)) (node (lf 9445854497302006923448) (lf 122607895019576) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100616656707719) (lf 102265520652346) (lf 104465013637162) (lf 100616656707719)) (node (lf 128106595147973) (lf 1080976068271767582) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 1135039055815114816) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260675) (lf 8707601867903835865096) (lf 3260675) (lf 3260675))) (node (node (lf 4093992973) (lf 1117002671837872200) (lf 8707746009480191049784) (lf 4093992973)) (node (lf 53331750412365) (lf 9298113868637915480104) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438094895) (lf 9372026969911710318676) (lf 69826438094895) (lf 69826438094895)) (node (lf 3522875) (lf 140747017928716) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 6272631653468280750094) (lf 40134926082057)) (node (lf 135802102669479) (lf 927841584031383576) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006204616) (lf 1116992771199598646) (lf 136354006204616) (lf 136354006204616)) (node (lf 16980582645) (lf 1062972118612672548) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080563219) (lf 131954482479134) (lf 1044925280483246116) (lf 2080563219)) (node (lf 1663171) (lf 837761893560287262) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 9298086856935755857978) (lf 7852564517) (lf 7852564517)) (node (lf 16846315707) (lf 129757338239036) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727649128487) (lf 1116994973108994106) (lf 1153035865225297962) (lf 57727649128487)) (node (lf 1663051) (lf 819747494782418984) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 9298086864632337252424) (lf 1925227) (lf 1925227)) (node (lf 3195149) (lf 8560054936911655288840) (lf 3195149) (lf 3195149))) (node (node (lf 26941189349415) (lf 954876383787122766) (lf 1098986069003108412) (lf 26941189349415)) (node (lf 14027448521) (lf 1144014369366392878) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 1004392885984198664) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 1071946878649925644) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 140748897206284) (lf 1597573)) (node (lf 62126769446953) (lf 1117024657037197347) (lf 140753059168360) (lf 62126769446953)) (node (lf 134704738771093) (lf 954873077803057198) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363561) (lf 122607358050316) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11476885643) (lf 102258473984024) (lf 738671706776043540) (lf 11476885643)) (node (lf 16711622839) (lf 116553870213144) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 9298086854736732602422) (lf 6510321749) (lf 6510321749)) (node (lf 16712130743) (lf 1062965521945559082) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 109955995164718) (lf 8707655927592038826022) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 1135007169977434142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 109957605818432) (lf 16577798375) (lf 16577798375)) (node (lf 1720444884832075870) (lf 140753059438696) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 128104984289447) (lf 10939531328) (lf 1098982774495150128) (lf 128104984289447)) (node (lf 100344827939109294114897932) (lf 837761896110571560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 954875277631717452) (lf 68726792429645) (lf 68726792429645)) (node (lf 3440927) (lf 1062924286098374664) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 936849882931986444) (lf 4630618117)) (node (lf 12416606373) (lf 138546786844696) (lf 1153055660864077932) (lf 12416606373)) (node (lf 1827033) (lf 116554675683374) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014896) (lf 130856849883148) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879440521) (lf 116553870237720) (lf 6789149506826970382372) (lf 11879440521)) (node (lf 1126004372998078634) (lf 112156629106712) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457315920) (lf 9372080996614564446262) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956300021) (lf 1062965522348212272) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 6778331173) (lf 107214598045750) (lf 792726996932493354) (lf 6778331173)) (node (lf 40136939708425) (lf 138546787123230) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 1135020364117164096) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224751857) (lf 140746615259144) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 102266058326154) (lf 918844288233209928) (lf 1062947375842558002) (lf 102266058326154)) (node (lf 100948774286038799349235726) (lf 900812290893873192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 9371900865823608832078) (lf 1957999) (lf 1957999)) (node (lf 3457325) (lf 8707908112678497615880) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 1062957271447273484) (lf 11208302727)) (node (lf 31339772796967) (lf 112155286683672) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 7822257256844736544822) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 950356289404665892) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981044251920580612) (lf 100066497314846) (lf 7231916400593078714404) (lf 10182981044251920580612)) (node (lf 1441187618913452080) (lf 131948912312344) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 9371846811632964010042) (lf 1925283) (lf 1925283)) (node (lf 8389615675) (lf 1062965522885083192) (lf 8389615675) (lf 8389615675))) (node (node (lf 819747502366670982) (lf 900827140340645946) (lf 1062942977796046890) (lf 819747502366670982)) (node (lf 128107668906181) (lf 1080977167783411742) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 1144052852273938496) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326211) (lf 6789149491433807593480) (lf 3326211) (lf 3326211))) (node (node (lf 3288637453) (lf 1144024264971190339) (lf 8707800052675719594040) (lf 3288637453)) (node (lf 62128917192783) (lf 9150666016837537234984) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 1117024657037197408) (lf 132507192090831) (lf 132507192090831)) (node (lf 3408193) (lf 1044916484389896204) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 747675607495917582) (lf 79791760605869319544422404)) (node (lf 9076653869361651925158) (lf 1116992771199516696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 7600959378354602573878) (lf 761883) (lf 761883)) (node (lf 16980549861) (lf 950356289538883622) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 139651063988254) (lf 1062953976670814244) (lf 12282159239)) (node (lf 42336097181701) (lf 92365419511838) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 9150539925943575281722) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050675347548) (lf 134155384815676) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31339370061861) (lf 1135009369000796218) (lf 1153055656434892842) (lf 31339370061861)) (node (lf 13893214411) (lf 92365419561000) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 9150539933640156676168) (lf 16040960235) (lf 16040960235)) (node (lf 3211535) (lf 792708305234821128) (lf 3211535) (lf 3211535))) (node (node (lf 61026184060967) (lf 1144027568137027662) (lf 1071971067906097212) (lf 61026184060967)) (node (lf 16174948557) (lf 927843783054671918) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 1004403881100640264) (lf 62129856913489) (lf 62129856913489)) (node (lf 3391821) (lf 828753594659684364) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 104465416192012) (lf 1204363)) (node (lf 32439284424723) (lf 1144046255204073539) (lf 8707908145663846449220) (lf 32439284424723)) (node (lf 1098997070630109332) (lf 1135017065582231598) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507191877809) (lf 14160461836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1207006482449645572) (lf 10939269144) (lf 7674611227969055965204) (lf 1207006482449645572)) (node (lf 1531963) (lf 138546787123224) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 9150539923744552026166) (lf 8389369941) (lf 8389369941)) (node (lf 17114783927) (lf 1004400585250062384) (lf 17114783927) (lf 17114783927))) (node (node (lf 1288081172555055126) (lf 116561319460910) (lf 1044926379994873894) (lf 1288081172555055126)) (node (lf 5302198343) (lf 918836583665713182) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 1144024264971190336) (lf 16040911015) (lf 16040911015)) (node (lf 141304358985919) (lf 140753327874156) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 101716168319113) (lf 131952334995520) (lf 8707746005082144538672) (lf 101716168319113)) (node (lf 130306155323589) (lf 9371783751342576058408) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 9371900864724097204300) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195173) (lf 936853185225162760) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 140749836845068) (lf 13221568645)) (node (lf 16443138213) (lf 92363272028184) (lf 16443138213) (lf 16443138213)) (node (lf 1728711) (lf 1144030862041055278) (lf 1728711) (lf 1728711)) (node (lf 9445818463007429755056) (lf 1004392886386851854) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1450121) (lf 6442999832) (lf 6494019616045590200356) (lf 1450121)) (node (lf 4362575931) (lf 1144026463994478616) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 954865381221597242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956283577) (lf 1098994319367241776) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1026913085091496068) (lf 927841584031383587) (lf 8560081977201117233194) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 109957605818398) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487591464) (lf 1117009263874179136) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304291852528) (lf 7674512142180183867400) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1053944578863022218) (lf 954873077803057219) (lf 1044936275599523896) (lf 1053944578863022218)) (node (lf 131405666967695) (lf 918826689403387944) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856897071) (lf 9150666037728258162766) (lf 62129856897071) (lf 62129856897071)) (node (lf 3277107) (lf 747675606019325964) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 140751447654412) (lf 13355835527)) (node (lf 11437512781245968695334) (lf 131948911902744) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8120967257) (lf 9297996782744185028662) (lf 8120967257) (lf 8120967257)) (node (lf 13724936101522781798484) (lf 122606552842276) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408787) (lf 109962102112286) (lf 1153018272636338212) (lf 14295408787)) (node (lf 175926222979120) (lf 1117024657037197336) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876069) (lf 8855355991966666555450) (lf 1876069) (lf 1876069)) (node (lf 8255332411) (lf 14966833212) (lf 8255332411) (lf 8255332411))) (node (node (lf 1035927981061849222) (lf 954865386523361338) (lf 882809991978319914) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 131948912312350) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789159081) (lf 8855355999663247949896) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 8707610875103090622472) (lf 3547567) (lf 3547567))) (node (node (lf 7315267597) (lf 954875284275494988) (lf 114361960628284) (lf 7315267597)) (node (lf 62128917192777) (lf 100059853537326) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 1144050653250650208) (lf 140203773485263) (lf 140203773485263)) (node (lf 3522881) (lf 792723697592205324) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490004103) (lf 3473791) (lf 7231889366900686536718) (lf 13490004103)) (node (lf 1515577) (lf 900822184887795736) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 9150485880549023481910) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 1044957720237375526) (lf 2023543) (lf 2023543))) (node (node (lf 10330428896601853558792) (lf 92369916002344) (lf 8707745998485074772004) (lf 10330428896601853558792)) (node (lf 97926681079912863791333380) (lf 102258474074142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1116994970223116346) (lf 15906676901) (lf 15906676901)) (node (lf 14020088509751603462204) (lf 17181696060) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57728185999397) (lf 109955995140131) (lf 8560118009296671146032) (lf 57728185999397)) (node (lf 13893197963) (lf 819747495453573160) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 1117002666804510792) (lf 16846282987) (lf 16846282987)) (node (lf 3178773) (lf 8560081958509419560968) (lf 3178773) (lf 3178773))) (node (node (lf 61026049810447) (lf 1117009268907638868) (lf 140753058463804) (lf 61026049810447)) (node (lf 942163) (lf 1135009369000722478) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 950373879711924232) (lf 62129722695729) (lf 62129722695729)) (node (lf 3457359) (lf 1071947978161569804) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 1062946276330831884) (lf 7158066364012550996100)) (node (lf 11289920813158002606098) (lf 100059182252056) (lf 8707908152260916215888) (lf 11289920813158002606098)) (node (lf 729111) (lf 112156629106734) (lf 729111) (lf 729111)) (node (lf 141303419347153) (lf 116011630624780) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 25840603750407) (lf 112155286593560) (lf 7674638249566820237332) (lf 25840603750407)) (node (lf 11585104750433446215706) (lf 954873077803057176) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1040479) (lf 1116992771199860790) (lf 1040479) (lf 1040479)) (node (lf 66528440393785) (lf 122607358148656) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 319523) (lf 138549404860462) (lf 1153029267886997542) (lf 319523)) (node (lf 13893181639) (lf 1116994970222805022) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 1080976068271767616) (lf 1908841) (lf 1908841)) (node (lf 9445881521099734106334) (lf 765686706262343688) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8560118009301034123428) (lf 136347495456832) (lf 8781587024572645507120) (lf 8560118009301034123428)) (node (lf 129756131049668) (lf 954855485616947240) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104396091597) (lf 1144026463994642508) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227943) (lf 7674728314962298044424) (lf 3227943) (lf 3227943)))) (node (node (node (lf 882795696851320965) (lf 3375473) (lf 127550328635404) (lf 882795696851320965)) (node (lf 16443187349) (lf 92365419511832) (lf 16443187349) (lf 16443187349)) (node (lf 2023647) (lf 139646433230894) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 116008006680590) (lf 16443662515) (lf 16443662515))) (node (node (lf 114361021612168) (lf 136352529055768) (lf 7674611236765148987428) (lf 114361021612168)) (node (lf 1423205656265465914) (lf 1117005965339246616) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876163) (lf 1135009369000771642) (lf 1876163) (lf 1876163)) (node (lf 9445854497302812360920) (lf 116010422599730) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88859811120685952419553314) (lf 1116992774085738550) (lf 828755793951522858) (lf 88859811120685952419553314)) (node (lf 99135754527527676485877828) (lf 1144024264971190302) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 136347495694400) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195139) (lf 738665109706276872) (lf 3195139) (lf 3195139))) (node (node (lf 7315267627) (lf 1080973869248479267) (lf 1062953978012991544) (lf 7315267627)) (node (lf 8781650092566125265038) (lf 8855364989270316662824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324303) (lf 1117009263874277460) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424567) (lf 78069352218636) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1071986461069115404) (lf 1122313)) (node (lf 105015777091763) (lf 837769590141796376) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901657) (lf 927841584031465526) (lf 8120901657) (lf 8120901657)) (node (lf 139104664576213) (lf 1004417077119418404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 116561319460894) (lf 1153022670682914852) (lf 14295408773)) (node (lf 581699) (lf 1144050653250650136) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 7822347331036307374138) (lf 7047258149) (lf 7047258149)) (node (lf 16980598971) (lf 122609505796156) (lf 16980598971) (lf 16980598971))) (node (node (lf 22542605918217) (lf 107214866743354) (lf 8707746001783609655338) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 1117024657037197342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 7822347338732888768584) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260681) (lf 765686707470549000) (lf 3260681) (lf 3260681))) (node (node (lf 7315365901) (lf 1080976073842098252) (lf 936856480001851452) (lf 7315365901)) (node (lf 114912858317001) (lf 100062001020974) (lf 114912858317001) (lf 114912858317001)) (node (lf 1080995317913796814) (lf 9372081028500401651824) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3227973) (lf 882795691481792524) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490266249) (lf 13086605347) (lf 8781442890692871716878) (lf 13490266249)) (node (lf 31339772715033) (lf 102261024309272) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826971) (lf 918834385984782390) (lf 1826971) (lf 1826971)) (node (lf 7986896951) (lf 950357389318963242) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330573028832560971784) (lf 107213658783784) (lf 8707908128071660404772) (lf 10330573028832560971784)) (node (lf 125907840344261) (lf 138546786975774) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 9298239979323086733370) (lf 1892455) (lf 1892455)) (node (lf 141304224719085) (lf 950373883738456132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727649128457) (lf 112161125400640) (lf 936845484885508144) (lf 57727649128457)) (node (lf 59928551710789) (lf 819747497601056808) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 9298239987019668127816) (lf 15772246187) (lf 15772246187)) (node (lf 3375385) (lf 828737102253850632) (lf 3375385) (lf 3375385))) (node (node (lf 4362477615) (lf 131952334995552) (lf 140753461166140) (lf 4362477615)) (node (lf 1728659) (lf 116553870213166) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 122605076070412) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3293521) (lf 93462515236876) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p36889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ca23fac57d09191f26424886310591ede16e84e508060bea3d8c39509191e2643087b08eaf03f43ab87888f67121c1ce47a98cae034494d884e86270b8c189479f8a1a157a3bec2dd05f6195c3a9c7e10ea320ec426474d80aa054a3a4c8610f351d1628686b50ab91d063a2879e8e7b12dc3a888288b9715c42b9848c86cb03bc13a40038006094c7b28f29038e3e2a129c185024a094409b84b909764a2a128c0090016054c26181b2836f15d40d9400380063e5a015c7490f6d001608682b08007000c94a8f8a80073e2c0018fab09f604946fb8dfb005600147b281c71e5100ae3108fac800b15d42d281b103661bf4152926c80073d4c0018f8b000a3e940ca92950c3a084a002d2811f023e2c08f850502d6001437586ed1f4e3eb427b86210b4a159c2b785751f523d940fa80b11e6a022493d879d0e821ea415d81aa800b4a047c0816b0a0a1a8c26d928d1e6e06dc29a832b06ca1964423873d0f364a047c086a309b64a3479b816b0a0a06dc29a832b06ca1964427874d0efa21343a487e110961d143b4853104a60944002833900563e7a19cc2e3007a13f4187402ba51a3cdc195836525023e040b584db1bf237d416e82e900620ce419682fb0856202c3a987f510ea00ac2c68fa6805720e441085e70a0a136c08f8df909ee169c2b3856f0aea12dc7d48f651f4618ec93d870d0b960da41d7400586fa4a3479b8f290056001406846398e321cda1b2c40108063e7c15fc2e3007a13f418841b7a5023e0435184db0f663df49468f37024a20b43a087670ef21f2442486590ca6100420186391f3e0b8c01e84fd06263e2c94a8f8b06fa09347948365057e0a5c0e3822d1eca005c0db436580563e0413d80cd000b001404b40039ea6047c9468f3725023e0494b8159032a3e9426d86a30a0a000c20084031f3e0b8c01e84fd06220cac29a928f1055000e7a99297032a3e9428292811f021a8c26d81590f663df4322928d1e6e04946fb92991f3e0b8c01e84fd000614c429a832b06220c3c20b84310866118c2f382e31ea63e942828f810d46136c322811f1bf63eb439c87371f2e1bac38b87190cb21c1c7d4851d108e0e5491f873d0772089c3cd8c8d0b7a04fa001c11f105620b439e87410f361de41b2800100054a6694b81951f4a14149408f810d46136c0ac811f251a3cdc01892990bce14c4415882d0e7a1d043cd877906ca000e00180d0a5334a3479b8031252e06547d2850525023e043518159023e4a64947c73d0f364a3a94cc2dd09b61f6c415884705f614c432c837d0b121bac94f5297a51a3cdc9408f8124fe3e7c16e84e50062100c94b8fa50d4614140b592990cb21bac94e879b0e7a1f6c41582fb0a620df42f38589253f16a47d3529d9f0205ac08f928ea5371d343be529982d614144248741105a14c42f38212a52f3e2c94b9295a52a3ca294bd28d09e21ecc7be8125026e3ca47c5800b252e071c7b252978aea06d41548112a52b077c7d347b3823e4a3479b92811f02030431e824f043e1ec439e87db108e1ecc93f8f9f05ba139401884030caa0be434d86a306563e947d686270ac51ece9408f81049e047c31e928d1e6e030410f87b30e821e740ac81951f4a4a3e1b2804901623cd2946d2811f02049401c928f1f4e13dc09b8159030a065411a82411ea63e947c58f7d1f56047c282824f09b618f494686eb1f5a18842d2856f0aea3ea47b281f5053204fc10e92938f3a4a4643187b2a51b18f40919281251a3e02947cf2903be3e2a946c159030a06547a98fa5049e1a8c32988470e7a1e6c3d883650006087a945c153002206ca944c37307394a1e92b81128ed720443b5528588c2105a941c7690fbf21443ef52818322049493f8f9f2502002c01080391e6e08bc11e8f7d1f563e2c09180c10c7a100c06887770e7a1ec41108297053206bc7b25281832249fc7cf8125026e08ec117823d0976135c27b8f371efa3eac7c58fa70182100c091863d0dda195c423873d0f62088414b829903623d9293fc125007a13f409b527d8afe02440da45ad8af606ca2d4c5a9097616b293dc121009207cc0a0527990e21e2a93bc50d248149d6143827d051228ca939c28105162982938c0450a0a0502937c42f085a042c936c091091906de2ba81b6a4d70b5c42c885b0fa13e8e93581f51f520cd47d1526b9eca0cd47b145658c4a158e2b284b90ac5056e0b3815b1e8949462519250868f0d3c1a38448a4d315ec2ef52679d4a3a8c22452659c3638742245263854608b426581b6a4c315f40d9525f856a497637486e709a90d96282814286bf0d94218835ea4b70b8c20884f9062515de2bc8577091949661ba848d0aee0f0292bc1090216007a29cc8150a6f21a440144b18a7212c429b525590d220523fcc37707811d563aa87f8884710a4211870ca4a7128c18f836f07be0eea928c31f077d493e36f8706a49b0dbc1cc45e39e9a3db40b58f768bc3178c26185e0a4971e2c438877ea4931a5c16452478942041c36a8119248b1c34921c793103a21e23fdc1af036604342be857f09190abe3ee88630ff50ab6157848b05594906276855aa47f16642d084d4a47b0b741eb83d505ed48ee22f82830d5148e62f785eb23e548de24d844d091e12aa91ac0eb022d48ce22c84a6a46348c401680271e4d48c67ef80231e81) (ReplayFast.packedGroup 6 0x48ca9f0c45927ba48da9efc36f07394f763ab881ea637038c98d53db8aa61afa9ecc0e504b94f5e96793d30e094f5633092f0a6e70fe406e9372a7a716549af52cf8b3619bc384481d8f8a1e3240dc13b22351e0e24d92cf1036205c40e885b10ba1e0c9dec45f0516019c29693bca7a30d7c1ae84ed0a221572255c49b09554f3e140867b0d514f3625080e3022d4f2e1e593a8a7934aa416b53c78f9a0b529e2c6dd0db613523f4c85b0fd103de99a80f6a777166c9dd53c388ba03f29e0c78310b64efe3e882d2a77b4eb407e53bb8b2a13529b7c49f0daa4dba437c871093e21bc38647b590a21ed29dcd2af0d554ba697493b7883e107492253b58bfa0eb4986c58326194ece25285d50e3e1c8c34b82c2a7630a049d7c67b0d55101e1fa8406a72b4e5416c536d89424db29d6c4290d554eae14382d6a7530c5c1a1538788c64e1a9d3c20f05ad4e960928244a7471ca434586c2a67f0bac19f529d894a1ca494e52ad848a4cfc123478b8cf20a1c25080e308be4ab43c553a18f721d2e00388110e954bae25092ea8b5b04a42d6539f81c603ea9cec6190e0d4e6e0fd83f10c614e66252929ca72f0fd40638408a46b128491a5321863e4c823f9c8710fe506de36f86670e0503fe09481b681ef03fc20f80f6a72b03ec9c9d3330fa14e1e1fc938688270fe420952a387f24a8a9c8c81f0fae0b62420c84310814e3e21a84470d851c062cf8700a71b1a3429d86bea7171294394868b0e414a161fc867125094e2610182d6a70f199420b47bd84ba1ef443893858f9a0b5a2f1d10d0302178a9c1c72f25b14ab643887cd10aa1dfc16b86ab02fe03f2433c4a1255909be1378866a703038c16992ab25894dde96387cea48b127c922532b88be4dda966c49f2599037e06f932aa6ff0dbc246537d8dca043497a537b8dbe4bd29bcc25f04914d3e24d84930d9a4d3a3c5c78b10de045c23b870ca6ef03ec94d86a884df21a442b426d84da111c1375341a6821a92922d245022d4dd61fa864d08114dce3388416a6e30ae4169529d85824a729b7c67925994db608b92ab05ad4dae95482d4a6d314dc42b52b78936115c24992b6a6cf0fe494247c590d21f129b2c3f505d610129b1c8710f794d8642b86a8901321c4404842aa6bf1a4434a84d4a6bb085412c535ba5ca0b5a9acc47725a51f5e3ec87d6a6af21dc3fbc8430fed4d562cf935387de0e729a8c6710e054cb6250932ca69f1c3496e84aaa69b116c9a5c5270d554bbe24f92ee894f11541eb84a6a6930bac1c4534787fa12329a2c5130abd4ce629d93390db61c0a9a1c3e9077d4d062128342a67f036409b533d8d9a4b4a99cc5472672135299dc42701f14ce62ca86dd0e014cb6366932d24694bf63e687d510e220743c5881b25fa045a975d2eb259d1e563ec8794a66f09643dfc85b0f7d4cd640b933390b61e0a998c589245d4cbe346868909a94ae643892b8a65b490c969532b81ae007a956d2ad022d4ca643488670de94c9e36f8702a64b085415853238f9a1f54438881d0f16206c08b846f09554aa6954886ea64317541dc531f81ca4c6a98ec49b020e12a4975c81310e2038c97552eda5da1e2a98dc4590936041c9828116a6331b8c37084d4a5c70ff437086428f271e4c97182d4a62f07dc8c25315821a044a989c3f9082d104e17e8412a6230f8c1b7839aa61f13ac2d2530d86ce0e7a985c3f908254c2640e881aa60f15bc3039296a60b492c07d530381c64b12980c32308914ad62a392b4a5ff09ec16b4df58a1a13ac6fa52fd883e12aa97dc65d0cd21352979c20705ad198e396868b094a196c33186d925e54be611182aca5ef1b3c15c86f2a5eb088c15852f38e3e4bc62e685d109a94bbe2dd870ea5d3127c97452ed90e2204a95cc49f25714bae3c58116a5d312ac409887125731e2c43792b8a57f127c95f52bb88a60fd495d52e7a46e0b4c972c81b25c720743ea52e188ca154c36352df8d9a48dc96992dd90264b6e438886ea5b3167c38252d784460a3c13852d5902648da969c49f0d061c32968c46f0de54b3e22c84aaa59b1c3443788710f9a0b4a965c4a1257f124c95392bf10ce1074434881509554b2692a86f2a58f21a443352c58942041c08b4807900e207443586f2a5870fd42268409258314e491b52bf893e1b34953870d257b219c4348872a577102407d8803900621a43c052b9822e10a438652b78de612ac92ad25510cd4ad634584a50a76135437185cd0e3d4ace32d866309a94ac640e8792a55f206c40e885ca55b0b4c955c78b255321c43e652a78d9a1bca952c46108294a8e17e8414a5430a2422f80fc8f3701b428dc79b10c21d6228cc51b0a32112294fc57b0bb94a7637286970e414a6e42e8787903a1e1a94cc4eb0ab94a5e27585a6a52b023c246528f8e061692946c46508914a2e2ba81b0a50318742758513031e157292dc68b0d893eae31087389f53144c0c7874c9f4b014c2244fa38a1a17727cfc68f1efb11942ac86c49ea702340d947e390221f8a79bc32106c53cd60018f431f1607647944dfb8646007a6fcc2dd08060be26fbc461089137d6303855e8d9300ec92d46c18d8210cc364482f90a220ba426c56f0b491d9e43187669097132c2ee473b8e76001a41cc11f049e087239fc73f000d20a627b85a48007000c7ba8f8b03a6)) (q (ReplayFast.packedGroup 6 0x175c26a54bd89ea0c3a9fcc0eb27f152ee2de8600a9731b3c23c54b789f20c2a3e3c7c710d952d61b9839ea9671e5442f54b1a61212aaa57c6e50e4d52b62218362a483144492054ab87ce52a618f83b8a7a7166c9e954a786d211e2344c6890c855296244839ca94713e418854a1862e4c8aa4fc48f089a0f441759418a93b02a400f549b80760c42402c80508115266988836f292f0c4427a839ca92b01540ab549386d6501a926c3e124995246396868b0d8d523e2c18604a91b1ca436c948b8d161c7a115c22b0c8552262a784d4a6831fa43f79340a90f13f418954858fee2062a41c3c7264552060839234a8ff4b6c3f986cd0b720ed421283b0a8fb15bc2d3533b890e1c1a1a2c3450686100c99d547b81ba044aa26c45d0c8a10641748345289a0d02a3cc487073d51de0a486990a3951d62ac854f061d51b608686df28d9519e366867928cd51ce43a80e5085551c63fb8790a603014c980546fa78a1232a36c7050e06123427985730b4d4e5e3229396a8d7118406e92a2a8d310a435454678b720ed2a32c4430d8d518e1b884d4a8bb1fcc96d945ca8c348fc1b88398a8bf1a4c1138642a8bb0eb423983b4a8b711dc3865459a4f24b6c9acd3592469515e1ba85cf0771515636686790769514e155848ca8a31b9424640ed898a19d2062c0ed0189513e04685aca53750f494d923a8b0b1614377542fa85e4b4aa26c4270d4603f2a25c6d5289319e438653af85064ebaa23c31f077551162309372a8874e34a20d3c50e0550fe1b9839aa87b039414180fca87719e49a754398a621f9c4165437806e0c329a0c64d0a4e4d02a1ac4f30b4950ce1b8848c90c303bc43054318b0618c2a17c879285b4ac408d542b820250a60638112a84f0c4c27a84f90e0d50963228706a847123c3269237284314e4202541d80fe5072a0fd2dd09555076232855927c9506e20388058a6e205425547f18fe22012a0cc4070a6e205425447558eaa2112a0bc679282b1b34386541388b212baa08c4650ab24bf697e8360844b147c36240c5844a0312a07c4f9061d4da69b48404a81b0dbc1dc53618b7a0ec295dc4530c9a125c20492bb0a6e10a49b0540b86d20ebaa04c4a90a7210222bbc5770bbd49c69388418a80f1d2c4054365828e0d929a1c7ef26864ffc17486450831501639d8776a807193491d53fda6664ff2a00d2af095d4ffe29386aca7fb205c25753e3a4f24ed640984aea6871fa43f78527067e109435553398db21c7a991c36907594c8611a818b04e54c76111826ca5fb110c36252c380760c3a95ac39309194a2e36692eea4e704d40998312a4e30ce41255263804a032492cc06d10e31cfc3ad486984fe4f8a431c5af077d0146028844890c303b400f47ed87120eb43f987ec90b712749da48598e5e4ce2429c49b2645214624d92fc8efb13943be47fb82521fea424c4592639210e39692b4907b123c961483b8946496241bc12b24c520d61f293209067128c9a14827824e4a2a412c12925151f66143927282b705940ad471382da49c2128c12904a104662508118895f126c257421f8246087a10ec1230439088609182208437048c10d4141823e05020a2c11f028904fe08f813e835704840d542f785ba0bda17cc2dd05f10bee16e82fa875f12741d7440987ea1022202c3f5080912b624d84ac8e1b127c38641158942045208dc4a102351c3e24f870e876b127c38943b3893a0ed21d8c49d07650eb624e83ac826312741d8411d823a04c23e3c7d90f8d1d0e42887428ebb21443ae47e790c61f9a39fc8630e7d208e43188488fbb218c3ee477990c61de23cbc8630f2d208643188368fe3210c3f847af90861eba3d3c8430f4d10ae42d842a8fdf216c42c474f90d21d3a3e5c8690fdd1eb643487ac88f321c423c47c390e21f0a343c7cb0d0d20463e5883c901f1f2c41947e58f961f923ffc8110ffd1dce40887728ec320443b0477b90761dea406c86110190c76430831c8e77218439d476d90c21db2343c8530d0d15b641a856c896f209425b480d904212da405c827096d1f9e41184b688f3203423c474f901e11e2215c80b08550c763f3831c800f1d3c00347478e8e001a3a1c743000d4fee33c93f98daa041c9224143823e050a253c49b094d045e2508116a7ef1164254c49b0951104e23084128e23127c388523b8cf648ea952c3f925491ede01887b69ea704a47a94f9f85223e7a3a6c1270e994fd628b9268a4c304a493047f989461fe2185c2e306150c4617183108c870ff432140c587fe031209bc125026d0556093815482af049c0ab41af825206ba0a9c12702a505460938150829f049c0a7441987f2106220ac3f908290dee173837a861b0b8c186430f85c60c3a1ddc4a3077506c609481b0836b04a40da41b3825206ca1dec4a307790ee625183b8877f128c1df43c189460f02393c4a50e4d1c7e252871e8e4712943914f4380063d0a116c12b04591c8625287208e4b1294392538b8db24e2a971c69125c53ea60938fa8a4fb04a493e53f3806e0e6a9f8c4650aa61b129f7c6e30dc2174495a92fb0d814ce633393390d81105e2318416a7db119433386c30d821c0c346854d2789105e1fc80dd082d4fae1908448a7d30bac1a053e787aa162491253e5863e0f9c1b144178cd6105a9f1c0e52467116424d80fd266a) (q (ReplayFast.packedGroup 6 0x34c297ac47f08fa4bd2b14c1f11495589eb13818102ea398ab13cdfd02ee379ab12c04f02a5588e027814eac43013cb0fc51302a53c6e78d8ef695e7128c5b98bc101462bcab0ec04300d9586e3a495f6ac3311fca3d53f98d064fe2b0bc32b07e5585625282a30591584e23f82310225584622a8d0cac1f3b4c1668ebcac1b129437f8734ac1711fc23e843f094a1104158827305953b460a9801509a93ad67758eb5059a3b42b04c48f29a1581e02295f2ac0b1b1439956038a2e054ab00c4a5059157fe0228142abfb11f425287350e6e199c38355fb894612942f055f98be2140429955f7809207e4af955e3894a578c16555f58946129430685e0abe714240a055f18946129430385e0abc7578c16455ef8bce5702aefc4a3094a15ecaef55ed8476044aaf5c47f022557a623f847d2bcf1c1caf2c2410225578e23f847d2bc553a622694e8abc7088c15a55e1a5da046aaefc5170bc957765d08b9d078e2e6aaedc1410a66576640787a4abaf145c3a655d58946023412bc0550155095612b842904a9574e0b981791ed94a0e01782f72506025aae8c5751ea5573e03695cd8fca1d8aae5c5c70e1d572618b83cb075d570e2de83cf02613636ae18d5707963632ae2c3d52b89571e1e483cd1aa957161e783d71aa1570e1e383d11ac557062b785a2ab7f118c332930aab7b174c19283b8ab770dbc1f0859d060e0e6297ec46525f956e627584f30d7d56de22a83cb095155c622a9570ab6b1154257545d88aa0c5c1e585c7095e517440955b38836109c25492ed022d56c61e785b910ee0ed420e8425095252141d6487790ee21e43fb9309075a106c25455afa02a43340ee9182ab5b18f441c4353806e13bc1a9830eab5715d427b85a6aae7115cab984aeab53210440c5573aae620627a6c44308663d32856c4f509f21c227a6c36101720d6a79ccf4d02e6059c0bf8f389e9b42b40bc81611e99435ead490d7231142b68568f3aa1af435c0ec9024ab5356a487681cf208d56a60e681d31fd1569ead390e7207e073c8c055a7ab4e40740e68fe2ab4f07640e990d2ab4b00cc04050c7ab4a431c80781d922a95696ad281c703823fa2ad2d58f21d9568ead190e5038640f2ad1c1c703823f8285fd14b200a076485f5587ab46561c7ff81c51fb5561e0e59586ab47410487481c3229d5686ad081c703b2430aad0d00903823f92acfc1cb23d95676492892726bd566e36c8704ab335664acd9159038e4122acdc1c903be4002accd1d9228e072c81c5597826a19bc12255959406149c4de5593802600549af559189ee04daa8dd51b2b22270c1ea89aeab230f5c1e889deaa3728044de83cd13d1542ea8d88e8a8131134a0453b9889a542a140c2812771563e823958d83864552ac5d0e5207a073c8bf558983524552ac3c1dd217556162bd81b0a15b05b485653b988ae14a49dc84aaa92b145ca4a558388ae12aaac0c13108d612a2abfc0c7254555f639187250d2a4c62abdc491095155e624883d5095155de26384cd0bbd55d625d85deaa2703ac33d84572a2653c6a7884aaa80b00949e6811b08e2041408180430856034416f9404a803115c1eb94012695096e08f812304b555ce4208600aae3124c254556f88be03eaab6c3f10aae0d8aab5c377003d4a8e23092a2aad34e8411055678ae60dea319c1b30af615d431955658986156aab1d35f0e49558608581092abf01ec03a801eaabb1b3c379555b88b212aaa87c6d52a1d55662438398aaaf10d42228360aaab539491a5553864e02a41dd555180560882aa7ca8107aa0f3c53c931114f554ee03f953aaa9b1a0c9a74805891e2012aa5c53300da55263b08830aa8f0f1caa2c369026154560729514aa87162436786f4aa83132c2d3530581d64c1491a553f835e54d2a9ec5910de954ee2ab83f106bd54d6a9a953d2a7644bc0ec8ff8aa7b06e40e781cd1ffd54ee0e081c3202954d6a9a90cd1fae071c85b5535aa6a3f540e990baaa7306e40e881cd229d54de0e081c5230554d60de81bb1fb554ce06180f0a277461c81181c72275549e22b9526aa63038c98293ccaa5f00ec189552d8b7229eaa95c46d095554a696e84a8aa4f114422f8ac48a231254204450f8a22143c2245525891e1022a91cac908b236faa87d50f0951548607280fa9e373c5c3768f1aaa3f0bac203551da61212a2a8dc6a9255e12a2a8cc45f0fde4ccc355842901f5545e00581b2aa2b038c586551388de11b492253378d064cdc43a551181d6214c16954cb821a532a952c30301b64a92a87c86f1025543629d86c0aa174bb4a7455098b3e0e62a83d333102e48daa82c64d0d51540e232855306b54fbe345872127de1c92a80c8430d8153fe1f780bea9fb4b1c3c654fb8b761c42a7cc08d003d53de40687daa9eb15d441454f3a46e53c6a2c8812a9df0f841de53d5a7aa1c7aa76c2e7091953ae174839aa9d3123c25454e78baa0ee2a72d2ed246d538e9218710a9c30cec302454f8a9e1b02a6fc2eb23bd4d069a080f527fd53761258133250d536e98c871ea9b348dc08394d51025535e2bf80910365535693c9234a9a71f043df92b110ea4d62a68c1070daa4ba22a8c5450aa21352a67c00b250d533611194cb8dca0ac2a64c28b0a521ab2a63c5590d8d53161b8839aa98704dc0048152a983155436054bf8bb2) (ReplayFast.packedGroup 6 0x3fc00d84d52c1605241654e2188fa1c1c7108e2f1c51394e39b8702974f2e9c11d95ea974f09a40ab8ba71cee04da5d3c47d09ee13ec2788e290e063c6c7298ba69cef00e4af54e479d26070477b4e1d9dae3a1c0e38e1c9c8705d47634e3d8012002c05541579c7a055caf180b11c8538f60ab8e9b1c7a39dc0fb95e31d0d38f674d8e4702ae57d471e4e4782ae3b4c7438e470946129430a85e09da7055caf14e9b82ae3b4c74d8eef1df20e9477e85b91df618843158f051d16072476f4efd84d212946044efb84d2300a77cc26909462ff2777c1572bc63bf248fc91f12421352769c4a3094a1784afa86151c793a6e0ab8e77abc63bea731c513030a13c4a614e4783ee3bea6f7c2350561379e28e84d482af37bc0ab81b11c3a3b5c2ba81df1df1055e6f38213016e37bc094847f08fa129497a82b12c2608a4af582350472380c2ba81b30022006c0ab81a109d6169426a87030a861cda0abc21308fa10fc252842f031e055c36284b90e6e4a3a6f3c2691bde08447238de704a6380c413857525ea06cc008814e9c8f128c0588211173a2ba45b480a31c85379e6f7847f08fa056405b8de71c760ac411a95ea9c7706bc0d8800b1c75379e701861d1bcd37be134847f094a0b24b0a8def2c163a6c05b82130162044c11d8e030c1a18746f38e469bdf585425282cb059209a409495d504a6577c7698245016e380c2ba81b30036398c1098e470c3a37ba731c4f30292084426a86610b49391e25184a5173a2ba45d48b691c5b028c2e38e469c4338d477b81df1e2d380e7108e191c06076c7164e4b825604a415a4713823e1c4a6fec0c1004a37a631e87a89bcf37a47258e6302da379a6f4ce771bd205846fe4e7782be05e473b4eeb898606ca769c47f08fa129476982b09d9b0b5c95487109d7b038c750c85305ad39c67738e9f03a2395a71ecef71d26072478b4e3b897604da71bd647023938569c892369bff017400f426984d23af46ff8e3b1c2a37fc75e8e371dae074c7504e3788fe11f42528eb51c7a57aa70acdff1d7a38526ffcebd04d202c46ff8e4103b2390c7388e369c7b08d4b0082b52baa58d41654e3b9c7a39041668e3a9d7b11fcaf682691d6a3af40588e369d7b09a475e8ecd1bfd3b4e13182ca9d9b07647204ebd81623ad274bc51302a1396e31e822084d311fc23e84a504d23a5c75e8733051e396c08982311d830b2c1584eb59d6a383c70c81cd1c053ad675a8e5103a6395a72dc4a5058e11fc72d4ebd9d2e09a404c847f1d7a396e089823b087a10fc220842f24ca3b5c0ec8e5a9d7b1294165847d08fe044c11f8707047610bc9b9847b087a1294147828d0e6e188430c93550b2a187c2cd952f017e0d6cad295351d7300440d94eb5839e076474f4e9b851a12941654e9784d238d423f8ef7022608ec0ec8e6a84d309a4b0782691d9a39c473ace351cd6076477b4e7188fe11f4af582352c020ad4129960a9ca73b4c75e4e2f894a1ccc2aa8734907313c4729426984d23b3404c843f094a110470a80851c5e3bac09284f71d3639d476095f10c323ad4b0695eb1d7208d474b92ad0c7a05640c593211ce20b1c41c95f69d8313dc23f8ead1d8202e401a8ea9026e01fc089961904820c4475c92911d4939d674d809904d238bc27b8e15010a11fc1668e751dc63b0405c80351dbe04dc03f81132c3209041888eef1db64a4626d8383066a4a0a760c43f094a10bc05f95eb0c3e090436287369ceb3a6c16680991d9a09a471784f7024a10fc25284412be2186475a960d03e23bbc7298df32c6e010caf58235255a3b040c593210c7a39d416395f310730a5c3ce929110713a6e1348e9b1c293bae1348e151dd63a6e74d81d31d8d3bae1348e151dd6395c0e78e9e9dd70b340ec8e509c5f38547178e209c2b385470782cd1c3138beafe8e2f0c4a13c405f8e5383362bca717c47f2bca38a623e843f094a10bc383960495e700d409b42699d9a11fc23e826915e658ccb0082b52c16094c12286ff1c4359140ee81d91dcd381e11182ca95e73b3413484a50e6a58e4b1e8627016e0844b208af31bdf589c6f78e5295e72bccb2282bd03ba3b9a134c4a3087a12942178e1504d21cd4b1d86150c4e38947178e29074a02dc1088de306c6060419e8bac84d3381c2528e191c42380c7758211059657f4b06963504d20912775c1db2c7e38b2710c0bd1c4a02dc6f184a3087a10fc252842f2bd2188437f87370d8a57c40ca8e2f24fe0e94710835d066e2eb2703ce15016e378c0ba81691c06381c12995e29d9b38747758ea11d960b3476b47999d9a1e62775ceeb1df93b363b080688ef31de43ad4def9bde05e4766564980da591e3b08798ac87130c2d3564188fe5792775c0bd016e11fcb208eeb2c865794b22ce5703be399ab21c47d0e0e58f2775c47b087e129421786212c1a1cdc36295f11dd6071c72d8e872b56065493f839a9dd7128c23d843d085e37cc76f8e571dd606541d2927f1db60d741cd8383066e3542b20c1d91dad58fe3108212ac7b10fc252842f0e661cd431386c4ac7712943158734ac73129431087349e1f0da436695b09da73b4c0be8f0eabe357c430795fcac6f0b340bd8df282ab144c0aa560fac1e3bdab1ac43f088209d41399633ac2a578ab18c5b9185958be28b8150ac5b01540a7562b8146)))) (q (q (ReplayFast.packedGroup 6 0x597ab79c28901c6117c25086790d9a1c34b25887510f221543bf92b10d524a8407d864d28095bc633c86df0b5e1c4443a87ef0d52191499386090e0d19b6336859b0e0d49461f39250acab0f240519654addf21840a3807501520c9c02e56ed8792028c08a94712ca95bae085848cadd3038c9fd8d42adcf01fc1b156a58baa5a92b72c06701f95b8e5d08a3f27022e3ab70c2892cb15b7e25f84c70ab55b76287855aa723131c17284cd05ce4e42b6dc2eb198d5b6696d8710a90f00f4a4356d7861a0c2c19c803709de0692b6ac4bb09861572aa0c58d0c093b2e0868ec91d965502b69d4d304b15b46a6b848cad9f042411642a18242048c15056cd8cf253eab65c1b52a695b2626084cf0b4d55063fd82b2897b053c0a880590a310e3e25e954087170e2c235838ea96748eca599480a4e319c493856c7886610d413947878a521aac3c3885cad8b11449ba56c38aea168ab60c57503695afe219843504e15af6071932aab2b1b34aca56bb899606c2b5cc23d2cf15656aca9416ad6f10bc24654b9894252e2b5ac45108b635aa43bc369078e171c43b8710ad67191428856b1878e55eab57c0eb2cd20a0c99a956ead5b549c9ba8ac4ad570a0c075932a84df09bc35456a9814e5272b53d3fb1bb11e1e3c3939ead4b0fa41de5679a6ce59e2039c25904ba08842858072ad470a0c33d87ef0f7e48ec12c8645042a091ab50c6cf09320aecb4988650f865a7e14f969d83522952b4dc327015212241dd535d8f7e4d72b4cc3210a391f1eb4982bb03521f1ab49c6cf2d25031608480c4ad2f1914a1047c78f8e0a7ab4ac6792892505cb3586d515095a4e15d953ca7af175436c93d70e3d5a4611b91b0ad1f0f1c695568bab660cfab43cd3d165a2a4cb458c652cd2204c96d92792d0e5a3633c966aad172a4c5968d3d2cd2205c999881324f2115c1419481273e32ecb44c0c726295a1e6a4937d2d0b4c0c65d568389ea54bab40c31f1d0d50861e882eb284212a2b3fc4a50dca49b4159567d8b221bc2938d271262559ee141939ea4e31184938567986721062b3bc125048559d6ad596738e0e59c62458112acdf06a414f566d81ba19c4938566b9ca21c32b34c4912ab5599e9cf9665a66a556ab31c147034559862c19424acbf11dc08c560dac1a2b82b2ec7072cb756ac122565985724e02b2bc5bd2caa1d543004ecd840e19e42dd8eccacab16f4aa25377a6ee0b52b29d471075d592e93c92db2c95594607280fb260a1dfc23b92db25a5593e15b9380ac9b041c9b6486f8cf20b5c9b687cd08ee21bab25d44908ee4f32925c0e32606492c9505647a4f24b6c08c8477289159162c6859119fd590622f82890d5558fe08382b72ad509be13786ee8a9714fc2a59318ac7b43540dc9138ac7719ec33c8c6aac6f0b941fd8448ac6b16343005633a4e60692907d29909d6590a8e8d1d1234e186c8d651d18c4a187c8d15023a046100c7e55175a0260e0c8ba50f18976130c2b04f9d9f3a483c0bc90f0a397472c81b838323a1589e095812704e5461e8be91870806426ab0cc40324015856191805cac270d8c1ae86ad89de0c4a25bc3f5092a1d3a039c02b096d01c6038800100e51a9e353841d0d594da624a84510a4e0bac9b486aca973041ca5c48d1919e234400f48eb91d623b400f544787ce511ab07c2b7041a0b42b06d37d14e1582e24a951e9da3049c768559d8d2e5672140c67b0501550e24c9542a537117c94d54c988be53229a5c455269550be075942ea7ff11549ff55d38aea169a6c6d5c51b19571e1e795c68e8b13b43a2553782ee574aa04c48f281106e60dc9536aa47549ca915423889a508aa66c2c129994ebe22f93aea87b117ca1e431d85be0c7214ec4f9053954ce0269532ac0b02340d7537d85824df241ac4a510695066226848f2831580611492e2abfb1b34974556b8f26046234ac3bf077a0c9cab544a7894e0f5c40c88410c091a4634a869126324bc43914df787f237daafac3cb062e0eb23f6c3690fd918fe12582430c7e19d2af8c2e301ba1052ae4c3692b9157a63458448abc70ae4aa1550985c60b9426384bf08c25422aefc6670e11575622c845313e1570617182e707de0e6aa8ed51d10d5568e231930aab2b21cc96386eeaa130d6c1ae807f0ab9540e326922ca9870b8c173839ea913487c8cd85ed24414ee61f6839aa72317741e050b3832604da79cc8bf0a4e227276bd5951401056e79c8ed702b642cc0b88f54a17f568c85f52f58e1a4a462148116a51f04b4ac381db2b410a96152848ca4cb1b7c382510d85ce0fec78dc10d0dbe123278bd17d210207a48a44efd87c23bea4e9c3c31da63bec4d9c9d3078e0f444d949d393a60f2c4d74efb85c60b9ca844ef987d23bbe17382e529cd3b5e79c8f7721a6057c8864ed385c60b94a814ec7832a4ab2758d3b9022d3a6e4f289d105d627f2749c2892add3a1e0538377077539de396948a9ce357042d185710e3d0a76208831085370a7423b829a8def150ca4446f18de211b437b4e6781460462728c46d08ee4baa714c1571d6938767388e1d039a076c7584e1d9ca207547334ba782ae3ad423f95ed2bd608d45d38e1c9c430e5c19c4e1d88fe11f415a96011c392e9e1208ba71c5220947104e29887e11f411a82410c862e9c09a812508fe12941588e210aea) (ReplayFast.packedGroup 6 0x49e49b187f30fde046c12c9655269a026410a8abb15420ad4a2386d789025b420d6c6df021a09a445a88b904460ad436b8277050e28fcacb96d1087610e41ff83fd04e6051c0a484d5035a007c09980d904851b5e9be8ad50cf229540ff86df021a088c15a88b511723b3442f82d710de2b3c3e6841f2de24b6c354939b0e2219142ba859b0b8e4c9ca2f81b309aa2aec30f80912b79078e24c81e100e62a4415e859103c629ac13e80eb0f51078e111937d15aa19e43669595259a078c3228277048d19ce33d827d0d510a6e275855a83c7031c06e8ac52d5a193440341e180e629fc0838a91056e0784535827d01d6219a0f0c07314fe19cc3a38ad3117222d436c895d159e16341268a91117222d436c895d159e083453f82b7020e22dc4598a55035255ac16a809b013e1f343e792790f861eb4962829f053607840f180e70dae00b49d0821e8e8f041cb50467380e62a4453f8ad5289621cc3e286d5020e0adcb4f40d189325a4a039c0d100e61ef43a3810d0dbe392c134910d0512038c4ac82cb12ba19cc4c8c20d03fe30e24aec72b0e0a4f4c9ae49598dbe043415882b3022608c4764926d1d951d1e14480e308be12841378bf318a225744ac81ff0cf64db416b96f508e2040c08287cd0fa23a4c950842b24f24d8c3f78025008e501412c923b0e8e1924aa847bd80e61ef4086828901c62644339c67305ad26469be828901c64c54063956f0efe592c0ff8c3e90af215c61c820f16dd215e101820717911ef6039828901c6593c5f981ff26da0b5c08086738fa24ccca148e9286670374339421784120b62068c07301a20a24071869b06660a5410b8ca1187a2f3433d820302761ef231fc24b09e618fa199c15900e6034414480e308be128442b8a09140a328461e867b03fe5bd49b682d71d264a8423881050f9a1f4493c88090fde501402393af0666498a42bc0730512038c3d4c499057a215a10bc2890d36085c06380dd25763eac61742178512038c34d8fab05122f7cb5182bd277d034603980d126fa1ea414480e3042e1e2c437898d83fe2dba10bc28901c6376410b849910af164416988670f8f1f3c23b93288f531a6c9be873305120a348dd82178512038c15e8dd910de07fc61e40d180e60a2407182170f521f1c4ae895919f22fcc5c7820326da0b5c08181050f9a1f4493c87ef2666046c74992a1277a0264051809f004a331c670873b063e0f9c3bb83bf01a2175432694c919e91f1e07196592c9a30f41018bcc8f530a34144869b04de33e47d58bf284df0a24b2742178512038c34d873305924704146821704de256467c96f319f509be15c96a6842f0a249c096e30f1633ea039c21700e60a0c631828b174209dc137937d1a861b7c0868223056a565c22f837d262a031c06e952f1a661254b2588010a22547c3228d0f2a765972137cc01042e01cc1418c631326263c0718cb9020e09bc34b935d2d0e5bb469493030f1a1e4429b88410506318c1458ba11326263c22f87a9018e037406c80d51a6615b424a951f014e0ddc9b447a9931e264c1418c630d2e4d74b4386d9197230041458ba104ee117c1be92711a661ea43e3858d040203d428886450d461c0c30287192df51f1e0628ba703521634089848502161fec2b6813300f6092c7b586ff1ed11ea636c87270bae06c43d481a901ea42523d4c1b1035208047b080b7226115b6b77801e84df5ba465c421780e60a0c6318d410f8e088c9be8d4306fa5b4c24c85912b2901ce10b826f18021ea49be8c630cf60a5c4c8898d01c6117c2508857249e4c9c2c1872b2d0e4c5406380dd2ade4c149958d330efe4ccc238847508ee040c327864924f24d8c4048073023609742d981f30ad9215e33d8991131a038c22f84a10c8a19c491d929b2d7a34cc42a885707ea125493c9363101214dc91a825d008e1014082813b05d6498a3d4c10d01c6117c6a1964b0efe50a407d4219856a381c159421788be09bc65c81070dd6038c1be869b1802450463182c30cf64fe4a4094b3260a350c3c78645018e1b643f793330f7e1c0cb5193af287a0964395829509b6009410a8217043209243d496b924e659d420181a922ad4da6a238d0ea283300422f826f1972041c4c9898f01c64fec9818d430f1a1e3c3c886970f9614dc3f7933310824d7407d80fd2d0e017cb768d2906fa031c36c898f13261a5c9ae8c01197206a4b43820122824de469984950b1a117c9b4864508061c0c38c96fb0c0a0e2429383672956343ab7dc3c307a6343ca5496f98912044a9b4c49526d210143538d0f05d2147c1f3835ea6f319c4938967926f1450634b87272b0a4504898828d04254f5605483270892511c233535d8db21cac96793d50e0509be6a096f918c64d7465c84990b2209bc3268d3329ab037498a426f8cf6117c91d826f10aa11dca6a46738ce64c4a9aec67b01c60df4a4094b30f1e4d74b6956f99a82117c1be87c704464df46a186792da61aa442a96f7a5b6505ab69c6450c9a34cc06e967904911f1e6a08cb9020e300436784990f8d4c9653580eb15aa0b2c99296d2adeb1dfc999927926c61f4408d825d03da0b5a7d5c2bd0b2207fc8dd91b91f5645cab2fc74b0f454e6e42f86790e0e191435486a7083e116c28f886f27362a8242fc67910aa217c93c92db0fae1c44a2482d703e2)) (q (ReplayFast.packedGroup 6 0x55feabf8cce92a3254c4a8895c87bf0dbc1ef978aa687115c293973d07ae205cb3e9342af5329a4a898accaf4f29f4a258accad2b5a5457057a5a4f2592c9818c58af47494c2ad57a189120e7abcfc2e32f425e7c9e257a185c65264bcfc14924fd53ae06394eb080d0cbe32783f501c6115c250939f01f25064145869f0052202419780472b9e0bda196c49308ae0fd49ba9423101200c426e8503065a14cc17b979d8fba20b2bcdd2371b895e662ba839eaf2f162c37740c581aa0312bcaca4914f2595453d5793884e0ec29f9d3f302255e4606e8418af1f0dbc1ef94a8a8af128cade9346a7af09dc9cf4bef8132046a483cbef120e24249eb41318e3e16bcac0811908de11d42549485026149361f0836f2b7a128c18f9457268e167417f924ca68f135492e9346af1b11bc254578b85fa0e6abc4c81327ed56063c892790fee204cac054e786de0f84a73578787d2539abc2c7030c8a5e0e202840905d2031cbc0d6f907355dfe06e967126a15df69818cb6aa1f115c33c87112a1e16ec52455418a5255023c3c45705161e1abb2c3d72ec95dee1e78d0a90ef124443b568f87aa5a3abbcc5c5280d4ec629493b0aeef3194a408cbaaeeb1b644be897912b928165028702a5b31b6439592d8aee72a340518a4aa8c334c49fd8cb4a12b1b6484a472187da01fc20982fd0cbe0d7c2a294610aa11a463488720aee3345c9fd8cb0aedf160cbb5576d86de554abb5c6050402292abb4c3d707aa3422bb3d5c113355d961e58d2aaec716bc0d656b3825604941218245018e5acabb0c4f506255d7e36c898b13122572baed6871a3d5d6e0868e4a850328dc5308281151d55061059540aeb3549cba697552eaf2a64a898a60aeab4e7c99988172e9248dc68d5753818e54c2ba8c0e305162ea49fd8b88ae9f1f6451b828316ed5d360398d1ca6bb226444b935d15252b161758ac4a93b0dbc743949d07750a7601d829cae97051c02e5749acd201caba3c2b72e8b083416a445b87ae116c9a157438052026c438c87100d15d0610681ff14ad5cee1eb973aae7f214416a573d87ae12bab9dc8132b6954c6a98939f08de5992b9cc8110f495cde2d99406ae6b0c5cada88130fe6520ab99c073176d4eb6409881724f21fbc9d68116a1e343c40d954b1a9621f52a4cd45f247e1c1a442c3e32931220e143828924ea220c442869726b9492e033924aae63029c92956f588ae5bd2b97c0eb02355bd63e687d525b64c24b7a4281891e0a02b96c5570e6d5cae0b29606ae531a8c30257278faa214c98480eb246e29a2b0ac1472c295c9696d9279258a2a1ca248477022d5c8e095812905595c868568312ae3f4df463e571d840e2932b8dc94f129a49b466747018e561b6438046f38d9e125c96382bb0de551461b9810f28a15c6618b83c506815c5e38f960125e1180e1e68317014616f4301571589ea1692b89c04324c55c4622184330aae5b9ab87c3c701465512b86d23518b95c2e26185a499c75c2c1eb83cb19c55c2e66183cf19914fce24493f324ad5c2626785a4a6c30c5c9b057078912495c184839aae0b0aec37a563380fe155ca9d82112c653e9602b8fa4ae07124c97557018c4e1ce2b33c4932ccd5bfe62d9481196154160718cb327f63492228c4512a095bf607180eb14e15bee013811cadeb54aca2456f3874a2b02b78c1ff04122dcaa4bd49707355bbeb068a84addb203442356e98cae1f2429956e3820e48d49818a70ada7541c9cf54e5a9ca4c0ab5ec4970c9a4bdab56c3ef07415a9eb3a845724d6207c3eb88170fde204c9b192790cf609f407593a110ba48d412e86ab05ae046c3238103009214140b381ed2d47088494981408a431484a03567588ae49ac40f87d7102a4b1c40987c30926041c15c9674ad430d9cafa569f86de0f8c1ce567d818e5462b3ac6cf053e0b54b2ec1bf0de9565604c8118a7274e4c16c47938f26045aab5c6cb0de952861e294a0a737115c33c80e32c963944409939b2489554622b926aaa7b10dc246551f85fa1184433807706b952ae24b92f6a8d351a46ab852d177151a629485271755502e1449530a80b0a249c053bf90a24ece10382d4a7574b9493553a18cf603ac12c87c126124ac49d047d385a61f443e9885290bb19cc42a885d24f24c249d0d235273711bc255526b892612aa3aad39924d61ce2301c6030eaa0ec29bcc19d0ac54da6103936ca657126437a847307111f4e20f87d2a65309f41448a70a64b0f1ca05530588ae09f4a88529b8baa472a939c2cd232549c62288495080949b636c895c916b22d4246526b8e66184c8e5c697058252ba8abc4f5061545061b48317078a028c1d750958e564eca7d5c6d90e563da616187209ec304ec61e4ecb841e4eaa764c31f07ce584a703c499057a54f26fdc49925ed2236337866109a9222e36c888b111a257261cc7410ed128260518a56940b19143524959818e092a45bd26b0d5122d6372967f05660dee2bf837a8fa71fbca3447af8f5e1f4a459c3c32395219e1728dfa8f7b088c3de485f83fe0b5a403c2bd2cf91ef614682468f5b592c6a74365851a0d923a3d6d10431085632294b283c71d9c3ad41e18fa20b5a0d6c6970e3d01ce0398a9103c2078c56981ad14d603ac13e867b0dbe043413488b51172295499281ff12ba0b5c56787cd0fa2) (q (ReplayFast.packedGroup 6 0x351aa26c8172666205429b821508ae0fbc9fd80c7284a123c9d88409080e191417483a10b3e167468a8cbf152e2694a9d8223273e09dc956542590264b6c5478cb726fa5a3469d53fb87de4c5465b93b1197e5be49aa53b1891e14dc22b944c8f7f5d9c22b87bf24d612bc1e193b1079650949fd89972eca51ec1b795532e0d4fee1fc885d152e269469780e309464c441b795bd2b76554c9fd93532e0e353c98c87b0a84b535465d885d197d4ec606e92a31a22217468a47bf81ba4a8ca6a8813102a205c93c92db258e1fa4292870128961efc9d0d30315251efe08380dd08ae0fbc42e931f0f7e1914989841908620ba49818a9929ce2a3418b83cb06820cfc02f852d146e0844aca80bea63f4c0c54b485da6aa1224a3d47bf89261b3c37785832df24d4a380d4d514ea038c409927901ba044c08081168a4b204c93c8503996211a69818a88842b1c0410a825b84b609f422b80eb28490cc610682d684b7115c42e827d274218f4075885305ae5a9c33d84a104b612ac91b84af08de11a491a878f0fde1efc21586ab04ba0cc426d850302ce5ba212dc27d05ae19ec0758813102e49e49b187ef290248d408d825d0d56040c02481ed04121414b5142158e02544c33d80eb042a115c250825b018e0374292894905022a3c44b889915320fd424792371026205493c88090a6e52049ba8409080e29d454b864505d2580492793110b322a3418b8a8907da01fc2a8835e9293115c14195308a4b115c5498d3505065b4a12dd3152dfa149412d8a8f29b229d212dc67b08ae0a0ca00825b246e12bc4c589891a1a0f0c1e78d2702264c441b7831f1d0e04241809553003d096e33d828328024c5407584570942204c40b927926c61fbc999948104b64ec4a1e939f129232dc1fa8809008e498c08292348a4b115c951852514ea2a24a408dfda5da5cf2292c4010cf603ac141934319625bfc08394b3263e1e3cb8187ef26661efc9d7943d04b214946fe56fd8cf603ac22b9777152632ec3c792790506041ca5987ef26661efc409931f0d56136cb81943d04b24cee91b8dfc92570e841ce841126751c0610a8701018e037449595072e0a205c9e793331d265bf452f570588ae12ac91b846f14d2038c144936917b95bf649596fd2d56541c22b8815102e206429b933310823a4c534820d091e1024203864505d2493c988858314ce0f3c30085bd148d3a4e0718e92adfb115c37996e38512599ab55d7ad14e1541e5368c952653038ca838e9292570df422b8c6514c2318424792371026205440b853726661024203832f05d20f3c9888c5e8e03085422b93150e024ca449596ab246e5cf4b71944514d209bc62756e3989609bc53156ab842a4c54994892b08ae4f3c52f963b81c60a24a12c20d1d414f3e40f87d72e8d24ae4958a6d280a314a994c215262a1c0422b8c65265248dcb9e8c61288a316a994ca61100b044c080881324f24f32380c45726521c0410688050f9a1f5493c930924d65b8a994cc65189231a415d858b26371b3c760c49324d6495437a4c59890e5092202c48f080924be1b7953d078124ae15b8c52900b0b54ba382bd18ad1c066299675194d0cb6367858b2e09085622b832d0b3e0854380885d0c8a1c1c24393548e0308541969355090e1224210859f28f64b6438381130c8a031c3808c5914e60a2498d4701a73620f45344421a6aa1224243859f262a4b6438382391d81085619684212a264d5424387010b3e4b643838a99042a3302380c67b0b3e4c5496c8707018e2a6432296aa88430cb42cf8457125e24ac1f7935514c20e84243837101c6108462493fb18d61c047d584f926bd108698a8707018e1044322880518c10cb62f38457065a10845388a972dfa214c13e885f14b5108621086f3ad4e115c93588150a6e124cb3a8a5f262a535406396c514d1108622b926b102649e41be84a114c203ac33d93cf29022a3ca6a8a74865b5e2c196867b0842315c63493292c9d1086196867b2f160fbc22b849324d6205429b84210de65edca26c64d2f051bce6308c490c9a1bca210c45724d6205c99987ef102649e433d83ef01c6037495184212dc24a84625805f277a2dd45f7c21117de02fa210d2a308ae49ac40b93330fd21fbc40a92c7102649e4249867b08420fbc071963b18b631249de81070d9e52e45bb811506ce084404c9353017e5a942c1805f18be1bbc1e5944c865b5e2c19697b52f764ca422b97b9246e593c67857b99026205c93c93332f7250acbd557bb98d234e4a6c8cbeaf6b0cb4bc580dd25465ed4089932901c6115c08097b90f1e49e43f7933310261aac07e84af067a593c66657b9a46a5b8eb718c56af6b115c6348cbf1a2a52043c792790fde4ccc40993af287a0cf4257432daf16038c2f3837d08ae1284935832d102649e4bda977d2f6f5b84b538c4eaf6b0374bd9c1132f630404b8157af842249fabc5c3ef0bce0df422b94d5262a031cbd6849324d6599cbc5881505120a0c34f85372f063182bd6c4572f561dfc9999279102e12ac91b846f246a3262bd5c0e31d264e7c1418c68af17038c22b84a1065a599c144828318c159f698484aea9df0dbca77432d88ae49ac40b87ef102a14dc409864d0d4a1aa4145832ca79f115c93588170fde205429b88130c9a4f3a9bfc4a326fd4f3e9e7832d0d49) (ReplayFast.packedGroup 6 0x4ffa4b9c45724d648dc5cb48c781c6104c409881524f24b14463897307da333a463c817266633a2209c457273619e49a78b9715b248dc4c4840fadb2204a1efc69b0d321cdc197845707be491c2078adb1192231c2098aa92e7a207c3eb94d50e435d1c543441387da118417e92a308261c84a1f93d100ee037a207c6990d361cdc1ef9247065e0854144840f27fa0cacb2793bca7fb0854197869b0d321cdc1ef840f248e115c9fe84ab08de511414480e31b024da460c53fd81c6204c40b927926664b14abf8e92881f115c98a80c7081e3a4c1e193fca48f0fe422b939b0cf2491c25584af08de11b41e1870d10f24ac408c809928ba5cf41e588bd11762af4251931106de554c18383090776495c192946ea8bb0cbcb7a939b29aa5114551974714ed491e40992db28921b2c9a843df865e491c1ef8ae12cea535454343dfa48e1a6419784570512517493584af1bbe0f3c9a18dbb07be56f2a2ec32f0512038c92386991026205c93c9333258a3a4c06392a3262a4ef66809343199d491e34c8457273619e49a78ad913121c4443c9309095e5cf41e795bd07be2b024c4c5bb14b51a6619784570d3249ac91b8989172e4d541b79247159a0a249de964f19e54ef6ba99314a48f115c255846d08de48dc9cd8ab9289221e495893bd02312e5e565939b1b99262642e84570d3212bc935832f042a53544c48ae104de341a4c4d5c107de4e6c33c8a851186491c04c80c501ba4a8cade83cb15824c441b7955329de0c2492b85cf003e06c4049469987de0cbc22b8813102a205c96d853726661a645cb93550b3e121c244836f07420ba4a2e898928523a4aa35c457273626264c497a6a8bb115c98a80c70e0e3a4c3229525159a2ae4b2393bd8146294a5cbc699102e4ccc40992db102a0fbc1978973277a2e5cb4d92db273619e4b238711013216bca778ac128ba296a4b9d2db2d2a505c9d889732dc233ca5cbc32f07de59dc34c88172666204c96d88152b8204345cb93bd28d65a6e6748ae0a8d74b6c9cd86792c8e230c388924d2de54ef64b98ce9ad123a4a5cbc69b0e664ccc1978215049a415c14b853725b60df422b9315018e3a4c4b98acb2dde5494a0c96470c9e02149414973a82e4ec4566469990ba204cb51969b10264b6c40b832f042a505ca35869907964ccc3f795c107de0314a6a9675150e33a44b980e325424ef4988836f2aa6017c5cb8309003e084405380bead371a6c39988132d365a8ea6a9695a5b649e4b4a80e327364b14683569bad360cbaab5d353091a160cab5569b87de0af48f856778d3256f66c3939b154d1a6640b933310264b6ca0b8aa91d265b840639315199d103e086811301b6035c49583f90dbe4c9c725865f0822103c1cd943f08f60b9c00f8861247e1a641948448a8c32a340719460ab772a240719770935726aca258946a9732e24a258ba8a54f124c953544d9a76512c65b5423af42044a9fdc5d50e714c361f7859f07420a7438349898e0e19142024701996e4df469d4525825659da1a3c6cf09262054963881307ea1934a1194b90dde0ba4986432f842a031422b85250e020cbc91b84af2e7a26244c58d0d07860f3c693931106de0c7caa98e870602007a197c5250e02115c409881510324b6c29b8841065e512ca2683470a4e0f5ca738a99151e2a5c24786d92b76031c204864527f556ee409832f0a4a1c0440b87e9103221041a394e7151e123c1eb8527020e115c08995b3067e0ba4bb797a0868f513440992db065e512c40c8841102a14dc10a85250e02031422b95bb112e226454c8a89151e2a5c25286970db20fb424797830c8a1c1ca4c8583068e0364a75837306de0e5400f8a8d00ee0f3c1af851f2ed50d1e19083ed1132225c08984850912042c1cd8301250e2184aa9814d068e2a3428e8a4b079e16bc1009572ab77204c19794e7a4f24c0aa26c525102a0cbc9a0c493065b4b1c196432f902e4ccc40a853710260854292870106fa115ca2683d72682539c65b8a75091e2014063832f0811281634d870b0cf21cdc502534187ae205c3f7845718b2031c98a8cb714ea19349a0544d902e4ccc40a853710260854292870106fa115ca2694e7196e32c453a848f07da5e0c40280c729d60cbc1b783cf1969539e40b9333102a14dc40987010bce0df422b869b26fa4c5439b80c7284a123c20484070c8a0ba49939311152e34bc1e7832ea89b205462c80c7262a32dc65883ed2761316624988150a6e115c9ba94248e03115c06e92a30e0212bcb9e83c3079e25f44bc947b2e0e5a6c68547019026205440c927925b64b1c42087012896316429383d727424c0c54c8a970db219c49fdd76f0e0d4e86249832c98b3037495184688f7f0dbc1de452588ae1efc292926b095648dc237846d1a6a2a3c69c80e32ebe34ec33c92448a4b08543df881324f214949fd93a107de31629fdc81325b61efc9fd8a9319764df4b468d48a7f70cac40b9333102a14dc409837d08ae0fbc9fd80c701b25094442848f2762102420382e90742167c54b8d2f07960cba292c81324f21efca2682970a4a0fb49d08c59902a14dc22b94e7091e4ec498f859f26aa3164bc1531f902649e498f54e7902649e4a59d303151d513640a8537042a1efc22b869b289a32ec6888d3526fa4c541f6848f29d64ec439b84872f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4404c886285171b7c1a3829708ae1a6cbaa827705161bccb348813102a5094b258537293e2ea44c48d172c661cda379cd251a36592c96a4347a65248dc40a8537248e115c34d9759293e549413b974f11761914b198e52827b0d1c09e86f313450d1e379813d197e115c10a931f068d04f610a813d0de61eb4063845701ba096cb55937d172e25cc2478813102a205c93c92db0a6e4ccca9284071d26139432482dd11822ad4b0682f50cf2591c388944908ee1b4c08b80e901ce296c04d97788f5b115c1a38813018e037454b97ad26fa1eb2379c13d0de62914b3a80c701ba50aa522c6f3027a124c22b80c724d6205429b9375102649e406e8807aefa230a379c13d100e031c22b926b102e4ccc749881325b6505c24988150a6e4dd406e86f326fa2b32403c49308ae04f4063926b102a14dc9ba8807118703745474807852e115c063926b102e4cccb3d849308ae031c40a853726ea037462c8c60827b230c09e8807134708544d18ab5150a296c248810710a24ec24d1c0e30512268cba48813103e49e43eb92c510be2fda4d1c2892c9e336a461c807027a085422b825b134623144618ab52c1a296c53884910cf25bd443b80c5044612aca4e8ac11026291496d9647051a1c4404c82430b5e16ec0998ad9134f0fa434a49a3852e115c144939b134e4df44d18be4934f4e6c144829708ae311c4d1d3fd10bd201e98a845724d6207c3eb813d2cea0af49e848058c8a201a09ec21508ae0d1c409881724f24d8c96d87ef2666201454b8c072d1a353c9818cbf01c6268c4d3829726fa31a4bd5867b050648eca1e825904ba48d4012863d018204f40829568900b124c22b8215068e20549639315100a2a2cb498a74a93b0a1c9c4540b90a20b5a994cc612a2634ea923cd252a26317245dcc5b2a26345a1a3d26b09561244691432f85124d0a183c373012508561a3832f042a115c062924726520c1c08394ed246e12bc1e188bb018e037406c940b115a22c4563973d079e2a7c55c831f293922ee22b84af078648dc36c811309120e741cd859905c622ecb9e83cf2a5a081ca87954f115a2a7c55c866f0bb25e3aaa7c11309120e6c17194450612226c54e9553250d54b6a968a53288a2932a96c45701c60a24429960e91770f0c244839b05c654b4aa7974111762b1cb83963f2aa6028c55e554f88ae038c144885310bd54b61378a56a9db0c1c197881f0fae491ca6ed747102649e4981881f0fae4ec452b466fa932198433753b1856e4ec2337c4d50cde5262183d329068e1b64923821526fa1a5c1978457060e031c06e948f095648dc237957ea91f115c40a8817103e206429b93330fae2104749945d150229242479525040e4bcc20386450d460ba4383954f291d0c1e0898101060e55fc91b8813103e537493c87d704ee53b4979952caaff29f46768bf101c60a249b454dd8a4a044c080881329ba49e49e68894a9bb044c080881324f253b4183881f0fae5174a6e952d25e64f341438a34aa5b201452454dd891e205429b881324f2044c244810108ae4f3408c8a49014629ec1f19553073a5e1437f94dca9db4f34540545d94fa33b45f8828925e50c1e089810b018a115ca2293730ce210641838309086210d40d782e329da092cb13945d24fe15b493c8ce3276953b6146821324fe54d2a2ec2e30226040412596272f3e49fc92b95612b2a01729dec3fb29d944f60e3913ca653491c10a8347065e115c99481072cea4ef406380dd28162b2c24792371026205493c85370232101c174931128b94ef699496750d361ce434b845702261224245871f277a12bc1e1839b073a13d4426550f81c60a24b2653bd9026207c93c87d726065d1c56c5329a6fa1c2c12693bd018e0374a1596ef265233c2a15c457092649ac40a88170a6e4ccc9ba8e9314f9491e1a392d9065e491cb3a8107068e115ca1580c701ba543c91b940b1595543e0838347102649e4981811901321c84a2ecac10146296aa15d6750226041c22b848928561e3493c87c50f9a204c255846d056e0a7c16981a90512296aa15c1072606046452d809901465a9456053b183fe0b52923c3470e160cbc10a824d07de491c91b8813102a205c93c93b126665bbc749942b2799491e9be8457248e4ef29fec7d510a64c24071926b2ddd4f4616982d5051207fc52453bda6fa044c385824d02024ef4249970310a229240ff8698a77b5bbc5fb80e3051207fc9b65247818e037453e96e319e1231e24986f48e431754a774699857a0b52209d67d10f10f7e93592371b990d1e19784570d361a6439b83df068e104c4638adb159a48dc40a881f0a6e1f5c4c48720918f115c4639247246e5cf456352479026205440b92db0a6e1fbca24944b08da1b2c6748a8107ae543a674c457131228142938ac6918f19e422b88c7095648dc257846f08da2b1c54f83cf0e1a2ae443c836f288e4ac4aca48c78cf2115c409881525b6591c29b944b0e220264463898914ee2a04929952c93134c5499380c70c8a5492463cac7153e16e49298ab888270cbc34c83df27360a240718457082612ac91b846f1b8e4da461b4413902e4ccc74980c710090d1e2098973102a14dc4638ae1159a124c1a396c52d122a1a463c973102e4ccc3f7881324f2104c0718289118e4b1474980c7262a5a546798d010c9a) (ReplayFast.packedGroup 6 0x535408686df1c962e9c886804708ae096c140937d12ba4c5406395072e0a205440b881f103214dc99987d710823a4c5348a652a4a0f54322924f0b06291c103972925e50a0609e86df021a011c5d3821508ae1a6c14080c50432535498a80c701b2509c22d84910956204c40a881725b614dc9998e930516140c39b8989159a294cb668ac68a07115c24884ab102a14dc062810d0dbe392c88683f10a0626242888645249e517c2ca859b0c321354b688321085a0d6a145c457092212ac40b87ef102a14dc08686df29aa392c5d3910d0d360a2c39b8989159a33a454f428b88ae124425588150a6e204c96d8503293e14445268aa90c8a19e43889647051621dc2d780990d2a2a72281c457092212ac40992db159a294c33c87112c8e21dc2d78099134e2ae222dc10d0dbe0864a6a8e4b174e443422b869b063a123c91b8813102a205c40f92db0a6e4ccc3eb898908123a4c39b8645156e293c927945f0cf21c44b23949d0b2a166c31084d503e207e451d96d1029239ba18ecaad2736365a140c04704b604f436f821508ae1a6c0ad84910956205440b853726664c5406380dd01b23a4c140942713121444203949f0e6e191418e83f12a76493c14a9275146618841049174863b31ec9cd8a628503326c9cd97a882b7321c9cd8a64808f04f40ad86d905022e9c10a84570a9212442558815102e14dc999845b288a140c1fa8525018e04442888407277a1914324864f05ba0bd438187070e565d74023889727ae5aca023c32b018e160c18e83d501b2035422b84910956206442088172666204c3f99279008e1a7c35285fd0c0a4f34b1481188d4b115c29486a32eaa28da34fc07f279a045c08c8a4b01c20264b2a9615151a007c283c3e72d01011e25081050206041c4a28a7501c64e7c07c86a30d3e17f44048507008e5cdc5f4431d87aa115c24884ab1032210440b9333102649e425086a5020e52049488a610f0e038c9cf80f9022a2024351804300da17f43ac83ab0a0e0c72352ca752d5e3122292c45b0a06115c24884ab102e1fbc40992790226040435286970de65d7435387ad0256049444b852504920a3432294c911ed1eb61ea81130202511422b84910956206442088150a6e204c93c8ba70f5a01f440693cd2a8228da406c28d026600fc12582e90c8a49c23d6c6970226042c24484850202204c93c869b10c24a1c9ea93cd2ee60462379c5e7279a4d72352c1130202115c24884ab102649e49e6923514c1140ea22845709221bca22dc457092212ac409927908b61a9406387ad293e140a403d30319611eb622b84ab102649e440346a7902649e44a5930311311a96089810108ae116c353975d07aa124425588170fd21eb4352852705d65a2a352c101102649e435247ad88ae1bce255881324f252cc65b46a789221b64395975f2eea5a5c381445b88ae1244255881324f2205cbbf80dd28f659b4395810104ee5d7422d86a5a79a2a222a4c13d02b61b641408215196626044bf8a8b12ba1a94a2285488d4b5d7465984571a120d1cb9e4549a9ca346a1a3d4e71025056e140813d042a115c25086f3092212ac409881725b64ccc0ad86cb090e122cb38947b018e5134a4f83f52b760d1c056807f288e51841b48479020e29d4ba8939e868f1bcc22b84910956204c96d848b28f6513440a85372ce2031c20382e90a221914a4f95bb07ea1b6c36e86cb10c626ac34d84a1068e5d7439b87090a920f9ca3083692b6211e40838cc08a930ba41af8551241d0d1e1f8835f0a9214f49e2415b850204f410a869b101a1a9c45d807d0d36203445d80d908ae1bcc24884ab10264b6ca2688170fde205429b834702b65d7439b87030c8a1014174803f02661a920adc7ad05d200f493886450e061c1c12582490c421864146826102b652e245dc4570de61244255881325b6513440a87cb0d3656ec41dd421107619148ab87068d4f115c10a82810de61244255881325b61a6c09e880d289a218c4d588150a6e1f2c1a380c5284e20ecadd86a7017201dc05b807f250e007c06385110c8a1c0c383945f0e6e16542cd8619026e1354a9a832124de0d6a353c2810d36115c09e82150de6124425588150f96204c96d880d289a509c41d95bb10c626ac40b87ef068e1eb4bae873707aa1c0c3229409018e1a9c94380b301de5854352d4b90a521a92431c94b289626b2353c69b0e6e0d7c7d6851f140a1a9c07a8a988f5b0fc43d6835e907712441e8942105d6191438187070e6e160c310861f0716464c0e991de901b5dfc06e867128f61cdc38396790216165431096ca8f5b147ca9d86a50c8a4e7438146a58d4a1a9c33c975115311bcea828a8a868f491cbab9669102649e4b258cc1290231aa145c6df249e187c3814281821a04f436f8e4b174e443410a845709424c5406380dd01b2509c145937d12ba5d741a388c314c22a2c14083f5246e527c075867b07aa204c5448809281249e43f9807f062a1914b008a4b2caa2a3408d83e71d9202641af842d107615421a3c4570942038cbaa89490fb224b44948c6118ba0fd491b949f07aa204c40b881928325024999884105ea0bcc32286490d3e1a8c07c924f1012160c02385fd00da141c3ac831d0b622032145c0dd018e0a2c4618a8b1532292c91b949f0cf221dc4098a89151a4b6cb2383e7063e)) (q (ReplayFast.packedGroup 6 0xe9e6a58c0525163512031d4d508b20bcc40a8537262a2e9c086829707de018c6a7870109260d0ea758481090e1d1a031c3ef01c6116498a80c729aa0bcc40b933301f2017c40a853710264b6c93c834306d6018c69c8c07091e53ac1b78e512b9634ba031c45901c6124c36683a72b964ba4b35870f0236041408186810b5e170404c809f29de349c4c28983173a549403180e0874f017c5ff8b69080e019c1748bf906db154c1af436b87de2fba1a1c2f3102a14dc40992db008e352c6028d3709261b34ae594eb06de34b2198c277051e2a546a5831d88b2599a177d315018e535402382ef063a038c22c82f31026205440b92790a6e4ccc9cf827706861cd41988d4f181234ec249840702360ba405193111a610d0e22c82f3102a14dc40992db24f2038c1f783431a9e302469d849329d6046c1b7962a8687038c9ac8e510e1e046c5eb85af0b8e0264a778c5e86630bcc40c8841102a14dc40992db0fe649e49ac8c6918c2319424986cd2a4a101c32282e90d824c4428f8c5f079e51fc2dc95b1074e216a18eca9711862a6496f8a6085e748dc9358d3885df319c6a68d4b25be34da170c065019603e2150d35914da29c49458a4685033a8c24642278c9619444054215a46e12bc256845909262b2a073c6e90b9e039a0adc0e3023503a622c926a81cf128c1b783e12a7a5032070c64b0ca2501a023c13d042a011c140815b01c203a40738107288a115c113849109562144a6e428b81b2044a113c107044e4f3c91b8aad01c60a249b48c1c844f3644a728ab081cf0384a2286d908ae1cac381864501ce220c15b87d281cf0fc4b8880e71f5503a609e8215008e0a040ad80e1288a115c0748227092212ac40f87d705160a841988ecb14690a865408b910512082416b428b84b6511436c82270516031422b84910956207c3eb88172666205429b88130fe649e4195815900fe0a841988895112229f4a479795018e0c7c1f38e87101a15b2150c4571502258c4b08ced01c60a249cf92a1279a046c08297128517115c24884ab103e1f5c52f8c5305124bcc5ea422794f2335c6698289246e207c3eb92f317d903a6070944504b61b6422b872b05e61c1438192cf0922165432284ab2b3a204c40b881f1f561c7c3f987ef0fae16bc07388830d521094a41885f120d039e146963281c3096c36c845705c20a2c08380e106d612442558813102a205c93c87c30f9614dc3f492c526060464213842901d2039c1b683d1044e0bbc1508a41063a28f2177c159051a59b456388af1156294c293809b067e0d0c177887086db115c12d82e106d61244255881324f24c0c08388512e8e2a8a1b5c10708ae0dac1b6946908b64eb4b9e8ab124962ee222dc289050e28ea1b6c36b08ae0a34b36836d246e5cf46c8436d82b2041c22b8813102e49e43f492c52606046421380e901ce228c44f8ab107ae149c527833f2e860d0a1b5ca9b1aae543c1038c0a81c30a2c12d82e10d2e1b645d384570d361cac84a977f0e3e119c2d7836b092212ac40992790fe64b1498180e1084e58dca4188a712b90dae13786d9114222944ae428b84b60b8434b845706d60db424884ab103e1f5c23c828b04ee0a3416b820d15021e0c5c8428b87a2115c24884ab103e1f5c40b87e9102a14dc3e5881324f21b64b3685110a4e5174175828b08b514461e88491150233b49e682eb08ea116a23cca7719920cc6144833086db115c53c963b19ad0dae36c870b0e564254b8d977f0e061c7c32285af05e612441e897352842337a179c6d912a10b8636c845705c2041c17984910956204c40a881724f21f0c3e585370fd24b149818427085203a4073888b14c6089c5368a69063b500413b966c85e71b646368933126a29944ae93031bfa3202170c6d908ae297c6258c4d124a249c144966907a2257440b8c530fd2149ca009343084a4cfc62742a1850e14b49d6422787a2124422b82eb2842116c324847305c20dac1b682a1044d0a2e23a968a84c30adc1694227891e115c202840706820cfc32780250a41056e0ad8281008e04f410a84570d3612841138261092212ac4098817103e49e496d93330fae0c74195828b07ea0bcc36594490a22041c981811908f202642a442f3808e0a0434d8215027a056c113845704c21244255881324f24b6c18e828b0656207c3eb881726660bcc28893030a4915261b38369288e2b0a292d3b114b91446543897512e2038c1448e93279a4f8408d82d7020a010c104926285e7115c24884ab102a14dc3e5881325b64e6c33c94d128921c44b2386d10da65c94447889308e616bc04c80e901ce494453d83c708b60bd41798503813a170ca03445ba4e259841c4431d88ae0854140869b027a056c1138261092212ac40992db24f20c74365828b2892116ca4f80c72ce10c7622b8261092212ac40a87cb10264b6c93c869b05160c7441d845b95524c0c667431d88ae1244255881324f24b6c14588150a6e1f2c9cd94d1289229dc23983d105d60e242c1946a85175e9c9cd930319e5098618e848f246e204c93c826119ba4c0c55b4261a736534453c4227aefe0374a2293730ce259b439b8431086659e420c824905c604ac11382612ce21c1c33685950c1218646f3415b8502011c10a845704b6056c24884ab10264b6cbd28a5f289629ca140c215027a) (q (ReplayFast.packedGroup 6 0x205c99980f9102a14dc40992db24f2599c13d82770d9a57f49a7870f0236041408186810cfa010c36b883d080e191432882dd05d200a498886f30e03088c1f046f38d4e2f6c9458c8a8daf535498a86d704460f8432282bd25951b5e5ee928b19291b4e1b7944711091a9e2dc85bf127a501a296cc950b7232221a1d315018e5354179804706862b5c56f8ac914b248dc96e928a8687124c07184592ab6205429b83431bba372c622840704720ba49888db88687124caad88150a6e204c96d84590d9a1c3c1a1840705d24c44296928b0a7236da296cc410b7230aa1a1cdc3251630ca179c06305e60d0a292c72d27310bce37295c1021a011c9be931529aa4b6472580c705e6149434f84590a5a32ac352c27b2a611a7e5648a59157e29bc91b80a301d65782292c72d0a4914b624980e308b214b4b33955b04f6204c6468be324f219b6051811a86870d0c03145398d9a572c1ef8879083e1086984926a87bf1b4cae5436b88b209eca884343821a2e9c1a186df26aa108424082232da20ad21a1d4d507de0f7c1b585391596123c1a1453987be0daca6a83ef008e124c353834315920a3c347866d25c2115454f4343889a0d0c91b436ba62a036406a80c729aa57041f7810d01c6116434f86a5044614e4147868f25c22214a4b848706e6392c00f886104e63944a98804f050a0daa29cc45929aa011c2908dc92ab60d0e29c9315174e04341a143dfa62a53545d383ef021a0f7c36b8acb089a123c91b88150a6e0d0a36bc3df29aa19b420f841d089a294c4568acd05e61b343868ab90da721e4051942c8cdb124c5d3810d24d62054963866d24d6205429b881325b6124c98a94d5174e0fbc0868e4b04320bcc36986d729d51b4e5298acd1572171c368c6cd0e1d1a9ea6a82cb2e460bcc353844d14a629a45668ab90d9a028ca1746a789264c54a6a8ba707de04349358813102a4b6c29b834314d24cf456643df8e664c5406c80c729aa0fbc07184590d3e1a94147868f0d4e1b2c24393530736525c304861905d21194bc786c50c8a0f7c07d80f9050a017c1b543df8efe1e0499992db0a6e205c20283df1b5a572c61a46a78d3e11640719315018e043472582f31ca254c4142836b00be03e41d3c77f266649e440b83a686d753543538813246e0f7c6d68c35178e572c921836a8d4f49e496d836b16e62f4cae58bc08d4b116498a80c729aa0b2cb918e512a620bcc13d8caf1932323c5f2923725ba572a34fc45901c64c5406383ef24d6204c40b881f24f24ccc3eb80f900be046c04c80bf03f61a62336c483090e0af4ab5464fa62a036408686e51c96535425293bd26220dbc2eb88850bb20bfc9a3463780be5042292d31501b2035408686e51c960fbc25293bd27321a2ca4585d10b9a4becb0097171086167436086bf26a618dc1498431086a0dcc05b80b102a237fa1d7d485075d0bce98a80d929aa5704086924d110908c619283ba80c708c40314239879e028c2de9581023508c69be9315018e08c44618a6114961134247923701d6204c40a92790a6e046c20380a305d24c445464231a62a031c08686e51c96535425293bd008e1494345852d046208e415a8459018e54c413b80d9277a5b4421683fd09020bcc12286c50c9213c495642f39ca21164322866705e6204c40a92790a6e4b1c9e6952508de34e4bcb8d348c93090409a86c51efa1bdc18897988473116498a80c72a6209dc02394d50a4a03641518239046a54d405e8213217e3df444285498a925d94688454987ae5dea118c10d0dca12949de8e4b262a031c02394d50a4a14b4345845901c6532c159938b295e08a411c823105e6205c99980f900be15ec9de96d11ea610b436286f70a1a084c2ef83e3017d14b622c86e50e5a39dc2e885cd25f654c4b0082772a01149622c80e3180a34dc24792371026205493c85370236101c05182e9262234b2290c493091e3722288c5bb1ca21c3c43c8479a6124ac41d3d55b08de4f32198c45901c61a0ca788e5108de4912031c0630dbe011ca6a9315018e0cc46a68a991a76199c9c18459091e48dc9278d49102a20642c185371082101c17493111a620f3c604820129750cc65d3910d262a043436f8e4b0662230c54a844d091e199ca78924f14c21684111828f0d1e526495682b502925b4421d827286634c5406c80c7174e4434a6a810d0dbe392c22c833104460ad4a988277074e199c347924f28be09142d08599026e5b4437b845b885a1b121d3ce5108b2038c4ce899f180a34dc247923725d2204c40a8817020a040c93c92db0a6e4ccc08d870d0e1e549420380f9013e1a0433e85c109ca00a4a03433181c64c5406394d50dbe0e9c3339383249e160c22d846f08da123c1988c6088b71164071955b29e2205440b881918c2319429b93331082101c9cf80f905d209dc02f931118be0f3c2dc85fd0a3e0cec97e8c5a874f11640718c6729e211bc236848f192e0cc6341924485df118c9894063808e4c5406382ef0662018c54b88c31532292c366844d246e204c9a7927925b610a408d928b0e1e572c04c8a930b5e53bc546406384464c5406394d5052e011c22c82f31026205496d853700c61cd41d387011a9a549432283e0874f031c1d383e10c8a54945ff8d35251634e21f0c68f048a1b0436184f1086a119413993212689) (ReplayFast.packedGroup 6 0x4dc2457c27b2a4122b6051972e91570fb495292a305fa50fc06b951f01bd229e05181192b66594a451c61d0ac51df631e877c819b030406647899f260cec8f447318dca1cc225ac2091319087e3a487892bfe12d410f48a189ba0cec038889fab9a0bda44bc0431127008c036484789ba1c4c17b87dd0f3921164238844911f1b9425288b4911715f40da4887a372093c8d746a988be0a2435448838baa1b6473b48718b5a218e008815290bf01240f6814090b7013c0c48080908f211c42d81cd039e410242dc847203e0764ad7484783b607740e89014908b21141508fd703be56ba150c1d50541211686a8fe503a643a241fc68304b911ae2be81b0875b20fc42287f3261212b4257846b08360eb2214c49d0922529a1dac11b0232109c214847508ee0ecc9ab83b490771b9438f480d86760bda3e9d36b26791eb607782708f0f041c08c478385864e2a3c0c1070daa4edc257445ba5b649e422d476b8236046420f978c87631e44ac087f708360ec23a3d3e326051a4e2269524880b1134202422b8d2608aa3a2c4572d691c06227960a8de7183c3a2434588ba0d1236bc4932bf91b4e39693ee8d4f1264af146a5ae2a0e6a34fc635072e18ba343d6710e05193e21894648c9314e452445ff820e4b6c93c86d525e916d62dc83428b63105c6e2445b8232046c23b84228827189430c83a08263028c0984343a4f24b6c387871108ee4a42179c7cd0faa214c96d93092a56108a150c1d71fb508e699a80f884371b3437a4215886e0eea031c2bd2e89001e1798063008e086c1a1937d262a031ca6a8007042a1a7c15080eb0a5a2b645658ac114b6113411c42a194d2123c15042f184f20b5a10ac00706864df498a80c729aa1bac249869f054203ac10a844d246e5c9c409881524f214dc08d84072a4a104c178827705260b5c979820f14610bc691b881324f248d4081810508ea03ac08d87f30d160bc452882070d310bc632284e5089a03ac1be8239079e028444382f1149a4a0c1f68f7d205e09e451842f185ba0bc4afa874b0b6a16c4113441394122af210aca53158e085455c4343a62a0364a6a864f2f1e221210ac0a3079e046c9768214854329a45368a47089a48dc40988150fe614dc20382e92622299c11c80a3079e16f4bc94007a6fa4c5406394d501c6116420980070bfe123c91b8813102a49e429b84072a4a0ba432293110686046c22d82a1191e08e45f245ffa6fa325c64c852d8cce0a863949326800f4c54063841308b2038c9be870b092649acb338813102a205c40f881904ee0a1493c853726661f5c42080f900be0a841fa84072a4a0b7417484e500521914325931106865c0c08d8475020a040c021845b0a5a2f6c49b8b7b040e001ca0882d50fca31bc376923d29c114b63f984a10472240c5b3800728222f6418b95f5101216d4343445b9916028c5f0434397c6329411c8c8c85434c5406c94d517ba325408d823901321b4c644421b80c6535498a8ba705e6043402382a104360d0c56d8ae115be297456682070dbe199c927844d091e48dc10c85832da2205440c84810a6e2104a7583c307c618042de8ac286874c5406c80c729aa2e9c086845b04460d0c41e86450a5a1b7c8869327249e166410c8e4b28be19bc39b85a12da21a34147842d0902091432492ac8a5b1cd41f08adc8687088c5d3810d115a2b2c4588ac90dbe199c9279499051e1a3c1a1445b859614b4a7994d5262a2e9c0868acb0dbe086415896d1046a116c76a452d8596535498a8ba7021a291c5348a6d14e2113410386df2e4e0b5410c82b12da208d422dce1b03b2396210dd315018e53545d3810d01c61164209821b08b6123c91b8815102e14dc99984072a4a4e7c174864504ee4c442f0874704460914092852d0dbe4434993924f2932086439b85a1255a5b442a185fe8a5b377c62382391b75116e5d3810d1b9a27f46e589fb19361b7c333924f29320a3c3478223068708642d092ad2da2150c22d421ba62a031c209845901c60a5c1be95311ca20e9c13b828501f2017c1a1848f246e20f49748813102a1914082810324f24b6c29b811b2cd61c3c20380430d0219f416e82e909ca00a43299311108e213c3a487890e761dac3f195f70436025c17b832b067614b411182451fda409c2b6c4f103164d12296c6a7126d0d0e98a80d929aa0d0c296856d07c60dbc442839d08ca5e3c2b78fa327c915b61118ba7021a17842b686df221a199c92782191c96517ca4c85990b425b4495686f70bff10dca3b456d986a0f7c6d6452da62a036406a94d5021a30cc4fb8dc913ea2f141ef86df1b560864442856d011a494a1a1c34316fa325ca0e8884882711643524343992a14b4644870f079e104a150c063262a031ca6a82f30dd6124c39a83430dae0a8456d8a5d159a081c2269237102a207c40c85370fae2104203952525e60b54174864504ee1bb498886c11586147c2de85fe85431bac98a80d901aa031ca6a86f3246e20f4409864524f24b6c150822307c30a3c1f046f394a622b4458853915720f8c1b79553110a5cc400f46d78dd61cd4249931501b2031ca6a80e308b2556cb338813102a09dc13d92790a6e1b5c37984072a4a0ba432293110e021d1e5f38ca904723242379cdc7186e08e408d8daf01321b4a36bc0e308b24c5406384932ab6)))) (q (q (ReplayFast.packedGroup 6 0x41c22c9703279a49e43ca881310f609a447f9237095e255446e48b1a51e22ea454c2e3001e007400d801511be56fc4754119823222a445c47818f1a1f14963965d053d0466454826911021e0424981192b6e274c2564119820e204c93c8119014622223c0c8a9110209a417188c5130e56fc3c088b11192113434587290db204c444449d3913a0f0c1e78ed31179261e13483cf117a255613483cb0786274c76989ca91bb0b8c4f995bf142922a646e82691152261c367895501c6041c1ef97031231255636788e308b22554935498791de041cb818a0c92770fc476948a9915223b449d86d5115209a417195bf11be238c91b895590264b6cae588cc92870c5c1e58d3701fa0d0426e8285287124ee45488dd11dd22a613488dd260649e43ca881310f6105c45488ff141a48dc4fe48ff8daa16e438748a991ba4c0c93c8813082e22a4aea88ff246e12bc4fc89d313e523fe5058a010cce0a3c39794c111fe24e6142964e9153041c49d93f9115224e249dca0d13fa55544a1491585c6282cadf89f091bb237436782b9122a038c981810716161e34b8187c5258e0a7c20b89f1092e597248ac8dd11c61164935881f0fae4ec446648dd8c6e23b407192c524f2204c20b89f9246e282a454d23712750e6617182e707311a669d9891684d3237448a8d3b13de09a44f68987115227a422c926b1026116c4aa89e7193a207c3eb81f10d31255669d89ef115227a446e939b082e27aa134c26912aa27a469d89ef1b5a279c24794d111b936b64c38d3b13de09a44aa86d511520b8cadf89eb1a9f0adc4934269930e09a48864d3b9a9e27ac69d89e89a9f27a46a789551b571b94252810d2779353e46e88a9020e5c0c31b89ec9a9b4b1ca554d3b808e237269bc455279534c634786970e6d1dd62b487749a5b172c9874d27807204da332c66505c656fa674d26b083a5052332c4630cc9337e9d292ac99bb047c284873c98530f5c1e58c28995f09ec9794c91840e3242654c9ab05692b7656e80fc994f0d8c1af830110cd3296347855505221b1a64ec34325a920fe07594d3107d3266a2c827b270932562ff93c699234dac3874c8d824e04940cf4c8b9d8e0912406c0291019322600a801d01e258da643c06727853206885907903e644ba63ac4a52c5e12f4241948a9007200c3804665ab7e1994856944298cb0f94a5447aba66a22ba0fbc56f0c1a169a0d5c08903ee0e943d581aa9023009410f80450eb201a2037c0f5004a01ba3bac5eb0a120e9405285c910221dd2504c0430052138c19b8a0911853166090808900861cea629c62b0e7131364078532989700c46fc421f8182087a622c0450a0a05b40a14c4182c2141402495da9857063c9a24c098182396a603c4a50e6d301630e929697df14142984655880219525f1c03521652f86011838310192f7607a838708062ab25edc0dd2cf12f4ebce84b0978f100c01880c11bd11df620180310ef904f6375813c972f0adcb374b8190e61e3436a842325892dce232868f0522531a5b8c0df270d2c2e08382b90f25196e34593a30db25234394865b0d8e1c142b786f695c31b54387495d88e6257256fc2b927560b52154c2a928a50bbe33582ee94db156456142cf84060b3a204c409161518de33386d90e521c0a204c637194e2b7c5708c95081232a436c935088133274536939b08123292570cadf193a011c652848f0c6e329c0db866718a61c0c36c94d119512b7e64e8637194e2b7c6548729008e329256fc70b0e6e29b4204cc65193a0e9c20b8c95246e123c40a94d10a6e314c56f828517024c54204800719012b7e64e83a708b25a249cf486f81c60a24437497381ba4c4a204c293018e29b407184088c6f25cc64e440988b21024a4f840701f2191463a82e90c6d25ce585897318a6001c5368c65190211649358815258e39447034adda66607824b9ca6d16162b3464e481d903a25ca566c1072e052b2624483ed06020e6a561c46506c52afe095812704d9203626e880c833b06742af4531828257642984ab98cf21c42551d15b06763d9254cc33b21e5299e014923092a316ec4a892f294cb011c0394a5d927a18b252cd1ff22aa07d488d492f894624ba528c2b9276503de07b84aa948b49f42ba9295036929063338a3d8526530251dc20916e108b6265822c94131f943b1806a940b0cec94149fb89725c2a4fac4e72df526ae08682a72da1269e9cc846b2b0a1c7a4d1c55f0aba1a3c946499f933e48e48f585e923d9267e8f791f50bea47e20dcc99f2a7206e4897499fa19a43a40df90ba933b184449e498da4021a8c8fb498988b24d3a4c2c3d509591086210886a9307063cb0f497f85064d324bad3d30c1a4ce24b9c6cf057659ba4b8c4572875258ea5882d492c35bb432a495d884a0eca030c061280d25461a187cc929750cc26a49498d1e4b5a4a2c05b02a524f642186e11ced22d62498459296222d242cc28f10b124de22b941f28950bce3e682f310a24b6c20e945a92671cbc0db49278cf20a2496647818f0217fc409492586864f1a483c59d09a9240e33484eb0d8110a61e3957b0852204a47bc5130e991d4e272875291870e0419b82f68ea7100c6fc87530cb12306261855e9177561cad081df03923f52067c0c1019d1eae05287730f55087e127821e823b057408e48b584f6) (q (ReplayFast.packedGroup 6 0x2ac2f28e2c85db116465792e52af104c61e38491083a10942549485264501961d6869900ca04c4176891304d2277c1e780f312a616f43a2957713ca028c8e5840f12690bb634c83ad00ca04c4079826909220f1c1d482ed095a204c3f9965512110bb634c83ad00ca0ea4176813112aa09a41e3957723960eac4908941014616f4207c3b111590eae1e38491095a204c40f87f30fae5954031890a87530bb413483c7092204c40798965095a204c93c95771236472c051972f08110bb613483c702620bb450c874512350bb61348131078e124425688130fe659542da892285b73c648864131803a003c00a801b0262234447388db04d20bb447782db0b7a2332176c8e7078e1a7420742db826209a446d84a50d160f1cb9a88d908ca3222098c4cd098e239c13488db01e6234c2ef83c7239623bc34e85b9115253a440987f32906109443b88cc80cb0eb434c80f304d224ec4d984b70262019446988cb0143229c477409d8d9a381a032c26901e61a641d6893b136612dc09888bd119624ec2f382db129e116407189ad013a056443e87450b8616fc72884af08f20e9c4098815102e21e422d92b90f961fa4b3580a107560ea423781030cfa244443f891312862254032833f05da140a43ec9e52d62204c93c866d12450276071809d13ca2744480849100ce0a14919409d81c6116416d87450b8616fc72884af08f20e9c4098815102e21e422d92b90f961fa4b3580a1013a0eac1d4846f020619f44dc88fd11f621f444a894300ca501c176833e93730a1407e8067122126be0be81771e7526b64d687451215253e46588c90e8a222245ec93b12a6253c22a96b110261fccae480a3121104c649d89b9135e272c22a9735117a04c24e5c93b119627443a28910935f24ec4d744b7927626cc07982690b5e26e425b89af91b65cd446c44b7927612dc4d78455136609a426684c702621c2c2f2413193ca1a2c37289130e5a04c24e1d5b50686204a25bc93b136609a420b85e713861fcc40996b129d2115425b49c38b5e24eca50970f122126e64a9894f122b1154a5087f31229232e345872d107522f63a28912914f171c466489985d6244244ad43909ba13641c447458146171c1d883b48d3b124478743ad875a03cc44a95c1130e253c67195b510261a7407188d28d3b49e4079826911a619b448443ad9b5609a417182e72b82530c2c1839b000e0f0c47788d511ce16e41d6869d0c01103e34188e7115216e420794e88d3b081c466469991d21a640798969000e280a34cc9e104d2280c45f84592d6223a440980e324f219b448e4451974e4432196c3c72b82236a08cc8e708ae124c25488170fde0b8ca85934b08a2191419688d881e703cc34c81188a4309f416b40f38232115c44c852101e6011c4408289130e239c46d9579103e1f5c97988cc865b0cb446f4521823203cc44c826913ce0b8cae0953b008e220446d84572d62207c3eb881324f20a2498182d71196080c466432d88c24c2a08cc119140603cc45f88bb13ee48dc4099279260623a2079c32d04c203ca24ec8e300e62772130c0dd05c619c420c40f384c2229ca8d83f30a421d1408c96df04d2127417189b9138628044f989df062e0fd4a74848f293e0baca108813102e484434e87e910120d0407988bc93730984453951b07e6148408c96df04d226e42de891105c6149c908891305d6245a4dcc1192a360fccb6f89b90a4e55dc91049b9aa3626f44dc89af29d2204c3f982691222595446c48a784c2148445389f1008e237a453c2610a42229c13085210d32123c44c82610a421a6402388e70a4e530c2c1820d094d1a6644c88e304de22e2290c11904d2280c50989f7079e53a4409927911d21e1c051891c865b0464130889904d21ce44e989ef0d32280c4e3852114360f3c19695708d33134425f81191132098439c89d30cea5b7c34c8ed71416540c4f8469989a212fc13481191132098439c89d313de19d4b6f82e3079e1a644e589f90a4e53a490c922d102e100c46282892a311a6613481191132098439c89d313de0f3c3a282b9092612a440a881f258e1f5c97b864d0d3127be4e18a13140228544f983cb29d219346a6881493a7046413489d31386284c5008a15079655c440f87d7117a27b6144937093a7046413489ed1406271c50d83cf13a655c2196c32d102927b64f681192dbe3ce446282b923ed27b608c96df05c627bc36782b901ba106432289ed256e3b5a4f7c28914164d0c4e549ed856e47da4f4d2bd0435098608c8261138e229e4de804711b109864f389e904d212441b483cb1132046413088e9020e229c48e426188aa5ac440f87d714ca2204144826093d75e4446f49e984d2279c1e584552b82244c9da927911b6041c73349e793ce57044ee49e78232280c03988e29133264c08c889891771184af848999342011c46a4849889a50821efc0e307be246225bc9f3127626e208cc8bb023209a44c98899135a279c4be83cb096e57044aa89a90926212446a44b78c6e04644c98981092209a41b489e712fa0f2c44c849d13521b3c46a810727ee205425b84171315279e08c889913261164134893b13360f3c4aa89a9092612a44e9d3411029261e17182e727712556abb948c9177046445d88d4922b204cb5848bb8232226445d899291bb126424a89149177) (ReplayFast.packedGroup 6 0x14d441587490286093c11a8e7e923b1e6472680391d2237ac21b8439085a49fc11d81371d123a042788e8d0d8a0d8435181811239225644a8e810f3239340c98483087210b44c382411d222f8c41c84b909ee3a343628e830e0e3a3c35186ed12fe2f424c3ce49112a3a043cc8e4d03260fe421c842d17c620e493f84b909f63a347448e910d8a100c3518bc512ff05acb128e6c912b1e647268193047a3a4411d8e4917c649fc27b822f1d123a3c7418e7f0dda22524bac50510bd259601b976092ab137c0b085050a65246e01d891a929f07bcb95494382b2084a4a0c6bd2e01248e14b8c08908f0cec4234921890a044a48fc60d0ade177a48ec33b176106360c69620923712041fc891a823b011408e491ba92e0c3248cc04500d91e6670481d91d050f6621696b6823b057c01380f50f320472157c2f7055e0f622e4c5092bee5ce42e4451b8a3601a248bc3a5122757dc3b9c7a30ee60292488c1bb2081242e48589111ff2072480a491183be072c897490ba03e44e40e39182921309044584905870e3bfa480c4b90976177247ec3851e0123b61fc848c889f113c9b248dd88b6204a38ec4430e3a0ee2466c8cd20a248541c2921a919b2334912838320c523361c0838720ad22f616b92a90e1d222681788892065226616181ad059122261c0902c8f0f110c1394775a4920b0a2e1c68f0d160b2a152c2a7054912a602481f9010a1dd2217d02320310ede03283b707d224641db84cd09a2131c25f84a90f0e2474769891107a2244c21785c3123d1e1e1db869912462464444939b119912a61db86991246246403284a3099a134426384bf0f0e247c77d89130922226448e84570952204c96d944b11b922661db84d1097e13342638787123e3bec48982e32b7e1cbc7698917113248523c3c3b70d32248c48c806505ca0b9c1dc85af077602642fe891d1da62444ab8881308b623322fec49308ae54a4a2a442f876e2464217891d1da624441e895c1122510be48c83b70d32248c249806505ce0b941dc85af28aa21e4984955b11110ede48d806505ce133417284c712320edc2ee869d12460ee404c83e7119a244422d973a876f246403284a305c60edc2178099119a2224988910d12262424b3492ed0f0d10be444891b12320edc466806505ce511c488842f102649e4251930311b90ede466806505c60edc9888912876f12fc266891b1232248448588ed12220f5cab8881910822054963881324f2019417382e506fa1a9c2c485a3121223f41db83c10b5e17f445e833b0172240245ec2e500ca0b9c1e0858905c622f490d490185ca019417383c11f6222f638c88bc876f019404c83b72e5e472c48248fd80ca0b8c17382e507760ee490985af015a17f447dc33b1f4d23b6249806505ce511c04c88892ab6204c93c87872e5e24249be890491bb443448448c381660f0245ec2e3240e0b9c03282e50776511c455918d117a0cec05c8f9a917b2444103897c9157019417382e5017a0eea454c33b05f11d4e0188752914f1cac4ba48478052211a450c029114119963978664912b13945e3487f8d2e269a43ec4e311850a860e882a090b7261c4554849a88a59b23aac4911091006600d80188e9b124446e474580be299a391c4e518951c4601a885a87bf03bc1ef469da72201921bdc09106f51a6677780648bc73be403245c39dfa01922dfc74d09863d4a2dac3c92cad0b8622982e08a071164a9844b7821e59fa00cc019299d10be22a973c882b11649cf440f80fe55b21efc0792c290eb606e96b88757041c24982b92e7d08ae373822a87530ea41d585e302fa05ec7aa43ab87523d3c884817f22250ea61d483ab02ca059c7c143ab87523db40b691768753058c0b581691eed0e661cc912703e241ca1ccc1ef03da422a196c32d03de07b47e2432d9fee07c47db42db9fd640840fc8fba81e7443c8d481f920f9028636c872b0e45019616d899305b60cb407980a100ca282c03989dd1b56283433c941710ea1fbc34d88b92b82261c76b9640865b1144079c0f312be0b6e050804700c909a69858241082904662e387108143046403288e308ae03cc469869b04d2003c00e801b002a220422888ed09260cb4254881325b6028416d88d107321d544774399914e515216dc49308ae0cb425488170fde0b8ca01923b11be1914bc840a184d2019407988d30232238c440845111da124c22b832d0952205496388170fde0b6c46d88130fe61a6c00784d1003a006c25f8015021a028446f86750c9a500c91388d1299a1cca050c10d05ce0fecaf8842f08c2123446c86e50142528216dc49305c636ac1cc88ef0b061b3437786450c9a27aa08cc3a9023209a447384cd01e6234c26383ab11de176c2dc82da8757129488643a99102046413488e311ce0f3c032845701e6234c171800f003a006c00a88ed092612a4409881725b61fbca3388ef094a4e64468867b28064ebc4bf88df0a3e23647a683a8823303cc469826911c6239c1e780650d3622041d587370d36003c00e801b002a12948e5910d11a223b433d828302310eae26680f311a6131c6d585da87532204007801d05ca006c00a88d101e219ec6fb897f11b1019603280f312be0ea46d58a0c87531c2c03288e301e6257c13484cd0036131c00a83ab14160ea488643ab8d9a0f7c45c43a99232))) (q (ReplayFast.packedGroup 6 0x3f2ea7d92a927650b3e14382ce9f8b0dcca4b4a5d8e5a29726f4c45124d91a5671686949a6f1cbc6f44bc5850e34da454c4dd11511b9e1c38bc484531b9c114487d805221f200cc01100313ede2e885cd0baa019426a4883a91a17342e8888300ca4aca52ece2d14b9087e0b4821e9883137c6204fab90ce0d8a2e4c3a503f2172247fd24311fd229e1f792888d33229c3118698955b0b941738aac8aef4dfc2bb4fa781de051c1394fa380ca0fa47164f9b88aa12aa76bced708b53d963c9820718793d5618f89ee9e9f4bec51e4a418e5e29027a6c5d51ced252e92e894a90ef1a34997925d286504c62e3813110ed3ce614282169e331a3c14786c49e1f308c642813b17793c3660f8c7f02762eda6c8c5891b213bfe2e585a49dfb0bac8f44945928a091277dc1ff12c52f9e1018be69df31cbc3338223259e337a777c2852711257614894c08233171c08c895d2b953b5e0f883429dab14641394ed387420e7417f9462928b4e5c1214519889214644a24225844a1812765c4eb1855363e2298d8e992316ec648472181321c8467242f184060bc2330c6612c0130761e68c1c9d9314dc3804ec789ea0d7a751cdcd23111fae39287eb0e4d3a4683c9317225d26e64dc90788a770a3c39686c10a76151c421931928bd3a3e964926a833f049c0928211033d365e98c948a9b2b02ec1d04ce399c633d46718cc719c60f346704d93867a39ea6c8c3d50c01363e13d93c1115d272e10385891395362613e92f28fd71b6439c47578eae1faa6a9c5910b1a3712264c4c9099e177a68dc48709120ac2370c4870e051a46370869099a70ae42704c7d890e0e6a60ec0a326c1241e2cb89068ce74abc3394a3b83fe28ea5a1c4f109f61b12556c3c100c9275e345872693ab16ec1a1496188da52c2331c6631a35249e32292f68cc72d0c55689271b22363c3318d9708f2394443c92ef1839249e4938c7d1b1e275c4ea89611b2a21640238d9292c3249c63e80c51b1e198c6cb89d713aa1b5c0808c1d0a7236241f4896124d6204c22d8343013216bc145869492c3116455649279b1e198c6cb83311559198e3318d951b1e011c31b8d928cc7363c3318d91183a081c1d58cd32e3e363c60e86631b22249c3ea84791559249e6578aac8cc72ab46c789d713aa011c22c8d9312c249e4409926b1b2a198c4938d5292c3363c0238d9301c64c0c66988cb183a17543368d88924f363c0238d9301c6523444185af1b12307405183cb076219b2270c6cd124e124c22c92bf24d64d3c40988150cfa1a0496d92c70e1e086c270856912c13a36969827b279136ee6dd8e8d21ce077c7f14e8d83b6077481f4dbba0b243fc0ec91f2988f3a346dd85bd188d3a362dd96309d13080c8c444198832119a741cf9321da05e48fb4e81a08e47f473fc1cb22a939f61c2888881ef116407b4e7b808a1414aa54e6d886210cc28e4e5ba2a207c483a4e599f963c8407a90129ca71b7c15a4e4d9b9a462489e90249b730b9c6dc4e49a2fa40640e391329b9b37348aa81d3201d38b617282e7077201920dcc1b91c5a39240dd81d52185392686a81c9216d38b60dc953903b658f270dce1b1c5a404c0ea90329c5b077c0e991789c3745cc81481d72371383e17282e700ca0fa46ff4e0b8af61792704c6df08d537fe1dc944f29ae0eea6fed5850c6937e6a8b8136889f12542274df7904a11ac38241ab8ad606aa6dcc2e51b7201926f5c0e327c137a6333950c9bcf44ec6f39045037a454a6f3c1d3037640326e6c1bd0376411a488c9111d3e383c0e38e7c9223244474281d31c1524460de81bb1c31242e4858dcd1bce06f44884de79b9a453c0e990089b9b07540eb81bf1ffd372e0f691049b730fa41dd4db787a60bac1c54daf8d1e4e3c13a40ed897203b22aec4f10ab936b608682b28f5b1eb4136484ba63a472c11187ad8a2e1eb2262c4c510951eb60a881530d2e1eb2114c2290c8505c60b8817502f6434a0b8d17702e2436a6d5c29300fe5042331c663189528ee1068a3a9a9b0b543e687d519d34b6c9848ce8821f06cca6b81b1021e123269dca4324ea34da25bc1b1096e06ca69bc28504f229ba644c10710a20b4a625c4650d161cb49ed4c09911a51025e3d39301f92f16271802f05ed290e5e28a3724ea290a5e2cbc516ee0a0c5d24bc584f649d45c14a1989ee2f8c1cb8a1896171d6c533c767012d286615f927f032a0d8a500c1c3038e39524fec4b92c8527e6231831093e713c40ca855e93e313c40ca855c93df11941ae49eb8316575a4f3c0450e260cf4012879a93bf548ca93844d08a62b42370c6e10dc64bc4ab149b393663d424eec5891a79274e92a86ee93974ddc37a4531809214140f68530936726cc88b49b9a21607e48c246a58d4a16a24d9c17921612416948941491fb23f44828f028c7f092c37f863e935b075c77249a79e123c4c3518ece827f07bc09f49938dda3c324c3c12907fa0fec2ba84f709a925d60b3897492ff0fe421b842d2ec2455c01b836291fb0e0c47e413f82c6093c284813e923b1d244a747998f3239ec74181d31c11225624295ec8f331e6472684852bca22543cc8e4d07f210dc2168e91124224740ac8185032206547368e811d1a136c351897f290e0afc1b183971d063a3c0ef8e0892ff3a342828deb008a1e647268e890676) (q (ReplayFast.packedGroup 6 0x4554a36882482c70e0c94140d181a208c43a78163140a049401a84f71d4604dc41c85750b56383c03a9287048202e49938dfc8ee702144ba80490ee5281611890d69037075c8c440d18462206c06891f11f2608c48c4904703ae47f40b189cb8c36182c8fb895d23fd058e82382312312075c8fe90d72b563732068d0471f2608c406889cb1036179c8c48337070634245988a9b008e0dac6ac8c6d02c647dc0bf8bd317c1058e2aa81631755272e8c4904704d6272c8f4915709ea4b0cb3893510b51272e19b83831a12302c1038d5692bb05fc0de91550aea0cec26e95f910621d8444b886d9ea6421a40dd1e90672435a3a7d047046246240eb91fc896b02ec8f842cf866a1d3a118c0b7208e3bcc77b8f9304620b3c8fe861d0c46021c8fb91f1067a1d3c8f48339297a12d4876474f87061a9e26e9282896b002c0e187fb22a90b3e7c982cf23e218a48fb80b5210e021425a84bd89b20e1c50242cf870a12f41088bab181607740e590ed22aa0ce412991e92236138c0b6816902764a0c8fb91bb18da020c14790f084630b3c8238231010e1a9c8fb8f9301a20f0c6c6874f070647a427a92c302261224058947d07791d3e19e80231aae025c2f7876923fe1f7c5f091e909ea51f2043c087010a362c8aa46a789d6574c8aa81c313fa27cc87645c38162421a118cf93208e08c4167c0bd23e108c68fe8385046247dc2fa833d1aad08c60688d8d078647f416781dd039643b48aa89f32c0a49f411842cfa3fa0e1493282cf097b0cdc25ad1e903ba0ce487642cf9aae162c6ad4291870a0e1c8f8834d23d10a1e07a80d284d746248fe81d7208d098e6318c0102762e82068c0d10d4e477414882630b8609ac1088b73194a25748c48463296e47a44e581ff191909ae14384b51de63bdc14791bb25c20b3c3a784bd08c626ac363861114b209ac28c44bd817a47c425e90468e9f2edc1428aae897b0e141c190d2859f2dbc1428a54850f2e8414792e11a1e2a440338f93082e50dc5e4426385224e6416791dd1a7e375c66a8ceb19aa34fc5e58e89179634fc0fd826323760a141438ad084c734fc13b826305a2446c3e6927910da592c492815b03f230ea148c2cf23ba0b2c2f186e52eb60a4446585cd0ba212f47a788cb2c5e446c786874f096b12d48c4474f8c2e18348f891fd070a411a25ec2cb119617546008d290146421c40d94950422446c8c481e7289e4552148c2cf052208448c48d3f097a01cc0ff8c1e897b0b3c148821123123bc469f4291852234fa167d1dd168a2bf459584bd059e2d643a78aef051e46ec1428a2a859f0b3c6758aee859f4e645ae8679050e0b3c8dd87cd04c64b6c88d9415157207d45ad81f922aa49946c5d5d1210d12f65958afd23ba12f4675c21103fe462266acc1f00e630ea42bc857174234f41028c00991b347469982eb1a1d12f65778afd1de63bdc1658b090276446cb1784bd086620ea353c0d11de63bdca3686a6958b411c8fe89dd83ba43b24e5cc1f18220bac617481b98c63004b16881b174123863c491f68deb571c6b083d31b1516e6013964913e90dfe1bf85bb0b710dfe6da85bd187d0346068837e852334ec14a91ba81a3034485641638d1e0a3c8dd92e102f6058c0b790cc81a3034437a88e11fb6277466a8a7f158a272c5c78b730522329466384632dae3bf46754ac5842202c405b8b8f210e3e4c0338fed198e175492849dd93ba462425a855516e60a4465294c1191a118c32288832dae47a456293030f1a4b1c6fd8663295636726fdcdfb1af20bac6e04ac5955e2b1455049dd83f639c443f80e32d3a4552470ccb91fb621fc47091548deb1bd485649cb850a0a3c8dd46f596361bd47ed474f96e60a4465294c1166e118ca5b874e81a303444ee8d3f10da272c0718e711de307fc61d40d196562d6458d8b4514560a248dd936f16ba3f6c57e828d01a12f2eb998bca9baf367c0398dd69a7f34740398d3e979334745e48d0e91c306a460046f58dea2bf2068cb2b16b223844718aef059e49b43e78b5b258e03423a7cefd16a10dfe3a7837e9ce3041c3c94bc99dfa34ca3a7c74f2159277666a807319ed272ea02974c90db42cc557474f8db21c1438184f31fb651f40d646f590fe5622353c5a9211647f21bfc37f13ba2d6c58d8b57218621b43eb8a5115f90dfe4ee90ad201a0dfc53f8ad3159e1b3c24c89cb14a90dfe0398ef11dea038c3538cf51ba2373c08386cf27024c0c24c879304ee09ec142878d03f6105c2048bc9258e1d3c5b986f506fe5b5c8f446a781c61a9c67c81071ec91a9e039858923fa1a9c67b868b1ce213cc27a95b923d2568c23296db19d5403666a8aaf020e038c80687928d4f1a9ca7e930293bb35044ee85a923f9434e8fe915723d143367c990ed0e22446a861cb5b2a862d123fad27d0fe9422e8458dd10b1a36724eec9dd1a3942de5578a2b216701cc56850ad8592477284ad02921b2070c89f508b8b1616446cc45b98b72309a83ece670b8e538a839d07315b2164455850738b16163455a502da05a162c2c68d22a05b351c2c88d1ea04743ac82181c322a140868b981cf21b10b660ff82d8a01b36641038c1ea0130fa434a4ff98c8a08aa7fbc18b0c613fb65f980a319c13f160058fc49fcb184c05f4fdb858647727eac67b04fa22da66eccdd0f49) (ReplayFast.packedGroup 6 0x17c28b818502a649fc02091e90f12203401495ce84630004035904723fa0d6487684f1032a39fc0aac57b1bf101ae00080d106fa47fc118823306663e4c03591f702aa446c0b69047010e008c13590872ba229643a7960684d7008c3ae415580d647dc000823104660ccc068837d030a49fc093d04723d21e2404386a680d70004118823306663e4c27b91ff01a20df40ca9047026e49fc0438023007247a485582dd024e4554090856b00d6446c52c8509008a05543ce960702d246ec11e822f240246c4272826a82ab048416e87dd0e7e1edc0609691240101ae1198231000213dc0ca8137007242ac00483331f26411c01180870c3a03441be8fa9250230ac0aa9087051e0cac02191bb012e03d40358768824f08cc118800109ee065409b800f0016411c30e83331f2603441be95d1024e53d4b60908722361b7c0db8703114608f419591bb02d21ae2119d0ed2b1e08cc11880012ba2421c82380b723ee03441be8f931d061ae419e8789072e47c2119d0ed2b1e0344000823121da08cc88d91ff06fa5744843804903f2411c043802d012e1da43b287410eda57dc052815f074a12d47c9423389d61874615978f00ca049cac7422b80860292093d2810a26063c09384eb0c3a15d4413930f1da23a5c959822a846347fc00080d123fa08c411991fd0ad20df4562819310722f8c129927f23ee12ec26b84fb223647a42808f532402047c16e9087009207e42c9816b237608ec11782912155164e08f85e90a0215a4af98bef0f3a20843f386470b2508c68ff91fd158a08c4119d1550396411a118cf93000203441be8253223608cc8fb816d208e008c3b38ef31dee08c2119c00104a6446c022811f01a20df42788195208e04dc93f8023007247a41d090ab05ba02d48438085012e1da43a087df0e8657dc3db80c102d248048d8823323750d668fe81dd208d0a468d8826b8f6e18f4a7b400181a20df47798ef72312177c135829123e21dcc86b803509ee182c8fb813702b2062488d800123d20e546e691dd054a2092000c5050bf6137419a8533105620b43a487dd12ea0bdc8438001289e0d62305c60b21ad1dce14891f104d6177c8c491ff21ae3a8c27b8035026e062488d81ef107247dc82395d1210e0e943b9429184d6177c8c480d106fa0e5c8f49047005e435c01a84f71b9a20e409b91f70312446c14891ff289e421c042874f12e90a462ef90d704d613dc01a81370312446c0ac80d1208e0e5c8f4802f06fa0a443b3d087010a1d76afb874f9872025a148c26b05224622305c8390bbf4624068837d1f26435c13585df23e2411c6e685750c1647dc0bf833d10da1ae601180851616225a305cf932312435c13585df1b9a182c88d86b923fe513c05f46b981a2411c011837d129e1e743b38097010603fa305c57509ee062c6fc45df81a20df41cb91e9208e373401485750d7247fc305944f210e010c04280970ed21d943ef876d101a47dc3a7850d223607b405283a30bbd1ae62ba80d1208e0e5c8f4802906fa25748fb861b261e1d7488d804502ca253c3ce87a30ece1d8404b806d00d2020c19596c10dbe1c0c12090ab01ea46ec0cc86b90ac51d762ba930f0a26062c94c8863036e5b023a7c6070a1a15bc4f5818b1bea494c2ef43598282079c8aa43578dd606544f989f1026e49fc195869b0cce00e48f492010ea642aa148d5d11b99087e71b806c80d71d7403541638c1651f209fc02909ba5874aa495f881a3034409f91e9043e13d40b1896505220d5c5f18ea2852304fc8f4816306a647dc068834d23e2087c01b84f505c60cac8238ef31dee43b486b81c303ee45548ff85752ba217bc2d590870522446c0fc8c40852304a4027882724ae1b7cb684163827e47a410f84f501a20a44a438163231237341abc575288a16aa0b1c13f23d20a44a43803d208e3e4c011821f09ea04dc5ed81850322058a148c13f23d2087c06890d7208e13d419590ed1f26070c0fb915523fe15d4ae895d3180a421c2f391f71d06137c2808287912e5524299421f827e47a417180d1043e00dc5628125290e01dc143421fa3fa411c40d80d1027e47a482389dd290e118427e803d1f26008c09b8185032225cc0b1c0dd02c6446c8dd823721561ddc10f91b0850f03749434231811a1fea0b1c401075a03748dd8287215504fe068832b208e058c1188125006a0a448c481d723fa13dc1ab835923ee137475181372b56056403c8189032e0f94305911b237601948ff92872bf208d441591b10e9204fa1abd04723e23a8c41c95ab23ee18d4167944f010a421a148c23102c60a448fe833389ee2f8a148c23102c6064c068904705221d3c8f8835906ae47dc0e58be322aa13ec19982532402198c88d8403215608ec8dd86c102d626345dd474f83962f8c41c9155097647dc7a990870dcf021416742318462435a0b1c2e901a2411c7c981632312435c0eb91fd09ee3a8c2ba95ab0b56272c2ba84f7024a0d7c29e86071c5a30220b1d04701a208c437380bd010e0ba419591f106be058c30e819509ca16a4907866724011b9e118904701a20cac8fe83870dce1f943b181cb22aa094c88d80bd1f260114174832b06be224c278819502d204dc8dd92a5007208f43319619215508c682380d106563bcc77b90ed09d227748fe808702c647c431181c30b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c6904eb982da3f4a758ceb11f6a077c8354eb183b607647e14ea383763f2420190029d2f074c0e39091080644ca748c1df23593a3e0e391309d130234a6b92610919364e11b8d929d0749fc134475788ba1d5a73fc4930d9a302c3774e7b9d921e3272dc51117e938de171931100c9383e1f39508829b053402e450f890611f428793c48e87032c064874292b3113c4ac949e9bfb011c58749d38b12274cabc47f58fea06d26fdc645048d2af62328abc9bf3124424786629beb124c6e54dd796b601cc6ce4dd596b636740398dd4882b599420a4dcd81d64cdc99e4dcb88b2038c9ee955a8473116407182392ab5364e11a93128d3b1a740598d929b6b075c8bf4db18b124d22095c12b024a25122c2c6510b093666334824a9b27131c26685dd1c59363615f829d0489362e09593a49aeb17a48cf4abd8d1a4faa555caab07aa2af2555cab1079e2aaa52cc3e71ea92566322895884670f141194871850629623ecc2850fb11bd637a887090db0ffc436409782fe025a6adc0ef2e9533a61478ce890ef10e443b4d53a9863b4a675c16d1cf533a65208ef894332864a4349e782da279a298c1670a61335611486f70d892af61e38abc8c9f15643274ca5a4fa20940d881af011e0e7c25d800b11da0c42050c72b0db202825cbc6d52606041c3c687c5172d3236681804716413206ab7933b287930ee0718eb0987307fc5f94c2b827a3412605c86519d221aa604c285238111be16a82f38f9a0bcc93c92db08de11b497a4bc7a46e2b1a2a7c46f08da2e5a0f5c2930cd2153a0cfc72d0d160a4c0cf8bc70aaa3da433494910d221c6c0f5419f8aaa067a5f7d0a1232e100c8d54bd38402082c5b44bcb889a58425e4c4931d1d108624984208a771cb414786970a764e3cb13484b8582212a24ac49517ad067e146872d147a067ca48865d0cd2178c7db81eb29151086210955c978f1cb451e4bab88c214625b9c46f08da1f0c5cb481d89264e841e7951c892b041c40e930281432264050423385d6125411947eda3320e0c812475784fe5b9218bc0e305d60a14033831680d70094035431788ba1d5cb8c4233862e1fb20f5c23303d527c624b89f096df162c2c88b46853f1b5414f49e993d24cf2585cc5d04fe2e6a3ecc7d904fe319a562d27d036a0e7c25d949a957312ecab248ff91fe4c0a52cc67b27b11f1e97992ab0cd9018e2c5820d00c61e4c23787c6940b1f2c963932a9403038c73849f39c0e07fc9bb449f893e1a0ca39933c93e3126433149eb8fb2290a4eec45f0512038c5e349cb867a0cec8e149b3808606aa431c4eb03ee1434bd1891e8d4f1a9c431498d89722632145c28b292d268e27b85aa931b130c2d5495d8aea13dc6fc48a9a0ea070c834482d905a3c9240dc81b07a20f1c68548a3805222a2449c431088656e2438cd8d1aea36641e28db090db04242464863a3d63e2c19d91de8deb571437a482d9ebe070c79f482b837a40f23b6c4eb0ed920862ba882110491a1e11d8686904f395474e81cf1c2d208636f810e8e3b3f3481d840320890ee61dc871d064a536a40dcd0f078a34a23b6d35f0ed920363cc8a011c2d1f9e873903f038645323efd0e1228e070c81c47b7831613c402cc0591d2d049e0938e90827f04fc8c0917303023dba02cc5132c3e016c02c47898a2e21c23b9c4b909763ae40a9476d8a961c7a3b4c33b17a620323b3d14b2b3e40f2028c04d00a1079e0f38c808ecb0114449475d88c6119415f474f97f604ec62e405980b2268a3a4cf5f1f1e072c792460b8d16182a0aec15d23711cfe0898019090a1fea327c64f14d91a9e353873e8e8319747db473fa3c20cf47c446a7866a0cdc7c6417782ee439c79f818121b105de353817502ee3e32353d1b702f23dfa0e2d14721c207148ec45df8bbe26ca323d0831f7e0774834415183ba40e20a7c14f02a20044775460b8e3e20ec23545df8bbe05840b68f3e8bbf439c7c6815f222d17268f690e503ba40f22c9cd530cc512f604284bc8ad7143494f40818022002c04041e98d1e0a3c97041e783d241d40f3906e83d307a46e545618a1a13c42b0456990c209ca135c08504d50d5e01e839e84671b9437193192ac605241614231875a521a0f5c43108661474a6d41e38ad2172209fc13f1f1a05ec8db413f82fe05f47bf41279cb607ac0f4908481a307bcaf940cd86560c3a04bc33b027d021e094925d111501ae07a80cc8003000403582310c1a15bc2b5833309ee3e4c2d2835723ee021c0ac816d026e446c0049602810f000403582310c1a15ac27b856f0b4a0d5c8fb83331f2603441be9047010e008c119911b008a049c1cb91f1067a025c0f1806c824f03441be800100d608c42b583330c1a13dc2b785a506ae049c8fb43578a1a0d5a2b5d0ed046201ac0008ef31dee411cac682918ade1834412810f0dbe1b9448085a484630344562829102b212d4000823101763e4a118c291158a00048fe823123ee411c0b6911b04a639fa148cac501a200041488f93032602ec25ad27f07410a468fe823123ee411c26c80230522446c25a91f10bea364a25ac23123ee0a4488d850501a201ac8fe904700460df47798ef7096a421c04284bd012e47a43b483910e8249ec8aa91dd054a561225ac06b23fa411ca278e7e85230344000806b046247dc562837d0467) (ReplayFast.packedGroup 6 0x42a48f1840323f50c962bd84d4801f003c192450f801e143a29dc00f0a75067e007819e92d3003c66a476d801e1db21dcc00f0771258600793f292bf003cabe4087801e021a2b4c00f0ad1254e0078d969297003c4a54877801e21da483c00f120d24f6007932e8d23003c348493b801e4eea49ac00f2abd196e007865a923f003cb54488d801e2232477c00f16e123ae007899c91d3003c49e4859801e2162337c00f0cdd239e007934691c7003ca2b48df801e526246ec00f2ac1236e007926c8a97003c2a54861801e218237bc00f0ded2366007946e8aa3003c2a846d3801e1b4a46ac00f297d234e00793c491a3003c9f648c9801e4bea06fc00f01bd210e0078842918b003c9af48bf801e4a1a45dc00f24ad22e6007925c9157003c92f48a5801e48fa26ac00f09a9007e007801e913b01540d1488189825c222f1cb431a4d17262e485e303b6077c7f04835a34646040ef901c90131c6448047adac0618c23d1cb5100e636fa3b8c1db03be3f623a6c5ad116115262a48d0f1a520f3469e474384da05243d6469da2de426420191608ceb145c48f46739fb243640ef90dd0c42437a2fed0c503b2402a1acc35921da3fa40ef910286b30d640ed81d920c5178e87d81d920a9131e5b784c68bbb10242c6858b1909168e0c7805889a3591466b858b19b5133672e8e5f0919131e5b0858d169112fe89b900703a6453224ec49300c6083420f896288a306a415b915487f71b94bad43b78d6e1cca197c129024a54d218dc6df2eb50bb622c82e7a5fe258474642e5897255d2171d55504c3204c082927904ab0294b974065801e04a4a7c401d83b2430200dc45901c609ec1d380fc802b03941418c80801f006c00a800f11760072007ce3704aa003c24e401d84c23e8c2d782e500ca0b9cbc38e3704aa127402388d911de17f41e8801c84c338dc12a8673099a131c25f85a304c2156c171897d135226044cd85270b121ce491542e384c238dc12a8015093a011c44088d9065e239a130c0150ce6383c03242558ce6006c50d801505c657c42258a0309260374bc88645134249ac40a92c725ee4c544b4401b84c20056176867300ca0b9c18d8e37002a26a44d0898b130219343aa897d04aa20d463287330b5e006a12ac2ed002a26a433989a11316193471b898109a212fc33a84cd0b461ce4998899a802b00541db401d8ce6278409e88da802b0c6c17683fb001e00541fd8e3706360074331864d08ae019493582551026205449a92db258e505cb5e89e52536254a00ec0151f4600541fd831b05da19cc03285af1da6175409e801b0c9a237a00dce37063619cc17684d1097e19d403282e3243a006c91385fd07ca3a6a00dc2e30ce60bb426884bf0cea487471b84cd070216ac9174015802a133426384510bba16bc33982ed0e7238dc18d83fb027a239c103845724d6207c40c87d7108229446c48d9112a64e6449a401586360fec22b8e3705da28544f19579040e207c3eb88c505120b5a007c00f003a006c00a804711d5114655680b31c590fee71b831b0ce60bb403282e3099a12fc4fb8a1b13c20fec2d1873914264f9c2c4921b05d60f9c4e343fb863619cc4fb86731f46178c2d788e9193a287218dce3709390bb671b845105da19cc24e89df1bf212ac409831b12d2011c469431ba5b619cc18d88e9289623ba18dc673008e17fc50e42ed8db2019425182e707f61144246810105da1cac71b83b7093a38dc6fc86730636011c509896913420adc9df431b8ce623a446a88d308ae07fc18d42ed80ca0b8c98883b70bc612746fc86d900ca128c1fd82e7091a0404007801d0036005438285830d3a011c46a88e711b6220410382ed07aa55ccbb188d08d3b19cc47492eb117d1276339849d140519ce33988ab016219ce339869d097e38dc33984cd0e8618dc2d14743899a006c0d9890a8d0b3de433fc33b232d19ce2f1893b0cfe26f446c89d10ce6227233fc5e30cfe232433f86851c6e2292342c67f11723e8c2d783d11386220233fcdb901323e8c2d7845d0cfe1a14471815b0f2a21ec38786cd0daa282c228895e8d0b3e8c2d7800f003a006c00a86731c6e236c3a684ab10264b6c38786cd0daa23ac22888d28cff36e404c85e3141a23bc71b815b13ca49e43a683d12f1119ce22c84791ca221e438785af1c5a2ab41e1809911ba12ba1fac3351f310c6e15b896284bb513c485425588ae19ccaa842218dca04342528ca92995050608f812304a9029602180c9004a4d8c1fa80e50e861d2c3b887b9014a07b46cc825c814b1e8c0219363014a0884404825d06360502110c7b90f4619fc342822104aa05060b281409b33095433f822086db0fc41b649d3826a366242fc3d127d11d060638dfa8a17113424789d2864b0ef41df837508860c9497d8cd483d7092c41c8f1881971cb451e88cb03d61d02025c6cd08a60fd413d883f093e5944996942f0096142c06480cb020a597c42f4ef585722802778d64b0efe3a4a775c72f0b3e577a644c4930572322266ac29319a9089632286ed04493b4e9fd8732876b572c92183b49da3001c674c10d0dbe33a4111828f0cce0864b2d924e8be307ec2f88ec886930d241a884489aeb35d48cd91a30bd646926bacd750bea17bc8d44d759aea4672764d4890be617e491445f18be217ec9114d21964e)) (q (ReplayFast.packedGroup 6 0x37fe00580fe9bf707347ef482ba29620ac8bf45fd8bfa408a6e9cdd31dbe3b742e545fd8bfa071c0e08fe69bd33d140e08f669bc73d846504de1a13e06ec84b4dd39ba6172c75481bb1d15374e3cc81bb1d4d37467798799038239a26e7c1d3037640024d7c181135d322e645902888d71c9ca57846a9b2743bc82481d923b117d62fa85ef1b25373619e8337209936fe8dc81cb20512d4619e8b51238536f694995ac82af055c4104d89a15e07647f747319d9e05ac73c43ff887610dc1ff8d8880bb10c421a805c8db704342468f1b0e61071636d81c49b7347cc7c78181237136de82a81c722c922a64548d529b331bec77f4d2789ee349a69dcd3b200e077c8b44d3b8392071c82c47e7a28646dc0e39030803b1f9c00e81c71a75365e85c8ffd03b244fa6c9d05f23f207648804d919dca38ac0ec8e649aa73ee47da81c11f7d34ee0e08fe29a6f16a42b986e109e6169a67ad4d7054a1f424d1c575134533760dd901c8ee31dc481981d921b932a60e4906299173ff40e08fd88fa3535c2359295035d0a6e4fd829a803b007480346479d62191a36dc6db0392070487746dba17a076c8ac46aba3123a4481242598e061b6c384401581ca0b5c7ea87cd0fa21f549b187ef26664c2412c86ab24d6136c00a47ab88b21eac07440e7a7be039c6544c0b850a321a441c72d1105297613d935a91071b644418702912716bc2c195728fe31c043f88db68bab0af470a409d981602721dccf4d090e1cb42ea83e92f0e297444983b888370da41e380a30836046c3b58427075d26162488984958b33740a244d389a633d24f1cd8b13c5110e21e844293c3362c4f045e38476178a2c2c4970b09290e0d881b8941b00a4506475781ca1d5a192c1290649274e14989d292bf0c6c6f4487791761232437c6670e5e1c2469b8d8b10dd218eb608ac48aef57ec2bb419f8196067a24fc60d10c5018e15e806287730ee44af443f887e21da16fcd8b1915012e229849f04f6373416f812300950ed605185c7076924ee27b84f10c591b6e36d893a893f4cb4238849e842f0adc10b49eb8982049426785ab03711f664f58d3b0fb2290a265c1290986132c2ba8d52952b49fcac883a08fb31f6454a4d8faa6a18844584d8980ba007a6bac39d24fa22c2632c335067a3d8c0e08f4083a307447278e6503aa39520e8c1d1039a076c75741d19dca074474e49938906120463289931dc134f67c98fb30dda3ec267ac8c904513356a6b87fb086e37fa65ec0d901aa007a654c36f0b3a238a64ad05503aa406a549c4f71525253e022879b129d32066f08de3091931967858f0909190a06752828097df3aac756848c864b14341924bc7ab0a182a5b9c2bd1e712dc665e8cb9008e2c4a5b7d4d707392d5eae880be883749e440987910fee5ac420d9324878b2aec55783c515410abe19a802f09ba0e0c1574b5186760cd47c0416f82de3dda3b6c72d0d21181e30386190ed92d0e1e883c7153905fe0b8817f02f2432a0bfc17f02e12b6e290968f1a3d214608393b10f9a2dcc42846039576180c52a49058f9a1f3c93c92db258e4b444824ad98f46198a56bc5cb09ea16aa567d4d726a51d1e22c8746958f13dc4264ab19de638cc0e98eba955b0e841cd84f706e21692257c6052b5212ba4f1c42d07fa278a2f8cd750be217dc7644a9389e218c2540c51d09a9295e8bd9039037a451a528c7331c9928b6092801f007a0e6a506c4dd067633aa317c54b0c5d1016960840493ff28b45068ad915260af44ff8a51158d27fe290844d152628344ff4a518a42283456c813d082e2b5a4ffcad9092627fa50dc169221528365068adb0c6e286a506ca51141a295c516870b143633a40038520941b2a0451685ff1026283491b852094af28b456c8a571502041c36b852094a31024516945910262a4c290825b14a1295e5168ad90d9a2a4c29080071816381c5584a5195ae105c5e34a1d8cce493a50dcad71427011c2904a0d8a4228345098ac6942b376c0238b6094272b6420b897115ad28363858ac714175dfc20b873693ff3bec52b49f79a3e5a1c6a249f388c619ac1238d93049520fe15e89f281fb247c34a404b81c61b34229827b28b220fc746804b0efe03f24c8c237046a1c72437c9030cce234c38140fd82ca03f2290cd3d0a42374415e89f700021ce439a841726fa36f4204810d1a7a044c0638d8f159d14864fb810d1a7a26444ff86df174e1484204937d04460864a6b96d107b210ec21c886f0cce0a3c6748f1904e6144c46f486f9a7a2644290840926fa374c5ab8dcf10de2b3a290cb571a7a14846e7852d1ba6326456745219a7a4c545678521018e280e3e893331d2527de5ab8d3d19ea0adc4c88a01159d27969be840893c71bdc4f0c93d0d89277e15b8c9493a32c9415b8b14938f075482c49c3908a2094a9a49bd844609122aec5130ab926a64d4901103763fea4d4c1d3038e44aa4cec99d1337266c0e981bb1e3d26764d481d3038e26724d4ce5903763ff407a8fc893433e4c7b581c71e5d267689680f52121266e79081c71eb5262e6e18cfd1bba58245af4981a3721a8c8f9497d9c76242a217c97d085e074c0ea904f20c2100c7e8471d9bce26048c3871d037a424c2019148885f2fbc0ef842e93033a5c751842e888710c422284431da925f68c3871d03ae) (q (ReplayFast.packedGroup 6 0x3cf2038c7e50ec601c20f2c1e50f5e0b423cdc0450f363112513d0b71566011c5134e65a4fa0ef2727c5592e59146e022851a84e734c4139455d83161572722c6270d7a4de25eec2cd231e405c8c5918d213a2f747b84e37a1463e1c8ed91d923aa2f7481c4c4383fe083462147618ec2075c0e991fc8ec3418c0ea90468e9f1d3c5cd4535867614143b0853486f3042c1bc88ec9c630e940fc8c1a8fbf39943ef4e2b824a04a40dc4e0f9c1e406a6fec487077936fe7458e6a97a31c1438482412ce12e965d282bd17a1222e36f888a9b2f18ac31085c89b270a543ec88469a97348468e4caba1fa076482b4005ace20012645cb71057631b65978d4b008e350262ccdfd1955314e163959897c7231438f4bbb856e0af44b64ac59e46071c7ae4a1ba3a6077c81b49a788ca1afcb4c88c8932705e40b08f56847f1b1c11f86be930f3fc482181e3208105466c9815103be076c7ee415182a2438247ec6290c561b0244ac1d91c65211e64590949063493c12093148f93002c09b47bba16a43fc0b68f468f431e843dd81cb03be44fa3ddcffd039236fa3d0d1452066071c8dc4761867620c43b08764897b3dbc80a9183230241e425e917c8e7b3dbc50d91728e6345f47b79181108e442a329ce37104e074c0ec8e4e87671fdc1d945dd851e03c22b0d0a5214e0e0c7e643ff857a258a0a2c48500a222ea00ac28908ae0052015c3f9069a0afc015814509020e7c33180bd11fa387c71583811c4505160a2892082d70654109402b924200ac0a2cd27030a00e41998125028a05ac0588093890a1204049416b830a065421b8439130e561428e4145887208d46938185032a00e427b834d090a120c24083f9086e0ad44c3851d03ee048e05e94968057269c015409381260ffa015c16b1d86121477286530f32044c1298e790ac22254767824f02460fe41a682bf1e020b741208e3109ca18f42ee82972b5a1eec01587a10e7a05142b38f531c8915861fe85090a0a3c4478484f10649051673c8049069a10e42168145028607e40ac87311e22178c2b08f088bbb18f412795852c0a3c44722850903f201245628567036105ae0b582530ca61e620b5c16b124210e421d889504e612041fc834d057e0e7c24284830bba1f246298241049e1c1c5dd81df1db237c41c38c6d190a0cec16f899297770fe41a682bf1c3e3ab464282eb18f105ae490843908762254139848107f20d3415f839f090610b40c982410e0e20e462985e302d638c40ef86ed17751f2675f81df1c21177673981df1c0900c616e8031114631643ed434d924208ec2ee927f0bba0fe4a43834d032a1f22329cebb1dca072c70b434d9b2e17741fc948709022f8c32981a3069a0e72329cbe30ca61bac2ac85571d492f8e6cb86530dd610dc21c8ea317c653d474a89869c6338c40ef8f129d2b14743048ab09b2f194c1fc85dd290e10dc2168185031606241b18397124226b41208ead1c55194e32982411241194e44a865297c710dc1fc842d0bba286493f8ea30a8a261a329c653134f08d449047c9886e10b41f696e68ca7194c0fd89a7135a1f240ea8e16934f177493f865303f60fe4a438437085a0e5c74d8799130e1514b7347c983f626b471546538bba120c1fc8437087210ec2168be324fe3df43298a1905be06143838ecf1d86269c1398eb11cf1194e2ee8be324fe05641958eb71d323a54757863d1d361e644c384ff0a8a3aac35184db0a6a1f243294be397c6314e76281df1c252f8e24185830e0e177427e8437087210ec216927f1efa365c16f8be3030a0d8c1398bbb03be314c7794bbb9c6238447138bbb1c093ac61278caa9b2f160c4d68e0c9777093c3518caa82d710e421686c51db23bb47628ee11c2e39cc1c386a302d62eea2eec921046a090411d8437085a3ac416f836106663ac42168437124208ec120823505be0d840c984390d8a365c2ee8ed303be072c76c8eed1d8a3b843cc83870d46094c5dd816b1ce53b4e490823b048208d475882df1dca3b4c75d82530f310b7e27882de9da7248411d8ecf046a3b0c73c824f087210ec1398241086e10b41b086c5134e3c240c9873117051776490824109061c1c75882350476365c21c843b1c62385c7088e131c3e38ac75d86ed0f32094c1398e05049e177464293f1070232ac71186a30c52389a758c9211d62349c764c9ad1c2e38ac0ea8e0c9d6310b4758843700fe0d824d6cec9135a3a72764c1d303be3aba758ce9b0f322484120823b0072365c2418437087210b441c84f106ba04dc7588f7d0aae1c1c7524ebb8392071c7154eb18c3656aa756ce170dda38c2754c093003d3a9639c8f151de6075475d4ea39d361e626cbc3ed1b2d3a6e74d8e170376383274dc1c7037a3a726cbc437085a0d7441c835a8f0f5b1c1ae84450f0d322e64581c71b2d3a3e0e08e009ccb3a3c85e81d91cc938de71b88269d2f59c498a8113090a291225fc4bf038e06f48c04e919aa607648334e8f8fbe071c7324e8d9d1a070c0e3908e9d1b424c0ec908c9d1739240de81d32291373e6e78e8e93232644a9a4e6b9c9206ec8014cdda00e337481f4e6994ae373c80b44cf899e16aa732c7df200207047ee4e5d9c66208272cce691cd6123271bce0d039a3802716ce2d204207640e990ca9c5b404c81481cd1fb1383e8bf81d921a1) (ReplayFast.packedGroup 6 0x242c42291831c5600f402d832b027247e4027911900aa019401e80d5117d04e6058825c80b702c4485884506720afc1ce857f011a53540da404f82ca253a022c1e5230602c4022813900b607948c1960323f20d4c027898323e6478c8f685e721060e94157904083cb013c02d80450272587c0fd87ac809f0d4c8f1804f1f1e12cc8fe91f30c56184c8c191f9012e02cc841405b86a6478c0278f8f008a0154841805b096647f48f9862b0c2612c48c1405b809e011402a80bf009e3e3c1a991e323da0cdc02280552106016c09c85e703f647f4313861523e60d7c8fc8833074a0abc5d68d0b02f206040f24353809e011409c840f06a647cc27f88f7017d103e20783f123fa0ce438f4353808a04e41a9908324fe16fc4584353809e3e3c8f6833d2082008c02281390bce010c93f90e9116205e426f878900da47e43b185011899013e05b80b906a6011402781392c3e18c21a9c045009e04e4b0140458822478c022813924fe2112022c40f223201147c7841123c60d4c8f98139015e02ec93f908323da43a4458816129ae47f430a91f9077a0e940fc8b6c882344640228f8f082202dc8f980451f1e460c297816709ba14140228f8f0bce25d43d2880f0a660cd405c91ec88231b9c88c804510723e3a022c04502ca05b48c184ff23e501162078411008a0cac30791e306721c4c8f9833d23da47f438fc62b10891c4e20783390dcf47f431388448c1f179c506833723e612cc8f644118052009c01291e321d242a406e9486808b01142f3806d0ec6203c20891f312aa33ac3cd90e909b647ec11e8237110d104620884ff8c4e47f2208d183129e13fa09cc211108a08448c1840f0bce242c3078f8f0dce47cc2088187223204e40f681ef2106513c8fc46e78c1e3e3c108890b2082460c0ac840f0aae062c19c911923c612cc8f680bf066e513c3b291f9123a1d62259c62523f910463078f8f0422242c8c1840f0a3e068c2089083017e0fc48fe83390ec212ca208d44f0821183e820840f00fe066c19c91f323c602b405c90830dce47b2297c0ad210504e602f91f302b204e42828a0d0e26068c8f187a50672203c195823d0a66136c8fd44ffa3f2183c8fe44b3a3c612c604b91f8882308440598ff71089103e2078acf1161103e207927f2d59103e108840f07de3b94773890b294a3a24a7f440f824a00d420780751176044c4538cbc881f00d41f78a9487bb0a5cac243b78c1a188438f421d90da562a0d8cf3b03b23c82097c2412a6a15d44be943521ae1864ad3861f09e616ac1be85e70ca63ad41978645018e06c4a6b827113565b441cd829711ce12dc155829d082213fc39983b7065611941908ac3157a1a6c716840f2a66093409787fd043a0f7443691d6843b001c41e8a2916520a14576412f8f6a20bc29784b1096604bc0be821d219125f612086ff21ad21b670781cd03a63f8241bc43915011a1e397886f0cce1a1a3b6ca3b17a6300c0fe8ba281fb03f437a46c3887a21b4433454799160adc15e8d02845b0a8c11681b0858b36440ed81df1c0109c6242810d0fa100362a3855504e200343478bdd108a22c470186270d8610b467a400d9b1609c43b688e90a8e155400682c5106e22c41518cde906f151c2aa8137007225f2006c2710a8e15544858845026e00e4005800d106e091a3b6c5470aaa18444858155108909c63b685470aaa1a3c5ee88451162189c9c78daf04e2260c1118011035d2f7609b8039048e088c168476d8eda21144f9c62706b11db62a38d8b0eda155441c8137007227cc4be8bdd0c4a1aaa5eece1b24fe10bc1d08bdd17522a3c13f8c6092fb1a742a38555026e002c93f800d0aa605543138629035e535c4be8247044620dcb56870901620ef460488cd23822c2c5454c09a3ba483415e8b43181223345de4b43878a2d0c55a497d8d3a151c2aa8137001606bc147822f0596001234ec8b1121604944be88eb0d3a0a3c1178c53055b0b2c156497d916205ac48548fd995245b40ef900e8d3b242c0ca927f13e6189c47e96ad1d0232a4466869d0cc50b46278812505a204dc004800b12fa3a6c31388eb035e587c1648daf18a532a60e38ca89d3725f416882129c6f102413d8ada92fb0b444be4bdd97ba38da168c19512165aec168449d857a1272717cafb14a630d45f88acd185d0b460ca890b024a1bdc355857d0e0e0654490890b1c5e1f420bfc17f05a13a663d897608bf73ec490d922b141a44a2298c5fb0a61177602680c30bb93a5641287de9d1710cca564e7d8e321cd273cc4f31b6f15d42d24229845213523b0d44f1fc91aae3b086aa984f074c82e4767a332074c82841c98ece36dc0ef81c920092a6654c8f42879b309c1e68c109cd72454aa28bf901462c924d2c9470576269270ec3f51c3a3e5a001c3f500063876901833b24110fd61fa8f95067a48121fac33707e927ae09489ea975328dc5748ba917420cc45bb4399832e2bca0e8ce1d03a21fea079c39901e5346e68d927c9b9f074c796477b83aa077c790475f8ef61d7c0344811a37242a48d7911910223e3a66ed135038e406a25fc4bf19b9295e6e78a569cd300f43ae82ef057e01e42ac8faa9b9f373c7344c4591120e0c73e91c683973d8c0e58f268a6b137429a4a81886e0ff45404ab398b61d5462e47af86ee007a168cf832a6e)))) (q (q (ReplayFast.packedGroup 6 0x140427f927f0a0a1bfca6b839e8a0b140427f927f048253d4a114501a1ae54d442286ff1cf113fe120823d046e04cc27f850112161bfca1a8ac70e721cd437186af13ae141419782c31f4e22fa282cea3044114065d382410e7d13fe5d384fb1c9a1aac6db85750dfa2ac408744ed8cd619c439c8e4d29ea1aaa26bc4d7197d137646183f289af2a5c6a08b2f020e30ea1c3d1c3239e0e1c44444b39fe6077c89044b181620eea097c12f04891046208816d1ded119e25d88c088230124410816d1de506866e881a10919103e4be931487bf1b04363868d11910dfe93f823b047a10ba1b2c39324fa242a1a9ca1b23750ca61dd86f48287074c0a14325905253d42b8857312223a8c246422b978e22c4484822a8637566471d815085bf1dec7bc42c798aa011c58042b3995a011c58842af8266521c06e88be850f0a1c6da903c850f077c64a4233a33a074c82a406f88fe09c2035c06b0ef201ba115c6c105be08d4168421f83be074c8c641f5a072405c0ea9048831f40fc0eb8834829b23f474040efa2ce071c82b409386fe1482024c0490cce105ca9a80931b16092c07788d101b21b8409140ef9c52079445886fb02920124a9a86370cce16646c5824b01b232f407783931e3607d43378861017602d4194814c82930dccb7540ef8092199c12580d9116216642d08d8b127a1beca9a8637082e08ac65e82131efa525c244821901de0b241b24093809208ac149821e811347ac8b181c121f1005633d80148093431ca9a822b042622c437f9535046601249b980dd2f2253541848431117e02dc0588d5b01dd012645886ff2a6a08cc0ac822b0e6e1bec0f285a11c520df405b80b1017a063c85f809301de0a5c33093150db60434159894b197a0e541b787190082052c19485fd00ba0d74044814900923a441d28d61166606ae0238d648293071c0d58d52809305247988f4b1e3e0e94042804882930cdc801910704d641da044c82d011222a44d983372291024ea9a80b1031e02dc45886ff04661bec2d08599045638a4146866f0c7e052465e805d012508ce18d8d8b051a03ba115c59f1161087e109953483f32e245748a37174215243a341f5858e1f7a0f2c799101a071c74741a188fe391c72c40ef85861f7a049c009028e03bc1ef81a101265b720c7c10b060d063608988bf2f022b241848466811322a441686b9074a3ffc7f88089009105e65cc8b9b173e08cc5ce4175906e12320b6d0c701fe023c41294d70dbe39640ec8e351cb9059682881c722c105768b581c720b9055e01584f702ae36da0a1c1d7005904e685881dd1fe1033e71587170c5d0306a38866c80b703d402cc1f50a36581a027d4d7295101161d2822a8063137c28085ef02f20cf4143402d81823e3c02790832082016402291f300b602f48f6833d008600c4874802d09be087a02cc04523e600c4874805b02f20162022c031116243a402d80cf097212ec27680451f1e050c88c818f02a600440da813902ea46e4927894123f904e6067805b009e00c40228f8f09de478c26b904121d200b409c90828287016c0279083208200c4874802d019e135c27791e3008a3e3c0af81398272048619b8383113e225a022c03121d2013c8419041010a016c05d818d23da446402291f9023e04840ae4045819e01148ec880923f9048606784ef23c6410402d80bb23da0e0c0c691191b2a013c84185af03f20e9460d92511c8a47f2067c031116204a402d80451dca3b9c2d19119019e056409091f90af615ac28683250e9a561446292690a0e134c2ad4121809e420c82080850242016a067c05b00b2013c8418ee71dca011402d85a3223200c48749041010a057c06791f90243047c09c40cf806243a47738ee5008a016c2d1911902be410402790830f3e0cac8fe88970de61d6c8fd879713e9012602481f9122500c60228ee51dce00c427887b702424462018c0cf215200e402d91f30062048488c8185026d00c6027908301823e3c018904100b613f48f1833b112e1d6c3ee8be10271048682080c11f1e008c02790830086033c85480390062016c09b8241032206548fd8235237226048f991af0a6a141426d824f0c7a478c0a1879b0f3a0cac4118655057d047e02481f9122d033e02d80cf030a011410940cf80b604e488c80c11f1e016c02780c70062420c0228213032206548dc91f301ea279c40881f303f2453c8fc91d905465612060c0b700b500c602d803100b302dc7c7403182b2013c8419041010a016c0218023006247cc2788059229e094c0aa927f026e44648fc91e3001600e408f81690a120b7485491b9047a08bc8fd91af09ca030431e94070e96159c3dc89230369016601891f302b2016488c8169237208ec85480cf047a47ec201927f23c5033e01891f302b2016488c8169237208ec85481212082008c02790830086021493f823d23c608bc8fd82dd235e030439d87770fb6033c033872280b313c40228ee51dce0162018c05f02b2147c0b68db92232016c027908304a600c48a74139817a47b2018d27f047a08ec8f191fb2152100c01880c1045e46ba032cab90365016e7728ee7121633d48ec404f816647b4820804f23c60e0c1d080b12306011402d8c21041a2fea02dd041009e0e840589183040247b48f18383008a07fc68f404f815a3e3c82080230162) (ReplayFast.packedGroup 6 0x148c6bb96e11541148e68782b90d9e2cdc08384171ad62a8424b93030f023bd2284cb371a1e2a845cb8c10822f35ec0868aa1022e35dca148ef0822f2a840718d7b0126045c290820d00c632646bc8ce918e5045e6bd80931aaa01cc6bb8aa101c6045c28482bd126635e2284c2d503fe304208bc0731aee26ec3e687cf24f25164963811718e611dc42c8e071af10466366883e81cf47c4823838323d1024e086800713762a8407380070a4209bc0498d7681cf0fbc07381ab1822038c0868113018e19b4051878f0f221e5499987f710f63a4c6bb81190a4a31cc20b88af08a635aa08cc1191af5024e003810d1542044c4dd85e70a1209dc13d828518e62ebc347841726fa088c06c8fa7110a304465e81ab012617841038fc5014602cc05e907e8a13001c6088007021a2a84071811312a21f1c6bd81ab0dca4c441f1891b26fd09be0238aa1051209bc663810d022630440638a0325e5141e59b82bd0a0e1bac284851b8e6a0002284c1ab0a0e2ce41698b3b0a0a2c1420b937d166a2c54226881c8a0f124c2828b0505a62cec0d58a2501d2205496385070a4a2c54493853a8a0f2894074881325b62cfc3668b3f2b962be2282c2d31676289459b850181d2204c96d933d167e207c3eb88d715f232bc1788b39033e2baa24ad37d16290b4e59b8a25051203a440f87d7057a0b4a101c739000107c62c8802c8357358459981f1198606ac2808d66835707c466181ab1ad2534424884951aa106ae31b81aa83e32a741018d6927360cc46b28c6f03e23b446b341f1981a2a7468582031ad203a4409845b1ca211e443c870f03e20af4237420383562a7407184590406358c4298d0b26fa31bc6578c0c840726c46858525181a31bc0cf8a9d07fe080c5d64501820e5c0c54e44959666011c6b280071986582420b8d5e87ff03ac22c827b1d410db615e85a9005905ee30c861b02f50d068bf8f6f066e45f218cc33b207d0ace01a8844825f04bc121c2490d6e090a10bc6e50dbe1ccc86b41e1821a5b3a0dbc8c90d810606892833b223d05ee8f48f93066e47c2064cc4b0ba217344644095812a06dc5878a1f16122c0c07482b301c1025604a80e114d606dc0f08a69089a2984538849304120ffa04ac21703c206dc070809501920a14104893918ae175462740c998d212546244095842e011c22c80e303c206dc07080071bf214046348c6118ce31742c884ab102a206429b8841012a5a2422c831d0472101c02f817b03020ba41b68a5908125a3c302409588b212ac40b93330fd2205429b87cb18ba1644494892d18b62acc03382e10e020bac1e8864b0ca203241a2838b06820e2429180950632524a280c209050a14ca10bc0e303c206dc0708ca118c6324c14284532cb2314410482bd2d124e520f0c2171606318c02381e0842f14042828a6b008e085a282c501036e038420b850518b23282282c417050a5964a6a82c7858e3142280c1b701c22c3c5848a1f01d20ace40f87d716e5085e20b8a6e83c3105c63341b783c206dc0708501143e141c5848b0d0a0a2c0428482b32dea085a284c8cf11b610242848b07268651145824509841e0adc70a4505a9aa1412283c1b7161214040f080e1082e14165839237103e1f5c9c48af48a0307840db80e1050a287a0f0cb03036f06dc63181b701c20784628893914d507860db80e10a0214b464f9315018e257c2048529041e29ac142951903c114060db80e11946140464f878b14d514060db80e1126610245358ca3050a25445ef41b78a0a14040db80e10a0e0824284851b0a5e14ce22c8ebc8a5f18dc539451b81c20a142968a728a130384280850504120bcc16b8277050a105c4378a69081232742dd8a468a0f297c142845901c6214c9c48bd48a0b1404282841718c114160db8c490a0203842828933081114160038c5d14c2124408683d52852116420a8239107a05ec0c08645095e160c92745018a02011c6334501836e03840238bc518aa29bc086800719061244a148414836f038428081b7008e1414633893f29a217fc24784910efe325c641885b14de31dca8a8c0a8a0b140407081b70a0a0bcca6880e1091e105c6fc8a691dd60a149d384088a0b140407081b7082e58246304501852e1e0c070804718ce24fc08388db0812083c6338a6f178a54549b641b7836e011c65641b78a02041c0db450197ce31aa0dbcc6b082e326c539848f050a502a070cb7f036e2b940238b8316ce10240708b851466144428041b796fe06dc5c1804715c906de5bf80e1170a23cc39788830cca2e1c5be848f036e2b94a688b748a0318dc5c344ff85e60b5a070cb7f16ce2b9409e8b8301c228cc074881324f2056c47980a316f60ee42678ed7170d038627f8b7715ca04f45c1849311e223d4204800716f22d9c4c2858907aa081c4098815103249e43e592c7108228cc9e6860102b6394423a8103020a16dc2d9809f0dde105c1c6838916fa00bc07044ff95ca2dd45668a32899f2ddc249845907fd12f60eb81df108a0fc419c91890c4a0a1e05c80b3097908ce1438233005913060e4862b12150ea626084ce82a7140412084fb09fe08f409b8af30a0a393448586ff0e721ad4004890b13f6054c3b68ac724fe0ea472484bf06fa5e04059850713721cc2283c99b133a2282282c50109fe14144ae86aa8a0b)) (q (ReplayFast.packedGroup 6 0x6b403980e9102a4b1c9d08494853f0294039849d035b4df40d680a500e6115c0238af9162a081c512828905ae1f343ea87c32612153c25541ad853e06b439480a505da01ca0d6c29f00e606b4052863705db2cec60a8851199506b614f80a500e61b64252804715f22c5410381ad07aa2cc46528450853f2a9c59e81bf80e6011c6c1937d199a4c0c93c8813082e48dc6b841ad8db2566c44981ac81d748dc0748a9e80c3018407581fb05da101c14f81be880f1cbc34390d6853f01cc91b829f080e03ac10480a4853f02941768061001e105c039829f1679101e1768813014a018400780eb080e2c5476b8bea880f1b3440a92c710264b6c05282ed00e603ac0fd80610bfe2b8415c8aeb0a0e16bc463855507d250c20dfc0a505da0184007841700e606fc66289b7136a334c6b842ed80c2105c03980eb05da2ce46b6923710263b5c60942ed814a083407542e7857200020dfc0eb037e0294b8e89fe837f01840528073082e003c5128a772c122a7a075c4070bce1c2c03081bf05da0b9c03984230e6a088c0528af9149a305c27f80eb050a19145b583e10f79108e7688af885cf029417682e705da2932173c07308b20b9c5ec440785da06fc03080a5001e304a176c1bf00c202941768407001e27fa203c2ed00e616ec0308417153e327451242ed80e6018405281bf0e16003c1768407167210240038ed11aae02746bf4407814a018420b8ba7021a1c2c2888b35160a48dc111828f1026207c96d87d725163bbc59e8aeb26f628743338ce91ca6565c2cc89e313550a7e66696091ae106fe03080a5037e01cc14f89df08de13fc15e827710de333214fc0a5037e01cc03088d713a2289458a845915be258c59e848f0cca2cd20dfc0a500e606fc59c89d1080e2be20dfc0a500e6277c6648a770a222faa030c0a500c21c2c0528073037e35f439b820d167612744ef8d83199649949938007174e34dc2798d5928da51f41ea843709ba3c1a0dfcb3b014a1c2c2848ccb056e01cc08389df29a22e0436b84910f8a360c6ac829f0b3e06fc01644079f963244103841d08da258a17ac437090212c475342f38b1e194473f40a5964a02945fc82f31a2e01cc4bc8417151234345e5851101c6123c68882f5196212aca788e511026205462d83b524f20d0c29b828f044603140d5811b0b5e25141f480990d2a0ef41df81330902110a17ac0731a2e0bcc20b96091a190bce03980471a2502960398b25008e344c4bd89770c6e105c68a8a891a1a124c07192371026205493c87cb014a34441798cb1000e4df4684976918b616245fc92351ca2046c23a8103020a142c04f838d07120bd4201873b063a08e43ac827f112d0bce03980471a26105c6869237102649e423440a580e62c940238d13082e343491b881324f22a244038073164a011c6898979077206ac20b8d0d246e204c3f98007119634242d7881b1cd5024e15d802c80c301cc0238a2500e64e6c1448093162a01847668af88127512c43c93090e1601ccaa88937246e12440498aa7153e2a6c42e8a0a81271b546a7406182622ce2007c523026201cc20b800f0a4a03140528061154e2894039809d01262a6a030c28f044611640308b3d139235c464e848f246e39442d78813102a116c29b8099128a0b745d98133182e0ed480481aa85bb0a1410484fe80c301844db89b504c30af4270406181d2205c9998815258e14dc40992db0d9a124c22c828f0446179c07586450ca2192c12380c7269e108c368840701f203ec34082dd00520a140308555057a02746a6821b0ed2075c81f406195d62dac36b85c102060182075c0e9102a4b1c15e92a680c303a440f87d710261b5c22d810500c22dac47c809f280d01861428eef27c2243403040a59b0e35cc249844d057a3bec60c400f8a4601cc00782f3014a141459e40a5882e0a5c24d80eb000e37e413083fb0d16232c39683b90b9a17440d588c909a6210c35f86c1089609dc255885305ae204c93c9363246a5cbc4568141020a305c5268c0f121e006c05287aa84c3126c55489cd139e361c6b9845901d2006c13d87ab07fe0984b8142f398f624c40658094801f01cc29184170a5a31e45318c7117b22c14074881308b6026464e85af05e61b3449883b51dde3b5c0d5800f099d14b6341852f0a5a5532297cb3d06622a9a296c989089a2a7a007c3e9106610c400745238262257c499850882631a6c09882d392be148c1698b3c8a47011c03941318a1201cc29680730a1204c41f484a30cf2043402388d712e22cf436f8523166212445129583102e1fbc3548645249e166c2ca88e306ee335410c41318a1201cc098852d808e2cfa098c0730356011c2838b3d0a462cc40988af88a471b7c98693148a13361459d8073154a3944284833118ee0a145d88c15076a06ac13b847910f2088c062870f0b5e11644e2809307d23564a6a84912cd235bc409881508b614dc04c894502661a52284c07309fe024c6ac966910263b5c60a4117856e25344418cca80e7343c59b81171aee142466380730126355208bcd0f0a12331c2918117166d148e2848cc71a1e148c6bc937d18e62a8459b80931aaa0394294c27b0f51148e284852d198d14262848d7b0a4635e429486371aed14a62948521166e09bc68745298a4635e42848d7b1376236a291cb371a1e) (q (ReplayFast.packedGroup 6 0x6c08288130f8249e40a08254870f1ad400041178806074c1c540c99cee16bc0648116863f0c7c0074351847a08ecb39426f8b1609ba176c3c307a6030216cc18b1306211214ecb5123990a0e2a9872d18961a2c2328c75019219a44d384c312a506a615b81a903fe44ba12ec2bd05b107b633d828308be038c91d88b710aa49e49b1811b03da21c210bc68b0bae17640e5c8c912d106e66228386835b0c9c65e40cf8162033a0c4c6a70392061e69d8335067a072c7d0414784ba18c2067d4d70779021e2ba81b32ba2002c00b869480f30a7408940318062121423f848b025e033c2cb8079021e54d203cc0cf0b2e13d41cb808724fe01e42aa875d035a24f417686090cd6232415f83211e6e062428e4079819e167c2cb812f00f200c4245847f090a043c528412f819e00c42cb86212f5e11fc242848b021e431a043c12502520cbc0a38125025222c203cc031010e04bc094812500f2051e31090c6825f01e4018848b019e13d42cb88c5076d033e018808787de529203cc03109124d4c197807924fe00c42cb80872a6901e6018848b091211fc24280790b2e17342c087d1021a00c203cc031091611fc24280790b3a13f408781b880f300c40438e4d006201e4043c48b08fe12140874079918a00c4245890b2a6a181c304803d0e4e01e446e81a3021a22ec0a382c280f30e5c11d8399030e08bc11e92e3120e39b40769313057d00c6018807909ea165c2cf80870c42033c12182170e661c5c0978a568557266c7928f6f047f06f47af42178eba5794176412f8dca2092067c087006201e4310823f1b1e1884412821705560a4c097408780f2021c067824385ae2e9c3d8419b97762692043c087019f435c1088030810f01e42cf84f5072e00c40928211019e1a7c2aa819b0a7e152c52880bf011a021a067c211024a090c1a880cf057d0d4603f80bf289e2944149864e81db39b479b40cf81ba59c203cc0ed00f20fac15f803105ae2e9c1c8848d019e2e9c0a694d50fa1090e38d8690819f0afc1e1862b0c26130420b80cf1c121cca067c0cf0e2a11aa03cc7b301da2e9c16b807902975b440a640798f6603b45d382d7007a13f4092803102260e740a495e701aa037411a823b048232f46c6837110ce01e42ab8e8b1586190c3998fb709aa052c28e40ed80620844422403187de49fc018823f04860d6473a839501d9090e3108b6f1b1d076e6dd85df0486076c4c942438bbe36ec3dd81df1d723c7211fceb5108a194c3d840ed86b21ec472c88951de500c693f87b30486188486387b304861884306861d09ea120c23e85cb24fe04a4ae880ff104a33d400588b9055608fc1d58031081a102c12440318b3e13d493f837d062203b41958351075e411c876908723fe47c47c9803123ed0ebe7ce83af1f8e3cbc7f49065008616e21d7c1d920da1ae47a443ab8f6613d445c861d29aa0eac188423f927a0db411f82ef06da4e34a5183ab816e3cda1b6c46513f10d2630c90d6848749fca9a832f0f6613d423e848301fe3a244128011017e0aac10b843f21ae090c09795a50bba0d22178c4450a310bb62aa829313c10b5e1fc834d057d0b4e7cf800e84df0af4016425986be003a103c7391c9a1aaca7a90d6837f2c4c1448a20835b0a4c1ef41ab81460f3c2de83b10236399c3b5842708ea0eba098c3b508ee028c1da8e6720fa11cc3c884250765045e48a800e81d70dbc060d4a9001d0296446825881370f54b1a95a9130901ce0608c1c80c3468405b8fac802b238430f86a6801f005404d8061001e029458a807301d62cf2039c09b144a003c58a801500c2029415c807308b222d42108b050c8a14ec59d809b144a029403980e9103e1f5c00789ed162903ae39580a12b0a114457c40158136005459c409b813600540078cc901d635fc0398107959a27fa075c073002a026c0308637008e35f204dc07300c2003c083894d008e026c6658ccd082e0ee453b80eb0356038c40992790cda2faa083c09b022e041c0398061008e04c46c18aa7082e06fc6b8955518f104c6052807300c20eac5668aa5033e082451c411780e62724566889a81370184007872b0db2029403984a5008e566c08b8ef3148a431c72681250d31018603980611832018404d80a5001e2144667409b80c22cfa007c0730136029429181ad09260af4098800f040e3bec60a42078136003c052813100e6116455241f18b520af40f841ad814a04c40078d82813702940d68073002a01846c089bf13822ce40038c131aae59a4409927902b64f3404d809f0206011c6be86371afe2794071845910a6006c3d582f1004a49620d6c01513fe06b405282d3154a003e00780a4835b018400a8d81014a04c40078d84802b00540528073035a09bc51282070a022cf200ac26f144a01cc1378b3b014a06b41068014853f2974a0941ad835a2c14137c073014a06b4137804718ee081c24e8c7884df0294039825b04de2a94052807304de081c24e8aa6840f18dc103426f80e6029410683fe840f01cc0308b3f00c22aa403080a5035a31ec10383fe835b179c03080a5035a09bc6c3829f1aba16241b64207840e306214fc1ad00c201cc14f8ccf000e2cfa137c061035a0a7c6678b3f014a01cc1378ed11b090a7e03081ad167e029403981ad00c22aa423c87d52e8d06b614f8a25053e) (ReplayFast.packedGroup 6 0x54d427b8ea312220fb41f883e702c6169c2d480010ae61bfc2e580ab024e2f6c2369535290e044438e818d291a023a055c0b300a9022e02a80b300aa186c045800101560054a9a834b06aa0fb42d482691222034475185cb0dfe15bc09383ed031b044438e8c33031a2b62055c05501160d2c00a953506aa186c1f685a904d2034475180010dfe15cc2b783e70ab25234693871d0166049c236808e8117015405980550c360054a9a808b09ee3a8c48880ab00021bfc37d86bb1572169c1cb92b502221062055c01500aa186c04595350ada079c27b8ea3122202ac55c85a7072e054c00082690df64ad4088871d186630bc0c6c04715f502ae00a808b2a6a13dc19780ab088e1acc358850f0e0502ae00a80550c3654d42b681e7011613dc055927f1a4e1e7c74186670e3a523461b8c2f15f62ffc3b6846e8157015430d80152a6a15b404584f71d460cbc0cc85430cb602ac0c685a70ae61374222846d059209d41f5418d802a015430d95350ada13dc2a1808b065e066432d81e71d4624441f18397072623640a9826908da044438e808e815715bc2ed83e328f9023e6188c3714a62bec61288ff17e1022e02a861b002a54d475189110b524c3c14d83e3072e119c2e5800102a6062c35986bb2b46022c0f3810d02221c74717408b81163e940554055802a54d405f808f00aa125415582ad057e063420b829a831b0e5424a882b035254d415f832f26e6118c206818c8353003c75180a90a9211b467181a918520f3429042ad811e0054a9a82ab24fe01541ca803d017e13dc7518911065e0d3c2a284b10b32234c452866f10ee4c041f586412b260ab2258c2ab002a023c24a80012a6a49fc2ac8738855700540478055092a0aaca62930e8557015400a82ab001e023c0008457aa6a13dc19785990962135437f84571c9e4b8c11a978088af115ca9a44b18a8a115e693978080ab023c00a953509ee0cbc258845700aa0aac2b888d3001e14f42d344b1811e005424a85a885570aac415423f847e3c9202ac0151056115c02a800f05570d04155833700ad06f64fe855e80ab115c04780152a6a0cac02a8d27250a125490780010d6a379c38e8663037a158224ac6191c9906f6375869b0ea645f402bd03b037a452202ac05508ae0054a9a84f71d462444197953b0b4e15cc099887680ab115c0479307002a20ac05f953509ee3a8c1978009002201540548057026e559c4f7835d033254ec21984610002393c2368727089626443318ad907aa0f1c6d44457802a54d412bc33903475114a43408f865e0054a9a808f076a521c19c846124fe3a8c48880bf1d164c04157408f876a0054a9a84f71d462444018808f09163bfc37d8000811f0ed401880152a6a12fc4158243011e2b1c155833d001e5e3c08680bf0116095c0d1408f817e0ed400a9535048600f4197808f0346015445d41a3aa6a0ed493f81a3051a0fae1618a56811f0ed400a83951d4611b200acb57002a023c1f5839707da003c22b94f5092a20847718edb067637ca24acdf11db20cec7704457802a000441383af0e6a15d475a813887d700542d495ab075d00560478457092a0fc41f5800f21ae0ce400a4495817e513c31a4457811e187c22b408f811e125430c8f92892b15d4987808f054737c46f98820811f15d4047800f16ae0346275861b07da169a047c4eb0aea0cbc19595d1017e186c98785a7072600040a98495011e129446287290aca156c0ac850d0a261fac412829705460a941d78ebf1c7e3bb47748e730332010c0688dbd1d89023e2ba861b261e1bec27585a702a60e4c39b86bd096e06d40478019174e12c495a44b78aea13ac2d38153261e4c5423684b1904e278c69344958aea186c98786fb1d3e3a74087447391161c1a035d09b22e201ac8b9446d974e3c6a1f5c3970c36187c1f588e1001d0f7e1ef91850bee47d2203cf6f080e4602235d03b141a40fa011c0230c3e18ac422802d031e0fc4007846906760fbc25e8339207511a67b781d71e49008e1da80230062115ca9a948724fe0eb40d14457817e57440a344519d6a1232013c027001e47dc7c9833d23e1009e19583b50bce084493f91f721da3e4c013911a83c737fcbb0413999ea12da013c4df004e33aa011c211076a49fc2f386150c42365c6dd80b1005a04e426c81e30c8e0cf44c3802319d5078e7a88f911f16078c79943c191aa0f02225c2c30eea15a2221c2772312442c39e917104e6093c070443f8e721cdc36c87068847186427595d28817102c2fc85eb2309102e205917e88432314399440b8bda47ba0afc15f1ce5101e19d917c82f70f44a6f401582f600521efc5ed0bd246021dbc28d2cc50ed61af86a7001d0ece1f8800e86c32a5c15d8a7482d347941c19042816b02d405b8f2a816b0edc82c927f016a3f048268169046a08bc7e7903101ea28241da4169876e416402f83b3200e094c7fa927f209a00ac81383df206205a412780e12d8e084c2218361001e41746e6862b20a50f7e81f823b047a3f3c82d86ed0efa0e041da43b78766257480343b3a07e49fc0d38d3b06663cac05e905306be0eca1dac0bd20a502d605a80af20a60d7c79583b39b9a003a1d8c33b001d0ebea9a8eb50ca620821d5d2ed2cd10e4642296c32a69095615c931a828309ec22984a12aaa48dc1ff84790f56))))) (q (q (q (ReplayFast.packedGroup 6 0x54792802d1f2600040048013817a0ed2004c01503ba3cfc313816a80030054000821124fe04bc00488b106b2189c009801d03b6008a009c001002a084493f800906b2365c30a862b1162380c09783f900b233d401680131162084405880cf0c8e0e945da8385207101661fc80150002084493f800906b2189c70188b1025e177c0bb814f04a21dcc133826517560c3a00ec2510ee60c4a009d04303ba43aa000c0090002002c01d803d11624c540d74001801200540098001003a009ca43831309f21c1c70488b0804f0fb41ce94a50f66579ca6b8048803b0afc18694a3009211cc05e92888003004c004801500020afc18688b129ae048a000c013001200b400a81fb00021ce428d8465003a40b4189859321161ab470a84f904ee02aa00ec46507da0e74a5283730226035400e812524fe0654653401d873a0dcc24084a50ff622c2009c0130002105c39c401380120054a2280bd0162000400e83391162004c2e4401da94a24ac0894013861e503c37a84b90e0e10fc31b929f1bf9002600a84f5004e004c1fc8059012e04744fe96c90b4e234c093882d00d6172c1bc8009297a000437f811126cd0026004830311de003c05e8ab90039049e04b811d002a004c93f81911091047604b8059002613d400a8309009204dc0c2867101db049406e89730162017445f40978026037404b40ab80021ce492d851a812f004c01382ef0405007685f833d0039016600984f5004e01646db405b9e36291202cc3f9174e2082009c02709ea004c15f83110616002c010803b072e0e5407f800f002a42fc024882d067a27ec352884d003a067455c84670bfa3b2c423815900b6025c02c80f51d1a3f3204bd10503863fc202cc05921260474273838722a5016e84790bb00b642c2009c01300e302f400a406b9c323a140e18e56809f007c02e8ca68027013c1ca802709ea01ac0858109021a5b04009978f109a5db451680488027013c035810b021a5b040848027060213d400a80130cea213402481251176219c50c80b100b9004e027806b0212042c0138001060213d400a8071024a04dc45d886714da004c101407180d6042c08696c10212009c0008301002a0124038406b89ea009c000808f002a090c04b8db72c7201aa04bc39507b200041be832b009204a4ae880ab0f6210dc1fe8df11caa385c71f8363114a025c35c40ab865610f46f98e19180e390472b83630d7a390c35c40978a26057a047c48308fa122c6cc40719102219c39c8a6d0425004e19180130df61664180839509ea00ac09b846d030a2864536819501da10cc39b866f05861c9a035c243101a1ec202bc43707fa15441b1404f804e13d400a81f70b4e574cb4194870ae617f485f94a9009e07ec98a80b111520e9402b8d29169a33845008aba80af0f545558d1916822804668404fa17e00540fd852115b637e4555845912c5009e00a86230c4204bc30e897f004e078ca4390c6804f188c30e8621004e47dc77b91f11f260cf40078e8b08c208441788362802b0054016846900ae013c00780710d5601acb5684bd0c4a0c6481d406b802a1aac038804f00ae2114485832f01160fcc03582690862118c39c8737087e20c427d865f016649f41e0406b809e01c400a80570d56022c1f9800f005a11a4422890b011e02cc04b806b0d6a1ce49209277157220c43fc81b480d700b40c78287067601aa04bd671085e1c1c2c9408f802a1aac422802d009e01c402b808b07e6128c1e18ec9121608d404788310fa1023e3558ec921161cd483984c704421d1c268408b9d922114485947902a6508c21f8707296a568c39a8863046a0882038c04f001e015c00a802d08d208cc1a0833700d7075c81d404f802a211402b806b076a13c448580bf009e01c42ab8e3d026d013ea27804e80e300544228ec900d602fc4858057076a00b41d0944f081627fc5d387b70a420004278823315b601c40cc85591c3610fc71b82370f0d01c622c8137254a37e4255881f0fae3ce45dc83c7177d01ae02b8015005a11a4764884512160f0c1f683f107ce0dec000806b00e227fc1aa808f174e022c81689f706a23c6c2ac86b30cce178c168408b8a42504c40f87d7108a13c479c808b026e2bc45e18039008e10bc35a8bce8117148442281990ab2386c21f80f505121914a048dc280e300b40c7890b01660a1c0eb846b20763efc7f8809727ea410a035c3ed002a00b42c6808b0cc60fc400083e707860cac02b8469108a242c035837f1c3601c42178039046a04dc278818f2aae0f7c2fb93f5088501c600a884506fe386c016858d0b0e0004234864500e204fc10586b50aba1cf2038c071176d01ae5d3802d0b1a161c1f6890b07ce0dec1f883c306563b24422832f02b204cc0558645048208dc11e8e1b00e2422c37c866700d501c6202940900520bdc07a807080d7352c43b820d008201aa055c3f11b5610fa045c01507e2015c422846109da4c2a02bc015108a015c04583ed07e20004a4384ed00a9022e02b8015108a49fc05f808b290e11840478557028d023e2768972811700544858057108a13f493f832f006252943d995e7073a080c1b8927d02a6119449e896880af00544228339057e00c4000815300ab105c21f4015802a54d402a808f1c42023c0078015011612fc2038057067608fa047c01500aa) (ReplayFast.packedGroup 6 0x1b4c7db889912a6121cb38822b01b202f4a4b898c80e3084403888eb0d16022c2e685d1036e021411d801d24fe04b413b88c92c5e183430b85af0506003c1dc8417012a07ecb3880b70192034c02940c98002003c06f813b01da3c3c6f180c9185903b600082bd1a7a019c52540df801e12cc06f83c516860f4415e8a8a81bf1d5c03387850f4e060a069c00124fe003c47585e70156077c0bc82bd1e1e2f040648bcc815702d40558f29141a412a055cdcd066a3c9a042c68b011618341ac4071842201c43ec8084811720ec1618724810b084414a8d9323761dc4339814f01fe183430e86232ba207646c48083206240bc7de903502c2047a038c21100e21f64042895d06a50216108927f00d21e8430e862306661f9c1af8ac516a2003a038c211052901a6000814d0666431a02ac59f00620fbcaac870480830d7c0c4800e805326341d485ab0aea22aa011c48f2835007600a83ed07de008c02c801d002649fc04540138052043408596c1002a007402c83ef07c60fb41e1801300aa01044cd8f6e8083215c00784552b6a205c3f4933300d227fc02082091a562cb49d480e302fa321a036cb6104aa2c72034c00f2b6a205c3f4845500da14ac107820527522ff202ac029021a042cb608015072e007402c83ef07da003c1f183c300d201540368067041e0814525406d841a07e202ac00f00d2160c02a806d03f228fc5c78aef056e2802036c0670a56180c515406993fe019c020405588aa12bc19d8e48808314844ff8af10e8e2e42014c01d1a4e044a00ec0150166016401183ed001e0fbc009837d02b200040a98ba7026a00a41cb808f003a0e4c08693151bde0c9495a83d9046a08ec2cc843b087210dc4f180410e6e18e49be80550ada01a40e9926706762fba034ce270676387a02ac05503a6384c1968e111c0a0b341278bd6803b04d40478133174e054c1b2801d02224ad44128ea280ab38e47068e6f04d63aca020c0011bda074c640401d824a22fc020801c8053016400a83ef02a6008c1f6808b00aa0afa00ec113090a00040ac837d072e00744cd8dbf1bce1c7419d802909ca0bec25f87e503321d8c4ce806880d7267454782b714f9016e34291a280b302f400a4023802a02f4011405383023d62021ccbd117d008e00a83ef0d563934558839329ea11b46fb40158026049400a978107360e84a1f803906e2008c02995910b3e0904108823b197a28f402186330c0e2942029c023002a5e0463e8aad04821c0a027d1930676466a022c4631f4a037a011c023002a0e6c2449781287e0e8463e8013024a349c11a823b197a01140ca818b017e014ca6b8273056a0faa022c125002a5e04a1f8039074232f411d82351a4e0e6c2448c7d00260d7c0078043030a055c15a844b1c39010e44e80be80470054bc08039287e0e8400981252b22186431094ff0476227465e4015802a008c3d994a502260e741b88025807a13f40928031026e090421f8235047624f43ae86c50d121bda011c015073a11ec3d994a505ae052a00ac01524fe00f40098031004602fcae88e4c8047004c0008125032a06140ab80ef1342057419e800f0046044c00c80b10212013a011c01313420004077815d067a003c09280d5022202c4183804e802b49fc1ca803d09fa0b5c009812500622e9c047848d0292042400a8195030a008c15f80b1009d008e00980dd05de03b437f8738802b00f4092839505ae2e9c27e8031011e123445d8041021204340a4801d0026000493f8159133602fc0a981111cd20fac10388df051a0edc4ce85450352525c6f08401004a1d7c0694013824a00d400988dd2b22004c05c94a4802702e40898035024a0354009807700fe007c93f943e8027044c06e80d5017204947e282bf126a349c1d04009aa6a2114522927d0aea1bec352400180020024011874500b2016c021806d0026438c83480ab217601c41da90bf09d6005485881f300d617f41c18085008a299c3b7401580460004009807100b60ed42758e551cae01642d18014823b0cac1be81bc8157005405e805b0aea008c0098e551cae000402c83b510424c3a009c001002a004c055805b002a535c2ba8001180a02f41cd40ab80b200544a18043001201b401188a9038600048a484e90e8a00540908097817a42fa036c0b10029010e00a804301623efa035d47d00922132021c015017a002401180012076016c02c8745002a0ed481e8337001e13ac02180991c2e386410985a302b215647f8806d093e1d64b0d904280b70164004800100461d1400a802d00d601c41da85c910fa0cdc3f2876300b6025c3238043128601b204bcfa904263fc40ac891880b700b443e87e50ec60cdc0ee805b0c8e3ea410990b102b21d9202dc4e31286048202cc023002a016402d862b06b101ae81d81dd21c5016e0118059002a00044f983b480b3000402d80148047000400a802300b1016e311861d07690166000805b00d600b402c801509e206540aa80970c52189c823911b23fe47c425485c2812f05ac00a406b802a01ac0ca82130c4e0532035c00100b7004c00a4059802a02f400a80011cc60ed2004c009105a1d240008015004702f41da861d02d5002600a80090aea008c30e82a3261d008e004801500020ed43118df31be203fc41282a30b52514428d401d89ee53d4047805a8013)) (q (ReplayFast.packedGroup 6 0x2e45798edf1dba47c441588dd0df65b4203cc0570026095c27b800b065e019405c80ad006a1c445798399174e237403a81130086090403c91e722fa420488a91df236a136c351853080f3002c6df80910ece1bec140848d03a6387a032c0570026095c00580011b7e56ac02c861f20a2074c09f405980ae002c5ab405780163b24422890b10622e9c3e8404982b20002013c46104d1005603f8af28017002c01380970006016410981911092000c1098193032a0164013800b290e02f41af8015001d009ea6b8e09004d00fe157927e805732ac8f840278016009c01f802b1062579c23f87d0807f02f42e44027801602f405b80010072009c71281d91cbd00e60018156804f002c2e48e97022212340428edc802f0004044835f001e2a8c0e08a98802b000400a8127038e2a8a00ad1eb20a6071c8b1400b802e00e4ae8801500065b2401383c30dea128c74b803f001606b41df403f89460a442d684371d0d00e601f8017004e003c01c84eb09ea02dc020c0010082012419b90f503824572024cde9000101066328000807300540018039002d00fe00b8015000613dc01cc5a70ae607dc01383c30dea02c41de4017802a000c013800f002e22c419c8041007202dc01f403989e2158c09b866700721a72020c195032600fe0c38000802f000c00b802b007e56142bd86df2bf6043a01fc015002e009c001800b00562e9c3fd4017802a000c01383c31c06005ca27874d2b0a15ec04886df021e10dc19440178092010400a8003004e0f0c00580a1000600fa005c1290786002c00b80fc80830104024ce090e0d010600a80270ce252da00ac02707860054944804108e6529403c83a0808301941e18015004e012402081930092003c0c487b300ae1c1a020c04924fe3654020406587860054944802700ca01240ca84b480cb000c239803f91161c1435a8064802b1684001803f011e0f0c00a841082170adc00040578ce20afa01fc003004e0f0c01f80b70002005402495d100ae152415b8ce329aa535c1454057a6fe0dbc10a403f8216016407f8048804f00fc013803f0786005402484cb016e04a40018163174e059437d814924de015c1094165802a02dc0b6800082c700fc1e180150092132c0d9416183460d7a01fc3c3007e02dc0019445290e05ac1af403f816e00fc08981631162535c05b803f0226058c4588e0902c1058e00183c302c61b742b9816082c7169c6028ec682c30f0c1ec8ba7288a036424684372c2500fe00180b702c60e3c0b0847f022200fc1828e9703ee431c37f824b04920784698828f04be1fac39b416388fe058a0b0c47f016e000c1e180b1022205840b1c27111610586085848b091211fcb648e97117e1b0c86386ff26ce5d84b0989ef06be4a0402e4155866a04be0978155028645f20afc8350286271c81f415d8002055419b815985be1dec6e74155825e050c0ef9196829f2574726414b867612ba09fc1652332188cad5413b8006084a097d019209e075481d4127a0963ca4829835f0761047e14782c1157e047a091d07103de41ea08fc6972732472c11192f90e7215ec14787432d7e072c42540ef8002017c4ee40ed83a6076486740dfa1ae268c35540ab8cce1cbc384859b0006435c7268a410156103c99340b590420b2452b40af816a02ba069d535045e0ad2067c48708625e1a05dc8cb0ba21a2c2e684d3108606da05ac2b7057a33e2057cd41057632e2055c7c92d810256464893d045102060bf89af02e205bc7a24071851e26f2029c10d0569000e00186210c4e18ac0388053016e0102029c0950176094c1088071000618ac31386210bce014c25980b706be003c05581df00d2487a029c071000618ac313805300ab003c05b835e80a702ec12994d70006188403896ad0c56189c30a821100aa02d40ef9229242e014c8918383015e0ef4718908880ab0cac10880bb00061884038833d066a015457984bb010206ca05dc0030c4201c43158627014302dc6dd85c900020d7c007833d066a0152038c09500e2000c310821124fe054204ac0b7000101c60018621042249fc4588e03058a33d2034c8fb2425014e7d78337242d000e108805300d20b2418d860d0c3a188c74a893b0005014e038814d00e2014c1ac40559e4e077c7d0405380e2014c308862929ae4d4c02a8069042249fc41c8001019e233404a8d23164e2fec68e8d250a72346204ac2bd177a2ad45a48d9d05ba369a029c359012a02f40008253042249fc2f3835f001e17ec02981df01550256a6b8069042202bc05d8af30c5a12e425d85ad0bca511c040407180e2084404a80a0819300c4a1f40a1974e2574a6b810d016e0004b6888951cb1025603894d50c4608444ae861d054e02dc000808b03c60d7c65583f5001d01c608680690422431c693967104310156034821100e2043493280550dbe257410c405580d201c436f810d043201c493286230c3a4c9c36f810d00aa535c98a80b70d9200041af800f174e3c6c0428e3303b2379419e8e60810b388c0ec84cc80e301a41648df700e22f440e2407180d20b24108861d0c46166c74a8003a4fe2bcc001825880d301a4acd895f0c1a0282034c07102520fec0cd806880e30214038939910fe01a46458547056e0af4590804719f1022e0188c7c810b01c49cc84170a760a3c0f4865d0cd2) (q (ReplayFast.packedGroup 6 0x56c04c88ad1a562b3465d810d00421b9440a8537082e34d440b933301c61164345899701f61a4c13b827f0c8a1b145d1806b042e527c4978d1e834701b4290800b000e351c56693151975067618f83ba81bf002c06f419b853a09620ccc00b0649064e07f81d08323002c556418f933a00020c6c06f2da1047e94e811e828b11fc0a24139894a04e2014c00b0051062e1bf8844810f04a404341218016081a017c02f024106265628000830f0b64b0f4023889a008a0c2c00b06c1060e0058ba48303002cb7840af801602ba0bfc00b1b6d05e60058ac682ef002c4264175801640b20b8c00b0b5505be00585a482db002c4f5416b801616a20b2c00b1319058e195831082c30cac186400f86c6003a0acc35b001d055e1ae800e829f0f94007414985fa003a0a0c301001d04fe1f6800e826f0f9c0074131869e003a03ec07d001d04b62ab800e824f154c007407f80fe003a08ec2ff001d043e2a0800e820f1534007407780ee003a082c461001d040e191800e81fb0c8400740ed88ca003a068c00b15ad02d614781ea814b002c77f40a180161a9204fc00b1a59023e0058a50800f027c047840900da284c010800b0a42001c39c9399020e33f2003c521000e27fc047840900da002c04f80e9102649e4981802126fa07c466b4007813e148403680a1082e001a050c06d013e113491b8817266627fc05080c72f6502860718091812203e2003c007020e33b204fc06d1426002c6ed8521013e001c67f89ff260649e440984172f35027e03680210016284c6ed8521011e10246d189ff2cd2204c93c9303023e33fa047c06d0016148404789ff18860ffa047c08f0a4101b60368520810b0214048c05f011101b6036840900162d84596808f8112017c4ff808581d21164072827b27b901b60058b61165a01b429089ff01d2207c3eb808916e601fc578406d811e002c5b08b2d001e148403680851dba02e4044406d801e01b4596800b16c207c45a3406d80162d8422a8b2d24d6207c3eb88130fe6023c00e809100da160c42281fb05a9024601084a50dca04348e5937f091a16bcb508b4e810b002c5b08455165a49ac40a92c7011e239401083d107962d1c5a7969f2622160c27a806d0de23fe4042408f80162d84596802105724df458e4089857a0002010c521004202244ff845924d6204c96d808f16c6505c5af408f8122023c044852113fe008409e8ddd1422283c13040918a420084048408f8a42008404880890a421004010808f027a262c6ee809d000e3682047c0890042023c2904091965a011c6a2408f96c625c45af40898042002c50a85208043002c39a8521011200845b18091011e2c72048c00b16c2105c5a9923710264b6c99e8409051e205429b844d0d9a124c11189450122091c3228097857a2f22047c00b05ce2d82010c089082e148400589ff011e1024198827b142e377c6e380210281023e4ff84170a42002c04780971b8a2b3467640978a4227fc047847910d61164044800b091e48dc4099279260633fc6808097057a086c1508962812f48dc4099279260611e44358e51003a381c66b408f851e14844ff84590112105c0058735000e088c6fc955b102a14dc047894504464c54048c24107c1023e20b85211b8a371c04e866281133524290800b1a8e124c20b8d35165a26544cc89ff01c6556ca688813102e32ec93c92db2666001c6018d1f00ae0bcc36897032cd6056c69585af0b8a170408181050cfa026404f925110161d2c170800e810b23548e540798bce1ce2035c559001d01962e885cd119214ea02bc5c70261008664494d90b6100563298450802720ac66e81d303764012005c00b00ae0054197801300ca005402b8013001618640a790d68027015c00a84eb00161bac009806b2a6a20e409b927f1a4e00040108dbf1c9a1bfc6f3871d09ca01e434d8659109e1f8c17c811d05f501e6005806b1c9a004ca9a927f002a015c2b196d5241e034422b406b80ae002c1d7805712ba004e02b800b075e015c00a84eb001620e40cc80130002095cad585a71222393475185730b961bfc236811117b61c7403540658b2a186429f80a480c32a8c19a833d1ec501668b1915d066e3d9a027c35f001e0164030804f1ee9018619a833d1ee501661af8059001d014e013833b036200040e681d31e39009e01380ed1bf64062013d03b21c6073c8be4015801600541d78056802b015c27b8053002a014c02b800b004e393403083ed07e256aa013c05300ae009c2cf83f102c1009e02b86ff0002014c1a684f700161bac03083ed07ce56ac2d38911097e266c6f385cb020201940138dbf02221c7445187e10ea2198c26d86590cae1a6c53286a107ee18ec56c8429169501961f6825680c3014c1af82e900c901668cd8f77066e4652029c05709ee002c197801300a612fc02c80350e222bcc5d388dd00ea010c03086fb011101868d38c2723ed016602b8013001612fcad58583000201648e8861f184d014e02b8013001e04b40058079066a0cec04280531e86266cad5861f1ef6074c7974053801e01e419a80850676015c00984f700160cbc05c80350e222bcc46e80750086014c03081d320ad014e0898235174e13dc005832f0df6022475180531ba6169c46d80b4811313dc2ba95ab012218240ba408580ae13dc005832f0002) (ReplayFast.packedGroup 6 0x224678870119b5033e031809100d601fc20b8101001603ec04482d3164233c4322840505d209640d78137000e339c0d58bf6816b02d406740ef824e001a072c0ef1e69038608780fc816b02440a5801b01c2018c2478ae700ca017c11c80c7022e2e2c0728b89246e2054963800b016a20145ca411781ca0194048814b003603840319237102a14dc247845315ce033c02f80b904725e0c0638645016903be07a91c281cb033c04880ed00ca052c00d80e100c648dc40a8537091e114c1478ae700be02e411c80c701d22e2c1e880e481d35e0cbc086450eba092a072c09100c6019457380e302962e2402f93e1016e02e420b8b8b036a0bac93991de819f2e2400580891729027600d8065189e37ac5804037882e024200dc01b128e00dc126809100ca2c4c04e8783033e018c65f8b89092609fc6e5805f0201027600d8b1300ca33041988062806f0274589806500c6116400d824d01220cc46608783197e49ac40a87cb0926001c0728037196616241ea8417020232dc06782eb293e1d540da8a05016e02e408b9192806f01941268091066233043c18cbf09261a2c4a3836f07c60e6c1ce84f50202017c01b823906da031c0a2811281cb0194031845900360934048833119821e0c65f926b102649e465a88ad17d1033e032805f00fe21a45c4409196e2006c04882c6813b0394032409181d22c7c5b88bf50122031c03280e3013a33644b380632cd20e9c28184590836204c40a80f9050a339493c853700be2e4c08d80c501ba036404c8cef0e020c7c09b8d5b0f5e0eea048c0e917ea018c0748b1f00ca038c04e8cd9019e124420d955b19ca204c93c811b0132002c68180912df25a9400340e980c6011c0328b7100162c84031845f24d6207c3eb828904ba2bda04ec06300163234074809d16e2024409e8007039600c4bc0409d80ca2dc4144845907860fbc09f9413000e149c9a19401102e546421287ef0fd24ffc19f8403013903a60958065163e038c22c80cf012249ac003881324f22fd433687210235033e0318065019e002c6818d0727362c82067c0ef0dd61ccc03180cf037e019458f80e910260b24003800323223b5c5fa41bf80ca018c07496f7102503be0df8063027a03ba0dfcd0500ca2c7c72d80628123024458f806508be06fc5b8806324d6207c3eb92f315ed072e0328289018e4aec06e8b18812301940718b7100c6116493597b1102e044c99980c7012102160bf81e4803f04240a0801f10c202120e2c0ed024e0a3ca4841c386de06720dbc4f502c506d601b816081df2c7c4b88b22819f30ac591409d99de011c58c4097800e049c077406580ca2a0c031800b150a04f4510406594ea006c52f8063036a001c44880ab082e2a1453e844d013a2a1c032853b1cee19143658096813b018c20b8a7d246e204c51081b5000e02ac542809d14f2327422d85af013253bc3248a7a813b06dc510806314ea04f454180cf013a2a1a067ca750036297c3478063036a001c448872d00ca29244748e77051e106c36380cf14f506f618f8137077d06de0058a84836b28840058a8514ea1274031414b882e2e3208ad2371032210422680f5283220f411286ed029603b2080c063036a06dc0038be914ea2c4c0718417196e114c4a3848f0a2212ac6608813102a18dc93c87f30f9632fc08a810108ea570c65a81c3037a02a40538cbd0225070e1e183e3026e36c465941b5836e2fa458984170132028c65a81bd017a06d20dec063017e07ec0de836f27be1efc0e0c56f014106f60038cb302d60f5404d81c90b5e39920dbcbe91626105c65b8a75000602ac65f8063092e556c40992790fe606dc0ad8099017d06de1f783e9076632cc8a08cb4836b32dc1f18137196605ac1758845290e04ba0d8c3e3123e02fa0d7c3b304b106b61d9800681f7002c00d808918ad0216081844880370214031849b035e06b420b80fb150a25bc4b58cf104f6116400d83ff0a060b8c91b40fb835e06b420b8063049a02ac3c180fb150e53cc53e41af810a002c59041ad80c6096c042812b8016340a042c2bd0016018c0958a21010a2c82095c12b00c60dac9828a828257105c0d781ad04f209f413d827700c6123c22681b1246e205429b812b036a001c51a819f150506d6031820d12c506c6031848f089a2884a788a86835f018c97381ad80c629f41b58b1881df053c18f815880c729fc077806319ee2c6c65c80af0002017c61c89dc81df2c6c65c8b8f14fe06b467b80af041203ba0d6cb8f197229fc142800b015e08240008cf9016e06b4147917281fb03f40ac41ad971e32e46288a7f01ca000c65c80af04121f4c8c4872d19f506a605c943e80c702bc0058cf9163629fc0718cb912b62fcc0ff8063000e067c00182c922f5068e18f83be81cb001c07d81a3001603940318cf883472c6c07dc00708b209ec072800b041a0ffc0428b21056e2b7402f800080db03b418f800e8043003c3568156800f01b4003802114263512010c5210016001c6a38493004201b44ff955b102649e407d8409023e5a1207dc0071806001c0058d4713fe01b42908acd1976043401086e5082e34d4249955b102a1f2c4099279246a22b423a8d2b01f610b4076937f1a3e0f441758175071103ee4ff80fb018e068a07dc06d0a42002c0038d47092627fcaad881324f2)))) (q (q (ReplayFast.packedGroup 6 0xe6ca6b80b7002d0156004805d023a0e84275805480bb002c03394a50f660e741d08149001202dcb7c80c700ba392c1b8837308f612040188003197a02140458076810b1ce406180ed012a043c028405d80ba0e82033c0090006019c1cd807d890211ec24480a480cf0e540a48141001600240018067021a05fc0b78571048602140d096391d3101de0868e4b17c60862033c009016e006c005803101d6000c003806700ee2a5c5978d411a5e0f3c3a340778216006a033c009003605242c181fb0d9e019c03b8ec1083e113422c8a291ce22a3a03bc2bb0035019e00480b7015e000202ec2e90016006c000810b015e0aec0118d3880630024001805d0012000c01893df06de0702018c00900060b9401880670206044a033c00900060b940bb94a48063002400182e502ee0e82004c00900ee00c2021d47b02c500c6021856f0062033ca1f404380fa0e82018c179032654d200cc6ab02f2435a004c0090032044435590d71c9a066406486328033044cbc094a501f600c408b4009865e019c0898019124257acbc0810d021200c4004812124fe00f4734804280cf0cbc0888067015a00cc05a80a12a6a0c1c54a8075197902d61ce8371016902862ba81b329ae0324050408d843a009c19a95a680cf044405f8067011a022a05ac7b307420094422408b81fe2dba033c001121654d40cc8235011602d401882b51352019c02c40e181da038208bc17f1c9902d6018841280fb0e743d988450af25be401286aa80ef0fbc001803107360e8430494d71c99017609f811700ba5e041cd943f18fa044424085770a1a0964019807c80bb04740bb8141022e57ec09f839d0f66529424083730aee14542868517008601dc028805d016202d44224117827e0cbc26480b10385040e01d80e48203535400d40fd80fe02fa07dc4f509de00da07bc0bd108a13d41c840f191763aa2068c4a506f60434152888e818724f4210407d80ee010a030c03904b2272c8e2405980b2096201ccf2300c23d747bf81d303b2077c7b68f3d00723e12030c1a7031101660308058809b044421a80c3056203c405c804d2a66022c06f807d01a2211407b82411e3103c60618111056202fc1f783b3065e498406f80110c3e1894422804902be00fc19d812e818703ec1f7800301be187c3128845048201bc00d80c3088210ec21a87f501720044000810b01e23c6464540fb8006346c2238445088210ec21a8129017e00cc0a2804d091a15f404580df01a2290c1198839007e057c0aa815881a31114220843b086a268c21180d1043a569c0ac8335004d03de11d818704d903a60b585c881cb03740b140cf89ea05ba05ac1991d12242a04ec127029e01b203ec07d0561010627b8af2802f005c020825880a3040c028800e8123000c003407d8dca1b7c3994073825a001a033c299003501968e5801a80c70fa400340378be2007e3188006803701940398063016a006c247807d006e019c6e5801e80fb01f40808090806f018c00d9237103e1f5c0328073006e3bbc57b407b863e04dc0ab401f80fa002c00f4037806e018c00d9237102601f405a8073013a002c00082bd1a0d00de048807d006e001c0e280fa806f018c00d9237103e1f5c05a93a700e5007e0448b20803701f405a806500c6116401b80730036024465b8b19189e007c6fc84ab1b96204c40f80670fae027467981c500f6001a04ec4ff08b607ec1078099035a02fa00fc091006e006c627868f1632255c05a806300e6019404e806701da04fc0058cf1063a031c490811300325e0423f801e813b019401b8b19016a0274031407d816a0194031803700be01f458c809d9b96124c0058cf080fb024405a803700c6017c04e868f016e0cbc05c806508b2123c91b93e101ee372c40a8817084e031c29b87e9051e033c58b885f00f9033e5d38921019d02d6032806308b200dc039801b012209dc142894718922c4c65b8ba702021a3c247923700be02e411c8815018e14dc49080b5019f25840748050816b02440328073050a040402f8b1300c600dc65b848f0472031c91b881726661fa405b80b9128e32cc05a807d80fa01dc45f40b580be06d43aa83d105d60d140be919280f74bcc5f840738016024420b80b5019e039403980fd00f6033c05c8d75036e50fc05b953e81fb01d403d8125026a010c0b181a880e702d40728091082e018c0678065020203ec04480c512da2c8467880e3246e204c93c80fd026604d40b180730362339c3368bf680e7019459080e3019e000c003819117ee0f8c0398ce681fb018c0488417020202246789237102649e40328b2101c603945d380cf138607ec001800717ee0f5c039815b19ce02641b783e305ea0e7485f82910779039604881170202018c03280cf08ba105c6fc84ab102a14dc1498089164233c466d80fd05d61d541e88959018e1914a4380e5017a063c4d1842e822f018c03280cf08ba024420b8df90956205429b8293017202dc09e8117196e04ac659413d816e02e40318065019e117404884171bf212ac40a8537052633c466d812b87a2256409a812a822f033c0488417036a02dc05c80631bf2019422e82bd022e03f477d80c713a604ac1e88bec825708cc009857502e1045e03180cf163205ec58b40fd80c60194067845d0122105c6fc84ab102a14dc11c805f0202) (q (ReplayFast.packedGroup 6 0x24400a8089001601dc039804b07a2004a027c0a500b2013c03b8018809f21142788cdf0d561ad400c404b800636940238b48800b08ec1178004807302441da816b009e0b3401c8061066e066a003c1ad000e011608094868037000c005805d02ca268c27b801b022500560018045002a012c0558b5b168a01d402b80b516ba046457e4057802a012c20b8b09000600545a2804b01562d6c24c804501120af42c880b9005a27a44b28b5d0126039a025c07500ba044c0018015168a01d4022800b16b628ac5ac8289018e4aec08087a2802b005404880bb003100a60548cbc8033000c005808f0e66037a00ac003002a02ac05d807500ba011420b80570032307c61f8c3d185e012c5ef82bd0b220164147802d013a00a40428902803302ec00a8057082e0114055869b00ea018c0628dd91b8201bc23b93cd0f1a49e429b87cd1dde2f3400c8701089e031c32280cf03fe3264650406f8156105c0318dc101763764503869b018a005402b804500ea07fc64c8ca1013a16bc037807d117a0254464828500e204d45e6409d88a601d40534063800602ec00a805701c6105c02280630746024415e81ff00261e4c16a87cf258e027423b8e071b3d027600182bd03fe0b54366883f124a27644ed866307b617142e089050ffe089a02bc003008a02ac5698aaf14aa046456a401980fe027200ac0bb008a01d40488ba7002a120c0509671019202b402b8019009b000c67a890b2a6a13dc0b8401980b202ac081804d0031015e0018417017602ac02b89f1008a024416582bd22f640e40ff81d7187e27a45ef40c98156022402bcdb31bb2015c61e4015882e02ac34d8045012200540778077003e20e40448ad3018a36cc6e083171799007e0a78844802b02ec03a805d01ca000c20b80d30176024470580150aea211400f94870191034e001809102ca21140af9487025e032c009833501c1032e04880c98172001c0d640158006024406f837b00ea03ac05d80951c16005405c81ad0116211427e8006802b024403a805d0292005205dc00300ea0174048809f0266032404980bb01be034a064c003019201d4084804515a237546cd80e3016a14a464f40c9800601d4022869b14ca42dc06480b518fd032600181091bae1a6c0808ad90c9a07b460f40459656011404bc0031a7d011654880750122263c60080451a86043409380cb0126098c5d0962f03fa4442022c045082e34ca022cc010156350436680571a52011438688792562056c04c887510e614dc071924508e2018c251870b094201d4229842b062a025c1dd82cb0902121c0c68140808b000c0318d1d131e01d433b841d01e216bc0228d33014f03e403180e30122031c0538099015a056c73d809c814f031c06488030379011607c80d7008a036c34a404587f2128c053804481f3017408940f18d06318c20e80750686200404b40c9818e03e402f80be812f000c0558d411a3a126420b828f00b234cc4a29487012e1c043a0844e812f03b404b40c58006366c0558d9c815f031454b40758006024400580750002042c15d80af1a46055c062cb2f07564c0a03ac0b9015a01d4422890b107205e203ac00302da0324a9a8159006a13dc02080c502e201d42b980f082f303241ee803682ef065c02041758006211419a812f00cf13f406640138006002c009821d134608ca018c4a500a9007635d8078801b019c35a800c803700c400d4007803a001a00bc5e7002d03de2f380f681a3034400d404d809a001a0b7c5e72c2d03a62f380e8813b0274003416b835e001a04ac095003501c6038801a82c7085c00d40bb800e02ec00d411f8036179c08f40d381a6006a0acc29707d502be14b80ae828f051c0034157852e06120aac2a9003500a6014801a8243179c090400d801a001a0a9c5e70ed9053e1a48006829b179c73e414b8bce310a002c005003505265498006828b179c50541419b5a006a09fca1d003504f62f3816a82670fec00d40cb800e032c00d412d8bce1eda095c5e702e904a6729801a824f001c292801a823b179c48041178bce1312086c01b1196001a084c00712be006a055c0ab000d040e4a4801a81d75d6c00d40e58432006a067c7bd0035032614b88248187179cad540b5a6fa006a052d4cd00350286374801a813f1b9400d40938e5a001a045c61f000d0216304800680fb173c00340778aaa001a037c5d3000d019e30c800680bb043400d40598446006a02ac5e70e69014e14b82c880871294af44031824a08d445540258b16024a00ec049025e1aac19d862502bd000e00180bd0172009409f8001003a2114ad3839700a5009600183ef00160094018953521ae1cd4252806f0ca6027c42240319072000427880250016000c1f7813f078604840a98031072e0664ad1810d00360aec15b84d71a7100c648594d700de0e7c1ab8042804b02f40014019a5f2006a004c0bf2ba2002200bc1210032182c72640098002013c0dd80588007002400180070062005c02a899f073a5be41b883a10f66535c69d814d039200942fa4055802e0e74b7c83a10076015427780e4802f005c004800300fa017400b80550012000c1cd800b000e05fc0b780010ae2019c089810d003602bc08582bb07ae2a5c3a38b2e80cf002c01d811102c6090c4769639218d017605b8008802f002427a84f709d6) (ReplayFast.packedGroup 6 0x16bc00c80ed006e001400b80bd1d5e33d448540178a3e3c0c0288017007e03a2002c00d009a017c05b80ad017201fcb118004806f04dc0de80ad00d900d600680bf00360054013809f0002039440a87cb009a124402e8019028602241c6838b06ce0da44768bff05d6040c5fe802f80d601fc0604023801a01347bc867f003d005e28f8022802b003402680bf002a489405e8016804701a412c401b827e00660068119001631b2003c00d000e292c54880e5102602ec5114007801a1c2c00c83c3009e013402a8007131e2cac69480ed01c6300404280bb10ca002c0138d4100f2126436686ef0da2191443c92b1023602640d1819d014e02941ba893d09aa043c35f40198e1600560058015004e02f400440158016037c05f802724490036006806700c2005403b811f007100560068019008a18dc075400d803200340058070801b006c00c80150016008c02080d30019008e00c8023260649e4409923701f201bca87841700e5008e00c80b5010603e41ff40158032005200dc019003601bc01a802301c1006e0118019003600560058014803748dc40980370176006a011c0ff003218dc01a4019802200e406f80250202032c037806701d60184aad881324f200bc0638023082a08e4174801900be09dc06b806300ce0cc403b868b01be01f401688ad011201d408a804b01da01ea017c0df004a0404065806700c2556c40a92c7102649e407580d700c60cc403b868b00de01f401696f9024609dc062827f0032032423b86ef019e0224b978049004608e47e8802f0229012606f80f50092100c03f8117016e465a024c0df005a3cb402481d9017a3d1c7a1809d032a012c12c412381d6040403780df00ce048c05e80b1003204ec4568293237e01d41a987190779048e06f8e1b0526062a06bc0d70071048606f802481af018403380d702460434090412380c2124c03383472ab5048603b811f81a6006208cc011000e0134375804700f2037c07bc009017a4892060c13700d900ee01d8118806700ec0198258806304dc06040018062000200ec01d000100960128000802f005c0004003800603dc00040d180060342066c00301990476000800302dd03a6000800301d1045608a80008233000c0b04117800606d2010c003004100fe001803e821b047c000410b85da000204dc09b0001042609080008207054c00040ff8006289a07dc14d000103e60a5800081e3000cb9040ef8fe20002075c0031a9503964c2800081c3051400040df800604f400040db8006375206bc0031a41034e2888000819f161400040cb800627c2064c0032e1903160018b0a818704b400040bf8002000c09540bb93aa0002055cc470001029e08e8000814b045c00040a1995e000204ec003290d025e2da8000812b58d40004093894e0002048c001000657ba047c0010006030a046c0032a5d022e00186c8811308040004087841a0002042c5bb0001020e0018c8481031634000407d8b16000203cc589000101de0018d2480eb000c68c407380063692038c0031b3901be001866280cf000c593406380063172030c0031a3901662fc800080af17cc000405587920002027c3d3000101361ea800080970f5c000404780f20002022c0031a4501060018da68073000c545403780062ada01ac0031569009e02a8000803f1814000401b8006293a00cc00317f500560018b488023000c000813d04dd00360018c228013000c06f8e4c800f025c5954005800600143a78b2717f634640519070800b1244256881324f21fcc0028007173a2ba44568b68800f12b4409927910d2288c54688ad149500165818bd718be028c0919546800302440008005017202b41598013108a242c76494d7107200dc0af857b02ea01fc57984b9033a04e470540058002024442280030002002c002801500ea024400380bf0026051c004807301de49fc6a5801918da04bc2c880b507061f6414a90328013000c1e8815d1a9649fc01e9474800f000c00081ad019600f40334001800e000c000809121ae053c045800909ea05c42ba95348003000c0008165000a024405c80ad02ee004c86b814f2a6a0214ad3857501fe021c0b8808301f60234013807f059e5894aee800d02ce05cc7e94001800a005403a8091000202e405680130022000c00580411072268c01a84f700fe12fc06683d1066a2fec6df8f1680030004003c075003500060018001000a005403a809121ae053c04081a5146e2e6c57484590922011caad8183102a105c0498537173e2ea402c8944800b01d40488005000e006c008c0031d6a54d432994d70aea05c427981550489001e001800502ca00540488277000e017c05c80ad002605dc86b9535029e02142ba80ff2b4e05c404180fb011a009c07e82cf2c4a003410481ff03022b8c6fa8a30801b0b6c7dd8feb18823f5a003c00500ea040400d80030122435c00f95350116078c0044005802a024400380050112000c4228231075a08ec11e8277001610bc5658c3516aa11640ff8ebc800b001c03a80910172211435583990292001438c82cb051e0062003c003012205b400380b9108a242c0098839006e057c2bd85ad0022020c01f812f174e0b3c764804d03e9001e00180750122211400380030122211403a800d008a00e2006c09100ea0174027804b0d56386c00687d88097))) (q (ReplayFast.packedGroup 5 0x36466800c809302840004045922a0032021d3b10001010604a800c807f1244006403d856e000201dc087000100e60038c8e806b0204006403380aa0032018c04f001900be026800c8057001c6d94029800e2b02012c007145d008e0038a5a8043001c616401f800e30f200ec00717c900660038b5a802b001c57f4013800e2c3a007c00716c9001600280b1001a001c009800f00162d6c00281fb037a16bc04d4011832a03a2007c0df001a0044007800b002a013c07d80812415003e005800501620ef4b7c800f077e0ddc19380112e02250435a8d8b1979005600280b1001e00540088005033a122400581132e02007408386b5003201ea008c00d001e0014008804f01620674b7c80df119a13bc098808b003325cc0464011801a004406f88cc8023004400784ef000a02c40ce96f901ba0232008c00f09de033401e802a801f0034008800f009e003406f80812449003e003800d002a0964174831f001e04140368011000a2994058819d2df2031c01980f101b6372402694188023004c00a806d0021005605b80048027128c006804f01be020400f920a8023002c0234005800a0cbc00884fd007a49fc066803f015203f2008c0112df2004c0ce80ad00f603b40844013801a013c0094011800200340098015022208ec00c805900ae008416681b900460e0c8de80112391008e8158011206900860068111005a05a400891d5070640e200cc00d002600540278111065e008480c918b070a00648cb4021801a004c00a804f02220cbc1c08383203e405c00cc0110216068c1bb8028802b000400680e70476005416687ec802b22cc006401189ee0244047871900a608d40944007802200060058001000e04846a04007801a000406f8025015d001606f8844800300340008019000e300404480211a520054b7c80051a8201e420b8d330266008c09d80bd01620eec1de843102c5008e00680df005a0024422901f043e027407d812f05d600c2010c00d000a00046a080790041005600680050002350403c80151a52300404480219656006e00680a3012d005600680d501b2031c00280010032001c6a0807901be00b40868c63082e34cc6008089002a071c0ec801b05d600ec903915f025e43dc1168253047646cc88e824f238d006e06f80ed063e04dc010953300fe010c09d89ac802b003406f901f01de00bc09d40078002001c6a140058002006400386371a85000606f800d0036013400c80e51032210400a80270002027c099868b017e00d404d85af13ae0194002801f017202f40118845006f105c04e401f9e0633d40e44005801a013405f80e51032210400f851f0136) (q (ReplayFast.packedGroup 3 0xc40068017004e011c0328001000a00dc001401781be00d407b400d81be005c35580bd0019005e01a80df005a00f400780890036009c0328001000a004e008811d0946022400880bd016602e47578009231a211402d80fb018603ca007c019007e00447cd88191082207c3eb80890062010c02085af010a003c032801300920092000c017005600a400080388023013c01a803b01be00b401e80111d5e46b401380d1121500460278011002f00bc019802a802302dc05e80df006a3c1491285c9004e011c092868b01da005c09d8011243d013e09b800480030a7c000404d87fe0002003c001000e03e2025c0070155) (ReplayFast.packedGroup 2 0x58001017a003401f8001002200d401d80df0012024c42280470a3e00dc05c805a8003000400f8005000600040088031000e008400a8045009a1d1c2d7804b00ca0072006c001003d000e011800181be00d40088031002e000402380fb02a2482c01b8012800300d406f802d007a003c044801b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36889 : (runProg 6 (evenMask 217) (s36889,get4 s36889 0) p36889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h64 h70 h72 h78 h80 h87 h90 h94 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R (R Z6963 u31 31) u70 70),(R u1 Z3 1)⟩,⟨(R u22 Z1205 22),(R Z4696 u112 112),(R (R Z7796 u64 64) u94 94),(R u22 Z1205 22)⟩,⟨Z2155,(R (R (R Z5546 u87 87) u96 96) u112 112),Z2155,Z2155⟩,⟨(R Z2864 u64 64),(R Z6042 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4056 u76 76) u79 79),(R Z7138 u94 94),(R Z191 u76 76)⟩,⟨Z1422,(R Z5008 u76 76),Z1422,Z1422⟩,⟨(R u109 Z2322 109),Z5683,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3016 43),Z6410,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z618,Z4312,Z7483,Z618⟩,⟨Z1770,(R Z5247 u79 79),Z1770,Z1770⟩,⟨(R u49 Z2576 49),Z5749,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3205 u110 110),Z6638,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z1009,(R Z4560 u96 96),(R Z7655 u94 94),Z1009⟩,⟨Z1955,Z5359,Z1955,Z1955⟩,⟨Z2731,Z5813,Z2731,Z2731⟩,⟨Z3433,Z6842,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z6979 u70 70),Z35⟩,⟨(R Z1279 u26 26),(R (R Z4926 u76 76) u79 79),Z7834,(R Z1279 u26 26)⟩,⟨(R u43 Z2217 43),(R Z5562 u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2881,(R Z6076 u70 70),Z2881,Z2881⟩⟩,⟨⟨Z318,(R Z4090 u76 76),Z7234,Z318⟩,⟨(R Z1492 u31 31),(R (R Z5024 u76 76) u112 112),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5700 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3066,(R Z6464 u31 31),Z3066,Z3066⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4416 u87 87),Z7553,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5266 u79 79),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2636,(R Z5765 u96 96),Z2636,Z2636⟩,⟨Z3260,(R Z6719 u70 70),Z3260,Z3260⟩⟩,⟨⟨Z1039,(R Z4580 u96 96),(R Z7677 u64 64),Z1039⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z5377 u96 96) u112 112),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2777,Z5832,Z2777,Z2777⟩,⟨Z3503,Z6865,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7005 u70 70) u94 94),Z88⟩,⟨(R u90 Z1353 90),(R Z4948 u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2237 107),(R Z5581 u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),(R Z6136 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4113 u76 76),Z7418,(R u1 Z414 1)⟩,⟨Z1611,(R Z5040 u76 76),Z1611,Z1611⟩,⟨(R u113 Z2510 113),(R Z5716 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3100,(R Z6500 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z959,Z4508,(R Z7589 u31 31),Z959⟩,⟨Z1859,(R Z5285 u79 79),Z1859,Z1859⟩,⟨Z2662,(R (R Z5781 u96 96) u112 112),Z2662,Z2662⟩,⟨Z3320,Z6786,Z3320,Z3320⟩⟩,⟨⟨(R u22 Z1100 22),Z4607,(R (R Z7747 u31 31) u64 64),(R u22 Z1100 22)⟩,⟨Z2048,Z5401,Z2048,Z2048⟩,⟨Z2802,(R Z5855 u112 112),Z2802,Z2802⟩,⟨Z3578,(R Z6896 u70 70),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z149,Z3866,(R Z7032 u70 70),Z149⟩,⟨Z1388,(R (R Z4992 u76 76) u96 96),Z1388,Z1388⟩,⟨(R u107 Z2270 107),(R Z5666 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2979 90),Z6330,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z512,(R (R Z4234 u79 79) u112 112),(R (R Z7453 u31 31) u94 94),Z512⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5056 u76 76),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5733 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 Z3143 109),(R Z6582 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z993,Z4537,(R Z7617 u64 64),Z993⟩,⟨Z1887,(R Z5308 u79 79),Z1887,Z1887⟩,⟨Z2678,(R Z5797 u112 112),Z2678,Z2678⟩,⟨Z3357,(R Z6810 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u22 Z1117 22),Z4640,(R Z7777 u94 94),(R u22 Z1117 22)⟩,⟨Z2078,(R Z5528 u87 87),Z2078,Z2078⟩,⟨(R Z2837 u87 87),(R Z5954 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3637,(R Z6940 u70 70),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z6967 u70 70),(R u65 Z19 65)⟩,⟨(R u22 Z1212 22),(R Z4703 u112 112),(R Z7803 u31 31),(R u22 Z1212 22)⟩,⟨Z2178,(R (R Z5550 u87 87) u96 96),Z2178,Z2178⟩,⟨Z2868,(R Z6050 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4068 u76 76) u87 87),Z7163,(R u1 Z206 1)⟩,⟨Z1432,(R (R Z5012 u76 76) u96 96),Z1432,Z1432⟩,⟨(R u109 Z2326 109),Z5687,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3028 107),Z6422,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4380 u87 87),Z7502,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1775,(R (R Z5253 u79 79) u112 112),Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R Z5753 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3210 u94 94) u110 110),Z6674,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z1018,(R Z4566 u96 96),(R (R Z7659 u64 64) u94 94),Z1018⟩,⟨Z1964,(R Z5363 u96 96),Z1964,Z1964⟩,⟨Z2748,Z5817,Z2748,Z2748⟩,⟨Z3439,(R Z6849 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R (R Z6992 u70 70) u94 94),(R u1 Z39 1)⟩,⟨(R u90 Z1287 90),(R (R Z4931 u76 76) u79 79),Z7843,(R u90 Z1287 90)⟩,⟨(R u43 Z2224 43),(R Z5568 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2885,(R Z6084 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u72 Z333 72),(R Z4096 u76 76),(R Z7261 u94 94),(R u72 Z333 72)⟩,⟨Z1509,(R Z5028 u76 76),Z1509,Z1509⟩,⟨(R Z2457 u16 16),Z5704,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3075 u64 64),Z6472,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4473 u96 96),(R Z7563 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),(R (R Z5271 u79 79) u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,(R (R Z5769 u96 96) u112 112),Z2646,Z2646⟩,⟨Z3291,(R Z6725 u70 70),Z3291,Z3291⟩⟩,⟨⟨(R u22 Z1044 22),(R Z4584 u96 96),Z7682,(R u22 Z1044 22)⟩,⟨Z2012,(R Z5381 u96 96),Z2012,Z2012⟩,⟨(R Z2784 u86 86),Z5839,(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3519,Z6871,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R (R Z7012 u31 31) u70 70),(R u1 Z100 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4968 u76 76) u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2241 107),(R Z5653 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,Z6182,Z2949,Z2949⟩⟩,⟨⟨Z463,(R Z4120 u76 76),Z7423,Z463⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R Z5044 u76 76),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2514 113),Z5721,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3104,(R Z6538 u31 31),Z3104,Z3104⟩⟩,⟨⟨Z971,(R Z4515 u96 96),(R Z7598 u94 94),Z971⟩,⟨Z1867,(R Z5290 u79 79),Z1867,Z1867⟩,⟨Z2666,(R Z5785 u96 96),Z2666,Z2666⟩,⟨Z3324,(R Z6792 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u22 Z1104 22),Z4614,Z7751,(R u22 Z1104 22)⟩,⟨Z2052,(R Z5408 u112 112),Z2052,Z2052⟩,⟨Z2810,Z5860,Z2810,Z2810⟩,⟨Z3599,(R Z6904 u70 70),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3875,(R Z7073 u94 94),(R Z162 u8 8)⟩,⟨Z1397,(R Z4996 u76 76),Z1397,Z1397⟩,⟨(R u45 Z2298 45),(R Z5670 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u90 Z2987 90),(R Z6346 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4244 u79 79),(R Z7457 u94 94),(R u43 Z530 43)⟩,⟨Z1731,(R (R Z5198 u79 79) u96 96),Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z5737,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 Z3151 109),(R Z6590 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z997,Z4544,Z7623,Z997⟩,⟨(R u45 Z1892 45),(R (R Z5330 u87 87) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z5801,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3375,Z6814,Z3375,Z3375⟩⟩,⟨⟨Z1151,(R Z4656 u112 112),(R (R Z7781 u64 64) u94 94),Z1151⟩,⟨(R u72 Z2085 72),(R (R Z5532 u87 87) u96 96),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2841,Z5976,Z2841,Z2841⟩,⟨Z3654,(R (R Z6945 u64 64) u70 70),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z6971 u70 70),(R u65 Z24 65)⟩,⟨(R u72 Z1246 72),Z4711,Z7818,(R u72 Z1246 72)⟩,⟨Z2201,(R (R Z5554 u87 87) u112 112),Z2201,Z2201⟩,⟨Z2873,(R Z6058 u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z239 65),(R Z4078 u76 76),Z7215,(R u65 Z239 65)⟩,⟨Z1448,(R (R (R Z5016 u76 76) u96 96) u112 112),Z1448,Z1448⟩,⟨(R u45 Z2331 45),Z5692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3037 107),Z6442,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4388 u87 87),(R Z7511 u64 64),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1781,(R Z5257 u79 79),Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z5757 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R (R Z3236 u31 31) u64 64),Z6690,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨Z1026,(R (R Z4571 u96 96) u112 112),(R (R Z7666 u31 31) u64 64),Z1026⟩,⟨Z1970,Z5369,Z1970,Z1970⟩,⟨(R u22 Z2754 22),Z5824,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3464,(R Z6853 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z6996 u70 70),(R u1 Z44 1)⟩,⟨(R u90 Z1336 90),(R (R Z4938 u76 76) u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2228 107),(R Z5573 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,(R Z6094 u70 70),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4100 u76 76),(R Z7402 u94 94),(R u80 (R u72 Z387 72) 80)⟩,⟨(R Z1515 u94 94),(R Z5032 u76 76),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2490 49),(R Z5708 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,Z6480,Z3080,Z3080⟩⟩,⟨⟨(R Z907 u26 26),Z4478,(R Z7570 u31 31),(R Z907 u26 26)⟩,⟨Z1843,(R Z5277 u79 79),Z1843,Z1843⟩,⟨Z2650,(R Z5773 u96 96),Z2650,Z2650⟩,⟨(R Z3311 u112 112),Z6735,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z4594,(R (R Z7704 u64 64) u94 94),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2020,Z5387,Z2020,Z2020⟩,⟨Z2790,(R Z5843 u112 112),Z2790,Z2790⟩,⟨Z3553,(R Z6880 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R (R Z7021 u64 64) u70 70),(R u65 Z118 65)⟩,⟨Z1368,(R (R Z4972 u76 76) u87 87),Z1368,Z1368⟩,⟨(R u43 Z2245 43),(R Z5658 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2963,Z6304,Z2963,Z2963⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4208 u79 79),Z7428,(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1647 u31 31) u64 64),(R (R Z5048 u76 76) u112 112),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u113 Z2518 113),Z5725,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 Z3117 45),Z6560,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z984 u87 87),Z4522,(R Z7602 u94 94),(R Z984 u87 87)⟩,⟨Z1878,(R (R Z5298 u79 79) u112 112),Z1878,Z1878⟩,⟨Z2670,Z5789,Z2670,Z2670⟩,⟨Z3328,(R Z6797 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u22 Z1108 22),Z4620,(R Z7758 u64 64),(R u22 Z1108 22)⟩,⟨Z2060,Z5415,Z2060,Z2060⟩,⟨Z2818,(R Z5864 u112 112),Z2818,Z2818⟩,⟨Z3616,(R Z6913 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3881,Z7089,(R Z166 u8 8)⟩,⟨Z1409,(R Z5000 u76 76),Z1409,Z1409⟩,⟨(R u45 Z2308 45),Z5674,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2991 90),Z6356,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4265,(R (R Z7467 u31 31) u64 64),(R (R Z559 u76 76) u79 79)⟩,⟨Z1746,(R Z5204 u79 79),Z1746,Z1746⟩,⟨(R u113 Z2552 113),Z5741,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3180 u64 64),(R (R Z6597 u64 64) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1001,Z4549,(R Z7634 u94 94),Z1001⟩,⟨(R u109 Z1924 109),(R Z5336 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),Z5805,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3385,(R Z6821 u31 31),Z3385,Z3385⟩⟩,⟨⟨Z1158,(R Z4676 u112 112),(R (R Z7786 u64 64) u94 94),Z1158⟩,⟨(R u72 Z2094 72),(R Z5536 u87 87),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2847,(R Z5994 u94 94),Z2847,Z2847⟩,⟨Z3675,(R (R Z6950 u70 70) u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R Z6975 u70 70),(R u65 Z29 65)⟩,⟨Z1267,Z4720,(R Z7826 u64 64),Z1267⟩,⟨(R Z2206 u110 110),(R Z5558 u87 87),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2877,(R (R Z6068 u70 70) u94 94),Z2877,Z2877⟩⟩,⟨⟨Z300,(R (R Z4084 u76 76) u96 96),(R Z7226 u64 64),Z300⟩,⟨Z1471,(R (R Z5020 u76 76) u96 96),Z1471,Z1471⟩,⟨(R u45 Z2337 45),Z5696,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3045 107),Z6454,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4404 u87 87) u112 112),(R Z7535 u94 94),(R (R Z748 u16 16) u31 31)⟩,⟨(R u43 Z1793 43),(R Z5262 u79 79),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2616 113),(R Z5761 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3246,(R Z6708 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z1030,(R Z4575 u96 96),(R Z7672 u64 64),Z1030⟩,⟨(R Z1990 u110 110),(R Z5373 u96 96),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2768,(R Z5828 u112 112),Z2768,Z2768⟩,⟨Z3495,(R Z6858 u31 31),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R (R (R Z7001 u31 31) u70 70) u94 94),(R u65 Z69 65)⟩,⟨(R u90 Z1343 90),(R Z4943 u76 76),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2233 107),(R (R Z5577 u87 87) u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,Z6122,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4104 u76 76) u112 112),Z7413,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1523,(R Z5036 u76 76),Z1523,Z1523⟩,⟨(R u113 Z2506 113),(R (R Z5712 u96 96) u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3093,Z6488,Z3093,Z3093⟩⟩,⟨⟨Z936,Z4492,Z7574,Z936⟩,⟨Z1851,(R Z5281 u79 79),Z1851,Z1851⟩,⟨Z2654,(R Z5777 u96 96),Z2654,Z2654⟩,⟨(R (R Z3316 u96 96) u112 112),Z6779,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u22 Z1096 22),Z4600,(R Z7737 u94 94),(R u22 Z1096 22)⟩,⟨Z2043,Z5393,Z2043,Z2043⟩,⟨Z2795,Z5851,Z2795,Z2795⟩,⟨Z3560,(R Z6888 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R Z7027 u70 70),(R u65 Z128 65)⟩,⟨(R Z1383 u31 31),(R (R Z4976 u76 76) u87 87),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2249 43),Z5662,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2972 u26 26),(R Z6318 u31 31),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4220 u79 79),(R Z7444 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5052 u76 76),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z5729,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 Z3134 109),(R Z6574 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z989,(R Z4533 u112 112),(R Z7608 u31 31),Z989⟩,⟨Z1882,(R (R Z5304 u79 79) u112 112),Z1882,Z1882⟩,⟨Z2674,Z5793,Z2674,Z2674⟩,⟨Z3351,(R Z6805 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u22 Z1112 22),(R Z4629 u112 112),(R (R Z7772 u31 31) u94 94),(R u22 Z1112 22)⟩,⟨(R Z2072 u8 8),(R Z5523 u87 87),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2830,(R Z5868 u112 112),Z2830,Z2830⟩,⟨Z3620,(R Z6936 u70 70),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z177,Z3885,(R Z7109 u94 94),Z177⟩,⟨Z1418,(R Z5004 u76 76),Z1418,Z1418⟩,⟨(R u45 Z2312 45),Z5678,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3005 43),Z6386,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4277,Z7474,(R Z587 u16 16)⟩,⟨Z1755,(R (R Z5226 u79 79) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z5745 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3185,(R Z6616 u31 31),Z3185,Z3185⟩⟩,⟨⟨Z1005,(R Z4554 u96 96),Z7648,Z1005⟩,⟨(R u109 Z1936 109),Z5355,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),(R Z5809 u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3413,Z6825,Z3413,Z3413⟩⟩,⟨⟨Z1167,Z4688,(R Z7791 u94 94),Z1167⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5542 u87 87) u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,Z6007,Z2856,Z2856⟩,⟨Z3686,(R Z6959 u70 70),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R Z6964 u70 70),(R u1 Z9 1)⟩,⟨Z1206,(R Z4700 u112 112),(R Z7797 u31 31),Z1206⟩,⟨Z2175,(R (R Z5547 u87 87) u96 96),Z2175,Z2175⟩,⟨(R Z2865 u64 64),(R Z6044 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z194,(R Z4058 u76 76),(R Z7141 u94 94),Z194⟩,⟨Z1423,(R Z5009 u76 76),Z1423,Z1423⟩,⟨(R u109 Z2323 109),Z5684,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3018 43),(R Z6414 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4373 u87 87),(R Z7485 u64 64),(R u45 Z631 45)⟩,⟨Z1772,(R (R Z5248 u79 79) u96 96),Z1772,Z1772⟩,⟨(R u49 Z2578 49),Z5750,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3207 u94 94) u110 110),Z6658,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z1010,(R Z4561 u96 96),(R Z7656 u94 94),Z1010⟩,⟨Z1956,Z5360,Z1956,Z1956⟩,⟨Z2734,Z5814,Z2734,Z2734⟩,⟨Z3434,Z6843,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R Z6980 u70 70),(R u1 Z36 1)⟩,⟨(R u90 Z1281 90),(R (R (R Z4927 u76 76) u79 79) u96 96),Z7837,(R u90 Z1281 90)⟩,⟨(R u43 Z2221 43),(R Z5564 u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2882,(R Z6078 u70 70),Z2882,Z2882⟩⟩,⟨⟨Z320,(R Z4091 u76 76),(R (R Z7257 u31 31) u94 94),Z320⟩,⟨Z1503,(R Z5025 u76 76),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5701 u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3067,Z6466,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4420 u87 87),Z7557,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),(R Z5267 u79 79),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2638,(R Z5766 u96 96),Z2638,Z2638⟩,⟨Z3261,(R Z6721 u70 70),Z3261,Z3261⟩⟩,⟨⟨Z1040,(R Z4581 u96 96),Z7678,Z1040⟩,⟨Z1996,(R Z5378 u96 96),Z1996,Z1996⟩,⟨Z2781,Z5833,Z2781,Z2781⟩,⟨Z3505,Z6866,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R Z7006 u70 70) u94 94),(R u1 Z89 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4949 u76 76),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2238 107),(R Z5582 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,(R Z6140 u31 31),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),(R Z4114 u76 76),Z7419,(R u65 Z434 65)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z5041 u76 76),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2511 113),Z5718,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3101,Z6518,Z3101,Z3101⟩⟩,⟨⟨Z960,Z4512,Z7592,Z960⟩,⟨Z1862,(R Z5286 u79 79),Z1862,Z1862⟩,⟨Z2663,(R (R Z5782 u96 96) u112 112),Z2663,Z2663⟩,⟨Z3321,Z6787,Z3321,Z3321⟩⟩,⟨⟨(R u22 Z1101 22),Z4608,Z7748,(R u22 Z1101 22)⟩,⟨Z2049,Z5404,Z2049,Z2049⟩,⟨Z2804,Z5857,Z2804,Z2804⟩,⟨Z3589,(R Z6897 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z155,Z3868,(R (R Z7033 u64 64) u70 70),Z155⟩,⟨Z1391,(R Z4993 u76 76),Z1391,Z1391⟩,⟨(R u107 Z2271 107),(R (R Z5667 u96 96) u112 112),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2983,Z6332,Z2983,Z2983⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4236 u79 79) u112 112),(R Z7454 u94 94),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5194 u79 79) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z5734,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 Z3145 109),(R Z6584 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z994,Z4539,Z7618,Z994⟩,⟨Z1888,(R Z5309 u79 79),Z1888,Z1888⟩,⟨Z2679,Z5798,Z2679,Z2679⟩,⟨Z3359,Z6811,Z3359,Z3359⟩⟩,⟨⟨(R u22 Z1119 22),Z4644,(R Z7778 u94 94),(R u22 Z1119 22)⟩,⟨(R u72 Z2079 72),(R Z5529 u87 87),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R Z2838 u87 87),(R Z5956 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z3639,(R Z6941 u70 70),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z6968 u70 70),(R u65 Z20 65)⟩,⟨(R u22 Z1214 22),(R Z4704 u112 112),(R Z7804 u31 31),(R u22 Z1214 22)⟩,⟨Z2195,(R Z5551 u87 87),Z2195,Z2195⟩,⟨Z2869,(R Z6052 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z231 65),(R Z4074 u76 76),Z7167,(R u65 Z231 65)⟩,⟨Z1433,(R (R Z5013 u76 76) u96 96),Z1433,Z1433⟩,⟨(R u109 Z2327 109),Z5689,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3031 107),Z6428,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4384 u87 87) u96 96),(R Z7503 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1778,(R Z5254 u79 79),Z1778,Z1778⟩,⟨(R u49 Z2591 49),(R Z5754 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3211,Z6676,Z3211,Z3211⟩⟩,⟨⟨Z1019,(R Z4568 u96 96),(R Z7660 u31 31),Z1019⟩,⟨Z1966,Z5365,Z1966,Z1966⟩,⟨(R u22 Z2749 22),(R Z5818 u112 112),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3460,(R Z6850 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R (R Z6993 u31 31) u70 70),(R u1 Z40 1)⟩,⟨Z1293,(R (R (R Z4932 u76 76) u79 79) u112 112),(R Z7845 u64 64),Z1293⟩,⟨(R u43 Z2225 43),(R Z5569 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2886,(R Z6086 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4097 u76 76),(R (R Z7264 u64 64) u94 94),(R (R Z352 u79 79) u87 87)⟩,⟨Z1510,(R Z5029 u76 76),Z1510,Z1510⟩,⟨(R (R Z2458 u16 16) u64 64),Z5705,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3077 u64 64),Z6474,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4474 u96 96),Z7567,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R (R Z5272 u79 79) u96 96) u112 112),Z1837,Z1837⟩,⟨Z2647,(R Z5770 u96 96),Z2647,Z2647⟩,⟨Z3292,(R Z6726 u70 70),Z3292,Z3292⟩⟩,⟨⟨Z1068,(R Z4586 u96 96),Z7683,Z1068⟩,⟨Z2015,Z5382,Z2015,Z2015⟩,⟨(R Z2785 u86 86),Z5840,(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3524,Z6872,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R Z7016 u70 70),(R u1 Z104 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z4969 u76 76) u87 87) u96 96),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨Z2952,Z6296,Z2952,Z2952⟩⟩,⟨⟨Z474,(R Z4192 u79 79),Z7424,Z474⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z5045 u76 76),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2515 113),Z5722,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3105,(R Z6540 u31 31),Z3105,Z3105⟩⟩,⟨⟨Z972,(R Z4516 u96 96),(R Z7599 u94 94),Z972⟩,⟨Z1875,(R Z5292 u79 79),Z1875,Z1875⟩,⟨Z2667,(R Z5786 u96 96),Z2667,Z2667⟩,⟨Z3325,Z6793,Z3325,Z3325⟩⟩,⟨⟨(R u22 Z1105 22),Z4616,(R Z7753 u64 64),(R u22 Z1105 22)⟩,⟨Z2054,(R Z5409 u112 112),Z2054,Z2054⟩,⟨Z2813,Z5861,Z2813,Z2813⟩,⟨Z3613,(R Z6905 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3878,Z7078,(R Z163 u8 8)⟩,⟨Z1403,(R (R Z4997 u76 76) u112 112),Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R Z5671 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2988 90),(R Z6348 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4246 u79 79),(R Z7458 u94 94),(R u43 Z531 43)⟩,⟨Z1742,(R Z5199 u79 79),Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R Z5738 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3158,(R Z6592 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z998,Z4545,(R Z7626 u64 64),Z998⟩,⟨(R u45 Z1898 45),(R Z5331 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2694 49),(R Z5802 u112 112),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3378,(R Z6817 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z1152,Z4664,(R Z7782 u94 94),Z1152⟩,⟨Z2087,(R Z5533 u87 87),Z2087,Z2087⟩,⟨Z2843,Z5978,Z2843,Z2843⟩,⟨Z3660,(R Z6947 u70 70),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R Z6972 u70 70),(R u65 Z26 65)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),Z4712,Z7819,(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R Z2202 u110 110),(R Z5555 u87 87),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2874,(R Z6062 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R Z244 u70 70),(R Z4079 u76 76),(R Z7218 u94 94),(R Z244 u70 70)⟩,⟨(R u90 Z1454 90),(R (R Z5017 u76 76) u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2332 45),(R Z5693 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3041 107),(R Z6448 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R Z4392 u87 87),Z7526,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1782,(R (R Z5258 u79 79) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z5758 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3237 u31 31),Z6694,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z1027,(R (R Z4572 u96 96) u112 112),Z7667,Z1027⟩,⟨Z1972,Z5370,Z1972,Z1972⟩,⟨Z2755,Z5825,Z2755,Z2755⟩,⟨Z3465,(R (R Z6855 u64 64) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R Z6997 u70 70),(R u65 Z63 65)⟩,⟨(R u90 Z1337 90),(R Z4940 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2229 107),(R Z5574 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2890,(R (R Z6098 u64 64) u70 70),Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4101 u76 76) u112 112),Z7406,(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1516 u94 94),(R Z5033 u76 76),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2492 49),(R Z5709 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3083,Z6482,Z3083,Z3083⟩⟩,⟨⟨(R u90 Z923 90),Z4482,Z7571,(R u90 Z923 90)⟩,⟨Z1847,(R Z5278 u79 79),Z1847,Z1847⟩,⟨Z2651,(R (R Z5774 u96 96) u112 112),Z2651,Z2651⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z6739 u94 94),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z4596,Z7714,(R (R Z1091 u86 86) u87 87)⟩,⟨Z2021,Z5388,Z2021,Z2021⟩,⟨Z2791,(R Z5845 u112 112),Z2791,Z2791⟩,⟨Z3555,(R Z6883 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R Z7022 u70 70),(R u65 Z125 65)⟩,⟨Z1369,(R (R Z4973 u76 76) u87 87),Z1369,Z1369⟩,⟨(R u43 Z2246 43),Z5659,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2968 u26 26),Z6312,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4212 u79 79),Z7429,(R (R Z485 u14 14) u26 26)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R Z5049 u76 76) u112 112),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2519 113),Z5726,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 Z3119 45),(R Z6568 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z985 u87 87),Z4524,(R Z7603 u94 94),(R Z985 u87 87)⟩,⟨Z1879,(R Z5299 u79 79),Z1879,Z1879⟩,⟨Z2671,Z5790,Z2671,Z2671⟩,⟨Z3333,Z6800,Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1109 22),Z4624,(R Z7765 u64 64),(R u22 Z1109 22)⟩,⟨Z2061,Z5417,Z2061,Z2061⟩,⟨Z2819,(R Z5865 u112 112),Z2819,Z2819⟩,⟨Z3617,(R Z6932 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3882,Z7091,(R Z167 u8 8)⟩,⟨Z1410,(R Z5001 u76 76),Z1410,Z1410⟩,⟨(R u45 Z2309 45),(R Z5675 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2992 90),(R Z6366 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z567,Z4266,Z7468,Z567⟩,⟨Z1748,(R Z5206 u79 79),Z1748,Z1748⟩,⟨(R u113 Z2553 113),Z5742,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3181 u64 64),(R (R Z6598 u64 64) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1002,Z4550,(R Z7643 u94 94),Z1002⟩,⟨(R u109 Z1925 109),(R Z5338 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),Z5806,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3388,Z6822,Z3388,Z3388⟩⟩,⟨⟨Z1160,Z4680,(R Z7787 u94 94),Z1160⟩,⟨(R Z2096 u112 112),(R (R Z5537 u87 87) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2850,(R Z5996 u94 94),Z2850,Z2850⟩,⟨Z3680,(R Z6953 u70 70),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R Z6976 u70 70),(R u65 Z30 65)⟩,⟨(R Z1275 u26 26),Z4724,(R Z7829 u64 64),(R Z1275 u26 26)⟩,⟨(R u43 Z2212 43),(R Z5559 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R (R Z6070 u31 31) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z314,(R Z4086 u76 76),(R Z7229 u94 94),Z314⟩,⟨(R Z1487 u31 31),(R Z5021 u76 76),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5697,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3052,Z6456,Z3052,Z3052⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4408 u87 87),(R (R Z7538 u64 64) u94 94),(R (R Z749 u16 16) u31 31)⟩,⟨(R u43 Z1801 43),(R (R Z5263 u79 79) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2617 113),(R Z5762 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3252,(R Z6712 u64 64),Z3252,Z3252⟩⟩,⟨⟨Z1031,(R Z4576 u96 96),Z7673,Z1031⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5374 u96 96),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2771,(R Z5829 u112 112),Z2771,Z2771⟩,⟨Z3498,(R Z6859 u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R (R Z7002 u70 70) u94 94),(R u65 Z70 65)⟩,⟨(R u90 Z1347 90),(R Z4944 u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2234 107),(R (R Z5578 u87 87) u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2898 49),Z6124,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4106 u76 76),(R Z7414 u94 94),(R u72 Z398 72)⟩,⟨(R u22 Z1528 22),(R (R Z5037 u76 76) u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u113 Z2507 113),(R Z5713 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3095,(R Z6490 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z941,(R Z4496 u112 112),Z7576,Z941⟩,⟨Z1853,(R Z5282 u79 79),Z1853,Z1853⟩,⟨Z2659,(R Z5778 u96 96),Z2659,Z2659⟩,⟨Z3317,Z6781,Z3317,Z3317⟩⟩,⟨⟨(R u22 Z1097 22),(R Z4602 u112 112),(R (R Z7740 u64 64) u94 94),(R u22 Z1097 22)⟩,⟨Z2044,Z5394,Z2044,Z2044⟩,⟨Z2796,Z5852,Z2796,Z2796⟩,⟨Z3561,(R Z6889 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7029 u70 70),(R u65 Z130 65)⟩,⟨Z1384,(R (R Z4977 u76 76) u87 87),Z1384,Z1384⟩,⟨(R u43 Z2250 43),(R Z5663 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2973,(R Z6320 u31 31),Z2973,Z2973⟩⟩,⟨⟨(R u78 Z503 78),(R Z4224 u79 79),Z7448,(R u78 Z503 78)⟩,⟨Z1678,(R Z5053 u76 76),Z1678,Z1678⟩,⟨(R u49 Z2524 49),Z5730,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 Z3137 109),(R Z6576 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z990,(R Z4534 u112 112),Z7612,Z990⟩,⟨Z1884,(R (R Z5305 u79 79) u112 112),Z1884,Z1884⟩,⟨Z2675,Z5794,Z2675,Z2675⟩,⟨Z3352,Z6806,Z3352,Z3352⟩⟩,⟨⟨(R u22 Z1113 22),(R Z4631 u112 112),(R (R Z7774 u31 31) u94 94),(R u22 Z1113 22)⟩,⟨(R Z2073 u8 8),(R Z5525 u87 87),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2834,Z5869,Z2834,Z2834⟩,⟨Z3632,(R (R Z6937 u70 70) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3886,Z7112,(R u72 Z179 72)⟩,⟨Z1419,(R Z5005 u76 76),Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z5679,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3009 43),Z6402,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4280,Z7475,(R Z588 u16 16)⟩,⟨Z1756,(R (R Z5229 u79 79) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z5746 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3186,(R Z6620 u31 31),Z3186,Z3186⟩⟩,⟨⟨Z1006,(R Z4555 u96 96),(R (R Z7652 u31 31) u94 94),Z1006⟩,⟨Z1939,Z5356,Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R Z5810 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3417,(R Z6828 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1201,Z4690,(R Z7792 u94 94),Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5543 u87 87) u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,Z6008,Z2859,Z2859⟩,⟨Z3690,(R Z6960 u70 70),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R Z6965 u70 70),(R u1 Z12 1)⟩,⟨Z1208,(R Z4701 u112 112),(R Z7798 u31 31),Z1208⟩,⟨Z2176,(R (R Z5548 u87 87) u96 96),Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R Z6046 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4060 u76 76),(R Z7142 u94 94),(R u1 Z195 1)⟩,⟨Z1430,(R Z5010 u76 76),Z1430,Z1430⟩,⟨(R u109 Z2324 109),Z5685,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3019 43),(R Z6416 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4376 u87 87),(R Z7492 u94 94),(R u45 Z633 45)⟩,⟨Z1773,(R Z5249 u79 79),Z1773,Z1773⟩,⟨(R u49 Z2579 49),Z5751,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3208 u94 94) u110 110),Z6660,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z1016,(R Z4563 u96 96),(R Z7657 u94 94),Z1016⟩,⟨Z1959,Z5361,Z1959,Z1959⟩,⟨Z2745,Z5815,Z2745,Z2745⟩,⟨Z3436,Z6844,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R (R Z6981 u64 64) u70 70),(R u1 Z37 1)⟩,⟨(R u90 Z1283 90),(R (R Z4928 u76 76) u79 79),(R Z7839 u64 64),(R u90 Z1283 90)⟩,⟨(R u43 Z2222 43),(R Z5566 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,(R Z6080 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R Z323 u8 8),(R Z4092 u76 76),(R Z7258 u94 94),(R Z323 u8 8)⟩,⟨Z1506,(R Z5026 u76 76),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5702,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3073 u64 64),Z6468,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,(R Z7560 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z5268 u79 79) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2639,(R Z5767 u96 96),Z2639,Z2639⟩,⟨Z3262,(R (R Z6722 u70 70) u94 94),Z3262,Z3262⟩⟩,⟨⟨Z1041,(R Z4582 u96 96),Z7679,Z1041⟩,⟨Z2006,(R Z5379 u96 96),Z2006,Z2006⟩,⟨(R Z2782 u86 86),Z5835,(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3506,Z6869,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R (R Z7007 u70 70) u94 94),(R u1 Z91 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4950 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2239 107),(R Z5585 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,Z6154,Z2946,Z2946⟩⟩,⟨⟨Z455,(R Z4116 u76 76),Z7420,Z455⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R Z5042 u76 76) u112 112),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2512 113),Z5719,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3102,(R Z6534 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z962,(R Z4513 u96 96),Z7593,Z962⟩,⟨Z1863,(R (R Z5287 u79 79) u112 112),Z1863,Z1863⟩,⟨Z2664,(R Z5783 u96 96),Z2664,Z2664⟩,⟨Z3322,Z6788,Z3322,Z3322⟩⟩,⟨⟨(R u22 Z1102 22),Z4610,Z7749,(R u22 Z1102 22)⟩,⟨Z2050,Z5405,Z2050,Z2050⟩,⟨Z2805,Z5858,Z2805,Z2805⟩,⟨Z3591,(R Z6898 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z156,Z3873,(R (R Z7036 u64 64) u70 70),Z156⟩,⟨Z1394,(R Z4994 u76 76),Z1394,Z1394⟩,⟨(R u107 Z2276 107),(R Z5668 u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2984,Z6334,Z2984,Z2984⟩⟩,⟨⟨(R u43 Z522 43),(R Z4238 u79 79),(R Z7455 u94 94),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5196 u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z5735,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 Z3147 109),(R Z6586 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z995,Z4540,Z7619,Z995⟩,⟨Z1889,(R Z5312 u79 79),Z1889,Z1889⟩,⟨Z2680,Z5799,Z2680,Z2680⟩,⟨Z3372,Z6812,Z3372,Z3372⟩⟩,⟨⟨(R u22 Z1121 22),Z4648,(R Z7779 u94 94),(R u22 Z1121 22)⟩,⟨Z2081,(R Z5530 u87 87),Z2081,Z2081⟩,⟨(R Z2839 u87 87),Z5970,(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3641,(R Z6942 u70 70),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z6969 u70 70),(R u65 Z21 65)⟩,⟨(R u22 Z1216 22),(R Z4708 u112 112),(R (R Z7807 u31 31) u64 64),(R u22 Z1216 22)⟩,⟨Z2196,(R Z5552 u87 87),Z2196,Z2196⟩,⟨Z2870,(R Z6054 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),(R Z4076 u76 76),Z7189,(R u65 Z232 65)⟩,⟨(R u90 Z1441 90),(R (R Z5014 u76 76) u96 96),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5690,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u107 Z3033 107),Z6430,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4385 u87 87),Z7507,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1779,(R Z5255 u79 79),Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z5755 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6682,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z1021,(R (R Z4569 u96 96) u112 112),(R Z7663 u31 31),Z1021⟩,⟨Z1967,Z5367,Z1967,Z1967⟩,⟨(R u22 Z2750 22),Z5819,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3462,(R Z6851 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z6994 u70 70),(R u1 Z41 1)⟩,⟨Z1306,(R (R Z4933 u76 76) u79 79),(R Z7848 u64 64),Z1306⟩,⟨(R u107 Z2226 107),(R Z5570 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2887,(R Z6088 u70 70),Z2887,Z2887⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4098 u76 76),Z7399,(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1513 u94 94),(R Z5030 u76 76),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5706,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3078 u64 64),Z6476,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z883,(R Z4475 u96 96),Z7568,Z883⟩,⟨Z1840,(R (R Z5273 u79 79) u96 96),Z1840,Z1840⟩,⟨Z2648,(R Z5771 u96 96),Z2648,Z2648⟩,⟨Z3295,(R Z6727 u70 70),Z3295,Z3295⟩⟩,⟨⟨Z1088,(R Z4588 u96 96),(R Z7684 u64 64),Z1088⟩,⟨Z2017,Z5383,Z2017,Z2017⟩,⟨(R Z2786 u86 86),Z5841,(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3528,(R Z6873 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R Z7017 u70 70),(R u65 Z116 65)⟩,⟨Z1360,(R (R Z4970 u76 76) u87 87),Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z5655,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,Z6298,Z2958,Z2958⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4200 u79 79) u87 87),(R Z7425 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1636,(R Z5046 u76 76),Z1636,Z1636⟩,⟨(R u113 Z2516 113),Z5723,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 Z3108 45),Z6552,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z982,Z4518,(R Z7600 u94 94),Z982⟩,⟨Z1876,(R (R Z5293 u79 79) u112 112),Z1876,Z1876⟩,⟨Z2668,(R Z5787 u96 96),Z2668,Z2668⟩,⟨Z3326,Z6794,Z3326,Z3326⟩⟩,⟨⟨(R u22 Z1106 22),Z4617,Z7754,(R u22 Z1106 22)⟩,⟨Z2055,(R Z5410 u112 112),Z2055,Z2055⟩,⟨Z2815,Z5862,Z2815,Z2815⟩,⟨Z3614,(R (R Z6908 u70 70) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3879,(R Z7081 u64 64),(R Z164 u8 8)⟩,⟨Z1407,(R Z4998 u76 76),Z1407,Z1407⟩,⟨(R u45 Z2300 45),Z5672,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,Z6350,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z554 107),(R Z4248 u79 79),(R (R Z7460 u64 64) u94 94),(R u107 Z554 107)⟩,⟨Z1743,(R Z5202 u79 79),Z1743,Z1743⟩,⟨(R u113 Z2550 113),Z5739,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3176,(R Z6594 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z999,Z4546,(R Z7629 u64 64),Z999⟩,⟨(R u45 Z1899 45),(R Z5333 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2705,Z5803,Z2705,Z2705⟩,⟨Z3382,Z6819,Z3382,Z3382⟩⟩,⟨⟨Z1154,Z4668,(R Z7783 u94 94),Z1154⟩,⟨(R u72 Z2088 72),(R Z5534 u87 87),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2844,Z5982,Z2844,Z2844⟩,⟨Z3671,(R Z6948 u70 70),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z6973 u70 70) u94 94),(R u65 Z27 65)⟩,⟨Z1254,Z4716,(R Z7822 u64 64),Z1254⟩,⟨(R Z2203 u110 110),(R Z5556 u87 87),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2875,(R Z6064 u70 70),Z2875,Z2875⟩⟩,⟨⟨(R u22 Z257 22),(R Z4080 u76 76),(R Z7219 u31 31),(R u22 Z257 22)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5018 u76 76) u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2334 45),Z5694,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3042 107),Z6450,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4396 u87 87),(R Z7532 u94 94),(R Z746 u16 16)⟩,⟨Z1784,(R Z5259 u79 79),Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z5759 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3238,(R Z6698 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z1028,(R Z4573 u96 96),Z7668,Z1028⟩,⟨Z1975,Z5371,Z1975,Z1975⟩,⟨Z2762,Z5826,Z2762,Z2762⟩,⟨Z3467,(R Z6856 u31 31),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R Z6998 u70 70),(R u65 Z64 65)⟩,⟨(R u90 Z1341 90),(R Z4941 u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2230 107),(R Z5575 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2891,(R (R Z6100 u64 64) u70 70),Z2891,Z2891⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4102 u76 76) u112 112),Z7407,(R u72 Z389 72)⟩,⟨(R Z1517 u94 94),(R Z5034 u76 76),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2496 49),(R Z5710 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3089,Z6484,Z3089,Z3089⟩⟩,⟨⟨(R u90 Z924 90),Z4484,Z7572,(R u90 Z924 90)⟩,⟨Z1849,(R Z5279 u79 79),Z1849,Z1849⟩,⟨Z2652,(R Z5775 u96 96),Z2652,Z2652⟩,⟨(R (R Z3314 u96 96) u112 112),Z6742,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R Z1093 u86 86),Z4597,(R Z7734 u94 94),(R Z1093 u86 86)⟩,⟨Z2022,Z5390,Z2022,Z2022⟩,⟨Z2793,(R Z5846 u112 112),Z2793,Z2793⟩,⟨Z3557,(R Z6886 u70 70),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7023 u70 70),(R u65 Z126 65)⟩,⟨(R Z1381 u31 31),(R (R (R Z4974 u76 76) u87 87) u112 112),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2247 43),Z5660,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2970 u26 26),(R Z6314 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4216 u79 79) u96 96),Z7430,(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R Z5050 u76 76) u112 112),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2521 113),(R Z5727 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 Z3121 45),(R (R Z6570 u31 31) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z986,Z4528,(R (R Z7604 u64 64) u94 94),Z986⟩,⟨Z1880,(R Z5301 u79 79),Z1880,Z1880⟩,⟨Z2672,(R Z5791 u112 112),Z2672,Z2672⟩,⟨Z3337,Z6801,Z3337,Z3337⟩⟩,⟨⟨(R u22 Z1110 22),Z4626,(R (R Z7769 u31 31) u94 94),(R u22 Z1110 22)⟩,⟨Z2063,(R Z5521 u87 87),Z2063,Z2063⟩,⟨Z2821,(R Z5866 u112 112),Z2821,Z2821⟩,⟨Z3618,(R Z6933 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3883,(R Z7098 u94 94),(R u72 Z173 72)⟩,⟨Z1411,(R (R Z5002 u76 76) u96 96),Z1411,Z1411⟩,⟨(R u45 Z2310 45),Z5676,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2993,(R Z6368 u94 94),Z2993,Z2993⟩⟩,⟨⟨Z579,Z4267,Z7469,Z579⟩,⟨Z1749,(R (R Z5223 u79 79) u87 87),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z5743 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3182 u64 64),(R (R Z6599 u64 64) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1003,Z4551,Z7646,Z1003⟩,⟨(R u109 Z1930 109),Z5352,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R Z5807 u112 112),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3390,Z6823,Z3390,Z3390⟩⟩,⟨⟨Z1161,Z4682,(R Z7788 u94 94),Z1161⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5539 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,Z6005,Z2852,Z2852⟩,⟨Z3683,(R Z6954 u70 70),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R Z6977 u70 70),(R u65 Z32 65)⟩,⟨(R Z1276 u26 26),Z4728,(R Z7832 u64 64),(R Z1276 u26 26)⟩,⟨(R u43 Z2213 43),(R Z5560 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,(R (R Z6072 u31 31) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z315,(R Z4088 u76 76),(R Z7230 u31 31),Z315⟩,⟨(R Z1488 u31 31),(R Z5022 u76 76),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5698 u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3054,(R Z6458 u94 94),Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4412 u87 87),Z7548,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,(R Z5264 u79 79),Z1807,Z1807⟩,⟨Z2626,(R (R Z5763 u96 96) u112 112),Z2626,Z2626⟩,⟨Z3255,(R Z6716 u70 70),Z3255,Z3255⟩⟩,⟨⟨Z1033,(R Z4577 u96 96),Z7674,Z1033⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5375 u96 96),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2772,(R Z5830 u112 112),Z2772,Z2772⟩,⟨Z3500,(R (R Z6862 u31 31) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R (R Z7003 u70 70) u94 94),(R u65 Z71 65)⟩,⟨(R u90 Z1348 90),(R Z4946 u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2235 107),(R (R Z5579 u87 87) u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),Z6132,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4108 u76 76),(R Z7415 u31 31),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u22 Z1534 22),(R Z5038 u76 76),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u113 Z2508 113),(R Z5714 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3096,(R Z6492 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z953,Z4497,(R Z7577 u64 64),Z953⟩,⟨Z1856,(R Z5283 u79 79),Z1856,Z1856⟩,⟨Z2660,(R (R Z5779 u96 96) u112 112),Z2660,Z2660⟩,⟨Z3318,Z6783,Z3318,Z3318⟩⟩,⟨⟨(R u22 Z1098 22),(R Z4604 u112 112),(R Z7741 u31 31),(R u22 Z1098 22)⟩,⟨Z2046,Z5395,Z2046,Z2046⟩,⟨Z2797,(R Z5853 u112 112),Z2797,Z2797⟩,⟨Z3572,(R Z6891 u70 70),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3863,(R (R Z7030 u64 64) u70 70),Z139⟩,⟨(R Z1385 u31 31),(R (R Z4978 u76 76) u87 87),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2251 43),(R Z5664 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2976 90),Z6326,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4228 u79 79),Z7449,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),Z5731,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 Z3139 109),(R Z6578 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z991,(R Z4535 u112 112),Z7613,Z991⟩,⟨Z1885,(R (R Z5306 u79 79) u112 112),Z1885,Z1885⟩,⟨Z2676,Z5795,Z2676,Z2676⟩,⟨Z3353,Z6808,Z3353,Z3353⟩⟩,⟨⟨(R u22 Z1114 22),(R Z4632 u112 112),(R (R (R Z7775 u31 31) u64 64) u94 94),(R u22 Z1114 22)⟩,⟨(R Z2075 u8 8),(R Z5526 u87 87),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R Z2835 u87 87),Z5870,(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3633,(R (R Z6938 u31 31) u70 70),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3910,Z7114,(R u72 Z180 72)⟩,⟨Z1420,(R Z5006 u76 76),Z1420,Z1420⟩,⟨(R u109 Z2320 109),Z5681,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3011 43),Z6404,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4284,(R Z7478 u64 64),(R Z590 u16 16)⟩,⟨Z1768,(R (R (R Z5230 u79 79) u87 87) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2558 113),Z5747,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3189,(R (R Z6628 u31 31) u64 64),Z3189,Z3189⟩⟩,⟨⟨Z1007,(R Z4556 u96 96),(R Z7653 u94 94),Z1007⟩,⟨Z1943,Z5357,Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z5811,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3418,Z6833,Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1202 22),Z4692,(R (R Z7793 u64 64) u94 94),(R u22 Z1202 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5544 u87 87) u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),Z6012,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3691,(R Z6961 u70 70),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R Z6966 u70 70),(R u1 Z18 1)⟩,⟨Z1210,(R Z4702 u112 112),(R Z7799 u31 31),Z1210⟩,⟨Z2177,(R (R Z5549 u87 87) u96 96),Z2177,Z2177⟩,⟨Z2867,(R Z6048 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4065 u76 76) u87 87),(R (R Z7144 u64 64) u94 94),(R u1 Z200 1)⟩,⟨Z1431,(R Z5011 u76 76),Z1431,Z1431⟩,⟨(R u109 Z2325 109),Z5686,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3021,(R Z6420 u31 31),Z3021,Z3021⟩⟩,⟨⟨(R u45 Z634 45),(R Z4378 u87 87),Z7494,(R u45 Z634 45)⟩,⟨Z1774,(R Z5252 u79 79),Z1774,Z1774⟩,⟨(R u49 Z2587 49),Z5752,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z6670 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z1017,(R Z4564 u96 96),(R Z7658 u94 94),Z1017⟩,⟨Z1962,Z5362,Z1962,Z1962⟩,⟨(R u22 Z2747 22),Z5816,(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3437,(R (R Z6848 u31 31) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R Z6987 u70 70),(R u1 Z38 1)⟩,⟨(R u90 Z1284 90),(R (R Z4929 u76 76) u79 79),(R Z7842 u64 64),(R u90 Z1284 90)⟩,⟨(R u43 Z2223 43),(R (R Z5567 u87 87) u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2884,(R Z6082 u70 70),Z2884,Z2884⟩⟩,⟨⟨(R u72 Z330 72),(R Z4094 u76 76),(R Z7259 u94 94),(R u72 Z330 72)⟩,⟨Z1507,(R Z5027 u76 76),Z1507,Z1507⟩,⟨(R Z2456 u64 64),Z5703,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3074 u64 64),Z6470,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4472,Z7561,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5269 u79 79) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R Z5768 u96 96),Z2645,Z2645⟩,⟨Z3263,(R Z6724 u70 70),Z3263,Z3263⟩⟩,⟨⟨Z1042,(R Z4583 u96 96),(R Z7681 u64 64),Z1042⟩,⟨Z2009,(R Z5380 u96 96),Z2009,Z2009⟩,⟨(R Z2783 u86 86),Z5837,(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3512,Z6870,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R (R (R Z7008 u64 64) u70 70) u94 94),(R u1 Z92 1)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4967 u76 76) u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2240 107),(R Z5586 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,Z6160,Z2947,Z2947⟩⟩,⟨⟨Z459,(R Z4118 u76 76),(R Z7422 u64 64),Z459⟩,⟨(R (R Z1621 u79 79) u96 96),(R Z5043 u76 76),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u113 Z2513 113),(R Z5720 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3103,(R Z6536 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z970,(R Z4514 u96 96),(R (R Z7597 u31 31) u94 94),Z970⟩,⟨Z1866,(R Z5288 u79 79),Z1866,Z1866⟩,⟨Z2665,(R Z5784 u96 96),Z2665,Z2665⟩,⟨Z3323,Z6789,Z3323,Z3323⟩⟩,⟨⟨(R u22 Z1103 22),Z4612,Z7750,(R u22 Z1103 22)⟩,⟨Z2051,Z5406,Z2051,Z2051⟩,⟨Z2807,Z5859,Z2807,Z2807⟩,⟨Z3596,(R (R Z6900 u64 64) u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z161,Z3874,Z7069,Z161⟩,⟨Z1395,(R Z4995 u76 76),Z1395,Z1395⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5669 u96 96),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u90 Z2985 90),Z6336,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4240 u79 79),(R Z7456 u94 94),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5197 u79 79),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z5736,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 Z3150 109),(R Z6588 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z996,Z4542,(R Z7622 u64 64),Z996⟩,⟨Z1890,(R Z5328 u87 87),Z1890,Z1890⟩,⟨Z2681,Z5800,Z2681,Z2681⟩,⟨Z3373,Z6813,Z3373,Z3373⟩⟩,⟨⟨Z1149,Z4652,(R Z7780 u94 94),Z1149⟩,⟨(R u72 Z2082 72),(R Z5531 u87 87),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2840,Z5972,Z2840,Z2840⟩,⟨Z3642,(R Z6943 u70 70),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z6970 u64 64) u70 70),(R u65 Z23 65)⟩,⟨Z1219,Z4709,(R (R Z7811 u31 31) u64 64),Z1219⟩,⟨Z2197,(R Z5553 u87 87),Z2197,Z2197⟩,⟨Z2871,(R Z6056 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z237 65),(R Z4077 u76 76),(R Z7193 u94 94),(R u65 Z237 65)⟩,⟨(R u90 Z1443 90),(R (R Z5015 u76 76) u96 96),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2330 45),Z5691,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3035 107),Z6434,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4387 u87 87),Z7508,(R u109 Z664 109)⟩,⟨Z1780,(R Z5256 u79 79),Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R (R Z5756 u96 96) u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6688 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z1022,(R (R Z4570 u96 96) u112 112),(R Z7665 u31 31),Z1022⟩,⟨Z1969,(R Z5368 u112 112),Z1969,Z1969⟩,⟨Z2751,(R Z5823 u112 112),Z2751,Z2751⟩,⟨Z3463,(R Z6852 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R Z6995 u70 70),(R u1 Z42 1)⟩,⟨(R u90 Z1335 90),(R (R Z4935 u76 76) u79 79),(R Z7851 u64 64),(R u90 Z1335 90)⟩,⟨(R u107 Z2227 107),(R (R Z5572 u87 87) u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2888,(R Z6092 u70 70),Z2888,Z2888⟩⟩,⟨⟨(R u72 Z385 72),(R Z4099 u76 76),Z7401,(R u72 Z385 72)⟩,⟨(R Z1514 u94 94),(R (R Z5031 u76 76) u112 112),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5707,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3079,Z6478,Z3079,Z3079⟩⟩,⟨⟨(R u22 Z896 22),(R Z4476 u96 96),(R Z7569 u94 94),(R u22 Z896 22)⟩,⟨Z1841,(R (R Z5275 u79 79) u96 96),Z1841,Z1841⟩,⟨Z2649,(R Z5772 u96 96),Z2649,Z2649⟩,⟨Z3301,(R (R Z6730 u64 64) u70 70),Z3301,Z3301⟩⟩,⟨⟨(R (R Z1089 u86 86) u87 87),Z4592,(R Z7701 u94 94),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2018,(R Z5385 u112 112),Z2018,Z2018⟩,⟨Z2787,Z5842,Z2787,Z2787⟩,⟨Z3531,Z6874,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R Z7018 u70 70),(R u65 Z117 65)⟩,⟨Z1362,(R (R Z4971 u76 76) u87 87),Z1362,Z1362⟩,⟨(R u43 Z2244 43),Z5657,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,Z6302,Z2960,Z2960⟩⟩,⟨⟨(R Z483 u26 26),(R Z4206 u79 79),Z7427,(R Z483 u26 26)⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z5047 u76 76) u112 112),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u113 Z2517 113),Z5724,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 Z3115 45),Z6554,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z983 u87 87),Z4520,(R Z7601 u94 94),(R Z983 u87 87)⟩,⟨Z1877,(R Z5294 u79 79),Z1877,Z1877⟩,⟨Z2669,(R Z5788 u96 96),Z2669,Z2669⟩,⟨Z3327,Z6796,Z3327,Z3327⟩⟩,⟨⟨(R u22 Z1107 22),Z4619,Z7755,(R u22 Z1107 22)⟩,⟨Z2057,Z5412,Z2057,Z2057⟩,⟨Z2816,(R Z5863 u112 112),Z2816,Z2816⟩,⟨Z3615,(R Z6912 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z165,Z3880,(R Z7086 u94 94),Z165⟩,⟨Z1408,(R Z4999 u76 76),Z1408,Z1408⟩,⟨(R u45 Z2301 45),Z5673,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2990 90),Z6354,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4252 u79 79),(R Z7464 u31 31),(R u107 Z558 107)⟩,⟨Z1744,(R (R Z5203 u79 79) u112 112),Z1744,Z1744⟩,⟨(R u113 Z2551 113),Z5740,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3179 u64 64),(R Z6596 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1000,Z4547,(R Z7632 u64 64),Z1000⟩,⟨(R u109 Z1918 109),(R (R Z5335 u87 87) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),Z5804,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3384,(R Z6820 u94 94),Z3384,Z3384⟩⟩,⟨⟨Z1155,Z4672,(R Z7784 u94 94),Z1155⟩,⟨(R u72 Z2091 72),(R Z5535 u87 87),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2846,Z5992,Z2846,Z2846⟩,⟨Z3672,(R Z6949 u70 70),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R (R Z6974 u31 31) u70 70),(R u65 Z28 65)⟩,⟨Z1266,Z4719,Z7823,Z1266⟩,⟨(R Z2204 u110 110),(R Z5557 u87 87),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2876,(R (R Z6066 u70 70) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4082 u76 76) u96 96),Z7221,(R (R Z269 u8 8) u14 14)⟩,⟨Z1466,(R (R Z5019 u76 76) u96 96),Z1466,Z1466⟩,⟨(R u45 Z2335 45),Z5695,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3044 107),Z6452,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4400 u87 87),(R Z7534 u94 94),(R (R Z747 u16 16) u31 31)⟩,⟨(R u43 Z1789 43),(R Z5260 u79 79),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z5760 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3241,(R Z6700 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z1029,(R Z4574 u96 96),Z7669,Z1029⟩,⟨Z1981,Z5372,Z1981,Z1981⟩,⟨Z2763,Z5827,Z2763,Z2763⟩,⟨Z3489,(R Z6857 u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R (R Z7000 u64 64) u70 70),(R u65 Z65 65)⟩,⟨(R u90 Z1342 90),(R (R Z4942 u76 76) u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2232 107),(R Z5576 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2892,Z6112,Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z4103 u76 76) u112 112),Z7411,(R u80 (R u72 Z396 72) 80)⟩,⟨(R u22 Z1521 22),(R Z5035 u76 76),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u49 Z2505 49),(R Z5711 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3091,Z6486,Z3091,Z3091⟩⟩,⟨⟨(R Z932 u86 86),Z4485,Z7573,(R Z932 u86 86)⟩,⟨Z1850,(R (R Z5280 u79 79) u112 112),Z1850,Z1850⟩,⟨Z2653,(R Z5776 u96 96),Z2653,Z2653⟩,⟨(R (R Z3315 u96 96) u112 112),Z6758,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R Z1094 u87 87),Z4599,(R Z7736 u94 94),(R Z1094 u87 87)⟩,⟨Z2032,(R Z5392 u112 112),Z2032,Z2032⟩,⟨Z2794,Z5847,Z2794,Z2794⟩,⟨Z3559,(R Z6887 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R (R Z7026 u64 64) u70 70),(R u65 Z127 65)⟩,⟨(R Z1382 u31 31),(R (R Z4975 u76 76) u87 87),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2248 43),Z5661,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2971 u26 26),(R Z6316 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4218 u79 79),(R Z7433 u64 64),(R u78 Z492 78)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5051 u76 76),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2522,Z5728,Z2522,Z2522⟩,⟨(R u45 Z3124 45),(R (R Z6572 u31 31) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z988 u87 87),Z4530,(R Z7605 u31 31),(R Z988 u87 87)⟩,⟨Z1881,(R (R Z5303 u79 79) u112 112),Z1881,Z1881⟩,⟨Z2673,Z5792,Z2673,Z2673⟩,⟨Z3339,Z6802,Z3339,Z3339⟩⟩,⟨⟨(R u22 Z1111 22),Z4628,(R (R Z7770 u31 31) u94 94),(R u22 Z1111 22)⟩,⟨Z2066,(R (R Z5522 u87 87) u96 96),Z2066,Z2066⟩,⟨Z2827,(R Z5867 u112 112),Z2827,Z2827⟩,⟨Z3619,(R Z6934 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3884,Z7100,(R u72 Z174 72)⟩,⟨Z1413,(R Z5003 u76 76),Z1413,Z1413⟩,⟨(R u45 Z2311 45),Z5677,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,Z6384,Z2999,Z2999⟩⟩,⟨⟨(R Z586 u16 16),(R Z4274 u96 96),Z7470,(R Z586 u16 16)⟩,⟨Z1754,(R (R Z5224 u79 79) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z5744 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3184 u64 64),(R (R Z6600 u64 64) u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1004,(R Z4553 u96 96),Z7647,Z1004⟩,⟨(R u109 Z1931 109),(R Z5353 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z5808 u112 112),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3412,Z6824,Z3412,Z3412⟩⟩,⟨⟨Z1164,Z4684,(R (R Z7790 u64 64) u94 94),Z1164⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5540 u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,Z6006,Z2853,Z2853⟩,⟨Z3684,(R Z6956 u70 70),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3764,(R Z6978 u70 70),(R u65 Z34 65)⟩,⟨(R Z1278 u26 26),(R (R Z4925 u76 76) u79 79),Z7833,(R Z1278 u26 26)⟩,⟨(R u43 Z2214 43),(R (R Z5561 u87 87) u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2880,(R Z6074 u70 70),Z2880,Z2880⟩⟩,⟨⟨Z317,(R Z4089 u76 76),Z7232,Z317⟩,⟨(R Z1490 u31 31),(R Z5023 u76 76),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5699 u112 112),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3056,(R Z6460 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4414 u87 87),(R Z7551 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5265 u79 79),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R Z5764 u96 96),Z2628,Z2628⟩,⟨Z3258,(R Z6718 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z1037,(R Z4579 u96 96),Z7675,Z1037⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5376 u96 96),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2774,(R Z5831 u112 112),Z2774,Z2774⟩,⟨Z3501,Z6863,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3826,(R (R Z7004 u70 70) u94 94),(R Z87 u70 70)⟩,⟨(R u90 Z1349 90),(R (R Z4947 u76 76) u112 112),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2236 107),(R (R Z5580 u87 87) u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),(R Z6134 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 (R Z402 u70 70) 72),(R Z4112 u76 76),Z7417,(R u72 (R Z402 u70 70) 72)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5039 u76 76),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u113 Z2509 113),(R Z5715 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3099,(R Z6498 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z958,Z4502,(R Z7588 u94 94),Z958⟩,⟨Z1858,(R Z5284 u79 79),Z1858,Z1858⟩,⟨Z2661,(R (R Z5780 u96 96) u112 112),Z2661,Z2661⟩,⟨Z3319,(R Z6784 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u22 Z1099 22),Z4605,(R Z7744 u31 31),(R u22 Z1099 22)⟩,⟨Z2047,Z5399,Z2047,Z2047⟩,⟨Z2801,(R Z5854 u112 112),Z2801,Z2801⟩,⟨Z3575,(R (R Z6892 u70 70) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7031 u70 70),Z141⟩,⟨Z1387,(R Z4991 u76 76),Z1387,Z1387⟩,⟨(R u43 Z2252 43),(R Z5665 u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2978,Z6328,Z2978,Z2978⟩⟩,⟨⟨(R u90 Z505 90),(R Z4232 u79 79),(R Z7452 u64 64),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5055 u76 76),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),Z5732,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 Z3141 109),(R Z6580 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z992,(R Z4536 u112 112),Z7614,Z992⟩,⟨Z1886,(R Z5307 u79 79),Z1886,Z1886⟩,⟨Z2677,Z5796,Z2677,Z2677⟩,⟨Z3355,(R Z6809 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u22 Z1115 22),Z4636,(R Z7776 u94 94),(R u22 Z1115 22)⟩,⟨Z2076,(R (R Z5527 u87 87) u112 112),Z2076,Z2076⟩,⟨(R Z2836 u87 87),Z5871,(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3635,(R Z6939 u70 70),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z3918 u87 87),Z7115,(R u72 Z186 72)⟩,⟨Z1421,(R (R Z5007 u76 76) u112 112),Z1421,Z1421⟩,⟨(R u109 Z2321 109),(R Z5682 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3015 43),Z6406,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4296 u112 112),Z7479,(R Z591 u16 16)⟩,⟨Z1769,(R (R Z5233 u79 79) u87 87),Z1769,Z1769⟩,⟨Z2575,Z5748,Z2575,Z2575⟩,⟨Z3195,Z6630,Z3195,Z3195⟩⟩,⟨⟨Z1008,(R Z4558 u96 96),(R Z7654 u94 94),Z1008⟩,⟨Z1949,(R Z5358 u112 112),Z1949,Z1949⟩,⟨(R u113 Z2726 113),Z5812,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3432,(R Z6839 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u22 Z1203 22),(R Z4694 u112 112),(R (R Z7795 u64 64) u94 94),(R u22 Z1203 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5545 u87 87) u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2862 u64 64),(R Z6032 u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3694,(R (R Z6962 u70 70) u94 94),Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36889 ok36889)
