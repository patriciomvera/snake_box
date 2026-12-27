import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s30217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 7600833261072361553944) (lf 15100813457) (lf 15100813457)) (node (lf 12819325111) (lf 950352988990685192) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 6936714443421567451156) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869320014209030) (lf 10939924496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550774955) (lf 102259682131996) (lf 12550774955) (lf 12550774955)) (node (lf 5167996939) (lf 1004406082002976804) (lf 5167996939) (lf 5167996939)) (node (lf 13429720636300764741676) (lf 936838887815643172) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 878304193998700596) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369121227708629008) (lf 7600878305864728363048) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632900) (lf 639585917098639368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2039929)) (node (node (lf 3691241495) (lf 79169937702928) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841239) (lf 113261777895476) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608356753915930) (lf 6567779557548658819084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359007))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 9371783742546483036184) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 950352989259120652) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 7231970434992514236436) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 10200834072) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 15033171996) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806795) (lf 116009885630506) (lf 61028331806795) (lf 61028331806795)) (node (lf 1958095) (lf 846767993437683750) (lf 1958095) (lf 1958095))) (node (node (lf 88520417992841) (lf 1008906383028650038) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213631667) (lf 1116985074618302504) (lf 133603213631667) (lf 133603213631667)) (node (lf 679959) (lf 6936723444023752441864) (lf 679959) (lf 679959)) (lf 8523735103)) (node (node (lf 84122774184073) (lf 6715389541134645952528) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120606745) (lf 1144014369366573110) (lf 8120606745) (lf 8120606745)) (node (lf 1810525) (lf 8707628891700623392780) (lf 1810525) (lf 1810525)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 123155503644696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 1099000914021089292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892553) (lf 93469226172458) (lf 1892553) (lf 1892553))) (node (node (lf 24740957921293) (lf 123158389325852) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 7600869293167915466782) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 1099000916034355242) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306045013) (lf 7231970447087142141994) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013707411) (lf 13423108168) (lf 12013707411) (lf 12013707411)) (node (lf 4094074901) (lf 98967589650476) (lf 4094074901) (lf 4094074901)) (node (lf 2023623) (lf 7674701293364533772296) (lf 2023623) (lf 2023623)) (lf 3252619)) (node (node (lf 10671579275) (lf 9150485859658302554128) (lf 10671579275) (lf 10671579275)) (node (lf 103916399583387) (lf 9150593969139103825978) (lf 103916399583387) (lf 103916399583387)) (node (lf 2089183) (lf 7674692288364302270476) (lf 2089183) (lf 2089183)) (lf 3211577))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 3288670245) (lf 819749693805658140) (lf 3288670245) (lf 3288670245)) (node (lf 40136939708425) (lf 122606956314666) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 936856485370658884) (lf 7315742763) (lf 7315742763))) (node (node (lf 17043571204107) (lf 10940039198) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040419495) (lf 1116979577060163614) (lf 16040419495) (lf 16040419495)) (node (lf 15101206735) (lf 1062972120223285308) (lf 15101206735) (lf 15101206735)) (node (lf 9150688575524852891828) (lf 1062953972912341040) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117108257235091) (lf 1144037463741677664) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460773) (lf 136350985551916) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885013) (lf 7010429357724455305228) (lf 16711885013) (lf 16711885013)) (lf 3522833)) (node (node (lf 10551960982613777367054) (lf 819738698689249304) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33539064438813) (lf 116562057658446) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 846754799298150414) (lf 876647) (lf 876647)) (lf 3260741)))) (node (node (node (node (lf 548871) (lf 3539285) (lf 548871) (lf 548871)) (node (lf 352291) (lf 6715425574329711493144) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 1004406080123928584) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 9002749779680795328532) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 734173610880778264) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167038635) (lf 109956263641116) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 1062972118612672548) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 6936777502612443775012) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361898505) (lf 1008905283517022260) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 837761894768394280) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 7674512142180183867400) (lf 134705007206549) (lf 134705007206549)) (lf 136905708437720)) (node (node (lf 12282175639) (lf 1143993478645252112) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161174) (lf 123157382692916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 8707601870102859120652) (lf 2056413) (lf 2056413)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 109961363914776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1556668) (lf 1004400582834143244) (lf 1556668) (lf 1556668)) (node (lf 15369543845) (lf 7674728321559367811092) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 107212987154460) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 6862945487022662680606) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 950362886877184042) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958097) (lf 7674692302657953431590) (lf 1958097) (lf 1958097))) (node (node (lf 114908697043081) (lf 13087719478) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061900174174208146) (lf 9150512894450206359592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038938879508502) (lf 7674611221371986198536) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 140204310388927)) (node (node (lf 720660063086346376) (lf 94567664025616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 9150593966940080570422) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 846753699786522636) (lf 6241820749) (lf 6241820749)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 139648178307096) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276696404162) (lf 122605076348942) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2040037) (lf 936842191719497770) (lf 2040037) (lf 2040037))) (node (node (lf 80999653353768227677749252) (lf 139651063988252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 9371756724247253647390) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 122608297689136) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724904574675183108148) (lf 9002857878166480322602) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190509587) (lf 116561319460940) (lf 46731190509587) (lf 46731190509587)) (node (lf 7852171285) (lf 7600896322462261133356) (lf 7852171285) (lf 7852171285)) (node (lf 6510288981) (lf 9002947931467330224136) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 837756402512576650) (lf 9664299024) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001528610987) (lf 13422395464) (lf 138001528610987) (lf 138001528610987)) (node (lf 123709890961569) (lf 7231979437793722482700) (lf 123709890961569) (lf 123709890961569)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 927836086473162780) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 122608164274236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 7674593222366639472676) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 878301994170105896) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819161231) (lf 116558836432926) (lf 12819161231) (lf 12819161231)) (node (lf 123709085524113) (lf 1099008066416705644) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 9003074055346641010738) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136316053) (lf 16644595832) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675319574692) (lf 8264961099116549947444) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272217) (lf 9002677717688710758412) (lf 15101272217) (lf 15101272217)) (lf 3227925)) (node (node (lf 8191210140627843104910) (lf 6346391613663047041048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1423171020843745308) (lf 9150593983432754987092) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 1892581) (lf 8781496933888400261134) (lf 1892581) (lf 1892581)) (lf 3408201)))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 2089151) (lf 1062972116733624328) (lf 2089151) (lf 2089151)) (node (lf 7852564549) (lf 9002776801278559600660) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 878301993096364056) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167022219) (lf 136347495530524) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535388872717) (lf 122606686961702) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627318350) (lf 7674692301558441803812) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 44533509398541) (lf 12080021539) (lf 44533509398541) (lf 44533509398541)) (node (lf 92484965266054652776169490) (lf 9371783751342576058408) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002018649834406036) (lf 882793497022201864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816747)) (node (node (lf 12282224791) (lf 86871082516496) (lf 12282224791) (lf 12282224791)) (node (lf 3691421737) (lf 7379535399074901999670) (lf 3691421737) (lf 3691421737)) (node (lf 1826971) (lf 747674507178983436) (lf 1826971) (lf 1826971)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 10201169944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1540256) (lf 855760900584882188) (lf 1540256) (lf 1540256)) (node (lf 1958119) (lf 90170691289124) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 107214463729692) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 8264898036627138740254) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 950367284923760682) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 801734195516145706) (lf 7852679219) (lf 7852679219))) (node (node (lf 936828446616682632) (lf 954870335869190202) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3557187621) (lf 9371900844932887904296) (lf 3557187621) (lf 3557187621)) (node (lf 2023641) (lf 936823494652854280) (lf 2023641) (lf 2023641)) (lf 1148553160883421374)) (node (node (lf 972865490711134344) (lf 6863008529720864587792) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576115755) (lf 139650191573046) (lf 34638576115755) (lf 34638576115755)) (node (lf 15034196180) (lf 1062926485121531916) (lf 15034196180) (lf 15034196180)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 1116979577059786780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276495052932) (lf 1004392886789505044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711983273) (lf 103364830920752) (lf 16711983273) (lf 16711983273))) (node (node (lf 95117487743109) (lf 878301993499017246) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 100066161770526) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412305) (lf 129756532932656) (lf 53331750412305) (lf 53331750412305)) (node (lf 134706483601589) (lf 1062947375842476080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801155093) (lf 13826023502) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 7674485122781442850828) (lf 6510288969) (lf 6510288969)) (lf 3178765)) (node (node (lf 10478164998020038606868) (lf 116557896908816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150620029098) (lf 123158724870216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8302034753247350751392) (lf 7674728317161321299980) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277117))) (node (node (node (lf 1122313) (lf 878285499884830736) (lf 1122313) (lf 1122313)) (node (lf 92919873962120) (lf 819754091852234780) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027399365) (lf 134155385176180) (lf 14027399365) (lf 14027399365)) (node (lf 16040943819) (lf 6936741473815424745508) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671497359) (lf 13087604776) (lf 10671497359) (lf 10671497359)) (node (lf 104465014505614) (lf 139648580960286) (lf 104465014505614) (lf 104465014505614)) (node (lf 696403) (lf 6051162634893771505672) (lf 696403) (lf 696403)) (node (lf 16712130791) (lf 8781713131959281877052) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087250813074) (lf 6346364587667236257808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 102266661453876) (lf 1499191) (lf 1499191)) (node (lf 9150593986187708924056) (lf 801728703997820940) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3408153)) (node (node (lf 10805829785) (lf 86871619387416) (lf 10805829785) (lf 10805829785)) (node (lf 12685058221) (lf 136354475212896) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 801728704534691860) (lf 1876131) (lf 1876131)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 7600878297068635340824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866551) (lf 122606285062156) (lf 140200551866551) (lf 140200551866551)) (node (lf 2007269) (lf 1098959680723877908) (lf 2007269) (lf 2007269))) (node (node (lf 7379454317793297612932) (lf 107212584878104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350187) (lf 13825064988) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939109294114947084) (lf 1004410480183771174) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 8707718976887310499876) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605734408) (lf 878304194132918326) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816619602099) (lf 109962437656616) (lf 102816619602099) (lf 102816619602099)) (node (lf 729159) (lf 6272631650169745866760) (lf 729159) (lf 729159)) (lf 1144052310303654074)) (node (node (lf 1677910025) (lf 7600815242275805528080) (lf 1677910025) (lf 1677910025)) (node (lf 8120623145) (lf 9371783759039157452854) (lf 8120623145) (lf 8120623145)) (node (lf 2056395) (lf 6567806579146423091212) (lf 2056395) (lf 2056395)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 10846928731713944436742) (lf 8265096191712208519192) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663171) (lf 1004417075508805644) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1062939682751217700) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 109964249595932) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723173) (lf 6862963501421172195358) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532717199) (lf 1062965521945559082) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 936842186350526506) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 109964249628744) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 139649252048936) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728663) (lf 7674692286165279014920) (lf 1728663) (lf 1728663)) (lf 3187075)) (node (node (lf 3959660571) (lf 9371765723749927010320) (lf 3959660571) (lf 3959660571)) (node (lf 94905178115550791936065562) (lf 1144016568389828666) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1040479) (lf 7010564465713276665868) (lf 1040479) (lf 1040479)) (lf 3195187))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 900812289282998300) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 122605479002132) (lf 13893181639) (lf 13893181639)) (node (lf 16711753897) (lf 130852622024752) (lf 16711753897) (lf 16711753897))) (node (node (lf 94567664820362) (lf 927831144039825438) (lf 94567664820362) (lf 94567664820362)) (node (lf 1062952877763674252) (lf 102265185058846) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 855781791305809970) (lf 53331750363153) (lf 53331750363153)) (node (lf 134705544077493) (lf 936852081955274800) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83418980840614172431630340) (lf 14228676692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 113261241024556) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 6272559594774731063308) (lf 5973286937) (lf 5973286937)) (lf 3293455)) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 14227767372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 87970460073998) (lf 843877) (lf 843877)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 878304191582781456) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 1008906378532012060) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 14564270217) (lf 116009482977316) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 9002776810074652622884) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 1008913530458210348) (lf 10671480967) (lf 10671480967)) (node (lf 130854635749518) (lf 98967321215016) (lf 130854635749518) (lf 130854635749518)) (node (lf 1990867) (lf 7010393326728413020168) (lf 1990867) (lf 1990867)) (lf 17114783975)) (node (node (lf 2080579607) (lf 83572547584016) (lf 2080579607) (lf 2080579607)) (node (lf 4228309031) (lf 954862082686812212) (lf 4228309031) (lf 4228309031)) (node (lf 680011) (lf 1062937482385784844) (lf 680011) (lf 680011)) (lf 3440925)) (node (node (lf 15100813471) (lf 7600815246673852039192) (lf 15100813471) (lf 15100813471)) (node (lf 69823216705591) (lf 1004379691844468744) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892515) (lf 1062937482922655764) (lf 1892515) (lf 1892515)) (lf 3408207))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 7822194189957278826520) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1564859) (lf 1004396184519131144) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 7010501419716539875348) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869320014209028) (lf 13087408144) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11611234443) (lf 1008908577555300380) (lf 11611234443) (lf 11611234443)) (node (lf 7181295691) (lf 1004407181514620964) (lf 7181295691) (lf 7181295691)) (node (lf 1639370194860736556) (lf 1062939679261065252) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 26939175854093) (lf 900827139937992756) (lf 26939175854093) (lf 26939175854093)) (node (lf 167129056116752) (lf 8264961092519480180776) (lf 167129056116752) (lf 167129056116752)) (node (lf 102762089264516544363790356) (lf 6936615357632695353352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 991349)) (node (node (lf 10268893331) (lf 1008885487810871312) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322675) (lf 9371873829932193398836) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827037) (lf 6936714439023520940044) (lf 1827037) (lf 1827037)) (lf 3408159))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 7600959361861928157208) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 1004396184787566604) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 8707709960891962720276) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 10201096216) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 1144037459110920220) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523139599) (lf 122606955397162) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718443) (lf 936839987327270950) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 1008913531129298998) (lf 114908697059465) (lf 114908697059465)) (node (lf 6863008549520194945170) (lf 11274911784) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778311) (lf 7674593206973476683784) (lf 778311) (lf 778311)) (lf 115457101795695841518534718)) (node (node (lf 88520954929289) (lf 6862963493724590800912) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120508441) (lf 113261912113206) (lf 8120508441) (lf 8120508441)) (node (lf 6510321749) (lf 8781415867995595816972) (lf 6510321749) (lf 6510321749)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 12282306727) (lf 9371954879332323426328) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115941660810297348) (lf 1004392886386851854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892521) (lf 801734202898137130) (lf 1892521) (lf 1892521))) (node (node (lf 42333143965709) (lf 136350381572124) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 8264952079822667284510) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092016033906830) (lf 122607492284464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 7674692304856976687146) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (node (lf 7852236853) (lf 6863008545114027376684) (lf 7852236853) (lf 7852236853)) (node (lf 1630359) (lf 7674728314962298044424) (lf 1630359) (lf 1630359)) (lf 3285391)) (node (node (lf 12550660251) (lf 109960827043856) (lf 12550660251) (lf 12550660251)) (node (lf 138001394393259) (lf 123157785346106) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826975) (lf 8707709956493916209164) (lf 1826975) (lf 1826975)) (lf 3277113))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 837764092583575580) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 10738098224) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 6272640672762163413028) (lf 7449960491) (lf 7449960491))) (node (node (lf 17043571204103) (lf 13087522846) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819193999) (lf 10603823134) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573265) (lf 1062972120357503038) (lf 123709085573265) (lf 123709085573265)) (node (lf 1103514964915290292) (lf 1062957271447273520) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 16643981347) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 139649520484396) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 7674512144379207122956) (lf 14564368537) (lf 14564368537)) (lf 3424531)) (node (node (lf 86441664369572064459407374) (lf 900803493189877784) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33538661785629) (lf 123159127523406) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 936826793187737614) (lf 942183) (lf 942183)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 417827) (lf 7379508360984463310872) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 1004407179635572744) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 6936723450620822208532) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 878288798956634136) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550758539) (lf 13422362652) (lf 12550758539) (lf 12550758539)) (node (lf 1053955576127045770) (lf 1071979317867429924) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307833233580) (lf 8707664933691781955620) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44533509398543) (lf 1008913530995081268) (lf 44533509398543) (lf 44533509398543)) (node (lf 32439284441139) (lf 7600896320263237877800) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470204565) (lf 765699906710355976) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 10671546515) (lf 6198817656675055681552) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 9371954894725486215220) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 8781388846397831544844) (lf 1810587) (lf 1810587)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 9371846792941266337816) (lf 125906229502117) (lf 125906229502117)) (node (lf 12752224416) (lf 950362884863918092) (lf 12752224416) (lf 12752224416)) (node (lf 1892455) (lf 9002893894868871446548) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 94568939094044) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 7379454321087469649950) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028197556239) (lf 1004406082405629994) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941713) (lf 8707709970787567370278) (lf 1941713) (lf 1941713))) (node (node (lf 114909770817677) (lf 1144021519950659638) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 113260972589096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 801715503818473480) (lf 1777875) (lf 1777875)) (lf 1148555360443678942)) (node (node (lf 7969714099905612644488) (lf 810727102864588816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638710399027) (lf 123157516910646) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820701) (lf 855760899175481356) (lf 6241820701) (lf 6241820701)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3178869) (lf 10000375941) (lf 10000375941)) (node (lf 12282290311) (lf 774706000279355420) (lf 12282290311) (lf 12282290311)) (node (lf 954873085387358340) (lf 1004407180038225934) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876169) (lf 1062942981286101034) (lf 1876169) (lf 1876169))) (node (node (lf 81000834017446539126980612) (lf 810737553727979550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 7379517371482252951582) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523155985) (lf 116011630624816) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087123332661300) (lf 8707718980185845383210) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 15944596496389) (lf 1335372) (lf 15944596496389) (lf 15944596496389)) (node (lf 33538661720085) (lf 7822257251347178405932) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385289) (lf 720654015100207116) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 33537050976269) (lf 1143993478645645328) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 113263120072776) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890896033) (lf 7674701295563557027852) (lf 123709890896033) (lf 123709890896033)) (lf 3178813))) (node (node (node (lf 11208417415) (lf 3178881) (lf 11208417415) (lf 11208417415)) (node (lf 11342766245) (lf 954857684640038940) (lf 11342766245) (lf 11342766245)) (node (lf 12101460473106039095304) (lf 104464342736958) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906726091) (lf 9002758795676143108132) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 878304193193394216) (lf 9731956875) (lf 9731956875)) (node (lf 16040583335) (lf 9150593953745941037086) (lf 16040583335) (lf 16040583335)) (node (lf 14027399313) (lf 5239505895649074839560) (lf 14027399313) (lf 14027399313)) (node (lf 8523800631) (lf 8707746011679214305340) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 17047249022) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574676) (lf 100067638165556) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885001) (lf 738678309214519308) (lf 16711885001) (lf 16711885001)) (lf 3277077)) (node (node (lf 8191210140627843072142) (lf 6641539518842936737816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107381) (lf 123159530176596) (lf 12685107381) (lf 12685107381)) (node (lf 1925349) (lf 738678309751390228) (lf 1925349) (lf 1925349)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 1071979315988381704) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 801722100888240148) (lf 7852564517) (lf 7852564517))) (node (node (lf 6198790635083801870468) (lf 878304192119652376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 622620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 1004400584578973734) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 8707709969688055742500) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398537) (lf 12080930868) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406334308386) (lf 900812289551695912) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9002984002601856041108) (lf 936836692550746120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816699)) (node (node (lf 12282159239) (lf 6715371526736136437776) (lf 12282159239) (lf 12282159239)) (node (lf 3691421721) (lf 8264979114614571089974) (lf 3691421721) (lf 3691421721)) (node (lf 1728715) (lf 6567788564747913576460) (lf 1728715) (lf 1728715)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1143997876692156440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 950363984375562252) (lf 565315) (lf 565315)) (node (lf 2023655) (lf 801730904363253796) (lf 2023655) (lf 2023655))) (node (node (lf 10403045515) (lf 100066497314844) (lf 10403045515) (lf 10403045515)) (node (lf 59927477755949) (lf 92369580261406) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929432590) (lf 1004410480452206634) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 846770192460939306) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233932) (lf 1008913531397734458) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3557187605) (lf 123156577386536) (lf 3557187605) (lf 3557187605)) (node (lf 1777815) (lf 1062924286098276360) (lf 1777815) (lf 1777815)) (lf 8523817057)) (node (node (lf 972865490711117960) (lf 7379517363785671557136) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 67623924949035) (lf 7600959380553625829434) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 1071933684510490636) (lf 1826911) (lf 1826911)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3309941) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 10603446300) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1004393986301149204) (lf 1630279) (lf 1630279)) (node (lf 2040009) (lf 104464342564912) (lf 2040009) (lf 2040009))) (node (node (lf 774698310208405636) (lf 900809546275553310) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846771849111306380) (lf 9371765731446508404766) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 129757338239024) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641205973) (lf 1098976173398310960) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190509573) (lf 14227767331) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996995749) (lf 11543347244) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120967257) (lf 720657313635139596) (lf 8120967257) (lf 8120967257)) (lf 3195149)) (node (node (lf 10478164998020038606860) (lf 123154966773776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150620029082) (lf 136352864600136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714764448) (lf 8707745985290935238668) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326269))) (node (node (node (lf 22541666230281) (lf 107212047613968) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 12080021532) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1004393987374891044) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 7010528450110397169700) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 1144021519011135528) (lf 113810124972175) (lf 113810124972175)) (node (lf 130854635782310) (lf 6862963506918730334248) (lf 130854635782310) (lf 130854635782310)) (node (lf 679955) (lf 6272523563778688778248) (lf 679955) (lf 679955)) (node (lf 16712130743) (lf 9003074060844199149628) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087049461892) (lf 6862873421732043227152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309043) (lf 8265042163909842763828) (lf 4228309043) (lf 4228309043)) (node (lf 761939) (lf 846764700271607820) (lf 761939) (lf 761939)) (lf 3424537)) (node (node (lf 123705863954585) (lf 9371657641756916432920) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916332548268) (lf 9372063005305799114848) (lf 103916332548268) (lf 103916332548268)) (node (lf 1925351) (lf 846764700808478740) (lf 1925351) (lf 1925351)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 100065759117336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 950349690724188172) (lf 12819325087) (lf 12819325087)) (node (lf 1876165) (lf 6936777493816350752788) (lf 1876165) (lf 1876165))) (node (node (lf 7379454317793767399558) (lf 927831143637172248) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 1008922871206674460) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 1004417077253636134) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958119) (lf 9003074047650059616292) (lf 1958119) (lf 1958119))) (node (node (lf 79724190736521) (lf 900827140072210486) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617462112403) (lf 9371846801737359360040) (lf 100617462112403) (lf 100617462112403)) (node (lf 974937) (lf 738665108900970504) (lf 974937) (lf 974937)) (lf 2089087)) (node (node (lf 1677893641) (lf 8264898028930557345808) (lf 1677893641) (lf 1677893641)) (node (lf 8120623129) (lf 7600959378354602573878) (lf 8120623129) (lf 8120623129)) (node (lf 1663131) (lf 6936741460621285212172) (lf 1663131) (lf 1663131)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3260781) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192706764834) (lf 9150539907251877609496) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1613893) (lf 1062965519932293132) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 765703206855852070) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 13086851100) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 7379472335485979164702) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 1062972119015325738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 1062942977795948586) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82814444134824463330082835) (lf 927851485340483656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 29140480991253) (lf 810742496027377708) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827015) (lf 8707709954294892953608) (lf 1827015) (lf 1827015)) (lf 3195139)) (node (node (lf 3959676955) (lf 837748700628860944) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559987) (lf 113262180548666) (lf 105016045559987) (lf 105016045559987)) (node (lf 778271) (lf 8707664920497642422284) (lf 778271) (lf 778271)) (lf 3227955))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 3288670247) (lf 92364077334556) (lf 3288670247) (lf 3288670247)) (node (lf 13893165191) (lf 1062972117538930708) (lf 13893165191) (lf 13893165191)) (node (lf 1117019166727536808) (lf 134151156957232) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 94567463469188) (lf 954870333990141982) (lf 94567463469188) (lf 94567463469188)) (node (lf 1062952877763625100) (lf 9150485867354883948574) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085573321) (lf 1004407182454145074) (lf 123709085573321) (lf 123709085573321)) (node (lf 1117027414004498644) (lf 1062952873400696880) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840616371454885892) (lf 1117015863829921888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 8265096202707324796972) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901657) (lf 666609713886167052) (lf 8120901657) (lf 8120901657)) (lf 3375377)) (node (node (lf 10551960965571011592206) (lf 756688302966538264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 15033172044) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 6936714440123032567822) (lf 876645) (lf 876645)) (lf 3178821))) (node (node (node (lf 79790579942186610048679940) (lf 900827137522073616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736873683535806474) (lf 1116992771199516700) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7969930299079227113608) (lf 122606552743972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 801730896981262372) (lf 1941613) (lf 1941613))) (node (node (lf 13892837519) (lf 11544059948) (lf 13892837519) (lf 13892837519)) (node (lf 26941055115281) (lf 6863008542915004121128) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728659) (lf 7674476113383164837896) (lf 1728659) (lf 1728659)) (lf 17114783927)) (node (node (lf 3691192343) (lf 9371630615761105649680) (lf 3691192343) (lf 3691192343)) (node (lf 3691307031) (lf 1008905279020564532) (lf 3691307031) (lf 3691307031)) (node (lf 679963) (lf 1098966279404814348) (lf 679963) (lf 679963)) (lf 3473693)) (node (node (lf 10805780625) (lf 7822176175558769311768) (lf 10805780625) (lf 10805780625)) (node (lf 69823216705567) (lf 1004380791356112904) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990891) (lf 6272631656766815633428) (lf 1990891) (lf 1990891)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 303139) (lf 8264916047727113371672) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 122604673695752) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 8707601874500905631764) (lf 1597603) (lf 1597603))) (node (node (lf 84122371432583) (lf 1144021517400522768) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 1116994970222805020) (lf 15772000427) (lf 15772000427)) (node (lf 99740291179273090748661770) (lf 1004417077119418404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1639370194458083372) (lf 1071946878650023972) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 44531361898509) (lf 107214463926324) (lf 44531361898509) (lf 44531361898509)) (node (lf 167129056083984) (lf 100066832859176) (lf 167129056083984) (lf 167129056083984)) (node (lf 102762974726248130400632852) (lf 7674485120582419595272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130805)) (node (node (lf 10671562903) (lf 1116971880478375952) (lf 10671562903) (lf 10671562903)) (node (lf 855784546461073558) (lf 116560312827956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810643) (lf 7010501415318493364236) (lf 1810643) (lf 1810643)) (lf 3440927))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 7822320290746845429784) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819341473) (lf 116007872364556) (lf 12819341473) (lf 12819341473)) (node (lf 16443547845) (lf 8781496937186935144468) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 13087473688) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898317) (lf 16643981340) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806791) (lf 950357389318963242) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114718415) (lf 6936777503711955402790) (lf 17114718415) (lf 17114718415))) (node (node (lf 114909770817679) (lf 1116992774085738550) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273753084066) (lf 1144006672785178664) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 581655) (lf 765686706665242632) (lf 581655) (lf 581655)) (lf 140204578889967)) (node (node (lf 88520954912905) (lf 7379472327789397770256) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405152774043533336) (lf 9371873831031705026614) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510321741) (lf 9002776796880513089548) (lf 6510321741) (lf 6510321741)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 11342766215) (lf 136349643374616) (lf 11342766215) (lf 11342766215)) (node (lf 97926681115943859833552900) (lf 950352989393338382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16711999689) (lf 846770199171924010) (lf 16711999689) (lf 16711999689))) (node (node (lf 42334217707533) (lf 1335324) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059277) (lf 9150395795362336374814) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 116011093688368) (lf 1712209) (lf 1712209)) (node (lf 13724918087124272316468) (lf 8707709972986590625834) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1220629) (lf 1144024269602144328) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 7822239236948668891180) (lf 3557072917) (lf 3557072917)) (node (lf 2023575) (lf 8707800026287440527368) (lf 2023575) (lf 2023575)) (lf 3318163)) (node (node (lf 12550627475) (lf 9371846788543219826704) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 136351925076026) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 8781496932788888633356) (lf 1843297) (lf 1843297)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 2751766537) (lf 900814488306286620) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 14966587440) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181262891) (lf 747687701318516772) (lf 7181262891) (lf 7181262891))) (node (node (lf 43432789811215) (lf 1144021518340046878) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583339) (lf 1144001175227039774) (lf 16040583339) (lf 16040583339)) (node (lf 14027448465) (lf 1062972120760156228) (lf 14027448465) (lf 14027448465)) (node (lf 1117027413064843444) (lf 1099008059235991600) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 99516071190661) (lf 16644333688) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 819754093328646196) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 8707529812508821061644) (lf 15101272265) (lf 15101272265)) (lf 3178773)) (node (node (lf 8191075032088930599054) (lf 83567984214040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658617006051033448476) (lf 136353267253326) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 942187) (lf 7231970431693979353102) (lf 942187) (lf 942187)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 810731500911099928) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 950373879711924232) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 765693303735009300) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 878296495538143256) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772115115) (lf 113254932774940) (lf 15772115115) (lf 15772115115)) (node (lf 44535388921925) (lf 950352991003951142) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 9002812838871671652388) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 1116991674574110772) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439150206995) (lf 8264979106917989695528) (lf 32439150206995) (lf 32439150206995)) (node (lf 9003002018649834406084) (lf 87970057420808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833403)) (node (node (lf 12282159251) (lf 6346391609265000529936) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 136351522422836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827019) (lf 9002749775282748817420) (lf 1827019) (lf 1827019)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1008889885857775640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12752224416) (lf 846753702135431180) (lf 12752224416) (lf 12752224416)) (node (lf 7449927751) (lf 9003074038853966594068) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403029131) (lf 107213926793244) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 756691603917439006) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 950363986388828202) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15973843152) (lf 8781496947082539794470) (lf 15973843152) (lf 15973843152))) (node (node (lf 114909770817673) (lf 900827140340645946) (lf 114909770817673) (lf 114909770817673)) (node (lf 1482805) (lf 9371873823335123632168) (lf 1482805) (lf 1482805)) (node (lf 1827033) (lf 846751500763267080) (lf 1827033) (lf 1827033)) (lf 1148555360443547838)) (node (node (lf 972865490711134356) (lf 8264952072126085890064) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638710399019) (lf 136351656640566) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241755165) (lf 882782497342357516) (lf 6241755165) (lf 6241755165)) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3195253) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 86866519113756) (lf 15503646887) (lf 15503646887)) (node (lf 1026930679425286276) (lf 1004417075643023374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876137) (lf 1098971778305130538) (lf 1876137) (lf 1876137))) (node (node (lf 81000834017453136196747268) (lf 878300893987373086) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812884133) (lf 8264961087021922041886) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 122608700391472) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641320661) (lf 9003074050948594499626) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004497941) (lf 1597516) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 102266124582956) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901717) (lf 639588116121894924) (lf 8120901717) (lf 8120901717)) (lf 3227913)) (node (node (lf 10478020865789331144716) (lf 8265069165716397735952) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 138001260109995) (lf 9371873840927309676616) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709622460577) (lf 8707718963693170966540) (lf 123709622460577) (lf 123709622460577)) (lf 3195197))) (node (node (node (lf 13356032135) (lf 3244417) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 11543085084) (lf 11342766217) (lf 11342766217)) (node (lf 12101460473106039078920) (lf 114359947386960) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906726059) (lf 765702099828031524) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 900827139132686376) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040386703) (lf 123155906297886) (lf 16040386703) (lf 16040386703)) (node (lf 15101206673) (lf 5460866824533992112136) (lf 15101206673) (lf 15101206673)) (node (lf 16712130803) (lf 8781532987974186729532) (lf 16712130803) (lf 16712130803))) (node (node (lf 810731505810817156) (lf 684626310076760080) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 9371765743541136310324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564270233) (lf 765699906978791436) (lf 14564270233) (lf 14564270233)) (lf 3293461)) (node (node (lf 8191210140077751713934) (lf 7379409281792660979736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 136353669906516) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 765699907515662356) (lf 1990885) (lf 1990885)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 7379517368183718068248) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 1004380791624548364) (lf 12819325111) (lf 12819325111)) (node (lf 6778560549) (lf 846758097833033748) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 900809545872900120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 139646433067036) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 950362886608748582) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 8781496945983028166692) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389073414974177288) (lf 13087703092) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031301390908245950482) (lf 7600959370658021179432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002017000365523092) (lf 1062937482117349384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846315707)) (node (node (lf 6715326495144419672198) (lf 6862945479326081286160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120623157) (lf 9150422830154240180278) (lf 8120623157) (lf 8120623157)) (node (lf 2056403) (lf 6936723446222775697420) (lf 2056403) (lf 2056403)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 113259898847256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1004407179904008204) (lf 1614019) (lf 1614019)) (node (lf 1892551) (lf 846766900637040676) (lf 1892551) (lf 1892551))) (node (node (lf 11476787339) (lf 107214597963804) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 9371702681051725103134) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858300615) (lf 950373881993625642) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846332147) (lf 855777391849898026) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233928) (lf 12483584058) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852171315) (lf 9371954888128416448552) (lf 7852171315) (lf 7852171315)) (node (lf 1728711) (lf 7674647250169005228040) (lf 1728711) (lf 1728711)) (lf 25770836088)) (node (node (lf 1269787) (lf 8264961079325340647440) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 109963645616186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1098955282677366796) (lf 794719) (lf 794719)) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3342709) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 819747494782369820) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (node (lf 2039977) (lf 107762877497392) (lf 2039977) (lf 2039977))) (node (node (lf 79174300680324) (lf 900827138461597726) (lf 79174300680324) (lf 79174300680324)) (node (lf 1062952877763674276) (lf 7822257243650597011486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388905489) (lf 130856849883184) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641205941) (lf 855787287454646320) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801187861) (lf 14228414548) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 1144008871808434220) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288921) (lf 6051198665889813790732) (lf 6510288921) (lf 6510288921)) (lf 3244301)) (node (node (lf 85837127663780156267462668) (lf 9371954874934276915216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 139651399532616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714698912) (lf 8781587004781436207116) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162431))) (node (node (node (lf 40133852274697) (lf 878288798419763216) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831861259) (lf 100060658843676) (lf 58827831861259) (lf 58827831861259)) (node (lf 13490495625) (lf 950352990869733412) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 7674611236765148987428) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 954857689941966892) (lf 13892722831) (lf 13892722831)) (node (lf 130853293572238) (lf 94569274638376) (lf 130853293572238) (lf 130853293572238)) (node (lf 1745107) (lf 630578717843881992) (lf 1745107) (lf 1745107)) (lf 17114783987)) (node (node (lf 954862087250813060) (lf 7379382255796850196496) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3691405351) (lf 109963242962996) (lf 3691405351) (lf 3691405351)) (node (lf 761931) (lf 882793497290637324) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 10805829777) (lf 6715371531134182948888) (lf 10805829777) (lf 10805829777)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 882793497827508244) (lf 1990887) (lf 1990887)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 9150422813661565763608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 1004392886252634124) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876133) (lf 8707664924895688933396) (lf 1876133) (lf 1876133))) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 1117009263874179100) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 1062972118746890278) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 765703199339659302) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417992845) (lf 107214598144054) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602945179827) (lf 927833887450169384) (lf 133602945179827) (lf 133602945179827)) (node (lf 729111) (lf 6936714436824497684488) (lf 729111) (lf 729111)) (lf 8523833455)) (node (node (lf 10330573011789929414664) (lf 92368640737296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3557105689) (lf 109963377180726) (lf 3557105689) (lf 3557105689)) (node (lf 2056347) (lf 7010528436916257636364) (lf 2056347) (lf 2056347)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 116558433779736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734412161093) (lf 1062972117002059788) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 91270202916902) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 116559171977244) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 774706002426953758) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 1071972721200316458) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 1098971775351783466) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 927851487487967304) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 7600869300864496861228) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023647) (lf 8781496930589865377800) (lf 2023647) (lf 2023647)) (lf 3219847)) (node (node (lf 3959644179) (lf 102264245534736) (lf 3959644179) (lf 3959644179)) (node (lf 105016045559979) (lf 9371873833230728282170) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843423) (lf 9002812825677532119052) (lf 1843423) (lf 1843423)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 954855485616750620) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 122606553661476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 846774597218435122) (lf 1925227) (lf 1925227))) (node (node (lf 94567664820356) (lf 1008913529518686238) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819194023) (lf 109961766567966) (lf 12819194023) (lf 12819194023)) (node (lf 14027448521) (lf 1062972119552196658) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004498612) (lf 1071960072789655600) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840616371656237060) (lf 15033720928) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 116559775957036) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 6567707499954620760076) (lf 15101272277) (lf 15101272277)) (lf 3408145)) (node (node (lf 10551960982613777399830) (lf 774702701744455704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33539064504365) (lf 16643981388) (lf 33539064504365) (lf 33539064504365)) (node (lf 827459) (lf 6936723447322287325198) (lf 827459) (lf 827459)) (lf 3195205))) (node (node (node (lf 79791760605864921497911300) (lf 107212048007184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 12214255644) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 1004400584444756004) (lf 1663051) (lf 1663051)) (node (lf 1639370194860933196) (lf 846766893926055972) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7600770206283894702214) (lf 13087637548) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369121227708629008) (lf 7379517376979811090472) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1744981) (lf 8781280757807751200776) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 3691175955) (lf 819734300642738192) (lf 3691175955) (lf 3691175955)) (node (lf 34638307680295) (lf 12080218164) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007691) (lf 6272631652368769122316) (lf 1007691) (lf 1007691)) (lf 3490077)) (node (node (lf 123705863905425) (lf 8264898033328603856920) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216672799) (lf 1004392885984198664) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 738671705970737172) (lf 1925315) (lf 1925315)) (lf 3457359))))) (node (node (node (node (node (lf 155655) (lf 3473749) (lf 155655) (lf 155655)) (node (lf 319523) (lf 94568200896536) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 1004400582565707784) (lf 17114325179) (lf 17114325179)) (node (lf 8929278100447367282850) (lf 8781388850795878055956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454791) (lf 107212584484888) (lf 92918464454791) (lf 92918464454791)) (node (lf 102815948431499) (lf 12482723868) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 1062965521542905892) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 1098968476816900132) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175854089) (lf 954870335466537012) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369121227708629008) (lf 9371765736944066543656) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134704738771093) (lf 6936642379230459625480) (lf 134704738771093) (lf 134704738771093)) (lf 16712114393)) (node (node (lf 10268893319) (lf 9663905808) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161190) (lf 9150593965840568942644) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 7674584201973245181964) (lf 1810635) (lf 1810635)) (lf 3473695))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 9150485864056349065240) (lf 125906229469349) (lf 125906229469349)) (node (lf 12752224416) (lf 122604942131212) (lf 12752224416) (lf 12752224416)) (node (lf 16443547813) (lf 9002857866071852417044) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 1144021517937393688) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723179) (lf 17046683676) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806735) (lf 1004400584847409194) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958125) (lf 7231970444888118886438) (lf 1958125) (lf 1958125))) (node (node (lf 88520417976457) (lf 12215148598) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 8265069178910537269288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 6936741458422261956616) (lf 974871) (lf 974871)) (lf 140204578889919)) (node (node (lf 119307817394313) (lf 774698305845559312) (lf 119307817394313) (lf 119307817394313)) (node (lf 1405189058061565992) (lf 116560447045686) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6510321693) (lf 801717702841729036) (lf 6510321693) (lf 6510321693)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 100616656707719) (lf 9372062965723380514840) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 1004396184921784334) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999657) (lf 882798996190953514) (lf 16711999657) (lf 16711999657))) (node (node (lf 42334217805837) (lf 1597468) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884139) (lf 98966650126366) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523156041) (lf 122608163455024) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434528969722038816768052) (lf 8781496949281563050026) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15944596496403) (lf 113262784528460) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852171301) (lf 100067101294636) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002143725928598) (lf 8781587002582412951560) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326211)) (node (node (lf 12550627467) (lf 1116971880478769168) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 9002857861673805905932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 3288670217) (lf 94563100622876) (lf 3288670217) (lf 3288670217)) (node (lf 12101460473106039095364) (lf 122607493185586) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040960235) (lf 6936723459416915230756) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593089371192508422) (lf 878300894658461736) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040419471) (lf 113260301500446) (lf 16040419471) (lf 16040419471)) (node (lf 15101206729) (lf 1071986468652433516) (lf 15101206729) (lf 15101206729)) (node (lf 8523817079) (lf 9002866889763781591090) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 16643981379) (lf 117108257235077) (lf 117108257235077)) (node (lf 846776247694688404) (lf 7600878312461798129716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711950553) (lf 8781316788803793485836) (lf 16711950553) (lf 16711950553)) (lf 3195157)) (node (node (lf 8191210140627843104918) (lf 10200776728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1423171021246464044) (lf 139651802185806) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 106994141370981130044981282) (lf 7674692289463813898254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 7600869289869380583448) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 1004417075240370184) (lf 1564831) (lf 1564831)) (node (lf 7315693605) (lf 8707628896098669903892) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 878300893584719896) (lf 92919001391241) (lf 92919001391241)) (node (lf 15771984011) (lf 123151745384476) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 1004396186532397094) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648386740300103782) (lf 7231970443788607258660) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 44531361882121) (lf 1116999922052169780) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284424723) (lf 102265856147496) (lf 32439284424723) (lf 32439284424723)) (node (lf 8117540287063797563540) (lf 846764700003172360) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114816755)) (node (node (lf 10671546503) (lf 7379409277394614468624) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 6272640659568023879692) (lf 2056415) (lf 2056415)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1116976278525280280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1556640) (lf 1004406080392364044) (lf 1556640) (lf 1556640)) (node (lf 7449927719) (lf 765702107344224292) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 98966985670684) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 7600815249972386922526) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 1004407181917274154) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 9002857875967457067046) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 107214866579514) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094074931) (lf 116559507521576) (lf 4094074931) (lf 4094074931)) (node (lf 1777863) (lf 855758700152225800) (lf 1777863) (lf 1777863)) (lf 1148555359906676926)) (node (node (lf 972861642219094152) (lf 98965710602256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064487979) (lf 9372062982216054931510) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305045) (lf 936825693676109836) (lf 15101305045) (lf 15101305045)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3228021) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 1008893184392282140) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 1071979316391034894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711983305) (lf 97867272699952) (lf 16711983305) (lf 16711983305))) (node (node (lf 95117487743115) (lf 819744752982736926) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 9150404802561591132190) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523123217) (lf 122609505796144) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641320629) (lf 846774590507466800) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46731190542357) (lf 139651063988300) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299797) (lf 7600959372857044434988) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973385241) (lf 6936615359831718608908) (lf 5973385241) (lf 5973385241)) (lf 3293449)) (node (node (lf 10478164980977407000588) (lf 113259361976336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7010609527555859234970) (lf 116561655005256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714764496) (lf 9002866868873060663308) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244349))) (node (node (node (lf 7305658333200028598407) (lf 3277185) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 1144008871808172060) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 129757338665068) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 6567806592340562624548) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (node (lf 16040583311) (lf 136350046027806) (lf 16040583311) (lf 16040583311)) (node (lf 1008921229322158224) (lf 720652915320127496) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114800375) (lf 8781587031169715273788) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 5829855753602429288464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098981675319459988) (lf 837768491838160948) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711884953) (lf 87970325856268) (lf 16711884953) (lf 16711884953)) (lf 3375385)) (node (node (lf 88521357598865) (lf 9150296712871999160344) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399665325) (lf 139652204838996) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876163) (lf 87970862727188) (lf 1876163) (lf 1876163)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 819738700165857304) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911309471) (lf 1004384090159480844) (lf 105015911309471) (lf 105015911309471)) (node (lf 1941733) (lf 1062930883168043028) (lf 1941733) (lf 1941733))) (node (node (lf 7379454313395251101828) (lf 900827138058944536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 1008919572671741980) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 1004406082137194534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958123) (lf 9002857874867945439268) (lf 1958123) (lf 1958123))) (node (node (lf 10035389090457605750792) (lf 1144021519816441908) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 8265042157312772997160) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729171) (lf 6125057697579801018376) (lf 729171) (lf 729171)) (lf 16846250171)) (node (node (lf 1253401) (lf 756683907336044560) (lf 1253401) (lf 1253401)) (node (lf 3691323417) (lf 102266795671606) (lf 3691323417) (lf 3691323417)) (node (lf 1728667) (lf 765688905688498188) (lf 1728667) (lf 1728667)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 9371873814539030609944) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1004410478438940684) (lf 1630403) (lf 1630403)) (node (lf 1892519) (lf 855774099891798052) (lf 1892519) (lf 1892519))) (node (node (lf 13624270987) (lf 107214866432028) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 6715389548831227346974) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300559) (lf 1004417077522071594) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 882798990016774186) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155217544) (lf 13087752250) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538661834789) (lf 136350717116456) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023635) (lf 7231970428395444469768) (lf 2023635) (lf 2023635)) (lf 25770786912)) (node (node (lf 2080612379) (lf 100065222246416) (lf 2080612379) (lf 2080612379)) (node (lf 94905178124558541550600218) (lf 12482871354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 6936777489418304241676) (lf 778319) (lf 778319)) (lf 3162419))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782949) (lf 837761893560287260) (lf 2751782949) (lf 2751782949)) (node (lf 6912860231) (lf 1004396185324437524) (lf 6912860231) (lf 6912860231)) (node (lf 1646761) (lf 129753110380592) (lf 1646761) (lf 1646761))) (node (node (lf 774698310208405636) (lf 107212987531294) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 9150422816960100646942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 134155384815664) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641074869) (lf 882808885621522480) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 83417800140907063963435012) (lf 14227767363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460787) (lf 7822347323339725979692) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901705) (lf 6124985642184786214924) (lf 8120901705) (lf 8120901705)) (lf 3293453)) (node (node (lf 10478164998020038557708) (lf 136349106503696) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9224218816401005428890) (lf 13825065036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013431976446263456) (lf 9003074034455920082956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 878301992559493136) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 954863182198259740) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14027399305) (lf 1004396186398179364) (lf 14027399305) (lf 14027399305)) (node (lf 15772246187) (lf 8707628904894762926116) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480971) (lf 954870334929666092) (lf 10671480971) (lf 10671480971)) (node (lf 130854635782286) (lf 8264952085320225423400) (lf 130854635782286) (lf 130854635782286)) (node (lf 1728707) (lf 6936606350433440595976) (lf 1728707) (lf 1728707)) (lf 16577880247)) (node (node (lf 1237015) (lf 684626313297985552) (lf 1237015) (lf 1237015)) (node (lf 7986405427) (lf 9371846808334429126708) (lf 7986405427) (lf 7986405427)) (node (lf 761883) (lf 936836692819181580) (lf 761883) (lf 761883)) (lf 3391773)) (node (node (lf 123705863954577) (lf 756688305382555672) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576148511) (lf 139654620758136) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 936836693356052500) (lf 1892547) (lf 1892547)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 102264782405656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 1004393985764278284) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 9002812830075578630164) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 14227767324) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139655) (lf 1099000915765919782) (lf 44535523139655) (lf 44535523139655)) (node (lf 2089199) (lf 6936741474914936373286) (lf 2089199) (lf 2089199))) (node (node (lf 114908697059469) (lf 954870335600754742) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619585683) (lf 1008898681950797864) (lf 102816619585683) (lf 102816619585683)) (node (lf 680007) (lf 7674584199774221926408) (lf 680007) (lf 680007)) (lf 8523800639)) (node (node (lf 88520954929301) (lf 9371702673355143708688) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120606761) (lf 12214435894) (lf 8120606761) (lf 8120606761)) (node (lf 9224371956932425629850) (lf 7231889365801174908940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 9150593950447406153752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734143692805) (lf 1071979316256817164) (lf 46734143692805) (lf 46734143692805)) (node (lf 2040039) (lf 846768000148668454) (lf 2040039) (lf 2040039))) (node (node (lf 15944059559941) (lf 116561319460892) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460059301) (lf 94568603549726) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297806) (lf 1098994318964588586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159701) (lf 8707664936990316838954) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403094675) (lf 954873085252239432) (lf 10403094675) (lf 10403094675)) (node (lf 4094074917) (lf 7822230229749414133804) (lf 4094074917) (lf 4094074917)) (node (lf 1826967) (lf 7231979435594699227144) (lf 1826967) (lf 1826967)) (lf 3227907)) (node (node (lf 10671579283) (lf 9371783738148436525072) (lf 10671579283) (lf 10671579283)) (node (lf 103916399648939) (lf 116560715481146) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 7231970430594467725324) (lf 1827023) (lf 1827023)) (lf 3178809))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 2751782921) (lf 11274616860) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 116009886548010) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1062952876890751036) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 1116982328389730334) (lf 1171471) (lf 1171471)) (node (lf 11476983951) (lf 9371846796239801221150) (lf 11476983951) (lf 11476983951)) (node (lf 114912858284177) (lf 1062965523153518652) (lf 114912858284177) (lf 114912858284177)) (node (lf 1117027414004367540) (lf 1098981670956531760) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 123156845821996) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 6936642381429482881036) (lf 14564368585) (lf 14564368585)) (lf 3457297)) (node (node (lf 10551960982613777399822) (lf 810731499300290584) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 33539064504349) (lf 17046683724) (lf 33539064504349) (lf 33539064504349)) (node (lf 827427) (lf 7010510423617259749390) (lf 827427) (lf 827427)) (lf 3227973))) (node (node (node (lf 79791760605869319544422404) (lf 1008913528579162128) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736881380117200906) (lf 1144014369366392860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 950362886474530852) (lf 5302231115) (lf 5302231115)) (node (lf 1639370194860933164) (lf 855774093315014692) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1187857) (lf 878301994975412276) (lf 1187857) (lf 1187857)) (node (lf 167129056116776) (lf 819747496258879528) (lf 167129056116776) (lf 167129056116776)) (node (lf 64327135043605) (lf 720654014831771656) (lf 64327135043605) (lf 64327135043605)) (lf 9372063017957968363702)) (node (node (lf 2080563207) (lf 837748699420655632) (lf 2080563207) (lf 2080563207)) (node (lf 93696104730988573316399126) (lf 8265069185507607035956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 614427) (lf 738667307924226060) (lf 614427) (lf 614427)) (lf 3522845)) (node (node (lf 15100813465) (lf 92369177608216) (lf 15100813465) (lf 15100813465)) (node (lf 1432213954964701238) (lf 1004393985495842824) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1925283) (lf 6567779561946705330196) (lf 1925283) (lf 1925283)) (lf 3539279))))))
set_option maxRecDepth 524288 in
private def p30217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c3e787390e821edc3b48f5702ae0dcc1cb8d4108062bca111c627019a08346948209044608bc118836506b60d840268d091a6a34e467d83af1ea9088e69482090c4e0334698820d04460a2469c82d904fa01347b782330f4a1ea41b2835b0e721d046848d350f5e1eec1818f5701fe0dc41ba8d230c6e035400c8250851334a41118d450cc208241b082cb1ee633ec6a180a3092a18344d3427d9a52189c10683db075e0b6469a804d06b608ca111cd290c4e08341668d3904460ea41d78d3506b63d0c009823284470b3c67d82cd1a7234a410480cd04fa0d94111427d859e33ec1668d391a52082431380cd041a08cc02882239eaa3422066c20d065a088c13e83a9051220fc14a87450466004c1a78d49019a3d0c16182cd1a6a34a41d78d38869f0cb4144820d0e8a08cc0288d09009a33ec016883f052a3dcc6a18433044618441a78d39057e0b346948d45107a028c24a827b1e961d423a2c83f0c4e35243a28cfb05963dea3a2c83f052a0a2431187451a52351441e8609065a3dcc6a18223181b028c24a89a78d0220d439c87a504f520fe144832d1a620834117822d0c4601346a28f85134d0a26111827d07520cb410682891e7234d46068d49069220fa606c20d1e6920fe6848051028208d42f68328879b08347984289981a34d4111827d07520cb410682891a8a0b3469c8341068634246a481411e850a261e68d29052a303469a82891a720b2c67d80a30cc2088c41f4c0d84460a541e6827d1a520ebc69c82cb19f6028c1668d451a52198441fcf6d04f50f3615f8d3905123da469a43cb8e9220fa144c28902823e0a144c22304fa0ea4196820d181d0a1e42d879884470cb41068209041634a469a8eff1e6e088c15f8d3906820d0c6848d4902823d0c35b828705120f141e683cb18193cde1058d35041234a4196820d1e6e34240288141046a17b431383291efa352277fc2091a520cb41068eff0e8a188c161822e9dff082c69a82091a52083414a8f7104591d1606689a70e8a352213ec32d1a62083413e8eff052a08bc1168623009a35147c2c2b519f53bfe196827d041a3bfc311822f04660b340288d391f070d046844eff84fa03346a489a70e8a34a46a2860b1dfe20d439c87a51edd3dce10680550c5208ca4d3c0cd1a920cb4106822d00a20d24684483d819a35246a2832d1a62083432f86611a8e34a43a28f41045a350c0268cfb05ce1d5e24a89a68e8b0afc7bd40cd9a8a0cb41068627045e08cc016804d00aa014467d8d431a1203343308f72819b3514306849508661a0441c883d0e821d143ef8757088a055406680a31ee73dcc694427d9a62094c13e8d351ed23ce469482951ec63dba3cec7410f393e0602682349e730cb41068333066a342479c8d489eff3c6c6a14f69865a08341978333066a34e46848d49057e3ce60288627046909f61968d31041a09f4684805102823da411a85ed0c46189c1948d451a923dfc14e82b31e7234a27bfc25305fe1ebc39c87a51eea34a47bec3bf1ef70d0c69c4f758cc209e27b4cf751a523dbc3d287390f5e0a547b44f6f852a3dbc6984f7584fa34240a0832d041a0afc69c8f75181f3d0c6074f75857e34e411183c5079a0f2c14382891eea1adc6074f7985fe3dde3cc885b0f5d3dd669c832d181a303e1a18d48981b083477b814100a23034607824f0872167c2848172849f181c015824f0c0e00ac37e8193071909f613e8d291e6e3dce15f83411a713cde106832d1e6d3dc60268cfb002234c410682b1056a34e46a28f4d877e3d327b2c20d0c4e1adc11a8013064d09f613e8f649edf3d9c13c8cfb0cc20b3c6a2427d852a0d0469c82cb059a33ec6a280a30cc209f47b6c7a50e723dae3d78f6984a60bfc6984f6586923d946a44f6781460a6c13b4f6584a60cb4698820d0c4e08d40268cfb01460a6c13b8f638f4a3d8639c8f5f8f5e0bfa7aec79b1eb721743d34f59875a0ec469a83531a713d5e09c83109eab072c05182a507ca09dc7a9cf4b0f953cce10683531e653d4621a80550c5211327a7c43500aa18a42274f4d8cda0a4a3b6c7450ed93d2e42d87a49e93001c18a4f47903e1d5a7a2c8570fbd3d0e35b83289e83083402a862904613cfe41c8f3d90ae1e4279dc67701760a4a79cc3bf1a713cde1a08333069234e469a8d49077e3cd631386b70652004c11a47518ea21f6c066815508893cce1dd8f3186460c9400985ed0469269e67d8d050262040c4d34f2f8b5e15742e84f2d8412017c11e4f2b90c61e02794c5290f0a216440746e18d6e0d6c3704f278d6e186436d45cd8b7a1734395859909751fb642487ec9e4b16f42b385d29e4716fc7844ccb999a332c2a34c33986630d42a347178e2e1c543034f219dfa07b478fc1c100553c7619783a49e3710d4285862508a119c6338866f0b3d3c662b681b09e2f217c4014f158b56140c0e78f13900a21643bc4f118b4e073c2e38f0f8eee217c4114f0d88fe125a785c48909851c9e2e085470e4e167a784c45909813c1e389872e9e0b1e04431876e9e0715bc0d84f018f1220a443343d183720f7c1da41b38cee167a0d4c1b30a6606a21e7c3d10b3a0f3a77fc6610cfd3bf60c581bf03d9243e0e181e6921b243c48686069df706040ee40b1815a02c42cf4ef984120eb413c4ef782820c9a77ac2050439) (q (ReplayFast.packedGroup 6 0x3cc2004c09f0eda348c69482090016094c06680091a6a0c8c3d387a90e7a1d043cd87bb1062178c798c3751e9208e2418c76d013e002469a83230f4e1cf43cd87159a4634a4104800b04a60dd411d43238eda34a410485df1ede09ec1d786611a720b346a24009813e1db46918d290412177c00582531e623cd40048d4505b21984055827b1a0a1ea43ce8f2c80133cd47988d390016088404f80210eda348c69482090bbe094c10682cf19f63cdc11d823d1e5a0dc40048d0506460c9c05983a90e2a0f5435786b704ee0bbc6a487a91a8e1d0433188310bce18446a18f398cae3d4279bc00b0eda34a410485df04a634c43cc879b0e721cf43d787a71ede09ec1d686631a82351c1778c0f1a093cd604f8eff8eda34a410485df0016094c69885e11dfd3cc6005809f0eda34a410485df04a634c41668d450cc23bfe7b1827a96df1e9439c8efe8edb2dbc6a0876d040e2dbc6a085df0016094c69882e31a0a3de44294eff8bbe3dac0054c0f82060bf25b7c00b04d6348c2ef825316de34c2606c20706ea0c4a5b7c2ff1eee2142429c85100be3504429823c96771e6442d87af05f92bce103823b047a0df402f8d4105c634122efc61d0bbd214e31782e51a8d21461038379047608e4317805f1a8e0b9c682483f809a036a3b6c2dd1a45177e14a8d310eda177a33ec73d106e19f23b6c2950eda33ec41f804d01b602bc0558d291a0a1a2c3338d471a62002c129826b1a4618bc796884d9eee0c1241fc2950eda33ec07f804d01b920f6219861109fe11123e8c20d00a20d7c11a476d852a34c414d87511a511da614a868a801734c4106800b052a1da4118804d19f60a6c15a8d290ea235123b4c00b052a34c431185df9a8a0ad414e8cfb1a5201341f2c0af01b509f642d87b684470eb41f2415d8eda214a005c27d044635240058cfb02ba1f442ed85df0c22350c7a08f73058634a4051827b0f4a1ce43e5883b1a120d643b4483b99f634e406681cb07d11f460ae8623001633ec13e8d3904463524066820d0ed21f441a7823305860d646948d090412028c0e583e90f961f3c39c87410f4a213c13d85e50f9b1f3436447d1801633ec13e8d3904463524066805500a2350c68481cb09fe0fa43e78741109e1c0c365476982ba188c13e8223041a34d43b4834f045e01441b547698416057413e8d39019a0b0c41e8d288e8701b42a3415d90763dcc02a84351a6209f469c82231a92351430e860b001633ec066874308a213f40ae83591a6a1ac4364884d109e1cf43a087b10f9e0fa4061830282bb13f46a4860b1a12072c01b83e914be1f3c3a08769109e05741d186ca8e8720ec7b9827d1a72088c6a48d450c16002c67d80cd107e34d41ac8d0903960fa43a187d0907f088c6a48d450c160334358883f10721d0442789aa907f088c6a48d450c161a1241dc2231a923514305800b19f6350c24a883f0e871d0c41d8684907f350c0058cfb1a8a088c6a4860b04fa34e430e80cd107e3424106805104660d6469a86b110a226ae38186c48fbf1f7c3a088390d09269e4228850907f125401d84330c16072c27f83e9088a3d143e7400b84fa34e4066820d009a0d3c1608d2904121874119800b1a120d6469a883d875e3dbc3edcf5307cd002e02682231a92187400587cd89fa13fc6a18757886a1142005c04d069e0b3c1118d491a8a182c1608d290cc2082406687570cfe20d441c87390e821e943b4884f04f61b2c001800b074605623abc2231a92351430586611a621b1e33f82ff051220da1a7c20d069d09f6106827d009a0b2c1a7c61d046109f613e83531a6a0d7c68482231a92033467d8037069e3d046a184330c2213fc3a284450d8e12546a286230ea319b434546c799f60d3c7a08d4304463524308827d06be342401b843309fe03341a98d350e8a111409c86b11a6234a43a887390eca1ebc425815902b61b1c06183a305f91d46051827d06be34241a98d350272088c6a486b10416033469887a50f6e3d9c13d83151eb2198c1ba8d411a8e0bac691474582721ac410587db0fc21ce43a187b70ed621443a28314869f09f41af8d09006e0d4c69a813904463524358820b019a0afc1668229045634a46a286610146182c13d87a50f521ce43a08765106a212c3dd8315069e12546a1843508a213f43a2c6c7073605621a7c6811a8909f61118d49019a3dcc6a1861104fa188c6a2874519f6125459d82bf069e34a23a2c20d009a0b2c116434f8cc20824606427d844635247b98d430c2210cc106822f04660afc16582cd005a01446948cfb1a8a342410480a30cc2125427f827b088a1e9442d87da84470834313822304fa34e41b082bf045d09f6111827d05860b0467d834f0ea20a043a24751819a34c41b2835b1a1234d40e58037041604e41f287cb0f9a1f3c39c873d0e821edc3d887691eae0bfc1cb81568e8b33ec6a280cd1ee6350c24a8b6e869f088c13e82c119f60b0c6a28627019a34c410683a9069e3dcc1198d43002612547a18d35075635041718d050262040c4d5434f99f634c41ad8d350756350417182dd1a0a04c4691810304b60dd42048992851321743d8427d8446189c066820d1e8208bc118836506b60044016804d1a1234d467d81cb04fa33ec6a18d31041a0ea41d582931a8219b417187571a8909f6105813907ca) (ReplayFast.packedGroup 6 0x114469a83b11a5208441d4833c86fb1e446a084511a6a0ec46948211075234c40048d1f040a348c1be825507d234141738d470c5e08ec3cc885b0f1a177467d833d9e6e351430782af067917760048d1f055a1e921f4cd310012347c691825508a234d43c88d4106fa0eac69c83b11a520ea410280df00be0be411c86730f321e6c42d885d0f1a1cec1f485e5061a1eec67d8039014208742ee800c8f77084405782c505250fa610880091a3e0ab41f480af19f51e962288d350012347c19882570bc91e463c8832380120c8c68f479188a234d40048d1f040a1e9469182dd05d60ba46988d291a8e341414b8b6f0f52215c3c88714867b114469a80091a3e179419e8d4906763424102821d005a01047bf47a588a234d40048d1f0f760cc43d28d290012347c2f287b90f1a341442d82ef0f9a351a3ddc7a51a52002468f82971a611e962288d350012347c10882e51a62351c3178af30f32216c3c687a5055a0aac1578cfb1a7235141de8f368f4b114469a80091a3e1c5619885e58012347c1028219043600b4020803d0c26350c6848f1b1a9111460048d1f040a34c413084511df21c5477f878d10b61e647988d230f4a35042f28d2905c6214c68247a59e62348c2288ef90e2a3bfc3c6885b0f4a1e640048d1f1a620984102837910a208ec11c8d290bc21eea38acd310012347c15587151a713cc669884511df2002468f8261042608142f28d2905be34147988cfb1e6e351430782af05fe0a2410d4f3188a23be40048d1f1a6209847984f378cda02bc16482928bcb34c42288ef90012347c13082970bc93cc615681031dfe1f3e14482fc8bcb1ce477f428985121e3a228c0091a3e34c41d485e51a520efc69c833f055611443c888570f9e0f9a3f1c3790c5e1f8a2f2cd310012347c13082970bca34e439c84508bcb34c40048d1f052e0ea413082050bca3bfc3c6878f10b621743d287b11ece3dd417e8cfb1a8a03fc16880d88bcb34c40048d1f052e0984102832d068a0d1c6848d490bca3cc410e878d10b61e947b38f7504f233ec6a2865d05a23cce30f868a9e6300247998d1e9dff114469c80091a3e34c41308eff1e6111460048d1f1a62098419f845081bb02e42cf40d981b2004406e4f358ade06ba799c615038e350a798c0091a3e081410d82190c2617946a44eff8012347c102835706aa35246848613007a087a77cc0091a3e0d141a38d091a9221561098854981b189436e47cd8cc61f325b7c663107511460048d1f040a11423dcc05f040a2dbc11e85d90bc2086c3dc883a96df08143cc879b10b621743c687a70436176c41d445184360d3410c860f1a9211446a245cd8a5e14c42e6485582820d747a1483b814e09ea3e6c62f0f9920c62d785108fc7081412b823a8f9710cc24a84448f733d2c3c6476d903e1f8a3a4c2870f191d0621984ff08851cf63318ef88e731e3c14482fe8e2b084c0048d1f052a0ab414b82af19f634a46a280af1e9917960048d1f005a010401e8d431a12142c0a0817288a3187c0048d1f005a010401e8d431a1210d42858450869b0814309834d0435177e32f867e87d3002468f8295052e0a4c69443cd8abe151a191c2611a6109d63438606844700241988d1e80db01b412841c780a63c6a005c74910a90026005826b001107160e381c50055033624e80fc80131db46918d290412177c0058253019a18743a080091a6a0dd411d879b0e7a1e9c3dc82231a720ebc60685e504f1088e111876d1a5208242ef80cd041a1f446848139062a1794358827b1a92028c1b08f8119f5088e3b68d2904123dbc19183af014634e41658cfa8013002c1298d23001235041bc8d310eda34a4104874104761e6439c85df1ebd002613a874100121db46918d290bbe002c12980cd1a621c5469c83cd044a0d6468488311a8a19843e687390f5e1f2c17e822307d120c63538d471a621db400585df04a634a469187410cc63d843e6c2090f321e9411e87bb800a09ea1e6c40908060f3238ac4091e6509d63a0876d1a4634a410485df0016094c13a8d470cc61c5411e800516de09ea38ac5df0016094c7bc8d3084eb1db4694820916de3dbc3dd82750e291eee3b68d2904122dbc2ef827b0cc21a9c6a2475390ba1d4a3a0cd230bc218bc6a3874106f235045b787158eda34a410485df0e291d060058d230eda34a410485df04a634c477f80051ef208e238ac27b014e1eea111c0ff0396034c67d40098e2a34d400480111a46177c00582531a62083430e823506b20d4c6848d390f9a1e9439c87af0f960bf407f87410c5e351c1118d050206037467d42238eda34a42ef80cd01560bbc67d8d410396088a3a0c7151a6a004410680090016187411a83530eda177c12987cd0f4a1ce43e583591a121d046918d291e5a3414055883a8f9b1d0404f876d1a4634a410485df0016094c13b827b1eb217843318d411e5a351c3ddc2ef1a091d0638a8d350012027c008876d1a5208242ef80cd041a1e643cd87390e7a212c3d3827b0bb617943308d450c4608d41ac835b1a121f346a447158012027c3b68d231a5208242ef80cd0e2a1e6c39e87a70f7209dc13d83af0bca198469c8d450c461f44684813906ea0c5238ac09f0e821db438a47418eda348c69482090bbe002c12980cd0bc2178c13d87a70f521cf43a0879b0f76))) (q (q (ReplayFast.packedGroup 6 0x1d3642b874c902b217440a47dd90ba1f723b3c85d0ecd1e3e42e878e901f217441b47f590921fd23afc8490ebd1fbe42c87ee8277216409d480d90be20323f9c85f0fe51f5e431880e8f8b218c3e244858fae121240ec7d7108d1f963eb87e48eb3207c3ac474f903e1d3a40dc84510dd1f0e42287c28ed721143b545e790b6179a40cc85b10811f5642d87d48bcf20b42f348179066179a40ac82f0bcd160640e8580902720642c0481190361602407c8150b01203640b85808a53204429447ef901e14a23b1c8130a511d1e4068528890b1fbc242413b8ec604ea006c74700191cfe39f800c847f081c11f4fef830207762dd81dc9fdb15542e3c5b50b8d3e8e01083289e131374784433d8b860cf27c9c2011f2520f601f883c96df08245b746e18c4e1b827a1c2131e853d961ad8f649e0f17047834f0b8b7e3c2a11ac20d046908ce1068232889310d4224444f886a113a35dc4f90d7508be106822e84630834118422d841a08b2128c20f04a117562de85d48ba716f42e945d18b7a17422e7c5bd0b9d145627a85148a1f13d4287451389ea144a245c4390915112e21a844a889b10d422644bd8b7e12f22ebc5bd0bad117621b845c8527084414944bf8b7e12fa25dc5bf097513062df84c0898716fc261472b8b821caa397c5c10e5d0ca610983288657084c195432784260c9a192c21306493bde1098ef69e07062478141eb8b8607aa0f2c5c303c9079e2e181e683d3170c0f4472d8b821cb2398c5c10e61105e20b8fa29e6f084479b4f3b84223cea77ec5c31df906ae0c181aa83db170c0f64feb87ea3f327f4c1db0afe12ba7f3c12d01353f96319865a9fc716bc7c34fe18b7e11642a34fdf8dde1c2436687a69fbb1f1c3c14fdb8dde02720e0c5c303813f6623785469faf105c0c883889a5316f42b58d289a3f115478684691a3e1fca7eac189035d3f4e37787090d9e1e9a7e8c80308cd3f3e0f981ac9f9b16ec0bc81dc9edf13347e047eb841a3dba3ecc8590fd51dfe3ec877e934b01e44d24f098d423c227e5c70d07f23e0a7e4c0c31aed3e162de81f71f093f1e3fb87e69e13170c07d8f088a0713c42814fc58186074a7e1c07702313f0622a846a9f3f16b47cf4fbf8ade1c223e6c1550f993ef637787089f7710f42334fb982aa07427dbc09109d604d277dc5bb07fa3bea18bc5c1062d3ed627881450a093ece04881a89ecf11647b34fb18ada024409b81350156036c027804b08f6150c0d5475d8eee1d723b0c7d90ec11fde43187f69f1716f40f98f8a9f5b17047d64faf89e215340aa86c30b5614127d6c69f0e5d3eae29985450e113ea675584931b2903a60c285c303de07940d881ad01d2057c7c84fa7829e07427d2c16b02c600aa7d1c5c30322070c0f64fa183720f7c0a681d09f3f030c0e74f9d8eea074a1c3c1550b561b0c3e64385870a15141c34f9b8312158c0d64f998b12162c1e94f978b7a3e2a6a3c58b0b06351a7cac0911e313e4e2de8f849f230224042802a8f8f217c3e34f8f89e210f42804f8d8086035a7c5c5690ba51a8e3518f889017218c40585289f131bd437c86069f0f16f427385650b9d1ff642487fc9f0b13b42ea4f8386160f427bfc7171efd3e0627c859e9eff10541e983d5064234d27bec4e509813dee37987089eeb14940ce4f7180ea06727b7c61d045d243e2e1890e9edb154426c85c6921f10144874f6b8d1a0bda418c4f510611e2e3ec878a8f7b21643de477390b21dca7b4c6f10dda181a427c857109d3d9e34e84ba9df3170420981e70b3a1cb23c0cef90f013d86388870f0c0d3d7e025816d0042036a7acc5b509a6171a288c4f50a21143627a850c9ea707447a6c7770ee13d260db81790f22077204ec5c108461a7c398409b8136003c04e47a78c921e9a798c6cf0daa181a797c14f0f9b13c43e64f1b882610aa349c6930d331a643034eff8ade06b277cc863104135262e1840b1a8f06440f34d458ade1e9220cc5bd083107060e080e903c9218643188609a8704040e74d4186320e2269ac28d0c0d10662b085af0ba50c5e20c83169a63030c03a8cee9a53139c2eb4d2388da200e4018d1f90be1fa23dbc56f0f6d201642c88049a130d5c1c44d059006217c3b84af38e261bbc429c5c1080e1cb2428c80310be1e0a3e6c5050f77201442c877903a11ede0f8818503591e9e37785c10c7e181c38886930e551e960c481ac8f1320a43c447999e1e07423bbc85f0eed1e460e8873b8f02218c3ba47158b7a3cba31ec6ef0c771b5c2f2c5610e110cf60e081e6843b010410e43238c7a18ec2a343178e261bec396406d841e18f4036422388a234d40048d1f040a34c419e8223052a0a5c15782ad1a52351467d866d015e0fa4684803d067604e419185e5043e1e3442d87b7062e1ac47998d488bcb34c40048d1f04460abc6a282971a520a5433686090d15177630b868a87d3012c06d4223844634c40048d1f04c21ce42f2422388a2088c69a43b1815e034a1bec7a710ba1ec4181433d9a62002468f82611a62114469a833d19f6002468f82ad0e2a34c43c88d4108a234d41d88d2906fa0b7c682833d19f6040c0048d1f055a1f3a19ec7911a82114469a83b11a5208441d48d310012347c79b8d45055e0cf43c7885d0f620c8c17f433d9a62002468f82611a62002468f87911a82) (ReplayFast.packedGroup 6 0x151a5f4d0c3097928ee51d855517d1430e17784baa183188c1678234a16f2fdc1fe8aee9fb710f42814f998d8626ba7adc0e5156d3d4e4ec873313a5175627085d49bb3100c14083d499ff1b0c51e4abb9eb61ec255bcd4b19fe04346ec498d96ba263450349a588020fac18c8f9893431ddc0e9498d934207e4100898d14d9268e7a9819c931b268c55b898d157e153c85b81b7029e16ac4d48b610d862d044d28fcd0f061ddc86081ce934b0fec8548b4c931b153c0a78d430d7a194c32a8af5134a263455e8abb00e6135469149a58a9e053c2d58179169226946824ab79fb6430c85f8ab6a187053c2d581b7168e41e43c18777039e26a4860c0c316a5268e4d18b63213b1bec2068ab98d3e1cc24d1cab916c2159c4d18b6282eb1e04848417182ea004c0b84ffd89ae030c41b4a059e5641e24d0ca6d1342281c5028b5f213a2d7c0a785ab0ca62d447fe89a903ea2afc86181b702f20fd40ee87850caa43027fec075105a13647fe50c3829e16ac55f81b702f210a41ed81d10caa1de4860caf50ee601e40ce50bf872e42f632a8af4a177194c5a849a1940e281453685ab13422d7c5b185b50df60c5c206872d0e622d34385869d03722d6485d85c709922d4a85dc5ab09e220843eb847f16a526864d08fdb95722d824d0cb5f14da28144d082031fb62d8a85cc3eb0851268607f81f513422afc0a785ab16c62d1c5798b4d20821e0c3c28f2b1e2e1dcc41086530a0606742e3846316a142de0db814f0b561414422880107b63cac7f5cfeb085142d619083190dc540d600880949a87159c7bd4b4982f206dc2a7814f0b563414282880110123cac3bf8d4303b521460ee88510a09268e2a7814f0b562bcc37789a3206a1c2255cc39b168d268e4008f2b13462afc8208b4693472ae45a189a3036e05e40ed80e5169142ce05a802aa163100421450af81f6130a856c3db085142ae1fb8846a1530fac84950a78b0e173a852c40908513ff67fe8824a14710e42cf509fa13e2d7a850c6270db5427e5b1909d8e662d8284dc4070d3e3c1a84cc4d716a5425e1fa8428a12b05dc1c45093880610a2848c5a30b8d423e34e84ba969341045a4908d88221a94398508b9e564102844c54503d9421e39687311f7a1c4438786310c32181a842c5330a6210046a05083809a08d2122c24504e142067958b5aa0ff199c3034817902e1db4220503f81ca40fc258507d81ca045281bc0e503b52d6e0dd9036934305ec0bc89a103ea2ada502ca05140615545ad4a058a9e152450247e58fca1e5a83dc43d02aa20ea83cc1b71df541de0db81dca0eb11742a3507381ca402a24dc5012002126a838c5a91e1a4004280506f818610f46ba506d8fae1fc2835c7751e561fdc821d04303b517d62fa86dca0d306240d8506788b212ea832c1b703a1418e23f87d6a0c3013c225505f8a8a06b282ec0e503bd03e622a8f4881ef03dc07c802aa0b71e042e35059811e06a282bc6ef0e55415604781b0890b14bc2a181ae801b121400646518ca2181a829c6290ead414626b85c69e4f0d9c793836ea09f15140d8504d8ffa209a825c1850361411e8238504a093140c823cf17208b208c2e350438a4a12ba820c3f703763fba81fc57f03b5218e2ae8862a07b159427385d6a0771ddc0e750398a82130a80ec0c32039348e21e85a91a46140a81bc3fb1f9940d635e8504a067013c226503182f203940ce8773201d40be05580d6a05b15140f34f7588aa03947ba900e9a0b34142824f758fb211aa236c46d08d613fc7ba502b8aca174a814c4690fb2403a424c17901ca2122813c41d2041409604a9023803605b2810c7130e59407e3fe87869f6b1af47da501d8b5a1ddc3f981cf0afe125a80dc04b01a53db620f8f6ca03314a43f6846aa02f181c80ac4870d2a12ea809c02102d940462fa86da9007200c280500f8f0a1fec424500d9f121caa25cc6710972122a805c455095d4026024844aa00f02ac06d48578326215a802c179036e076a801c73b03b540063fa88069fa316a421e8fd10a0521963f788650e453ffe312844c9ffb1f643b9819d0dcb149423546df8dca17b436f4ffb8ace175a3e7c7cf1de93fe62bf84ae9fef200c2344ff59e7a3bd27f9c5151ea20dba7f8c6fb0e593fa62b285ce9efb186c2264d059a0a06727b6c24307193d9e2d7855d0b9d3d5e38185049eab015431482349e9311fc2564f2f86b209ac1c54f218b4e3fb278ac31907093c46121838490df186c22448638b5e174a42fc0450092143a42ec19310b7019c2a3485980a2144a42bc18d005521262db8fe88f9b16ac3e648478b763d22422c5ab1e5d1d1619a8744841308247aa48418b863c8241dc4f11e2920de2da8f10906713747b3482f8b7e3df2416c5b51ed9087630a821c9053081c41d47cb8c1a1f2a40fc20b1ead077e2dd81de8473081c11c431584160c52189c20b06250c461058310847b081c11e4241840e090211dc207047509ee104827a84ef082413b4279841209e213fc20904fd11062198440888710cc22144458866111210dc205043512be2db84ae8a0b13c4282450189e214020f1c5bb03c5076e2dd81da83c316ec0f047238b721c8a259c5b7096512b62db84ac896316dc258421f840a087a10cc2050431204641488108ec720a43b1477d90521df239fc8570e7d)) (q (ReplayFast.packedGroup 6 0x14fc296898a93332fe429f852d06b2262e5578c168f03306411085910b1e16f41658c470f02331c4c58b0113320f5c66183af16192c062e185bd156216fc59381271336039462480ab2281262e3c082cb188e306411085bf0b86262c5808999024e2acc671899c9603331c2df85910b1e0f5c66183af196e2c2c4ca812b199e2bfe2648b089333301429f852d13312abe0d7899293171e044c58c1893330d640d78c591327066c4ff498b989202ac08e822901a921a641088ea8f030b2c60c822118c21e04434898b214a264a4cbc4090719262e557898b0b7e06041fe873303c21e1c79587fd1042265c4cc8b29163a04ac08e8c4d09a6194c58a499795fe265c63885a508fe171c28c84ae95ff04ac08e8c4d099a1324589865316412abe2df85c1165a267c095811d194e2c924c5c5bf0b862abc4c5812b023a329c55649938b7e264c580812b023a2bfc653c4c9189921a61108ce68f03318416582cf044208346538781160e21a467350918a7a14b45984ce78b7a2cca434c1bb07f6077c3c588690e1a163c2c6853d0a5a429458286eb0e661c8c346867911e22cdc598c7090c7e3cc2583c5c1167123ae2a490908f030b2c11085bf0b22163c2e085bd0b0614b44758b35165a2c4426883d707aa0c641ac835b07ea2c1c28881810f022cc2475c2210b7a2ccc16582cf044208ac10685910b1e163429e853f19ce0fd41fe83d511d62bec1c4838d063a093430391458d2e19e2673cb0f0b7e16442c785830a5a0f5c18c835906b614445958b05165e13440c087818a9242443c081e0994f08847b14c61988e30641108ca7024e31846738f638b862aca673c5bf19c703945954cb78b7e170c55480e51615318616582cf18c1329e62380a705960b3c14a8ca701fe44dc17e85e10cc2198c3d987af19c2339c3ce8f4b1e5a09dc64e83ad05d6338a653cc47014e0b2c1678221052a31840838c110cc23d8c13d4c61814e0a542c8858f226e0bf46ec85e10cc2198c3d9899519c21e741d68f2d18c2338a637c1071339311e60c822118d231bc65b8c03194e311c08381fb1339329e2df853d0a7e170c296811d015603f40348c8f035e0d64653838b22870dd45824cb7844208a409380d522520064623809708ee32dc0858c70a283018407e4c718b7e16f44cd89990992265a637c2210b7e16f42e18203025632dc5998b2b09922c8a634cca318cb0b046134c6199ce0bac64e4c19852a306416082cf059631846378c6918ca198417f87af0f623d2c4078279075e319c1ad8c710c1619fa89fc03904313a5e1a083451d2d44f62b5856f013144ee0198ef4a273028c331913786022aec13d513586023dde7bb823c81e3103c078513388aa133425751318ad207fc0d640f183ea03c2897c0fb082d44b62a2872b05d61cb2895c6b7064d44a6021811b21fd449e1a283331cf544961a283331d15448e23a9008a0fb132c83e449b8a96126a059c13f016600aa890c5190a4a171c3c081dca23f36a473e82bb1db50126024861b08ea113241fc2c1107d44760228098a2370dbc0a0832aa2330044010816ea22f003c00d816ea22b009400b80daa227069404951118c4608c2823c549208d2a060f881e682eb15240ba49bb87be1f3208cc0c3023108be313822e92ff25fc06380c1137525fe4bf80c5150126864d08782a21f040c088905b03b5443678781d2a08b1ddc8224e9b9cf23a6c14e8e86a217363474d82b51d0d39be737910b1da20a5c745510b853a0a8c73d4e8d804205ca737cebf1d620abc7374e1f9c3e3a341a48dfe9c3f0d1c1a28e1ea20f441c6c082971b4d44262a68386a20f0a8414d8e7aa20b366475882ad1cdd075e311822e83ab16b406381d4839b07342bb81d6a20712c42bac5750b8d1be637c8f60a203013c87fc0ab01a943f605780d4a1f7014428a50f980a2015428745798f0e1ff43c285bb01ca11543f78579095d40ee81d8782a1ef1e0c06185ad207543d630f86dca1e7070c10150c18d3e1cc439785310df2162428785110c4a3d8278fc0c309aa045272ec4c1097e150c2cd81ec83d3012c027850e831f062c0f581e9031e3c7a429cf890e61022e07580ef0055021e045808700551a8e02690c086971cb4351872e86771c4c4294339855e39ca19bc34b066e0cec19c8e34869737c472e834b1c6543c67ee83b4831706fc0c581e6a1df0fd421647e58fca1102876c4eb026d43ae20281e8a1d3031c41b50e78a92169c3c18f2b0eee3c5c41081cf0a0612442e34ff5860e183c7fa87b2a1cb010c06a50e385020f3a870c5990e5d03c607881e8944b15342ab8a24a1bf103c07881eaa1bb43742e985310a663be286ec58b0b12104c81684130e59436e1ef8b96a1b3159427485d6a03316dc22a90189be706dc7e6449b8b5210f424d43379be60cdc6f54a3988aa28e286bcdb505423af286acf3d0ea9434e5e38733178543461fc83fd15ad432e86590d321a23acc15b8d96a1a70a5c15682ab1b35434614f82a11b51432e8658e7d1afe0a9473650cba19635f41588e70a19f0a5c15782ab1d89433614f82a31db5432e14d82991b05432614b82ad1b49431e76f8db5054a3af2862c0511733189c11a46358aa618d25c9cb930e662e62861c0530ead40c607a813490cb11544324a3980ea40c231ac54d0ab628e2319c6350c66) (ReplayFast.packedGroup 6 0x16f44ca849503962a3c548862b8e662a52141c0490483096c1338bfe8017000c1f88bbd0456083414a832d0b1e14f42c1852d182613f4421850d0a221aec21a8169001610a4141824107cf096c64e42838b1e163416e82eb0cf218dc303424195fe182c129826704b6324c5ff86b108ea1b2404d89a701fe1ed4181400b8a5a160c28684350a7a163c35d851109fa0fc40018bf90b22376414a832d19ae334c661860b0d6230243648cc91096002c14387d307ce0ebc651828505060b743038fa5192218ac02c83750481304e1f88bbd08520fd458480030b1e16441f88dd90b6530468698bc4981f1ccc57745b38b7e16cc2e085bd0b860e645e28bf715de2fc45f28bed20821c3437581bb0302168c2a484f10f061e1440687ef093e4482605c12b01a930262e085c318122e5c5e383fd15b130262e085c318122ec41fb8af098130fec1fc8ad097f3094c663826704b6302458a8c96977b0fc48524ba592d61ccc4af4b2d8b1e16348a24b2984b63262593c6a716420bd4592c63704a12c86032806105e92c7e35382f4963b2c7463d825719212c7612d826118e52c5631b806504a12c4e330827a96232a94553873315412c3612d8c5296173d4c4eb4b098b8216f4583cbad17561ccc5d84aff84b6327a569c12108610df65fc8c131806040c1be8b6e932b096c60f47b9966e1ccc599450b80b601ea144cf010e45000e1f88003017a0a241698221041a0b64343899484ef330c1d787db04ed0a260018295065a0a0c3dc8ad304422bfc17182dd05ca0a2463d8c491922142c66a4aff999216fc2e18c83227e1e3c3d88c0f05fa312c07f810d01fa0184605428985c60b74172828915fe0bfc63987b31e7a44fa144cc8b189e44fc1448c0e95ff0bfc3d98f3d0f3a44fc2f08c4295a70a145694a5586ea2952554c05f15512b4e10889958b8216f459989951671210e2c1852d06b20d6c28847b987ea1cf61f884288d8f03fc101450ba27e1d242f0438f80ba1e02001c3f100050d3602e823e838f16fc2e180ab0a15000e14a838f038e0d34196800305fd18263cb83cb0cfd142e08d91408007081414a87b30f5e3cf47a5821d0432086c0018033007a18242ed86130c1e210c164827b1966315c660850b21850d360e3838f052a0cb41a686c70e720862363c6131882185461b8033007a2fe43638c16869b0cb439c821a838f0d341c78295065a331c664873d1946071c3c682871e962b4c66a82eb05de32443dc8c4895a7198c5b7827b18920014174878119211cf61a68cc9184e0e3c14a832d0592334c307821b0f1a0a1c17182dd05ca31246488cd50bc3017c3c0434d869a0e3c14a832d184e0b24669860f04361e3414385e119220de411d82390c5e017c66a82e71891178614a832d0592334c307821b0f2e0f2c1708cd5052a177a1a6c38f052a0cb46638ca3075a071c3c682871e961cf466a827904ee178400280a7047a31241768c90838f081429d853d0a7e14b410e8219069a332c01e8cd7038e3162421cc1118b633a467286c78a16448a1c7c38f183a1b1c4218c8b0d4e0fc416a484398ee0a5433183f119020b5463d8aff19062b4c33185bf0b8602ac1748c730c5e2c1c07f80fd00b2210a583d13705fa00147bb4aff8d1a16fc2e183f50e7a0bdc1798f4b015601a43d780fd01fe0bf2569cc43014e44dc08586ab19091e06317823c8d8f0e3c60e82950592322463d87810d8e31cc17082dd19161c8464146c795fe310c56985d90bc21b1a580c62f15a52bfe05785bf0b860b9c645862f05fe1ecc3ce823d00b2017407e811b17f92b4e02f88439ef208f23c0c38f183a31ec1648c89058a02bc14a853d0b8214fc2e182810f02210c64582e505c2320c639838d06f22b4a421c2950cbe210c639899985ba10a23c0cc7b1912307405785bf0b8226645de8b1115fe322c32f884318e60b7c62180e5094e31743c089be908716fc2e1884295ff16fc2e08bbd05ce0b8462180e518ba26fc557c12704e126666448c1d0b7e14f42e0853f160e266464582e505ce0b846418c4318e60fdc02f8239050e1ebc17e80e5071a2e924ccc0af0b7e170c32f899918e6210e317868f108620643ce87af047a0c0402c805f01fe03f462149998b7e170416e82df0486320c62183f7174a317407284a713721e060958c84871f0884583829504421e041608c65058630f41c78f630a7614f429f852d07f630cc17182dd05ca305460f8c3f00be18bc11e865f0f4644d440e80e50d210e3e3c082210b7a0e3c1408b0c871f1e0463282c11832088414a8281071d265639988f121222cda1c7caaf15fe266457f8bf9071e03fc0928c1500b6265416e82e5183e30fc554c62f226926562e08b110b862aa429e853f186a0ff41c48afa871f170458885c3155214f429f8995020e305416f82e3071e30d41fe8afa95ff16fc2e1812d132a32dc60a80b522812abe2df8b0b15fe30e24c5c1b70b4e073a3c0c78107e230bc4c58c2318320a5429d853d0b7a14fc2e1852d155e080c07f8121184e3054053913705fa178433187b30f5e30fc3ce8f4b1e5a09dc60f83ad05d630ca557c22118321e041f881fb155e30e435582d8955f16fc6388aaf09a2135c58e4aaf8b7e16f459384cb163d262e1f88781184608842c8858f185e262c1ac83d718520ebc587498b97f2)))) (q (q (q (ReplayFast.packedGroup 6 0x6c261bced71dbe13fc70a4c359dae3b642478eda986701840218096917b13c42d4880c900722f445f802a88cf22d4459802a8107200c2334081810200040414c2f83124152468c36f06ce1adc19548cf919e23440154c2991c2238c0154c278d423c8a2e8c6fb0dea0c9a2cdc4e30ba214bc29984bd0b360792611c5a91fb5307e2d68fc49833152c6914c178a963f4260ac0452225304e2d1904698130d2474b4c07852e433251dc635147513ce2d39064827713cc09d4bf98b822fe2540c185150128962ad8a24980b07d486f48338ace3ef210ec5c110650816102821c8f9700ec3e54c038a92168c82444b9830a12e24d3c55d134d2ffe0fc90dc97fb0d948624489831244c2113c319044e0894244490f83fe218a25cc1f1121d0f3627a83cc895b133422a84ac816f167c05b84b883df07bc0c281b103823e425fdc47f22652fe627b84370ade1bbc2a34bbd8a620e2a5cacb9512292ebe2fb85ef15fe196a5cac6c312b12e4e2ae85af0a192d0e1f884309653031c43e4b27886a18042f785630a1e14340b486dc963b1c642cf4b159c3e0cc47044aff89d62bfa586c14f1abd2c268408800878f0f1c2cf449b89aa126a428c5ab10a1251e1fd905c927b251c26484d31279251e4a384cd12712bfe21a8437012215b423d4acf89ca10e421b908e953b168c88688ea952b06ec0ba4a858372211253fc5610a1d29e62b784f7086e1bcc0c4854694ef061477f4a5187be06e40e84a479e423c3c7d0417582ea0772428c155036e214250ec1950a8d26fe2b78fbc9373100c2164489870a091c12481c507a71c5c1e940ed81da122425e49a78b5e143a4cac243082a0e32328c6470ca121162a788448cdf18c433786069087159c37790868a17041c285483f87fa0fec5a1458d907e163465582ab18ed163614c858c907f331c63d829f19451f6e2018f368fa7013c31087568f731a6c34b86068d7702bc41f4639937e0fdc4dc45b38f722ce22c8c6790c0d163e10882930bfa00aa2c6c2971901160e00a80da8a7b0134888453b8c3a0134118452d8a5a308c1518c3c8a5b0a8415d8cba87cf307463b82a919110eb61b1870886fb06ec7e642798c3a09bc120c047046108261368b1481930a6c89c400b8c720942001c209041a14f4296800b0006094c2c7858d0e7a1024120863705ba0bac128801f01920b3c33c8f310e11032606482410006094c39e84090c6e094403282e905d60b7414a826706f90326120800304a61cf4204863704a2019400f82e905d60b741f88bf9041208ac106800b052a14f42968c051946335462480a716de1ea43d5884f1e8e09e41678c27020200bc06481cb18b20d9438442798e020cb42c7858d19a619e4798860719ae1abc30586c4848309e4648800304820fc439e840917f2082400585bf0a7a16f429684310e121b5c1ad83652246330c1ba83e70a760eb409684ee8a770824005853d0a5a1c241ad8cc306ea000c1f88bf90b1e16446ec80bd18d20ebc5cb43e78ca6002a1d6cccf199a316461381cb092229d213cc00304820fc439e8409041208a4005825304f20b0c3538b27164210c409082838ca6025a13cc00307ce09041f882090452083429e852d0016094c21887090dae448c594865304f20a0c354812d012e007c590828521210a0e12d8c9a84f316fc2de848f17ae2f6c2668bc884830904602825f192108261f8800304a60822005c3f10006094c0058209963a18dc104806504ef42941284209841231ec1328c048413099c1308bfc838f11dc04b400b838e002c16782c300060fc45de8253052a099c10483ad0851082613b81c700160b3c0018b0d132a000c0e3824107e22ef45fc800b04a60b0c133825b05060cb484b820903960ebc13c884306b62bfc8918b2909fe29dc1cc8a9c875b1a9c1748b2706fb0df45fd428398062c5464742778006071c12d826700160b0c1f88bbd17f20d6413b8399212e163c2c883f11bb2000c12985c10b7a0a0c13c83af172509de1ac8003038e096c133800b05860fc45de8bf90b1e16446ec82530b82170c13b8b95159e2ebc1fd8283075e09e213bc3590006071c12d826700160b0c1f88bbd17f2163c2c88dd90b82170c1cb827707ea0dcc8688427180e069452342778006163c2c883f11bb2094c1418279075e09da13cccdb180e09e46494283995e300c647827985d22c9a13bc003072e28740b485b2838f002c16782c300060fc45de8bf9052a0cb46518c270146071c1ac8276838f002c1678c270586328c00183f1177a2fe42c785911bb20cb462c820903960eb41d78cc310860d6c66b87030b6629ea005c00307e22ef45fc858f0b22376414a832d0b8216f4005835b06ca071c6698cc318b209e46518c6903960a0c1cc8a790e6629fa141c5c314a229ec54283f706ea332416e8c9084f319841d787db04f1071e00581c7050614ec5968637086a08ac114820d0c0e1b443ab453b838e0fc44cc4283838e0fc4141899905b10a0e001822b177a002c1b281c70a5a160c287825305820a0c032901104a10a0e00183f104562ef400583650b22071c29685830a1e163c6ec82530a7618dc128865b00d211ec35487d305ed071e005836500060fc45de8bf90b0614b458682830a1e1aec120858f0b22376416081c705e21f4e1fa85b316111aee59483e70b82) (ReplayFast.packedGroup 6 0x334c16c822c81673be429881b1035a018402280b2a313011c119c61d0465461e0f8842ea30b416404787d104e1459e27d84f502e542263998b8e9bb307c46ec4f9198860e22192c6b706493766205842e838306140e081e5026a06fc7c84b09837606041fb81e28dcb1a8417b43cf86ca376215bcfaf02aa20243bf81cc85230adc8b340b7816e4222124c51d0dc9091e2a785ab0e062c2428242278802089c18c83cf070a0d9c1b48249048e3e9436c86d10522181a113c401044d460e33a8292952b060454a511f881610aa53fc6e314fe1b72050c0a101950ade8c182b705560ab46e142b7a30636c415b911ea3070ae415d82af1b51459e8c191671afe0af488f51678566459a8c1ce831b120ac47495181864641d28bfc14d108d45f60c281f11e3145ee2db85a520c545e627a84f90dc512a628f84a91019166e079859b03ee161c2c584bd0a8607928bbc57b03c5078641081e0a2eb004c00883bf057e0a4c2fd8328a2e705541f18d5e937706e44dd50a189da3fea074c0e9037e07ba617c1fb185d30f6850836a8c9f053c423464583121bcc61e45778c9e19147b041e183c2077c28e8576a2bb1fdc795915ca2070d5c37145198f0e440c3fe8519096540fe0728f2b0fee3dfc1fa87310d1a40fa2cdc1f70b353eb62088fac9847152c6114c33823630ca236c55908d9089e10682268af3133c2bc507b8a9641ea682c54f1a09347e2638d1ea2e31bbc7915039a0721cc28b7c243031915d62a884d901ca15d28b6c6b70dc521a6268916b10d1444e0729113096115d622a8574a2d713447bf51698d3e415a8b3c2b51b05378e1dd838c9aa335440868de29ff313ec27c83269eff1fdc79580e50a4b07840ef85251ff1137e20a824d1efd03b626f80ec8c83192c3205165809a417a127c4150486022c138838505e20c8430e824e8c83190430350a389ee428a8b1c4cd16b142868508366a2c33bcc764829d1dbd217642e809698cb084c632515f8e662922126c24d05f14576072903fa07e149425945758f0e3cac3fe88210aea12ba8adc4d10b4a171c4108f2b0fee410a828c5a520a115de2bb85c6a2b32e5c8abc6fb081a1cc2821c47f01ca410a8aac0750229440e3c38f2b0ffa20848815153893e2032847c4e5211d454622c8826a29f0f8c0ea514d836e3fba780cf0103c5452e1ed84f2a09f14c48274505829e1412097c0bd025d45261f090cc8a2b144428a855f1ea1451e0288172a28b01c423551418576395a40ec2710c9a08d2227c629089d1e8e40e87a2a27313ec2cf412f825e04dc06f84c5095d0fbe18c83ee905f09741c7482781ea1a8441747ed8fda209a89bc455098e11a289ac2f305ee44ce0348250a263188430f850ca237012c0b751138ffe1e2c0ed5111881a10ba280c48d0a013f767ee83b6a1db018401550e389d611ea86fc1790302286a86eca9f151610f45494fd1976a3f445db50d193a2270c21e89c8a19b16b406381d2a18b02140678132928f06ec4a350c38eee424606081d287df10541f790e29eef10f47bb80f8a10307a406a50738b9a1a7427085870b1212ec2a0872a81f3131c07c471589d21c52606c50f181a14427f8c43b1fe141ae072847f20d6074a7bbcf770a01419621e85018a9a16a4280504781ca11fc823505f85820ec282ec6a109c212fa824c4e11ecd3fce35084be889b3d447f9844ca08f078480f9010891719dc245503189963c327ffc0711ffd404626584aea01b135423f9072906315744184fff8aca116426d847a9fe7188416a41178eb6045a62cc24318b13fc60a289a69fb715740f48ce49fa310f45df45d5848609c22e6c69d09c217542e685ce8843090c2104fc58b7611fc07284cb18b6076c28f880d0f053df623f88bc9eef1ff44034f4988fe1fdc3eb851f1e913d8e2f886030db93d4e0268ca28beb17a42fa4f478bde180436e4b1d8c0217f421c8b1c9e5b0e645b44f2388222ae274dc09121d93a5e02a90529bf31fbc4094dd980a208ca691c051194d3456110836e99d3446c1b44ce782820ca2672c55d10623ffc4d3447388e6217c2264ce38cda0a4a66dc20d04220b4a66bc22105b533562388f7c99a7188c1194ccf8a6214cc1c44ccd8d6a1c624d8c5eb0bf61b7231cc63907f60ff44d84ccb80c2024a664c40d1fe133062f585fb0db52bde6fc819b1a2927f657b8a11073e27f20c6c385071a06341944cbb82f240da65bd1251c0a0e0e1988e1c87030e0c1c085469967090c1784caf8d6e31c2653c6230469328e313823295ef0e841d18af6993f187c36d4c938d3a324a64ec6a101ea12fa64dc5bf08b20f3264cc4d508aa316a649c21d0b32121c325900c9923101c7834c8f99fe284a613c4dd184d322e2068428990b1f141db4c83880e10aa640c40d085531de203842881db11640764c7380ca025a638c6270db931a6288855f1fe531961068366849f0a34145824e98c314c4299899498b711fc07281db203e12ba62cc4151e29108634f842105f1315e7418c071d75314e1108270989f0a4c2f58234989b10dc27b8546819f033c068802a8357158c0b081aa98973a6c62582af052e3b32625cee505463af2624cdb509fe356a623c52b0a7206b2621c53120bd31062729030987f35946aa82af1ab530f6109820f071530e629b84f906520e2a5dec189177a)) (q (ReplayFast.packedGroup 6 0x37b4018819b00fe1d2c4658e4306a61d12465c139119535ee4e68e2f052a18a43e887459c8a0acc720474186be0d846f68e4d0e820d8472684ff06a61d147214d6d852a27347178e41056639146b68d738c3a1f426b6c9cd1c5e35b46858ded1ae63d447234d778c3a420a6b9c031052a2734717867b234e46940268e41056639148d48e4d0c16187411a832d06a6066c0ae8e429adb27347178b79852a09e24e6c2af054639024cac01901a526161b8832a8f9713fc01d87450f951ea62fd86e28a6714cc06280c712d914ce4bb80c113c909fe4d8868a82b714cc06080c5152100de8d6815b0f521f8401b804704fe0a6c685810d130e1dae06389c88a67271c063898484ff46b40ad87e10f5246ac311829504fe35ec1b0822f23621a2a13fd1ad02b61f843d48037008e33bc02a8d75052a46ac31187d11aa61af427f876b0a662744089827e8a67075c35e86230fa2015400990fb0a2616242c583f30a6214cc34585fb139a35c44ca8326939b0c2420183d88fc31f846b682971ad51f86156829b1c5d1ea63d482b1053639123d4cd73053235b201bc2952356188c1188ca7235a46a401b8f390ed735ec1a98d710c460a543e88d531aea00fc27f86110e8a20f43a0868b1af635d46a984ff0cce19ac3b589a70a2614bc35584bb1aee135426384d313991dae4e884d504ff1aac6bb4037a3560a5465386230fa246a4118815b053639346f6803709fa13fc829403782b60a6c1a98e432356188c14a87d11bda393401b86571ea2391c3088745107a12443558e4882b746b48d582951c8235bc1508e3102b63d4432b8f4082b70a541528e51054238c431187d11bde00dc34591b31cb6199c72c865d0be6395427f827f13a20304062883d0fc21dac0ad834916f1056e196835302b604e4727427f9cb6395430882a11c620a9472882950c461f446f784ff006e028c289855f0ac209fc65383531c9e1d1441e80c5018e1c0c4c2427f8c4609fc112865a84ff011c68681d707e6094c1d4827f0f521e741c7826b1c7946ce1b0822f236319544d851af8bf61a2a8d6c29501b146ae14a91a701b246928d4c3611731414e8298e46a34f469c15a82a91c81469e725829b1cad46966b78d79053a35b2420c0f71081468e7a08512990707fc64151a183fe10ba292c7f90f061492870d0e1184543ee02a90fa825f115423f812f1e19467e208842e83c7060437583fd03c546760a78502a1c320043fb80f8a0fb080479245058b56141281cc6a521c240e23adc0c30b361d6c83e519b808602548ccc01901a9465e2d5814f039d46562b381f90bad40c62d680c3206103a62b780e8a0c307f43ab4e6188be10f426a8d7720c239828afd15f1f7d3f0e17d8fc2a0d706dc06184cb20d5464e2cd877499070fac6415087882215bc8435191856a34ea7f5c1b71fd50f3e31383cea31b084c1078384a2fb178c11f40058c5e198c00251778de615bc384861922d9057e0c1815f1dfd457e621904f028a01c460c44278802109a894c101033943ce1988ee8a1d743ac56345798dd206041fb855701ca06ec0f1c57903c543c618590f0972b2e544b450eb95de1b0c57450e39ade0404686485b830e216a826d04d1c6142d61548e6ca09b39041508d6e9f33275c7cc89d09e07083c10882f49a531bcc31d485d8186347a2c2cf0303123bfc02286f30ad216f48508f250caa34a42c2885c9a8303e42a885a51a81301e82690cf180e3aca826ce7d1d260a7473850438a9e05e48bf8fe9868621424d0d079018226827dcc619137d3ede2d58fb89e331aa44ad4f15877e0ca277cc1f921d52ebe2ab84cf0fb23f0236ac6f307110f4e2008baf03123c5418c908507d63dec21586d521e618dc1e94e9b9a8a3c0c02281729c7f1bcc2008189071215bc7bd8619216907ae20884288167104c0f88185150202cc0f54d41a09a171a5dec5bb0ff61ffc3f7878b22ed2ebe3798d4092b71e9c387905690bf16bc42f8ce4902f10cc40b492588060a4a490c6ef0e61164627b84f90b2616542c847578ad2175a23ac4750ead02b606980ad03c9243600c8011012d237e72882551c7d1eae8af8a448eb3006400880928c273b5c74782551d4d0d463098351007a087a073c0a716de039c3ac87aa91970dd477c48c384ae087a002c23d000a09ea459d101225211ea457c59d03d91d5e30d865a89d313a47f441c18b4a135c7f640f381e613940e041ef8d421ab20dfc185036207bc09181bf03c91c560ff8f968b371fdc79581b72085138e271859a8d930b2c29d415d827213fc358815902ba1b220abc13902ad17e630c87050db9150e24384c2866f04fc0e441ab83f610ba067c657035607ec5d783370306061c0678e9a866f07ec7ca41ab835607ec2f880150eae02442b68f190a86438a0d5c1fb012206ac109820f1d363edc05e80df0e2a3c640d4917d177a05dc0a28169066e17e44709003072a22ca2fcc8cb200622ba19bc6030bfe08342fc85f10426249448688df118606dc0c085a703b6400c3c181450eee0cdc1ed81d28e2b07ec04881ab0e2a256c107821303522ef40b48921072a24220d5caff035522d645b88b507ee22a20d5c1fb012206ac8c680cf030e3e528c7c5ad17b5400e0db9003131546360fd8e9aa3170fb42184fb383f63eca77cc28704fa0d342f18314835b) (ReplayFast.packedGroup 6 0x5c421583eb06c6350c41f45cd8aea3d9c2d78f8709c22d3a239c0ff01b2065c2ba85670b9a354c6b185cb131a269c418862508e633b40838d5a8b9b15d42b3814d0b9a3d9c41886d709c22cf22e6c14f032e15d44c685cd16962d144d285d29683030c3bb8c1f1f3e465c1ed8145029a15d45ae8b410b5e1b5c634451f8b5a06dc2dc847f0996316c81b91130a3e1e0c38e880c8fff194c3ff4a01836e464c7cf47ff96a203fc3ff80d914da030c500444f8aea113c7fd4a018aea28040ff890f1ff623d46ba84e1087a2d5a500c575140213845afcf67131a3fea531c57514c313847fd47ffa01a1ffc3c587f90eee1fec072845502ba251c53081b7183e077c1ed909694c315d40ae85b913ba298c4878e3f14d62984278854b14df1bac0c087ee94cf15647b848fb840226a247bc1ff233d23d66bd9009035122b60618d4a9157156403a8f748f4f16ac7d3415d91ea23dc2ba88330ace18642de88ad1156194c0ae86550f4e3f4c5338a6514d22bd411784f9098e306200ec01d004603f478148f794de23d65a98b630aea05742ba883316b22d7c3298b51098e23ec31e86cf11ee23d43d348fb8aea159c32a8af5106618642de9179045e23f447d8c198c7e1bbc7b08f191cd244b43a1c74323012d7e5ac857510661af42d690bb0107152c21e84c708aa020a5a6c1b710892d1e014801702da3392029cf6710622e4c0298cd4965b06dc279873b03b928167878c1e931706dc06190790f061ddc4c58341183d06ce0d983d8932f21541c545758aea2d7a3b7c28f05e919e6201842e8c9f102421745758c9e1dbc84f8b631a0a342472485750ade18fc5a888fb11fa19e45a382510412061c0d881fb14da26a42d38a048cf31aa435586490ade18fc0c486f31ef61024125838908521adc1ab860722f20fcc38b83bf05ee2cb433c84b7230115d67248b51169a26a42ba8a6d0b4e28145a381890de6265a2bacb511c922d344d4842f07ea2bd45a88077098a3f7c55f8b530b4a20b441088251e561f64536824920ed0786072857522d607825a6c4c503f610c42178b53169a3efc8af8c4316ba05a460c4b4d89ca2d640fd842f11fa23ec2b781bf157e10c42a886a907ea0f6c0fd84c508062d3438681bb1a1606a403881231f820bd43f382731909392631f8b5115ea39244d481fb1e2a10c42178ea3204a40b4734502583f61024812502d86c208ba812c25105d2021409a4f1596a2134c5a94ea3886223ec47e856f1f7e3dec31f85410dda310c82786490c0e1f44104901522c639a2724cb5115ea15bc26c80771d463dec7248af51cd208241114ea395ea2d4403b84d901fe23ec47e86490e0a39241118e690412092c0c48409012e0e2421480130d6e0d5c78a8a6d0f72169c17b882d01be2d4c41587611e3d39a67518e8104b639a2751c25704c23a8a724c279001134263278653213d34163278655213d306620183f2940b07c44168a6d157e2814410476f8c9e2d7c503909f204a2d8c5a0876f217e2d1a3b7c5550de6194c31d8b5116ba168c6828d09157e30643b74d0980f242f2682c6f30c7626342058191223e3424724476f82f234140ce86bd0ede3dec795908516b62d327a6cf4d033940963278a07213e19541ce8af49fbf103c2174e498de6102c2f28e489a6b34d417b4f39881610a272dc1f5085d393e02290249c9b0fec8bf4e4783f610c2327cb5f0c9e391a60cc14f14d9193e27e8e5b131a193c60c8abe8c9f193c4d4909d1c9a2d1a327c4fd1cb6263450385a31c9e10c41fa841307b62afc3278a6c9cb742745a388fb11fa02cc55f8e4d135239660fd919e9c9b39340c083f7037642640ba4e4f885e06ac4c64e49931a10ba723d09d16ba23ec47e8b471c922afc0598e4f1c8e281a72ac5891f59393e5a08b4711f623f40598393140d39268cf8a6d16be2d1c0c085a716ba23ec47e8e491c9e18f40b48b610aa607ec4d48e5510423cac83b83f52181395684c85c69c9f2d745a38e490ac623ec47e8b411fbe0e545b04e499c92393684d8b4c9c932d7c5038a6d0b4e2d7482087830eee3e845a08e478c7a0e6c5b04e4583f64152721c6d702d9390600f8029032a313271ec1db104214742e34e3b83f64442717c6ef210d37b621e8d1e9af7014c22541fd83fa4282686d03d1f0e16bc4c64c1988263eb404e859d20592cfe3c49040939b009401481c921451d9626e90668e8b01e40a78c188b9b05342e647418b56193a314c5ad20d517360a78b3e889f13845ac415d8b9a1a742c4905682b316942e3407f898a1ab2018c9cd0e820a740188e3080ab186c819403182ba1d0414e8e550e8a1d0414e82950c5201547a087d1046a094c19683531bde393c09c826f04d6343471e819b0062232c02e874b0eca01fc0ac845f09fa113a6bbc05519a905763a0829d139a05747184d6d80260ca20aecd6d0e8a1d04154829d0cf6469414a861d0fa200d4306804d210646a419683531bde396c727819b02b935b63a0829d1ada2de46864d6d939a1d0414e8e309a170d8c1f947458e820a741538e508e831d144e68e2f1a16391c3068d6d08be1d0433d8295234e35dc8d247418e820d7c01f8dec9a17273471782951af609e46854d7b939a38bc14a8f411af609ac71d4d7b939a38bc02a82950c5208d41968f4104a635b422f805d1af6))) (q (q (ReplayFast.packedGroup 6 0x45e43b81fd1246254400b8029004a007c07e88cf022e0fec8b8892a822f03942688ddf22d6097c12d811683c302440fe8951002e00a4012801f07ea1024491887709a212b40c28653119e078448d44ad8122102443b81fd12460fd44a880170052009400f8bf912561c3448e84a1081e233a250c5a508fe13442db81bb01ca14948ad85171019024604881fb0c9e24a21bbd05b20ed02460fd842f086a02441bb8655094212244ac44a18942104448b44a188220e44479437786ee2bfc4a1437783fa30643b188c712a21544266840f0afa416c83c4091812206e446340918ec60fd40fe8c1906ee1c34626809100e213f40fd801700522d2c2508173128610c41b1915f129912862a484f103f6254477f8177095a128453b4c4d83f615bc82581b102ee12b42bec0170052009400f8c28895b2d2c0ba437786ee25ac27e8017005207ec0d48173137e0d8c218437792a21d8c048837722e225121bbc3f506ee05dc0c08bf9081e23921bbc4cd00e2152427881fb149640643f387f708620f6c1bb857d0e1612b43469057169d0dde3e2837707691d8e0fe895e89431bac22a85b720321d8c3f78867102612843914c199832257a53bc1fb035229dc04888d49833169c4634b59837606e445441fd929a2d640fe895116b207fc38a858b182e005c0148025003e035407e8c29115b231c44180e51159305e2078a8096b32cf44ac8b59002e00a4012801f185225445ac8567129a305c00b8029086a009400f8bff14ca306423388c907f207dc3298873012a22e421e8075081e34fa60ccbff169e16a4278847f0b6e06e40a78813100a308c5a24c1791162d8e0fc8fde96b325445ac894c96c311fc0dd85b70b5222f45ab878316b622125afc47f037616dc44e8871114e22f43c1894696b322945ae8029004a07641d481c908fe06ec2de84f716b22d3c58e85a116ae220a5acc179037607642b385bd0dde2d64720858922ae173c34684c52226220a5aec20121412d662b385bd0dde33247204b5782f23f125a9cf250402220a5a8c20110f92d3e386896a969725442668b458ca6250a48fc91f10ee1d1c48e4b41929a05662648158895f01d42574b3d886a005c01489a71c862e4a536c6f314d92c562b086f31899122636b87f8884f07fc00b80290912109c0b94abf87e2335a3fcc5630ff12af670f8333162929b62de8567189929ae137918894d307fc2184a658de6170c0c88c4c94c706dc87b9076949715447b74a078cbe183c33f8f3f2275280e50182ad05423ad2501cdab052e3672500c3e1212127a61f8815c93bb169c52348ab82f222aa4d4c0c70182272a344c12b01b109d6344827492e3047406c475d8eba046247dc2bf06a60efc62747fd85c610a23f9c10319dd12be22a843d08fe44dc7e384ae8e8f06e42ac843d0186053c41d45298b6e04be263845509e216a421e8747101614a43f987e70ffa04ba42ecd1d04ba399a424c30907a120fe20686fb0aee1cb23ffc6f706420e223fcc1690a251d6e265875a89331fc424c47718e9244ea213c3eb084d15d627085d682bb05742ba8b511a1a18960ff903c82bb15d40ae86250ee2065c5ac904913191dc6312857503fe281a312ca6d0ee22d4c2ba886308be281c312883f11ea03fc06187e981b235d23b8cb530aea29b40ae8b5910c613843b889a909c610bc21883f507b62afc3a08b5c8ee303fc06c84d51f9111a603a855702f23dd20aec45502ba155c3ff87f910ba133c03a84690fce1fa479587f70fe621243b88fdf149640c455e47718ee215d2097d13700e204ba42ec7f90aea29b44d4820110c62d4c5ae84c708aa053c60b47f98ff2281c41fc57503fe1d5c27689a8906313b483047f996a61fe40a288310ffe05742ab85750e2a07fc2d081a914da01c442e483181fe2d4c06c847f0ffe11540ae85570aea27742d680c32062347c3f880710fee40348088771020e438a3fcc5750ff220c4431883f03f227a241fc90f0ae920c65a987ff02ba155c41885750e2a16845368b5d0a0640048184831899e2d4c22a8c1714051fe63ff883116a640343fc87f31e2e40c46118a6a906315d42d784cf0ffe2d4c80687150ff240744ee47ff8aea10ec31288630b5e3d9c4d384c5028a2d4c10087150ee21ffc4ee8a0112e11ffe2ba862510c605743b882010876269c0a28f67098a155c51c89a88ee307e455f462596ba10f45a945d3829e16ac2ab8fc10fd23c5c7ab45cd8b5615647fb919c889f33ec8048dd082bb05745b0857503ee174c31285751ff61314431865316a629b45a889a916ba113c503915f01861732312c5750ba607cc50341f783ee42822e9c5d3032e26347ef45d38aea07e443145cd8d7a10f42a590708af706443798f6c82bb2d8455f815d16a5078e07281e282bb05742ba857b0b9a174c0fe89a88ba7263485089708b9b15ec2ba8197131a42844d4457b8aea23ec43144738dae014a0aec15d0b7215d43ff817908e617342d78f67098a174c0728f8714ca156422a904718b6403c38f857b0fdd174e2ba8f6709c229a22e6c4730ffe05e40cb8575131a29ac7fd8a630a9e131453480e509ce299403a8455087a40a2239c7ff032e15d423984c516bd11ce0ae87ff02f2147c06181b716821e0c3b88b5b20f2076c83b815d07ea05e40cb857508e6051453385cd131a) (ReplayFast.packedGroup 6 0x74449c8551127a21c62e28403035642e460c88bb113224142e3882110463cac3bb875a83a3194c49e81d112a11d8e20181ab2172225c4818fed1042208c795877711721d6e0a6914b1fd507463468d41168904be497892d01f3154407c87f703a102560488951004a007c441809501fa1d6c3468951025e15f23adc8e3126e25342d2840305ee42e4140891511fa231c1f1906a8ad720ac3b08114812b25a44a68719097222942028951110613442d28fed10421fdc04a892921720e4c48a41178cb2024a04ac5c312a2220c26885c5002e007c532841714f215ac06f84ef012a1954111811711322fec44b472787da10a2097c12f118d1c6604889368ba70fd483b4519880210ba233c1c31df104be2d381b709a2039428c915d1c790246048812f12d10e06100886286c7169c7d3412f825e257c1b18951118e0e0445285531682169c0dc882110463cac3bb8fa10e6624544b5846707b60fc40ae90cd1299119e64589292082238c0fa8f1a8703220c463836312a21ccc2d3855309a2171c4108f2b114a2334523871912d6238c48a815d08261cf21b1c8c707020d8c4a88e5908ce169c2a98aff0b921ccc472894512564104266905a8b9307ec327446786c606146024381825e257a1b1c12f12be0ea44a88883095a0e042338363213a22d2233c38109a2154c2d385c71042119c47183f7207e1bec49444678e6625aa1c0c4d10aa6231c2d385c710423dfc47143638e6623220fec413150104be00b8025025e07fc3ab84ed01aa253438a858b03fe2544012801f182e03f445688e2825f254400b8029025e080486c84ed10c605bc452894d12b2250c21a84c7087a38a40a788c6825f04bc4a885b70ec60d8c443888b1132225c43881b90b5a2ffc0fc847f114e218c386889d09e210f40fe43638ec6005c01280d5025e0ea44a8838108ce07e4454887511aa1d1c1b188da88cf005c00f8095086a00a4012886302de119c45c880310e610f403a8d1088cf119c4e88d31127d119e21a814f1bea354c21e80c310f50e0645d88d7127221f40fc8075099e218c2e98948825f16f404883a912a2076409782010ec60d8c1c08467139a1684452894d02f206ec2e488cf11711726856906b1105119e452870b08ce25340dd85b708fe172445e8783213a21da233c89108ce2d842e4c8bf13a224fc03a875a88cf22ec4a7824712910e0621283f504021d8c1d481d906c6289400b802902de00940e481bb0b7a180427b8437003e119c6458b1d0b4217241c08c3d172a1c9c7e687830eee3c5c47488b91176419440148e98a0a3e8448344678c02289400b802902de0ea41958c3d172a119c393c887113a26ec4474467802e00a4012801f0736119c48f891a86c7009401481c90b7a10d421c84f7086e007c2ae89a7172616bc5a38363163a10a420681950e4d233e64c8872825f233c00b802910c605bc81e81d912a210d4012801f025e03f404a8f5b10e621c443e887b13a210f446ec14f1be904be467903d10c6289400b802902de02441d489510c0217bc00f84ed026e1b6c04c842f08120cac137836d03c204bc47f48cf802e00a4431816f01220ea430085ef222a1b6c21883db05960fc4194842f03c20fd4458888f0e82241a448cb5f113121de82088910e3221da097c5b70dd206044a68959025e250a3cccec31d720aac73a4763886a005c21b801f0aca195c273876287670ecc3eb4763812611ea363c9a717fa2e4a0fed06d2061045e03a807311d9024608b809103fa25443cc8763119e05741f884310852103c36348cf89a2229446388cd8372169c79080c107c24432408c8a500ea250a3ccc1fd12be25440fe8091022e134448a88a51832291c4634719837632ea08bc11722e225aa292c4131cb5078655e83351c3d07464108158822f1c6429281e1022e07f44a88c19002e00a4012801f0f3207442078409119d074600b8029004a007c72d8b591152233c3798653085223541ed84cd1e42291c41188cd0eee18ec0e8814f11b51e6643b887510e610240c886530b8606e42148b1510f60f6c4e884cd029e1e644754719822e14940f088830e320c2c454471983fa254438685550dd60fe460c817b0b6e06e45a58fed1042208c43087230952202c2be81f50a7f103c635452583c207f443f88dd061707d47ef41e1822e07f460c8b5b1e5620844af8b4b1fd9045e4528091895a045c0f081fd012225444418c190a4a15f40c08b5912be13448908c5b129907860f5917103c20f6c1d48b5903fa306408b809112a214945a7830b0a7e2d0c2be904121e2245229fc6010bfa1c640128029039210d41f9848906c63bfc29f85b121450c2e30083a9169e14941ed802916b20dc419585b7084a23a41f8891506160ed466c87c910221e2423f904111ad23a61d480170bfa009414980d3235205742fbca031cfe39cc14d8d8483c33eac04885f7084a07822fbc9bf169e045c29283db16b207f460c83a9005218041b8832b0bee0fc448a830b076a3b9c3e483490efa1e240e89041115117de1d48025022e007c04880fd06e217f42fb82930caa0944178452587ee0fe447241e18ade005c00f86550ca6025c0d841178caa02442b783a9002e1804014801f03c212b408b81890de6194c7bd8389012e0ca41ae81ae822f17dc00f88e904a2045a256c1f11fbd)) (q (ReplayFast.packedGroup 6 0x323429c852b028a066c0d7823b1962118c65a8311020e31141768cbd107a281c65c483d85a21a22188c463196a04ac27a89d1087a25da10acca104c200f40038c8d184200e415682190f1e1ec410a8c01021a0bf210ac63719423084156820f042a13e427b826d15ea09d416b423b89ea013c2258cd508be020665a81130101017e16b815c807b0cb41a38cbf0c3245e2003c237000e00f4196833f06620c4443e8ca90776329201ec257007a001c02f8375194a13e41b884fb06560eec654878f0f62328415582fe80bf00f43c68287000e095c11d82390c5e017c65e82ef18891f8e0229166807b00f412b84f51079001e12b823709ea14dc29c838d0622001c3cd878f0fc620f630a860f196232e43e98c21227e0ab465047e3800e1e6c3c785370a7208dc1c68311007b230c0168033007a300462a83519176317a003c5370a7208dc1c68311195a0de412b84f5000e09f43c68351047e17644618041006632c48918c0086a313d4000805d1186300430a8313a24632c2188c32d06623fe46524007995a0de412b823b062232a4656837904ae178c1898ca5062a001c11c4313995a1f8c65e83790a6e14e411b838d04ae13e427d8213064e0d541ab8c55197e1a9c1a88cb90f2a1db411c84f500be01746228c01224622fc6588c21092a20f2188ccad06f214dc29c8237071a095c2cb859509f213ec1ed833f07aa0cac65283ab06220c4c003917c917f010c27b84fb015643b245dc4f509f606940b748b989ea13ec88d48b78532370a45ac29505660a746cd87d11ab122c645888b51b2e0a9c6d448b5857a0aa475948b19b623aec1528eda915b22b415682b5053639da456c8a91b120a5c6d048a9853a0abc6be48a7855a0ad4643489f9ea20f3c286489d868e43ca44cc66307760782401c54b1f1d198e3318c091c020d1c713466398120cfc1a18e08879308144018eea84f7198c1c78f5d04f50f1e1e483c6912f05040b74893989236b23f0c7e12099148e2d590428953148c25447e580821f92041c5a9010515f62ac857c9123153c8ce485f8aba217a43ec4fb10f9029e14e80a6911f222c47d488d823e4402282c54f0a09222e1a991748bf31acc2fc453d8b4e463a245c2cf0a7902ee05d848a910f2b3c04844df9e06137a442c5b71e9121fe2658c5a90fb14e461c487b8b5e3f6a43cc73b183d21de204820886ef169c1bb487583022cb2439c043205d21c606f82731ed5204614882db02b91f9630a87e50409200e3078ef4814f029c58947a9855e0ad46b547638cda3cca3a2c5eb0f511c666fe8d551c0a0ad40ae45cd9ad20cd46ae450f8c1e44ea213c37516d5073e1ed843082a715bc0f8904a817f16ac05f8153039d0fbe0c485631c8902561f580170c0217bc4d28319164e1b6c1b48c5907de08c2048c09501222e9484d8718828f08847934117828e1cfa048c6010bde025438080910dba42a438c4091822e10d45c98959086a2e4c463871912a20254048850f084e16dc278854d1286115449486e90302202c3f788010f0a3ebc83c8915190625aa287c943129a10d45c98017005205bc21a8959087a143c452820111b915f62678a3888f70304594409188f602444af450f914a220c4638959129a250c40884cb08aa10f42e6447b96c6238a233c50d06ca143a20cc50706cd04be21a8017005205b47a385128123024449b80950e66426c4b541178aca10d400b8437003e40f432b84e708f608040ff8092812b02542be84190e3204bc4b4895115e623240db84670ca6253c08b894508aa316c5ae888488cf05dc0c08a6d1255106638c812f12d2106423385af0c0217bc6a189a50dc5119e4b4871908321d8c233812f03fe16bc4a881172126005c014816f0c0217bc1f683eb046a1b8c19381e10caa223c45889051206241c3a288e68ec719e438c44af84024362233c65312d1045e2b38435002e10dc00f84c51ff608040ff8467022e11ea233c46716a2133c49c44678996131c43d441992d204bc4a8907d0e2a2cf420c89d1113a05e445f851f129110664b4812f0ace173c262871520fa254420c888710e6153c07288bb0ca612bc45c4419825e25a45a981b7025e25a438a85670b9e13144a8894d0b36030c3ba919711490a260db81de83ef0ff4375828920f102560fb8969012a194c0488951002e00a4012801f03f2465420c84c50ec621cc45b88bb1172200c23384b90a96037c25788868ec707e420c8017004a03543298091086a16944978879125a41bc49845a583f219e204ac095012224cc2028727012a07dc43f88c111f2030400b802501a6024449989690972227c20280290bde169485c890b02da08d40a68c3f0d4e359a2d2c8c115e6258444f8017005242e4485816d029a16920fbc96903ee04be4af8095812224dc04a81d1025d16963908d6083a3101472d412f8afa25440488969012a194c49e812f0ca6169449c81d1125916962a885a5125e056441088231e561fdc3bb8bfb01be1d8c44988b702f217f4012875b20ee24041fa842905ee0fc41494763835610241fa8919229a22da2d2c5510b4a05644108823104a1fdc3bb87d917f6037c3b1840303560bdc4439093050206dc1ed90cd11191d8e32a8a4b00f223c22d2c55110e107462d28762825f194c49e809112a21a3409781d111ae350446a41d18ca6) (ReplayFast.packedGroup 6 0x2dd41658313142605e42ac820b16d60fdc18a8b8906ee13345c0908f0d3a15043984315840210ba189ce59059707745ba8a730e262dc42c489af05961c545c482bf09b22084795904116d61bec846903f17010bb600980968597076420882cb059b080c21742cb83ba2dd450989af00ea05e42088913122a41cc5c084cf08aa03948078baf10862e320eec71316e229cc0dc870b0b1207742b284e90e2a2df42e789af142616b45ab84db170109f60fd81891f2907763898b7103ba0fdc84e8b6a83bb2e240f58a730b4e104448989150e1e16241ed81dd135e06ac5098741108e2e140a2855f0aee30320eec71316e206e42ca827d06fa410414481dd14262dac07281770ada1bec7f08b80857f169c416427d8f061ddc134cc1f16f908fe34c88528477158c606422b830a07cc0f3421b85a60866865815c842b0b54603815c84171bec55c4157967e1f2209cc56f1ef502063a1838c80d30ad466f40418586057201ec2bf02b9001e1ba8afa800313d40038c75000200f413c8a6b22460b2c166836106be0d4c6588c21197232fc62a8ca50c221f2a01ecc01000e31d4000806918aa066c2958539035e328413384f5007a3084020826b13f602041b08cbf09fe3a5c6584081984200040038c750fd63dcc1668cb1197212544fb406989ea13ec028835f02e50106646805d005e328408682670002066c03d874b008201a46528333119501a627c84fb0a6e14e41948de3064d010665082670002001c63a832d06a6232c652403d800e31d430e8c011942099c000804d05961b2411a87d104d60cb41a98c55191a32940cd88cb06ea1efc1d24001800e31d410685970b2a32a4034808100020d641eb803d059e08841158215043618dc1758590807b001c63a806900020d9465f8703007a010409c8ca902ba0f84552403d8082001c63a806900020d9465f808109ea055c3e98cb10c2210cc1ac8ca50d62082c196820d09f213dc38086510d8a09ac01e865d1096323465e862f0bcd055e6548ca119720acc0ae40418082000209cc00718ea01a40008359194a16542cb83d70a6e14e41358f2f191a0dd45cb400198aa001c63a808100d213d429c852b00020d6c65f813902ae32c427f823b059e08640d78a3c847731540038c7500d200041ad8cbf0272055c65884ff010232a4650820d0b2613e427b84f50a6a14e42958cb9056628f40ae81af188e07c40fd822b117e2ba44e88c4501ca2f843dc84c282af001c63a84f51d2d04e627a819b18020c4c62f8081033630040938197197e001c63a804d00d232a465084f509fe04e465c82b302ba08840498b2f00ca096c6464139800e31d4040819b18020b3c13c400198aa08ec000800718ea066c1378c00800308ec129826918aa329409c8069065a0bb46468375074a1efc3e0828704fa1d9c18a81570bc6000411f42ed8476001c1358c7484d308ec0038c7500d2088462a8ca9194a05741f0826906ea09ac6464269800e31d4034822104a60cb4654881f04fa1efc78e819b04f2300211dc5950b2e0f5c62a8ca9194214e42958215043621dc60081af04ce264a10dcca5194214dc29c8c8d0716096c8a14215994a14dc29c8cad07120dcc1d58b96835b053c50f4081800e31d40408ca1041a13e427b821905b206b404084f5224632c410a8c2100d232a40038c750b2e165429b8539047631540e58a5d09fe32fc1ad8ca507ae295c1d5821b195908ee0038c750102011c1a8421b90ee32341c58a548433001c13c8c74842b0204003826f18e902066508ca918420ac4034800718ea0204110815c810330846008ca1021a32a4158821505b232841338ca1000e31d410686a7010232f46468b3b105d020627c84f701010856650826715e906b612d8c8d010318dc13a406989f613e42ca859700d20f5c193840107a901a627c84fb0652020410a8c21194a32a40038c750a6e14e4197838b00d230040238269035908560038c750a6e14e4026838b04d608ca040c4f909f60ca46528ca9065e13e427d8329194a0204610800718ea0134119800718ea09ac2138c8c810313e427d8329194a32a40038c75017a02046008047035a09a46468375065e32a43f18c55039629c2040c4f909f60ca46528ca9065e01a60388ca9000e31d429c852b00d231540d781cb0336277a034c4f509f6451a020c00718ea01441a7403d8c6201a2003c007195232841558261007a1e3c3d8804080d313e427b861720fd010617f8ca0807b3284130800719520aac01e8219043601043078cb8808313d4020803919621f4c610400798be328410a8069024e46b40938007191a010c032826109ea0204136912315ea025c65882d108ee1f9465c848f196902060038c8d00ca010c093845f04da025a034c2151942098401e8c0100d200cc27a8295055e32e43e9883d196232d430a8463043e1e543a7831112e23112034cc010066098401e8007191a083c27b84fb04321e543b6874f04760c446228069015600ac0258c5505da066c04042ed89ee13ec1078069015600ac0258c550c6e20f465c860f111a0bb465885910886186427f8cbe8623016c083807c84773004019803d04c208643ca874f000e323427a845f0476315445c804b032e112c6588463196a20f465c8a07197a0bb42858c4484773004019803d04c208643ca874f000e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3040e6471389b223322bec0c107c6074a286c82b0ec2143205bc713016d11a620491a0883b05342be41c3899e11a205bc1c30b86107481380b71e0d227e2b38fd288cf119c44f48f981760f1a233cf5108cd0c8e3a183230dfd23ce0b38088913f43e444f8ca30a2923b60268232915b04d402181328837106c3508e5c8f33134c4ee44bb8aa20dda14fc799115a0a7c25d48ad915a3a4244ec8e911ce0abc44e48e986620cd488548e79b0239ec15a8e8a8bcf179c73748e583f6416246ed1072209179e19985e691b712c419883350f7d235e0958e3491ab003c00c80da919f049c21848c99a5a0a7c69248c39a5a066c70a48c19ab6066c67a484b8872212a45fced71b5a0a9475b48bb9a4e3b1c45cc82f1d3d22de67b8dc5105e3652458c7b905e522b63cc82991d0112ee76182971db10ae621b843909760242153cc0705720a9c14c82b31ced0a9e74182a71cd90ae660390cf0572315a40bc81702b91fde05787f6912f2494214488d85ca10a2445c7a902b9174e0bc8505100210a479585d2900716a4401487d8c621ab243cce631cca0a64733485390a63a7c14b8ea090a70aac14f8e9c909710dc25e80908f731a8404887b88b07008c2c148438f061ddc8cb483f95062a6c54b8a4f154606ec5ad870d0f062a3c2db8f7c907b134c1bb481fa18e207c6e3829b1d91207e15882991b490b9e09882e70d59205e4588817103e0a6c45b481f902e3b141588da0902f0acc15a829d1b351f96010801301b5179e2cc85e70edb1db46fe44bd89ca12f23f1c4eb1f610e2e43b838a8d93006c0078172831f03dc0c7433986721b22018c0310fca1f8c72b47f78086036a3f2c0311c951f8e14b8e388f531f8c3d48e39055a35e23f1ce31228235ba056c04310e602b2151c8ad05451f4e70983351c311f4615a8eb08f973af46d282b51d991f063e0829b0552385a3e0cd5b053a359234cc699111608d2274c3fb0e81050e0a181c8854713a415182bb21690a8e6bf82a31b2d1b263648e7e8f7f363414d8e788edb166414e8e048ecf1d9c3b68c1c87070abc89283828f2b0abc1988dba8edb1db4157833119b91db61988cc28ecf1d9c64482b518f51d9e19882bb19b91d2e319865a8e4b09841338cf08e231c441a283311c251c468938dfc8e1f008400980d282b3433478781588b2b16546d546c99dc20a8c75a46c580223a321f4c0af07d11b060d2804502d9179e13982970bcd1afe0c486d48d3317ac2f68fa3052519c60dd8fdd20810ce619c8e99052e3b2a19cc29d067119be31390828ca309ac3f546359f561b5230dc43d09a6300a2f3c3451c1a17061518e168b33383c70682af1bf5165e08981071aa116566e682af1b0916461f6815c85030a040ae457782f215541bb456d8dde0274396408983f602240d4456b90f241e22afc3f103d514de7d5836b06da192479a83f1048114ae0fd808f230a18741384511897612f434680df1e021c8a286c0c11f85142e0c0837689ef15ac47544e9915a3a0c75d82a11b6112ce0b8889706d102de29b80b6896312c476983311d0d12c61a383351cf5120e29b86711ed1115e7898c228897183401d8440884f0a7408380a715760c021ebc6d90a210f5651d86350a92153c51f43cd872a27ba1c3c20f04220bca11fc70f0e2208fa11dc00f2045082e0089012813b427404e41e78c323dea04ec1e70416279c04e839314f9082e20881e7118e2314105809d213a2a941ca8a7c84171c3c4908fb90cdd079e2ce81e703fa079c34f809d041616248ab87150626257c4ae8e2e8417104404e820b03ce1a7c4908aef04760d961ca8ad08653186c30c850c8477248457785530e262b640dc83df0e1e162437d81890712339c11d838715d1082e0f3869f013a455c20889210b4e1c4c2cc83290eea1ddc795882306ca171c26287310a8212ec10581590e261c2c5cf8157176d0d9628e855320ee2f141fb8bac8653248438787130b120ca41ef8bc5072a2e5a194c1b709e63edc0a2823b17da0e545d341e7879a079c194869f013a0f54490870f0e260e841ce8365166e1bec8b743d58b4e053438983f5081a0f54423839321b50f561c98ad0879b0274194869f079a0e4c8ab8baa879b1a7c8ab81e7013a0ca42e083cd0dde159c7208393124e256a1e6d15707420d961c98bac83cf0ca45ff809d0d3e079c20983648757307c5ed436592422fc48ab835187362eaa0f3c7130b4e079c3bb8fa1072645620f3c82307263c84262859d0b32104c8ab87310a8a15040f384bb03ea2e8c26889b686531a7c04e909d14360ca44f8841312420d3e1ca8a4486531c4c50f870b22ae286c0abc3f702ae3e0a189cbf1072a2eaa10ec5530a922fb2105cbe5072a2e8a0f6c6a517c107768c68926813b1c4c2ce870b0b822dc44888a73122a244c0dc841103ba2b1c5408bff14262e242d3820b135e027437d819103da037c189868d06522dd441f8b8d043a2e042688f211042208c3fb88850eee3c5c25984b108a6115c24183cd170a02fc28288910d7e1b0440b421d94e610440ee8ac7041602742ce8a8114262ffc5c489af032207b41948b750b320872194c0df00ea0afc41587611e3e2df2189d157013b16745408a1316d6027449082cb87362e3204ec7250139082e2ce81dd01e22b1a0eec41114e61c4c5b8859903ba) (ReplayFast.packedGroup 6 0x21ca163c2c70ec50d6e1ad8cae912316ac44848cb809e3352455c4fd1cc11fce12f88ca84ff187c13f46fd899e22aa16dcab721c6041c3f942d58b5e157416d82d5015e420237bc6fd0ded24161cd8bb0849b1ee412689228def150437b90168907051452844239eaa1b1a07bc4230d3e430407b84828b4b11f42c0416b8bde18042d2416389ae233207bc16b02c603da38bc437087224120d9c7170366181a49fc5ad17b124f60b48489009206a2496c09109ca0ae2491c7b91a69241e36b8fab120d247e03980751237195458d46938d263d0a48cc2171afd24461ce8b38920f05a424480491e69240e1cb8b3890b33d5442c48ff841e084417845458b561512457c5b70ee92106061907a8b6f16dc831459d8b3a0da23ddc1b703722b5a288c4e10a2110560c486f3082a0e223dbc3bd077e0e223b2c6ab10211d7627081ee8e873da459846f18de21bb413a47318c921122397c14f08ad1a9606184568d271d0c07d8efc8b4b1ee421c90af0121046626a80770231115e22b81cc883f1954599424b85ba09c20d8c41f07120e3418d824b108102160c38085036109263ec82488b3b3ed41b345458f76308a29bc6eb0b7241e40c08f2889731bcc0c489068943135c0618a9c89330a6c0e944838e621cbc2a288ae87ab132c24c43158086243406a422b85aa3d4c16c405f8546017a10ec8230eee294207cca0f141603e450641fd813a45a20f6c213002a009c106816f06d9079635280910d2506fe2c581e482e73e2c2c5822a829724c426a875c81d3095474840b7953e052c05b80e909722ba20a5c173016e03a45ec81bf02962bcc5d381ed13a242a45c2898b17dd07b60df8ba7036e07ec218842f07b60fb41fa815d1fde1cec866414b81d2052c0b941bf9c7e240a0b9c0b701d22fac0ff8678827f100c0d540f384422afc87e82d481d32efc0dc80b703da2f6410e81fd0f6e051407489d10186135c41b8551123d03a605b87b702a601142b7863f0b8a16c40f881850b863e5404280e902e614dc8b38027005204fc07981bf08ba151c32486ed090609d435641fd843a02dc0f681fd11fd0a860b28088843b02dc0f681f1182e162c7cb8bea83fb07f4209859d0e5e1a740488955016507b65df80b717b207b40ff903d0eae13b427089d1043a2ba45f78bcf17c2403480f8946843b23dc05b41ed87aa2f642d680b7054227440f6891b15d22fbc5f585bb07f6135c2508be1043a2e9c491818103ee1e2c1bb868d0a2e15442c08bcf08fa1d9210ec91111fd07b615089d107aa2f642d68beb22e2135c574821d22b6171c0f6882122ae3cac49142a1816e07ec18a891b15d22fac47f864f05422e9a2cdc4e519390a860ab82a117090c5672c80b681c307ec5a140b7953e28f405b80e10b4a166c0708403085202dc27086a10d5a185c18a89d117b2030c07084030b5a0f6c1f68ae90d1606dc14681d305ee1dd406f8f2b2009166e18a89d101c2100c5f0842917b20f6c3148ae88a7f0fb4849449d801e466218ac0e108060c5405b4499818616b423f859b0931073e26d85d6822f0f7c72640e197b202dc07081f9147a2efc81e8bcf01e2274426a8075022e13845f08bff123606e45f781f90b5a12743ba81cf183d03c67c2858b01e112762dc81f908fe24643eb87210a7d045e7e4919b1a2503865ec85ad016e17141ea895312ae28f45df8ae902f212743808b5d0e6e274443680c3125a2f848398bef16b60fec3c38a630ebe194c5e784d500ea045407180e1022d24b60bc847f16ae132c889870b12361a3482b449d82f216b45f6855b127a274424e8be120e62fbc5ad83fb0f06298c3bb8145029a307c49083a3170a0f6c0ae8147165d12765f6849d125a0e8c32b8b2e927b08047c984ed21b2161c2c485d7179e14bc49e8be120e62fbc373892e927b16ec23f8455098e31b47d68bef12361b9c6fc49338dde423248cc4cb11090f560db81b915a9074607a8f3b05ed02de54f8a3d07aa2f642d88beb1232101405b81d113a2030c26b81c110561d844998ba7072642e45c2493391fe105c32980df22aa2f3a48ccbeb07aa24cc0a58ae9174e246449e90b907ea15da499cbeb0aaa0f545ec84011206194c85c8ae908522f3c5c281b707da134c0a690e902b90f5654f8bbf147a2fac1ea8933127e2f644a28ba7072e1954597493d927a2f624a2c40b0ca61cf472d8bcf02ba274426988cc92672fac1ea8933127f2f645c2865313ba134c5e7493d89a6247a499cbd915d2194c5e784d31e4215dc41183f50eee1cf4498815c87ab2a7c5df83d517da28f41cd8ba687ab0f545ec8beb126623fc49cc09d199124ce47f81b9081a455c39e81ed02ba0f840ac493183724522496cbcf125a2f82497c1bb0e1a0fec288492d83862fb2495c14d14cd0d2e06f9004847f08fc1a548e588121b52074c95512b203a229bc1fb07e610c21dac09d1f590a8682087830f8e1ddc1fb81b90b4e10c45a183db02ba19c427981d3076a2484150829b028a0c244e88e3111ca0d8429b4923974e410457449218372280248fc653179d2476101843092371c345f7491987262e12488c409031215bc36a8f7b0852079c35b91029217027482b4907a2ee0e22482c4c30121240e18b88fe9203101c0d5414ba13623fa08bc14b022d23fe5f7873317d923f67b4854691f7)) (q (ReplayFast.packedGroup 6 0x1a6e36685e48b27164c027862b0eb2159c2a18445841a1a8404886970d3610a417282d9088a1abc3844759809e18ac2c9898714be0bec0ae84ef041a08ae35080910d2e1a6c214843105ca103c11582031f7e1abe3248f688c630b9410a462b8caa164e2a1804f0b2618ac2ef8201207a081a2efc5df009d18ae2c98543009e177c4c3842908620b9417781ff05b2013435481290eb203522efc69f1621164e2a1804f0d3e2c442188201130e10a417786a904de04a22b2c3cb12b1150e10a888d009d13be44682148087010c13844eb824e0712242cddd04aa376a216c2e5085911161068f311ea508ae798822a8867338414e8caa8797044c0868dc0862b337c14e8000840f18c430e865a82531e0469c810b1a05048e24a84931dae35dc76c404f840e194c32a804f0c3a1ab40948edb198e08346bb8ed7062a13b41e58da9092a1594696804702450f2e76d860d1dba013435d83cb0a750c5602781291db61ab46bb8ed70866013c10386ad0caa194c0268431085204ac277831501aa02ac785852f0a821c2420783cf090a080a103c129009e1ab46bb8ed7040e3b6c21884451b52125452d8a9107460e644f28a7503fe322c3158a8e888b10c40948edb009e1ab46bb8ed70c1a081c76e804d0d7614ec09583cb81aa3acc14a80ab1bc22dbc3d683cb0bbd081e027861d0d5a04a476d8edd0cbe094c32b826f04d63d446968ea11dae18bc3068431088a36a424a8a910e06081c76f44458256027a219cda9092a2a4a04fc04d0d76036406a8eb3052a027c13d4207806a10cc103835b1d9e0dd41a6879b0fba205422286af09fa1b6a119c9a7085107ce577873315e101f6017807c80c7018c04981a3086104a6027812904f229ac001826f008e187410686ad024604b45a1412388ee048c38b8097013610c40338063034e07fc27785430986164c42d8f690e9506fe0f981be82531ab440b84ed009e04a430e89c1041a24b416c84eb1ea2271c4ad8a931c8e279c2728429086207d44b8814500a20f3c1198231000627342d880b702de13ec47c883f0c36296416e8608939b17941428f68938f18741068b11082208fa12ecdbf1dda34dc7758de5056a09745544971938e066c4b849c79c46357c24a8e209383205c21484310caa08044d3c4111621264e171810693173abc75384ff1c15260674b84711ecd25c667b8d3b092a34da4acccf70222002240bc12905b210a41718987020f041c67b81031a050b6616c881691af464467b4107820e04346a7485d812e026c2b7885a825304a402786bb009e0134356812b023e1e8c1198b430a751e8e13582f48253013c026905f02521ae606a80ab05e91826133825b1a41099635c836a800b349c69e8d2105fe1ecc3d7879d1e9600120e3cf79105d04a6027804d20be035400c80ab02520bdc2048b24825309ac02740a79a4e34ec0538d02809f013c0e38811025220441e4804f838e39f402782651a59071e02788110c12071c130825b1ccd071e0e386ac8c13013c30482671a391826130804e838b217413182551a4104a60938e50809f1ab440881c5009e34b40218215015e04a2027c04f0d590f260218980876317846f2404f838a085440880af009e34f4021812982520352027c1c51022013c09581291a1d013e0e28215102202bc1d8829501aa00b4021804f1a3a34ec1e4865f0c1e18221d8c15d0762010c3cbcd1d055e34ea3c7c98b1d4d19f633e879a838b20440e286ac8f03044c0838de6850f047421841c5838a0a1c344879702ba0abc46b428780ba232c14a878f1cfa3b7401983c90f1a0a1c3c0478f852a1e8c3a4450f905e1e6c143878f0f5e143c4ac8dda8e933bc4749882f00661d241e447a3852a1e8c7478e950c1a197c417879b101e19fa3d1c29500661ce41e444df89be399a0e2c1c50f46235e46b80d88f470714344815d055e1e5e06c812b1cbd1a263448e5089bf3a841578eaa838b25c414a88cb042a02bc3d18993038a185410287970796137c2ef49939bca37844c5c7390409177e76d85df1db9260687e821492e30a5410a82df12c33a847338eab0e72143a3e7c2ff1bc11e8e73e8e8f1bb6041c01a895900b61ecc3a6807b0336380471a804b181507160198eeb1dae379430781c489bf08143c787b112b1071608387ce80cb185c108806504120b7c0218f37038a137a091c0610245071e032826d008604a40e3441b905e1e8c20d4959820e0c02091c123012d188631090328acb260452d8077151114a62a58528839f15940e741bf830a06fa3b6cadd087a2ba22e0c5c117bd1dae4e3843d138117065db83fb15c51456060876a86c30d841af85148b331db42cc82970b81255e2b481851f9d255614a83f2845b08bc42c822c8bdb17b48d7495399fe29123c8c3311b4d0bc63c8900480170bdc00582f0871706243799069097245dc1c542d7823e0b5a4a8c5090365253e0a786a492930fb485849478d862fda42bc857193525166968ed908c63b5a49fc22900ad22a669681011bc11a3e317823d0f461a3a43fc6a90e5521ee2d5893e8a8b053c2a2487388fa037c82e485fa18a04d20dfc1bf1f15082e727885e83d315742d781e901aa082c43d47f3836e21fa20dc62f0d2103ee07d841a8ec70ad445443e986661fca0b5c43702d50b1616283e888971254225411b8236) (ReplayFast.packedGroup 6 0x19e16f8717041e0b7411f404f893a2c9201fc00f132900b601f802d009e3aac7508d95056a2044129826f1a42043418387b1101e02c47d4849500ce3aa42388ea6809f03e401f8ea1005a094c1378e6709be10a402788cb0f1d03e601f8d211d563a84016825304e210c421480f9025604743568ddd084e0b9474f40f9805a013401f8eab1d42094c8b28e9f084e43fc6ee4067892a3d44753403f807e2044016826f00cd02c634185db0d09019e01f8811005a10a403382d904a60b8c07f81310d5235dc058822b04ba0b0418287b10ea603e468181c71bd103e601d8b010142125477840b19db636a46f08ed71dba048c30685e10cbe19f2033c02d0caa019a053c1070d5d019e01f82d90ffa00b401f8811085209bc053810700cd029e408842904de34b46d48de10202019e2088b0a807f00b432a803f119e00fc016826f0791013e0338214807f013c01682530c9a195c02a803f0d7610c421483f5043e03fc0fd812b023a07d435682e7060a1ecc3d7879d109e3d2c053805d047a08e42ec85e306f602c411080f907260e545178a2713de28fc0ccc551107903e629e81990d1a07ac35080f883332e1c1cd8a1081f3422407c8199158902c635d804d0c12057440e80db062a10cc19689ab22c21ee435a86d10b6202c210fc02d007e1aec026865700aa094c06c80d5052a02ac10f82ef0d520bd2177c2e70f0207ac58542e7986a25145e442c1909a0b02115c84d04550b0611588d7056a20bc778422b99ee20bc6e2421f9a5a0bfc3d78f4b21fe029a08fc62b1db100fe138802d805a00fc08f821f04f229ac2148b4305ca049c16c421f90220854093842c823f00b41e2803f0ca6026c214856f088a18c201fc3c5005a00fc02786ad023e04b4218411f898a194c04d8431085207c41fa840915662ccc5828b19030212ea019c047194500b601f811f005a1aa4754804f1a423a840898033133a10a42188e4713fe08ac17282d880673a8475584df0066399a08fc02d1d4200fc02786ad078a1c0408f8e4707d227fa08fc03f005a3a84690821f09be258204fcb2b099a15da016c03f078a00b404f8429086213bc08f8e470d52013c4ff82e704570fd40fa80ff0a76047414a82c1060e14f43d78f4b014e2acc0ccc19b108d047e04f804f1a5a10a41fa8e47086207d44ff819903362ccc5968ab2813f13bc04f86a90cc21824277822b0a75027e696899d08521aa476c810905de3782016c3c50e0200fc02786ad005a027c72389ff0a7a047c1f4c0ff098a10c421481f507ea0c143da881b156615dc39b411f809e3b6c6968edd00ba0fa4218811f033607d46d4884702462ab204fc02d007e027c10fc03f0852267410f899305b1087e026853b05821ae204fcd2d1dba3b6c02e83e91daa027c16c8da90c162672016c6ad102200b40958430805b00fc10f8811085200b4249850f18de123a287c2e30429123e6ed8de9055e143a016c811042a02bc69d802d01a9087e4088215015e1ab46968e7d043e123c0688688843f3b6c02e8edd07d23b5473e860f042a204487e804b043e0dbc3318af88cc315944ce411f823e1aec17a460b82020b8c6f044938d5a232c8d68748891f3b6c3078edd0d5a047c06d8de1052a1dc42f043e98cbe1c8434743c5807e0f12019c0331fe900b60168d1d0f2e183c39c8ef4878b10a459b8b330e66104459c421f8066004c0258e1503360d1410f878d0f260fa43e18ecf074a1adc1e28984834f1c1438381a684af095c73e41a79fb2217201fc03f034e11d675082671a41112e5be814d1461069e40b803f807e10a42188127025a0b64033c2e50d59018e3998bde807f205401f80671a42011c64b8c951d56182430e827914d60a5419680630e02194c04d809710ba241c00f87051ed2448c757865d0c1619fc41c884f13561b2c358898b06b23a92031c815007e3a8430e80671a42011c64b8c9500c610a421881a708ee11bc23c86ad1d52151c3948b0b02160bbc6ee41a78136069c3a54067807e099c750403f902a00fc12d8cc5198e205c023843114d6194c04d885d120e069438280b7224630da01fc815102e00fc12d8da91db6187413c8067052a21f476c84750cb6124c76b845f0c1a1f7c225403f902e205412d8edb0a760b047598661052a187402384310fba21f476c84750cb63b5c22f860d091e1a0441a88391e963d1441484411bc200fc66581a51c29019e6628cc7008e187423b809b012e3f9403381a31ca11f7602387dd01a9205e12d825f1a59205640a8ea104c2399a40ac25704b639f212cc1c504b239f203ec05d00f91f7623b890c8f5b19242b788fc8f372dbc6ed44eb89d634f23acc4d509ae2c5a2efc5431d120ccc700454386620d1470d44eb9a4e2dbc681444996162f2426c8bda840f1574233404f8a86013c3548f6709d6081c324865308921d62103c04f09d6150c76d84ef0d523d9c76c85df040e260476b848f1525177e32b826f1e9e34b476b84631515150e304804f0d2e1a8404885df0c923da43dc86530a8613ac34d8f4f0eb3437476b425984b234b2357c8a91b5118ae0848de08347069c0d185468c13083410882148b2704ac5a1404380860352275c5930c56297c02784eb111a0b6429d88ed168610a409382eb0c1113ae10a84eb08590b9e17382d889d7085440882e109d5))) (q (q (ReplayFast.packedGroup 6 0xfd484a40a38be2180c36d81ec81432bbc5d690ab1789025e004845106d901f650f83fb13e101ae53983a113cd019e076885680cb062c0c7406186aa0e2202dc3551e2101662d48dec80ab042c0888cea800b043c6a64001800a041c000404f8bd2015201ac623059e1a2a016c5310651000601686a70e2e1aac01a8617000a18dc000804f0cb6016458580610162019443b82f680b3019c20882f6809f00b435386ab006a001400090a5164a082402c80b1133a016c245804f007d016e01a8005005a4294592800f0c2e016c118807c80b700d4002820f005a1a9c38b8001214a2c94035800f00da18dc13a84f900b601f64cc821a80b700b434386a70e2e0b0c66982f70006103c3d6891c806b00141368001005a10a420886ab0caa02c4585400180fa212c01a8001000a083c01686370c2e016c84e8f61164a1cac00780190dea09d406d405b805a185c03e803500b6102417b866d05921a2a02dc00100b616cc01680050d5601f401a848b01fe2c941048059012d016e00290a50412001431b8001214a094402c802d0d5601f401a848b01fe016c04bc8d5009f0a54164804f06061ebc7a584eb04c602aa02dd0a5000a000401a807d01fe00b432986ab0c6e122c12888d500b2003c14a82c9089a013c06482fc80ab17cc3454035800a00b421486ab10ee04c2000c00504da00b435581350146016c03e80ff03ea07ec002826b005a1aac0ae84290fb60a7c32b86550c2e18dc05e80550d161f9446a85fb0cd612fc04b845d0b1a000421483f504a600140168243212610440ca832b0dfe2c4419180a109fa03a438180351dbe106487a4035860a1ecc7a2874d01d600d42318311088618546ed40eb9a4e0a5c68e40e98a7a29143dd81d30eea3cac7e68aeb15c2134c56d40979d1e025c76b40a3800a09b4051802c80b70014136802d00fa016c00240a38d5604c202dc29504a603fc214843105ba028c167812b0cae015406483010f9e013c02d8d2c81931ecc3d78f3d1e9602ac1028eed1bca2dbc76040ab9d2a1e6c73840a384d6086a030c06108ee029a050c57114390016002807d8d4e00b2030c06101d201f204bc2971d8101860308d4e800b07ac002407d9bc2041476c40619b52042c6e0405d803240d201cc4b701750016002802d00720b0c04b403980ba001401686ab01560a54164804900fa094c32a86570ffa032405180ff00720c0c3d98f3d0f3a01841028e671d2a17846ed40619d4e0ec477640399cfa01846f08ed70072081486a80a081472c2c05180e98222040c6f340a380c2112476c407d81d6391c0028211005a19b435582b90c2e0174055829505920124075807d0c7e181c7b480ff000a1ff421884290d3603240fa83f5016e03a44ff80a314bd01f607f80050b6601f4074c0e90c26124401d87fd02460c0c3d8875301421212075c05d005a02ac024800505920a5435587fd019203ac4ce8a5f01862c8a075c0e90c2612440918111139103266d48dc51b2a01f45808d4e815700b430b87510009025e33685dc80fb36a46ca82551b05017608f8097005a001432a86ab00ba0b2403e899d02621ff4002405d800a025c08f802d0d5619b402e80ab026202d444b405d800a00b432a899d00ba10a204bc271012d01f603e80c91db20f2c69c40c9821e044469640ab9e6e1f6c4dc811d05f1025e08f85b280fb36a41e58cf680bb19b43ed8925016a029a021c40f04050016021802d00ba0014535827904de011c311820d0d561a1c15c8743164244f202ec043000a1954016807d1c8e122c496820d01fe017437886ab026e07d40558cd300a218fc13a8295012e1a6c4ff8a5f016e053c7058e251a0e071c70a40ab8caa10a41fa80970c7627fc52f80b701471d04559405d8caa122c311815d0462014404b89ff00ba230a03ec02d0086001432a848b0d5608ac04b899c80f7195414140619dae124476c40058156018417a802d00860a1c5698004805f357c6df84ff1b8d0016355892d01fe025c2d98657005e017400283070f663d443ce874d116e01ec7568eed00fa118c777407b819222e202ec3050f661e7445b829b117500be04b82f501fe08347508eb31dba34b46d4805d014600bc1c7827b01d603bc3d082950e9e01f403d894503363d547a78fa51c29025e40b847480c3018410f802d008609bc355822b16150186016804305ea087c10686ab057216cc58581290d0e08ac0238a6b199601840018097086211bc3208c1509f2068c3598264845715946968da9021e3b6210fc02d00860b3c026902f05e904a6245862302ba08c417d80471a5a36a408786ab1db1010e094821b00862abc21840ab88220bca021c12904360bd40558042825304a410d828705e9000663f8cc5052e0002094c21b02520bd417980ab082216cc10f90e5133a2ccc01682950d56194c10a8ed904463aa40e38eee843f036410d421589b22c620e2c72113a904a610d811f0252049c46f8e348253086c08f802d0d560bd4619847908de22ca091c2571d4103a676c80e91d51047e12c81c51d41043623b8fe681f31acc638404f9dba3acc6f08ed9094e039a016c02d009e0bac214404f805a1ab407c826b009e043416c89990059043629d859311d9041e1748428809f00b44cc80f9005a09ac16c90a5009d03e60168999042902c6094811f1a59) (ReplayFast.packedGroup 6 0x6d67b380b682e71c846184137836e0bc209ac9210e7641e2083c3fd0e81040e32a8a5e81071af404140f1826a1f9c89b407d8ca601ae03e80f110622914035807d10620e0409b8171040213b42eb852f1f26161c08380b7095e03c40a78bd30206308c4008f2b17ca138c25e834b15dd04de03e8831020e01ac1c080b7095e03c41ed83eb07e205745228bd3021e06e45e2410781e22f7203ec0f100fa275a081c4c7087a13f44378e2881e3041c41880f100d6041c1c080b7095e2f7c5ea8a4902060e845c7410387b60fac1f88bc702ba06e408740f1820e20c40358107070202dc10084af07b603c40b986df02e2040c5098c8f043e28a40aa80bd09da10f409b90091c55040e035810701e20e0405b814f095e05cc0818171040213b47c98587036a166c1d08b80836b131c6fb4173870202dc278887b095e0f6c1f583f102ba031c0b98a1f145206e43868f93087a161c0c5859b1469062e26385b70fe23c320b9c0c7029e05cc21e810f184615fc0db81b9100e2b643fa84e3092e131c5dd4173829e13c45da81b90e1a091c0ea8add0eea138c2db8bca81e328c40788bb707d6062a078c381016e091c0788ae2820f01f44ec807d00d61b9c4e4810713a23d9c431890f09ce13840fc842512f2270c4e789910ab611fc22a817902e60e844d74173836e27242d685b907d60fc44de815d01b21c341fd80c7186237e2083c06b00fa27242d685b909e213f4083903d138606d47cc9065100a073c2b4857502e6273c4c8847f1eee06dc38e8812839f26bc1d08978836b13f481e90d1138615344e483db07d60fc44de815d0372031c08789790ad21d5c2ba84c5036a273a083c06b00fa07fc0838978821f10f40a788911e260752035caa500fa261c087883100d5043e552807d021e0fac4c38a53154e2a4c54381cf1062279a0e7c381153e12bc54586e7040205e42768f930bae161c294852f125e2a62087c07d01e2261a03ec3db00fa243c43181f9084a073c102810f03da0fb411cca4515de2fdc5ee8b8d178a16b472641ed9ece16bc2ae80ff01b2108c0ae815b03da03fc5228aef17ba2e3485b8629073a2eb45f28b3709b6082c2ea420989c22e0a102c1cf021e01f443181f91ece243c1ed8205041218a42708b81074228d2104cac7074227c2102ca3103170e845be410f81fe01f443183f101b216bc1b083eb039e10940fc855d1ece243c1ed815d018207b42e085ad098a139c270810f040a18a40c583fb17cd08162d68ae715b22bc410281b90e1a1c8444241ed8bee16548988750839f2a9403e81cf121e01aa0e7c07d10c610940fc85af07d60fc41b08a9301fe03645298aa7150e05741fd80c50b2a17dc38182c71b9d01f603e8aa5039e2f740ff856907b605cc57786290aea2f920e7c07d154a02dc43d83db039e02dc43d8a4517ba2e340a7854f01860734352877917a620141c985050a062eb421d81ed21d607e42058d47205507b60a786a517a618a406d8fff17c9073e27883db07d60fc45228bf717ba02c45e2815d126207e438681b90e8e1dd45e985b7039e2f920dfd03d09c22b7c3148bcc80fb07b41ed81bf00fa02dc10481ff0ad2175c11c8173881e05ca11cc0c3098a153481e84e1047218a415b8b80847343ac3b6907115cd06fe03e80b703da082411c83f102ba03fc06c81ff0ad2175c1ed84e1037e2f9c3148af0847301f40f680b7041218940ff88f507e2057407f80d907d6030c05b85690bae1c542d084e1047106fe0ff85690bae05cc0df895705c60d7c35582a2847313c46ba843d1fa22f2c38681b9115e24c2104c1ff0ad2175c262854d0e2a162c5ef820916fa3ebc270880117ae305c09a8ae2841307fc2b485d70e2a162c1f58bb7037240f42708bc917ae305c571846903c62e7a0f6c07d03fe15a42eb80b7152607b453986c3207a13845458083153107b654981ff0ad2175c26280b70a9a0fc40ae80c5207a138486e8a99036b1c0c838407d836a082406180b707b601f40f6821f816e0adc50941ed8186087a03ec07d0472292203ec3f102ba08241f580b709e206d4061887b07b608e450f870d037201f481e8a29087a07b451a84e1115501f650f81b90e1a16e40fc90cd13e201f43ba86291e561f5c51a8873051108e610481b5018602dc10fc3db029e07343bc88050e061412104caa7016e06d4035854d0b7203fc1f583f113ce2a1c06c815d0e1a03140e3903d09ce07e42128a5316b60fec0dd87831b9622f478b87030a01071e54590dd00ea135402c844f09c22a620dacbdf15262f641ed81b5036e44245188b7d09d20fac5db41b595260f6c5188ae303f2071c0da8d4907362e7a102c0c30eea1fc40e68ff1206107b62db87f12061071e05b87031089068e2dd81810dd23ca4820418f8e062d320c5cbb5178a070c5dd4135a2ba1c847bf412988461752091cf7b1a521af45a680b6823f03042c84111945228d44f88a1f02ba133c2bc892114361dd437d903e821f292450f8a29146a05744f8807d0372133c0608f7f1f39036e0db817901b5041e05b83db03f2276408383eb1f320e845a68ac6820f264427489bc82070e845ba40ef8e1a0eda075c99115d22b745718ae70a9a031402c40e98a9e053c0ce40db8a9e1e9c0a78f4c8193022c42f40b1978a29142748aee8157037c0db828903b6)) (q (ReplayFast.packedGroup 6 0x1c406181ff111102ae051805917fe2bba04bc0a300d6007405b805300b20f6c0558b4d03d21af4419809717a502ae00e80b700b22ffc02990730156159c0618fbd0ca6234c04188d88157028c035801d016e0fac02c8bff00a60f6c3dd8097021e2b6a051c06b003a02dc1f5805300b20f6c3808097014623dc5ff9073015639547c940ab8b5a0a540888978814716b40a780a303d204dc1d1839b01be2c642108b9c81472ffc839814f01463e4c27682010b12175c298872b0d1a2b9c8708adc814713f40cb87010145025e04b903c803b01645ff9073012215742d783810d3e3eb47918329003a1be2029c05920e6024403583db17fe2b8c4a580c317ba23dc0298a310156218c36c8425047d030e02c90730122227a029c05917fe2b8c03583db11ee28c402980ab90f602dc0a7813707460e6c06f8b2308422e7a051c9f113222b74577807501d501ae035919f00b101f6062898680e301c402c406b84020164839809100d6076434f807d003a256a03ec05900fa41cc03581ff154a2a644c38a8b0386279a04bc0591fc641cc04881ff084a028c325823e80fb3e1c2c48fad00b101c63778f251ff6162443f406b94a62ffc02cc06b00fa4284038805900fa025c0558bdf10c602dc06181b713b221045c740c396c6016457840ab80d601f4850805913b201c403e8863016e025c055843d08be030c08c40ab87e20fac04b807100fa218c43d80b700b22d8c57289cb02a22ee45aa8a33124211a43ba908b1741025e02c8097095e2f5204bc05913b201f4078807100b201ac7fd8b6307b606fa03ec07100b22d8c03583db040201f404b89d903fe2f7c07280c3036e18a408380ab146e412405b4107818616b40db81d30ef21dcc3148179129e299c05b814d04123d9a072c1ff13e62b241ce86551569025e03e845f084a08040ff807100b22d8c03583db07d60fc423980d9131a02dc39889a901ca10f422b8dc9029e25ec4f98a210c5206dc1fb809681cb01f410081ff00e201645198151139501f60ff805900d601f43298a2b16ee0e7448d407d840207fc038805916c601ac1ed8473016e194c56f8a2b138a247c06d4071954e01661ed80e5020e01ac0388863016e04a403e81e9036e048c02c8567214225e44d7838b02aa26dc611880110121f143bf8fcb229e16444de407d80d601c402c807d2142270a094c06b039e01c607281c7036e062c10081ff0246041c2d6805907b625e44d7855902f239348bf81e9029a268c4de83fd016e0e7403883ed136e04a44ce41c78402071a0c5c20100b201f44e1412381ca016408383eb07e201ac23980b709e207540db807d0246078c21e8b5d14c2062a0f4c1b70a89062e2d689cf137a057428a870d0315078e5ae89c283ab01ac09181cfa142071e5b180591321048e0358473016e01f439883f107d6041c02c80e516c6159c1ed81ff0402109406c898d018e071c0db90cd0eea3cac83c8123087a043c6e483fb12e5048e4ba81231365071e4c7872f12dd041e02c806b16ba2722055d07b1425016607f80e500fa01ac1ed81c7018602ac083886314c202dc21e894f00b206dc314856b20f604645b38585141d01661ed80e5038e02ac035810710c602dc4a7843d0a96298406180ff00fa2d8c352814502aa04644f58ac1035201c402c411990c601ac1f887310fd1041e05580e5038e030c07f807d00d60f6c0ff81cf036e18a42b58c1f0ef61d7c0838097016e3d9c2d78473041607a42708655040e27e43928118812f307c3bc880509aa030c07f85670d4a41ec40181450d7a3dec32a8a091432026c4fa84e100ee025a0e7c1ff16c627c4083c42503fe02ac07281c7018603fc03e806b07b601d44a780b71ece11cc10581e919f21c843548cfc8157071c072807d16c601ac1ed80ab10c6298408381e3036e18a42b58a230b0a2e6a083c0b70186159c0a781cd0ef2201428286bd1ef619540e78629020e2e6a055c1c701ca01f45b1806b0ace0f6c0ff81d503da27b40db86290ad6307c5118a150eea13847bd86f303ce3cac7b385cf0dc6161c35b80ab1fe507b603585670c7e10940ff81c701ca01f41ed81e3036e18a42b58c1f0eea1de47958805200a2d6c06f81ed016e3d9c59e84e117662e6c49d8f7b03ce1b3449141ed8a0a036c35e80731ef6195457e41e380fa2d8c56e41d583fe03940e380c300fa2d8c035856707b60fac23980b71452053c0e68779100a141435e8f7b0caa073c08384e91721073e56583971555071e07280f100d6071c43180b702a2152c0e781b714c22f5c51881e30b0a2e7a0e7cb6315c5071e0ff8a3100d603c40e380b71ece138423980e516c62f5c571841d16f9071e0ff80e5146205465b183db00ea036c57140f180fa2f22072c06b01ca2d744c340e581e201ac0a88863016e3fec262807d16c6039453084f10b722a2c4f38a531532152c2c28455201a29f453787fa81cb29844f28a89149a2a342c2854b01ca115453a86eb03020ff40f18bbd0afe402a078c1cf00d62d8c03e81511ff6131443180b70a9e29840e38a8b21ba2a6403a80f0839f2d8c52941c79512293437e8a8c82a301f45498a8b09aa2d8c52981cf03fe071c53986fd153213847b3886f016e43740b881511c51071e0358a8b0ab22a4c07f83f108e603640ae80b7018a071a0e7c1ff13cd) (ReplayFast.packedGroup 6 0x57455385a70616276449087771046027c055cbf70aa641445ef409f80b2015c553830b13b2169c1f58bc707e205744908777104620b4047c65317a9015e04f8059003a0fac1f8815d011e015c5888c0f020606dc2d3801d07b60fec3998b0b026a24845d6877508123cac3e2916b051203bc09d8be480af027c04783f102ba015c1f583db018a241c09480b7084a02ac543898714a629f41fd81bb030205d426b8a928157168c06181b7015626f44d08b96815718fc38683fb015607dc338868d04e60bcc17b8655226502ae0db80aa81872b644c881b909422b8a047c05700b200740188b1100ae027c01881fb07e205741f58c0f036e1ccc2178bc50812065c5d6403183f60fc40ae83eb0ade0314091863f010a01b404782510122022c1088030813f12b402b40618352011c08d405780b200740308b1100c20fac081805707e2030c030809f02ba06e40b1873315de065e77d87830eee24c45ee41638e662eb204fc3f102ba0fac02c801d0616027c081c7331789027e3998b0b119a13642688bd31e122f92030c0c300ae018404cca7d072e040a030c3f102ba0fac02b83db02c6026456c8b97036e3bec03087828133058c2d380c307e2057402b86550ca6065c1fc8099072e2acc09a899c81330fc4329865507d6068c2128099013d068e3298107013f0e5c559809f1631065e5688b9d21be0fec0c7c199173d058e06183eb00ae0c2c0b18b97072e1954587416387e2057432a865302c6062c46683970429062e1cb899c82c726dc3898b9c81870fc40ae83eb00ae287c50d89e70372030c4f88efb0f061ddc4988a3081870fac50f83f113ce169c3998a4502ba0c2c4bc89210eee208c4168653145101863bb90cd176d015e02b8059003a0fac6088059003a2c441f580c300c215541f8815d081200741ed81b9059a041c3998bdd02b22f92061c3eb00b200746088059003a0184588801d07e20c2c0ae805907b6169c0dc851503a61ddc4118733161607045ee40618e66291202bc3db07d6194c69480b700ae01845438ad9143e2ed40f48bb680c30fac20483f1003a193c02b8203020e024469480b7231a194c386806101862a2c54c8a53099a06ec1fd817902e901861f5840907e2007432780570406041c69480b70a9205741ed89f113ce28d40dd81591461015e6948409231a0fc432986f3061606442bd816b11ca018404d81b106a61cc406c805682bf06b4543406d9882166c41380f50d42023c79d806d05e903c62a580f082a30fe41fd8acc811715bc15081fb0356057c042812310ee1924045413b81be09cc372408b8056022c3a186970edd0266272882701ea3104456845b013103c60c086eb09e216e40788864818b03143274129852a048c32a865304f224347c6811b852a1f8467187a880630a5413c87e10062046c58f41238ade413c1d681a8823306241af83531f2101ae0fd8c2f00d64162056c185015a406c0d44111870a0e341aa8c42821f133452587ed1fd9030e69480b70de6102421783db0372030c1b18fab0c6a1dd43bc80610c920c2418d8353063a1f1440283b90f72224413982f708760474045812100ad041e35081d10b3503de187813a81e3060427881bb0a9611543f78df90f0a12ac58440eb9f662f52072c93117bd0316212813906ae1afa061c6bd0dae2a1405b40b380f22ed202cd17100b1028670b8ee309fe3b92041c425006101661f8815d00b2020c4b28969014202cc57740a1810642745d68aa507d62f140dc83db20821e0c3bb90cd17b9020e02c83eb01062a1c0508e59130d028646288c70166294c84e8a7d07ee007455090411e56208446388c500e202dc2d18869105a2a646498a8a810701641f580a1213a39642d383db0106030c4de8937126a2e5c56c80c1030206dc0e987750eee3cac4119037105a2eec6498bb48187020c2a985a70186264449087771046171c26b8ae281870f6c0dc85a700e202dc05590410f061ddc8668921139102ae4db84a1173d028602c83eb003a25744af80b315da028472c89d2814300744af895d178642745d590410f061ddc49085ab005a02da041c413230d01c67d680970b122c9a02cc05913ce2a9484e839b14f9012613880490a25016602c83eb00e22914041852513e1020e50f801d148210440dc85530b4e16d4452909d1f5a025c0418a1b21be1c2c05b8a3507ee410427883770f06454c0d1407180b20fac1ed8071110e169c292909d012e02dc0a780a1031e028e1cd8ad080e300740388bf0812f1a7c20883870059020e07a9038805b3eb42088ab9047e1624016406b86aa333a02cc3f102ba01ac522806b00b216b41f5801d148225e450f855309ae4114498406b80b20fac00e806b13ae2fc40b18bc480d701642d683eb003a0f6c2ad806b13a6220c4de8881037224c40ac8777139e208c7f684d31926270a035c0c707d60f6c03884d7038223344118937126a1ddc60f81cd036e053c0358ad880e3007484e835080b30fc40ae8a31139201641f58bb71296253446684d117ae13646498bc880d703dc05b405997b6007602c801d0769014e0db8fb70e760a2200ec9e900b20ed402c907300a6007405b809700d6159c03880c31f7a194c0ff88950106226a035c06b0156025c051805300b241cc1ed8a4510622f9431489d68157025c02c8bff0156)))) (q (q (q (ReplayFast.packedGroup 6 0x5143ec91451e69082626284cd0d5a1a544e74163a2e2058a0ddca29033228c20c7c18f1739058e2e28075040a02dc0f481630b8a152409a83f500ae437c83b83770f0608241058a490caa06ea105c1b90a9213c42d385b50e1a00ec29b880d08a6127c4138a348413286c01d8bb082c7080c0b14205816e08143298075158e081e56e81e315c506a61e780330351081601880751322391c4f881e900ea2b440f6c655072e2aca0f4c0312149032e1f1815c814b286c7d08b6a80770fec38681b90a9213c42d385b5029e2d6c0bc85770f061e1487387771e2e20343b99197112202940ce803b08c6032c3aa8f450a0a1844220414183f6062474d8d45028223920e8c15503a1078e0aa861a83ab281482841c182d21b5c2448f5102350466109820d023106c62d384d90a1a20b203ac4ad00e903ee5a180fa82c700c45a1800102ba05261f089bc823f1714608407583620ed403a40fb82ba015e0b580568103058c5d84075810203ec03a814d0292101408f83930e4e05740e88777104607045cf411f810203ec03a830b01870e4c4db408181f601d40a681490616020408f912f0186208c3bb81d102ba0fb479c40c38b4e3fb415f84d10186071e3998be4823f03ec0a684050ca615ec393815d03a21ddc411839d057e2c62040c5c5161602042e28b0b0ca6270c05b861b139101d60a480fb061606c44d781bd00ea04565b583970caa2be203ac5a7082e194c06f8b7500ea1364416882b0ec23ce408f8114810313d42b08080829303ec18581b103aa078c0e381490399078e2e28b0b072626dc2bd839d1339075620780fb061606c44d78b710372075479088230eee10a41ed826883ab13642688b751e122e020e6c393073a195458241c7874205342aa8bc503723ff45ee4149829a169c0e68653016e071c0a48bb4838f277426c839d0caa2c620e1c65316e903ee0d883b5038606c43d580fb09ea15840408a1b142619541c889fe83231c846c54081880a170c0c886f30ca644bc04040fb861625e40d88a130386101405b815501f6071c0e8c3e311f503ee3bb882301f623aa0e3c72702b903ee26284d101f628d20e1c1c303620ed20e1ca1f0386071c524830b039f0f7c0dc897914363f2c3e4877d183e28c20e3c1c703621eac0e6c191081613d42e185610de61b54329838d0d2617920e3ca1f038602dc18581b902aa15244bc8ffd1461070e0d88a12837f0f8c00041bda1122e320a4c4d900ea20b460988250fb21dcc23640f7829203da061c0c317a906ee4818bb08363103c09a41ad89fa254a04fc2b5013d068e0188ce8832f00c446840f7837a03da0c2c5af040d05ce19f854282d700c44aa416593023d420acc0311a29052e0188c8a828f00c413f413b803a10c209ac031085104a6376869a824700c41b5411b80620dba08cc03106d104460188366820f00c41f941038c0a05aa079c03118c903ae47f824c81cb23fc49140c5806203ca056c031028d02ae018859c813f22d43b1408b806230f2036c031044d01ae429887880cb43243df40618c8e17d202cc03104520dbc02582d280af0f8400040498ab21e9c3ba87790ee62014278814f1122202c230819c8063007402c803117ea0fac1f88bc302ba2a8402b89d300c201240f88aed00da00740188061009207c4576842507e22a840ae83eb178606e402c8bf507b603145f886e700b61dd404f405b87f61c3479587c510c2077c07788710e45012600e8031148201245d58397166619541cd8bf08093015c00e80610406109401883f1154205744e980c107d62f0c0dc805917ea1c340248f0917c62f6c06c853d1262132c3ba85b702e62212024c065016e015c00e8061040606440188a41084a0fc44e98aa102ba0fac5e18bd100ea2f6c0a582fb16663db4788824300b614c41ab83530091019602b801d006229044e98aa100ca2f443298bf10746195c599406587b600744a78bda80c3007401883f100ae274c02c8bf507d62f0c550815d12be25740358a4100c22bb4032806d975614f409a4065806200741f58bc300b22fd44ae895f07e2057402b806b1482018457683fb13a610240c481111ca6090c17d8b3280c3103c0c28065067a0594056806080d7007401883f1154205741f58bc300b22fd47ef80ab15d9015e00e803115420fac5e183f102ba01645fa830b15da015c0fd80ab1481015e018801d07d62f0c02c8bf507e20c2c57683fb154206e4386815d0b72257c4ae83db01ca290404587e317e22f44373855700d62eac036818120f219c45f187830f0a11543bb80570fdd01ae00e803101ca29041f58bc300b22fd41858aed07f6102472981191c6e01ac1308b3281cb00c400e83eb178601645fa83f106162bb4550815d01572d6c3c18777013f24c45ed40578ae61264631403180b2015c1f583f1178e057455385a7006227644908777104620b45ea8653015500c602c8057013e2bc455383eb178e0fc41ed803117ee154c0728a4903f617245d8806d03020fdc5f38b2d06ee051426680ea81cb016402b803117ee154c55383eb178e06e41f8815d07b60394327890481cb10940838be702b22f7a018c05900ae027c5788aa70b4e0fc40ae83eb178e00c4524865501ca2ce4329877517aa3cac03c810f06fa2f9c1fa810681873c245f3409f80ae01641f583f1178e) (ReplayFast.packedGroup 6 0x5542a480c103a220dc3ba84d91e562e7483c8bd48193018c05b803b001a152403a84030e4e05740e8877710464144571406380760cb41da80b7001a00ec03181550a92047c0dc89bb1ffa1b0c5ee4063816e152401d8155001a018c0db8ffd065a04540648bb702aa169c52887750eee3cac4118653208220b45ce411580c606dc05b803b02aa0cb400680ff0a9201d42d385c5040605c43278def21be443c801810b106d018e05b803b02aa00342a4807515b206e47fe8ae280a7100425c403b801a01d42d380530076018c56381b7022a2dac84d8403171e41e484987270f060f6c861815c822b0c5c71f81bc80c742a401dc053001a02dc03a803b16e22b1c0dc83b5037a2e3c1fd865316ea13640ba81770302018c5b540c98312018e8bb88e4807702dc006803b00a600c421483f5082207a42a480c9010206041bb84d700c62f7206dc1c717cd032605b800d006210a41fa8869082206dc2a484f10b4e036c32980c881b7152441684d9104a05d489087d903023eec5cf40c98ade06dc2d38bd5173a250c4a08bcb0a6e114c8908649098a40543a140b389b20dda058cbd30e662f5201dc053001a02dc03a85a700762b640dc855f11c2238c56c80310a9213c42da81f315e215bc38686490ca619543a18add15661a1c34b8285105a136403b82d91042209405e87d70fb213dc23e846b1496037c22984c315cd014e00680ff016e152403a85a70b8a080c05880c900a6284c0598f2101b60f6c4dc40c9816206dc00680b70a92032408a814f1ffa2df206dc14f01b6042409b41158192284a07dc15d00ae2dc2064c0310162171403a800d01fe080c05b842b07ea2d0c0db815d0182015c50f88431be502ce412877310461ddc4108f2b036e053c0bc90052252465a058c075158e014e00680498062171403a80ff123900ee03a85c502ba015c56c400d809200ec00685c521362c2a024c049001a2bcc01d8053016e15244d7815513b202cc71f80b1136d02ce4ec85c500ea080c4bc852301530ff432789b6813b38fc044c2030c9d012601d8075132100ee00680b7013a00ec0448049015207ec28c909b036e15244a380810f9a06041ed90ef10a102a605b800d013a00ec0448049036e02cc18b840701522eb41d08a1a81672fdc1d087aa809305542a4871b00921eac0fd8519010202c61fe818110a20d0c59640498a460fd4856871b0e6606dc29185c50e3e05e42da8049073a2f4c32b85b2811300ec006807503e6240404e8075007600340f9831701120e4c1e6403b816e02740aa800d15e602c401d80b3176206041c98a491c8e06ac1ed83f5165902ce05880b7013a1c0401d873510d61f540068af300a60ea41b8814114920ffc291403b816206dc05b809d001a014c2a480b3027e05542a490df007603241fe8fe881930f6c50d83430ba500ee86f84f3165a1de43bb83fd0ee62014411803b11d502ce05b815508020504379817108520f6c1f687cd02ba1af432a8fab0f6e1fac1a385991c061a9c3908e06816302dc04e80750ca6081a054c0b7215a15243e6839303590276006909b013a014c5c7409d801a014c05b809d027e284a04ec71b037a01d456385b5022a05e40db84010ca62dd421483db0e821c7c024408980ea2b42029d0a9001900ee2a48a1b0ca6053c4488b9d08c60672006c03b076a00ec0068053137a00c40a58e47178a287c1cd8b968077003408f8089001a00ec4de80b70b6a2dc40aa8bc7013a287c723814103560f6c5cb83f510e902760db81790a460ff438f8b97214a194c1ed804917690226006811f00a702dc006803b137a00c42a48e47026a0fd450f815f02f237cc3c286550ee62c3c32980b3033900ee03a8ad8801b027401d8089016e0ed40dc854909e201d42d385c50b6a06f4585815507be26ec7db91090002251c3ba87790eee1dfc4b38963020e1c341fd80b10f8a20144118581019e0f441db8b2d00a6140c475848d17a60c3433280a902fe128c21f800c813b00ec04480750192027466480fb06ca2b1a07dc07515dd00ee01881eb007602242e28b0b0b8a07ec07d403b82c6022405b81e30075081610180fa83c700c40f5403b8b8a015c3d5803b17ee00c438185d282c700c4044807502c6078c723899083c701d40a58aef014627c20b1c089019301d40f94089a2e208240b18205037202dc105808907be3edc3ba8f2b0ca641045ce81e3173d02262a484f10b8a015c4d7891302ba391c0d583db07ea02243868b6b030207dc29b837708a612944138b80811307ec48b8b6d03022cb41bb8145098a022477f81830191082e05b85490272050435e89bb135d08260b18205016e08242b683f5013a3324485869d041605541ef90df1659082e1fa8a13170215dc26681c2841302dc10281630b8a082400083df07c2284c01d8b8e841306e42a485a707b6041c14a820902aa3edc3ba87790eee195440288230a0623ac10589111491082e0dc84f10b4e16d4386803b0fae12345184209942613a45c74163840a02dc0b191710062391c0dc854909e2169c2e285b5041218e402b89b702ba41040c0873d13b21e0c1bb870d0a6e20342628453093e11f45f489ce841315bc31f80311c8e06e42a485a70b8a194c37981890c8a04e435e86cf00ae220c0ae8b3104ea1cf44e183f5041223ac8908c13104a)) (q (ReplayFast.packedGroup 6 0x1d4047840b0e7a2904076c39d1711023e07d80e70112080c03a8a41011e103c39e408f81da2eaa044c0fb01ce03c44a4808f03d2012404684250111023e07d80f11292052c07381e900922fd45f886e703e22bb404781b9161601fc046842500b7016c3ba83aa81e3052c07381f101f614fc0248bc312ba2eac4af8bf515da1c3482085b902a21bac0fb81810f061e143e38fcb17120554380856f120e1cdc05b86490ca621ac27885ab0e862f4440c865d01e2152c348862d0fdd055629f80fb00922eac1cc8bf08297157c1da40fb81f6007485280e701f607fc08c41158c7e2cf4094827481f703ec073811500620fb42128a73022e0224091c39d13cd04664f3839714f9045e539839114f90456852842901ce010c07d8429130e039c0f8840314a62a845438a7d20823cac4108653151615448288a9281f7039c0798b11003a07fc85289e707460e5c53d40f7803a07aa079c1eb00620ed2077c3ed18ed02262b781890d7e04e4329808881db0e4c5c440e78276039c21883ed01a1039e09d864f01ce10c401883ed00922eac1c88b8881cf29f45a1839114e5036e2b781a90e1229ac82740d19666012452f40cf873e3cb2065c049011902960c282d4812f41e43c5878303ee16e427885ab0a9a14dc2c08453095211f42888a34812b008c00a80d519b5023e8698bc0811b000403fcbc307be2e22038cf89204101b6033816901e6158c18c89a5012a3f5408883d700da0902033c1690ac61b5c0e086590236048c1ac91a2809301d4024806315de238c470803b0e6600b4578404980c600ec024806700fe0234399807117620e545c7407f80ce01fc0dc8939011e154c3998b8f17be0f7c04b81d513b1025e033893900fe169c047873317be154c02480630076045413e87770162208c7ac408f80ce24e403f81b900c617145ee8b8d17ee0f7c1fd808f1616307c3ba87771e56208c83b851d20a1023e0318067171a2f74024807f0076169c13e81fb17a63e6c2a884d3028a08742e34067809201fc031803b0b8a00c40f480571c8e057439e83f500ce154c399807101022f7c06589d880cf01242e2807f00ae057439e83f50062391c0f4803b02d203cc0dc80630b4e16d44b48bdd175a275c820818109ae1e2c0cc837722422f4c28b851b0fe62f9464984dd08b22fdc497870d0b49012603f806300920ed403a81bd0f560f7c1d08238809301fc03a85c5040a019c0f490df0092154c0188063007610a41fa819906ee13240478887012d023e058915101b5019e02487330076252c4a6802d17bd012603f806317ba29142aa817900ce2eb41fb819906ee01245e984c913ae45445f2406780c629145ee803100fe01d42e280670406275c64084d717ee0fec2bb406780c629140bc855517ba25944b4807f007617140a58bf707f6015c0cc837702ba02c426284c90c962f9437b8066811b01fc0dc806317ba2eb45c683f7208206041ef81990f062f4c3bb8931183e057406789d680ff018c5e28935126e00ec399802d178d019e64d80ed00ce064c7d2808d088e034449f40638076018c31e81fc80c701d40318ad9178e2edc03f8b9703020ff40cc8653176901fe03a806315b22edc01d85610b4e01fc5b88f7b0ca619545da855109a6171c41088231e561ddc3ad8a1f0312193c0fd80f7011321547a1809d035d01fe694803a80c700ec2e2808901f601fc4838063014a2f7c5d883f70302066404740a5852a0fec38680a507be055c3298b9f0e1a0fec0dc85a7031e2e7428e85210a4e05fc26985c71042208c79587c510c245ec3bb81df01de1c8c60f80e6814b2df45b581810332070a03fc0fb011201fc0528b8f14920e4c5d840a5a1be169c1fd816320ee06643c187770f8e02947e581c280ff03ec04490df007601d42e286d70c76015c08c81290a8205740d1861d0ca62d0c39e820307ea209c0dd87b9012215dc378807e81f7022401d807515a203ec4838ac70caa0e4455940fb80ea2b440f689f0811300ec2b085c51a5204a4031815f011203ec5c783df0002194c0aa40fb8b8a00ec694806302be02242b0812907f61c3432986550c9e07ec0ba8177022e0f7c07d8000822f135c2d38b7515f206644168077022d05de0fd803b1a52169c2e289c3135e154426983df0b8e000441084250f8a212435f41758b4e27245918bc90aa21364416807706ee045e124882481130a5401d8d290ca6022408b8bdf171e29243cc8bd4822f169c1fd816302ea05e408b819916e905d62d381630e1a0fec0dc8a13037628a41ef851d0a42149c0bf84d30b8e208479587c510c245ec0ef80ef01ce1c8a0b1cb7d022e28c20afc03b025234a42b080750b8a2b8c563865307be2b7400084d313ba27c40aac64f03f603ee21280fb1ada1afa0a0c2d705e902ce0bc892a811303fc0598089039a073c52440898b8a01d407f80888167284c5c78b750aaa05e41fd80b2823f0ccc71940fb83121bcc7bd86550c9e109435f818d10aa31cc0d74063820e018c07d411583f638ec7cd8483171d03de0c488e48197135c28540c982fa03da04ec01b05d9018e06580008077018c20180b70a9200ec0aa800d00ea0cb404e80c9036e3ff4856910917b903268758c1303e61344648869d15cd0276031803b001a03fc05b80750b8a2bcc0648403013a1c9c0ae8653036e) (ReplayFast.packedGroup 6 0xc9c48a818107fa35c41f18333165902665308090812f07c4048893303fe021c04885bf14f2025c21a848912be00ec46340978bde000c2fe868b02ba005c11a8097084a231c23d8595125225ac00b8029004a007c1fe8c28812f0a440ae407f8122138403f8090810f005c01280d480ff1a8415c407985920f92031caf300c501b629683e680a7014c02483170b8a01e403f806d010e2c2a036c053009200ec001807900da0c5c03f81bd00ea07cc0db85a702ba03042be8777104620b404b86570161025e07f81bd0ac6000c0ae85c5045a025c2d9407f80a6012420080790076000c03685630ca6195432781fb215a000c01d822d0b4e01d40ae807f10461ddc04c8991036e14540e940998b4e01d406081d3036e2b740d88ab280ff169c0ae807f018220b458c8b75012f085c17d80d91afd01fe4e185510b8e134c4e4407980a60124200918d062e169c03a803b0006057421483db006201fc04a86530c9204a431f807913e228a42a880970eee208c2e384d31461025e0db85a7011302240e940798092169c03a8079012e0e7455940798ca6169c001815d15f224545ba8607036201e44d7810f1702121c2cd40978802053409b839d01be23c407540958b8a06f43d5839d0b6501fe2e2805300ea0124200842900620f6c18b85a70076000c21782030caa07cc0de87ab029a04dc1d080df12d2021403f8cb280a717140298095085200c449c80e8812b014c2e2840d01d1014e20485c5012a279c214818914be2314001815d0062041c49c8a730ffe2a9c58882170ade014c0f3822d0c9e07ec4c382fb0f723a143908e7e812b297c1ce813514e50226063844b09e5021e0fd8518810b0fbc2008c611e22175409783210c9a190c09080e480ff46346308f1105160c7c1ad808710b2093a021c35b21ea0a8a001c043026a102403f8003012a010c04280311c8e29045d58397083d02160218031214a01fc04a800300862fc45d580e10736290203fc043026a01fc201804880ff010c01890a50086000c04480311c8e02644f3404380fe02545c480430caa021403f809500062fc41d085c91481021603f809500862eac32a807f012a0e545f8407f808614fc024814b154e1ccc32a8aa4808702540518b89014602545998043014602541ce8a408087010c04b800303fa028c04a8e4703f615bc06d864f0c7e021459982510ca602cc048807f16fe24245b48b8b16e62b0c0568b7a80ff000c0fd80950146193c5d5853f012a01fa056c1810dd602b2059c4e50d4203d435682d1026502b63248003098e14a473480b70d521aac0948607050a0502051c53f0092028c055ca5f024629ca051c0030a7e01240fd864f022e297a021c0950112010c4fe8bf0812f0c2c00140438112025400181fb085e462c204804301a10226044809502962c4204ac003011f080409d407f8722034203bc20d1ec60782039c1b7207637ca02dc17306820cbc6ff4059931200ec4ea4043819e2e1c1c88ba8800702fc02d8031214a000c02d804303f22d0a021c53f0086000c03b807300b60884018873d011e02dc056805906ba1af403f89d715de2d24522407f8b5600c42a680ab10023cac03f85d3014501fe50f89f12082286a021c05b00fe000e00181e900b5000e02d804300ee01cc02d822100062d0c39e81f107ea14fc0248bc312ba257c5f88bab15da060482087830f0a3c5c3de809509ea158c0b48159032e1b4400981830c6609d406240958dd2088405b85ab0a9a02ac184837f046e314c0d280ac80ef02fc03b40439686010c39e407780b600c48528aa514fa01dc046c39b13cd01de052807680ff07fc5a1407780b600c4119405b817e016c03b807f011a016c04a8a1305962daa04ac095003a10c40fc8ad1072a2bba04ac01d21be025421483f5012e053453183a117b9025e1a78a1a812b030c4bc408d80e6195402d801d214a032203fc0a500b701cc04a80e300b6039c03f8aa11712274c5e18bf51482023432c8bd1012e15ec576409796b63c14059408d80fe2e2402d8a4107422fc203fc0730caa038c02480e71621016e071809500e6062407380ef1542274c046805b0de604e42b7809680b72a8403f8dd915da2f0c0dc8bf517e21b9c204805a81df0124074c6551621039e49c809481c7252404ac0bf0a7e0254588804901c62e2204ac0730caa0252071c3130092032204ac0c9012a0c4c5c440c994fa2a941ca8a72811f3d9c110801d011d016611084b300b2011412540bf8caa01ca052c01d14d1025e04b84250d7e0e3442a826d1fa9025e0c490690f4a09b44cb409581de0122039c073012a01de00e90a480e701cc0738a5f133a2c1404a801d03fe07e421489ff15660fd40bd839b166e01dc59180b7029e298a04ac07314be2ccc044c53f009101de329801d012a045405240738112007485280e7011207e400e80fb08520fd403b8097016e01cc1cb8ad080e705e46f983970f0a26dc3b9807301d1025e044801d0aba16bc7b38f8708ce023e35582d480ef022400e84290a7e039c0fc814b07ea07fc2e280fb143e286c4f889791146228452481b9208206042dd870d0dd61e0c3c287870f161ddc3af808f016e13c42d58097019202fc2c08a450e6e194c4368a311452120403b8f1f01c61cfa047cf6709c228c428f8a34811303ec07380890406))) (q (q (ReplayFast.packedGroup 6 0xcc463341099b020cd46c641058216041467a410182120402002cd5102260012059c25b0165024633687688113007404480311711022602d909b00a600c45b58031171e05ec0bb8179036e169c00180310122038c1ed90790f061ddc0444091806229cc0488031135e05ec0bb81b70b4e0604001803107b603040e987750eee3cac411907903b640dc15f80df1706309c5bb409180a602420bdc03100ea29ca0bcc03114e505de0188ac68203165c6a881011b5d05d63e58ee5055236d20b9c3e1178505b673a8d8705363a02014c295005102fe14a80be82bb0a542f640cf852a033a033c29500cd000e001815c809f0a540274169852a3e3201fc295007d058e14a824082bf0a5480d4159852a108a0abc295200d055614a858282a30a5446a414d852a1b1a0a5c2951ae5051e14a866e828b0a543874141852a338a09fc2950fd504d614a91a882670a54816412f852a051a095c2951e65048e14a8f5482430a54117411f852a420a08bc2951249045614a9182821f0a545cc4107852a329a081c2951a4503b614a853a818b0a540eb40a1852a2ff204cc2951ebd025614a8f40810f0a5479d4083852a3d92040c295046901fe14a823080ef0a5414940578752015a016c00302ba144c016406380c6369c14c8d9880c70ac41528eb080c30184017c02f05620a64679406180c60ac4152806080c7230414c819b1ab101860cd8e0c805f33d41528d24805b02dc006c00d005a0ac41598dd31bae13fc6b2402d81420af4449400d986e00bc15a8e231dd613fc779400b801a000c0ae808300060574006801d00620a8c3f2806100c62354062842f023a195401680530015018e001815d1272101c19d83390ba239bc1b98b6a80c3000c0ae800d05461f94031803100c20cec2e883331cdd0186001815d001a0a8c3f2806300620ccc1a48e6f189644ac029802d00a6007432a80611621003603181450062038c00183bd077e03b404387e511aa426c040802d00fe00340f08077085e396c0958195012a21f435687050c92194c38386a122f241d2006c3bd00c603b4043909b010200b4018801501fe29cc0de842f001a04a431f810680ff0ef4071806301da021c00187f7077e00c40ae807f0132284c0a2803101c62bdc0cd81031a66098406c40998062038c001815d055e2dac5098099033634aa04cc373033634ba043c3bf077a00c4001815d010e01fc04c82bb055e2dac2ca83731b4d0266001815d0062021c04b809906e6024204cc0991b9902460188b6a810f239c19980871b123a641b98090810f021c5b540ed8062014c49c80810059036657c89ff029a297a06bc6cd0da60392055c7ab1481021611d911c80c7038c018909b0102018c055406593ce0e7452f406387b60074018800302ba038c076909b010200b404281f501ae194c00a853d007604a431f810700c62b1c27987771046019426280d880cb3c842e385511415018e1df83c1077a00c4001815d00ca018a083c12b01b31ab4324867301d5035e0718094810b038c001815d0062035c07640818caa00c400e80e31622031404280530f560e4c0404085805a1954030c031003a038c0628a41000605740718031029a03b41df806507820ef400e802d085e040c06c871900c20e841c9806302e202145d44103824e04ac13882e10d5903b61518f5f0b3100b6016808f166500b6018808f01c6290404780ec802f005c01640e5802e039207dc017036503c600b823e81df005c1e940eb802e181a015c0170055039e5ef808f0e662f6a071c1fb0006057409f816b086103861de83bb0bcd036e14c8d1881b30a8c1df803681af0ef421740d580061a2a064c0c9068a047a064cdf1066237aa059c26104ce345a014c02700520d241a38ef7019202cc6fe40d386620d1c6de40c391ba1c4419883330185033e32882f281933bdc1938e1100260d1c6538dfa818b06f45c440c39bf602ce14d8d54813f02cc0618333013e3832061c7d11b3102ce3e0829d05520ccc6d34071802e0054203856d136201c2056c0b3066602b205fc0310d31028e051834906663ba2059ced11b760a6c75f40b1866636ea056c7c11c1d028e71683351c3902661568ee0812f239c76882ad1b75024653880c716c9021e1b98e7f056a1652031c017002a000c0ae80630ece239c19988e90e3205c409486d312a101fe1df806480ef31f41998c5080cb0194162807700fe0aec3c8407f86623b4203bc2ad0f2901961c1871080c731e44538c1a80b7000c0834037913a12c2014c8db11b9009e03290d71d0d009602d85de804708441068cdb043100564898037005200940018027002a008c107821300c6034c295816d0caa01da031c20d041e000c0ae8603042217c410988dd06620dd419a86550dba39aa01bc029072223ba014c02503ba000c4938401020d0096001815d0bfe084410685f10d160a9a00fc017042242ca00bc07f0006180401b85ef0122005c21c85fd0052181421b8025003e25a45d2908f03ca035c3458c910b1e021a01bc4370122209c0018017004a034c0ae8063012217f42f786a102060ae42708203006e249409a868b046a222a043c00302ba005c2f782d9054600c411a4063812e0264001815d012e021c04885bf14f2005c3008029004a007c463895f110624a401d807500c6030449e8c2912d6) (ReplayFast.packedGroup 6 0x1fe457790df06ed010600180350056003c01380070cae3d440398655016e010402a809c813f003c01a802b0006009c00380230d56195c0da865502ca01cc04ecbdd087a2f4a039c8bf0532367a027c0731b45003e01a804b000e009c00082010d56008c0018657036a19545bc816504561dac6df40078c2e000c01387690cba01fc008800f018a013c0b1802b009600d40038da31b2e33cc13381e904a20bcc17a8d8f081e100c20d809d01a1001e01a804b0056009c001861700fe058c02780c500621da432e80130022003c0ae8277000601cc17982f5081e1024201832b00f2001c6d48cf70002106c04ec2010199001e017806304be0ebc00340799b220a646ca40739b660a646e24027806a012c01586170006086c00e80310112109400a804f0ed217dc0788667004e03d432a8079010a1aac329809b00e6014c89a409b8e4a2462042c003006a00ac025821b084a013c0fa8653010a049417b408581c6000c2fb821b006200741ed8131014e037c89a8a5f13fe0364029853d026e2ac203cc035009600ac30b821b00061da401380f50caa199c0188015084a03c403c80e3025a194c04280b880f300d4025802b0c2e086c0018769004e03d432a80310cce005421280f10bee022400e86ab0ca6026c04e81a5018644ac0298073042e35fc6c582fb038901ce4cd8b23166a1d6403940278c2e000c02580350056086c3b486670062005421280f10bee05740b58089003a009c069802906920d1c3818053063e35fc6aa8d8b0d821c943908bf30caa2cd2039c7211ba9017602e85151525012e2188179000500d60018035235a049c05f8430806b000c02586bb009a122c0ab80350cce1e8a035c0e717b9012e00191ad01c6055405f8151017a023c027815d009603242188655085200040fa83f5013e4294128806b04be27fc52f819b0a7a01cc559404b8cda01e4075804b0c3e024a064c003235a02fc0f5808f0852100c001800116220f84608409f813e0aac06d8d1a817f00c43518003011205ac8d680e3013202fc1df82c703c102fe00191ad02ba05ac044803101c6026435180bf113210bc08e804f0c2e039205fc00302ba05ac8d6803101c602643518089016a26c430f86690ca6188453f858b017e0f6421280c8817f000c0ae91ad0c3e05ac02783bb085e047407240b9806217dc0538b2314be03640638d591ab60a5c6aa40a78112007410b8391073a05b44f380a700a6285c2698a14814f28b452180c70321024e08d86630031024608a859e801314e429a84fb001101f6311805100fd017628a807c8047008c09d404182ba327a011c201000646b40ff8701003a10a4011867b21261024020821b16f21aac0b28f67036a017435e80a10dc20244049887b014e287c0308b0c814f13c410d83e10372074c1158d9b185a36fc6e08db7150a1dd44bb848d0765024e8d6821b16f2024c4be89e100c208aa049c39b073225b44f289db0936195c4f14091a35a086c5bc853312fe0184542822b073625f202ec01d235a0156381881e80831c04011802b8122000a011c1f90402000c8d6801d05b2010405d8811085207fc2de81650c3a053405b82e52126104435685cb004602b405c9119001a1b6c6668f8080470074408814d05b2008c2de828f0cea3304006911700a20cdc89c802a8033040c05f80cb0006041407f808903fe46b40538811043600643b280548033043c00880190cda01740494055817e022408280ff000646b4053821b05c60152053c10501fe032c00191ad017e07e40ff808902b205c40848107001e0044023810f014e03f4270822b00c2284a053c0bf0112041406581090006041c008810f008e19ec0ff815902e203fc8d681f9000a029c2708061141e27ac50683d513bd043e33680ac821307fc001815902e202dc09180ff235a0b640068627021e0b8c0088047000a02b42e585fb14fd017616e80ad04e2195c02e4105935e023c065c08914e6424c0654103811210c2080c0ed000502fe0448428807b02fc01e40f5825e000a05ac12b000502b608b8002813f232468d406f85b2040c865400980de00aa002c0050012027c0828d0080ab0014111810500aa3402020c4e10d420104056400582020012020c0f50082000c07c866d0d42185c05a40f9803a46b414840b589c21da435640b181221ab2020c0b50d42138405886ad02820102058c61d05020a343b4875c815b130425f852f214d027e02a85970011010e0bd8017808600c40a38133026a02841ad86df136204bc0088089003a083405681171e22005c04f80b1072a2c1a058c0b111e6056a058c089003a05fa04fc0b11ac9010e02181330caa04cc1358135002200c44d8888f026601dc1de8f1101f204240be81470112028404f818101c6056c6ab83331b25027e0448395013d05f609a80110062022411b8043111e05f438083950bf226c403b8117070a027e00e833b160d010e33d8031028e02240508627013e1adc0bd804282fb04cc32a817d046e04d4008888f02d60ef41c280310bf204240c0c089003a1cb40bfc177015505f611b81350022223c0b583bd070a00c42fc8109028e0074071872d02f6056c583837506f236e20bdc655026501562cb805482f319e40b540918c2e02420bbc393160d04261e1811481a7034c0844113879e00cc0d7410b98ba)) (q (ReplayFast.packedGroup 6 0xc0248172802b002c408400f85b2002e0038003001600540078024802b052c005400f803e002e001805b0016003c017400b8016005401880988017001c04480e1085e005400e800b03ea46b200ac029001f00ec00380370086005c007801b00620054044805b077e0ef41e08047009e05c427a81290a121b4c31f80fa806f00f402d4017802e0ef402d401780b6005c01e400b8016080a00bc05b0086002c018800f00b6006c21786550bf2010c1df80af011200740af803f02d2080c3888fd7164a02cc026400f80b6022401883bf077a0f041e1800f0dbe17d400b84f5006e10bc02787670a0e14242cf83b5017607bc35084dd0c3217e425a803905f2196c2a3826d0486091409e819f032a022400e81f101560e742d98f1102ed00de0078017001646b2007c00f006d00f601e800f808a000c1df80890296003a022c01f000500f60018037877e02240f082c5006d00ee140805a805701dc666808701b9008e01189d8803304ec001801902b200aa019d1ad000500660ff8171003200ec01980030102004408f8123016e007401e803300060204008801d0e8a01060568428807b000c214810f001900ee01980030032047c01ac01d000e0b6200cc1ff02e2007404981ff02e200cc00e916d003100ce30e802b800e000c04780f8803f00c401a401b803e00c4015856f0caa006c0c4811300b6000c1df802f81c60102015c0e300361954018801f2256004c6518325077e000c0a28029800e017a00fc0e300b600cc2b7863f0036195401884150806007c1289133030e06bc06b86c8803f016c20184150062006c32a8003024200cc0a9802f0ade18fc00a801f030e06bc01486cd0da622c414680ea803f016c20a8033005e007c018801b0caa000c09080570111007e201803100361954001812102a618fc00a80290d9a1b4c0b0816701ca007c45840298006022401886c502be00a40158a5f05f6085c01e8d1a805302dc0018089003a00ec01481d101821dd404d8f2b15622cd483c8b02806700c400d865500660224022800300af46b4003804e805300a402c40458062006c32a8033011206840d2804522ce042c0d3402f806207f200dc0890062000c32a813f003600bc4df80e309620bec8d68029005626a4069401b9f7e1bb47d580e3027215bc018801a805f00c432a8fbf0dda3eac4df80e3027215bc017801b864e3bdc00d801300f606ba017c031000604fc044802f0006297c06091ad01a501561e38090809b297c03a8b32807b097c7324025808602240078025077e00f2023c0890ece0efc0364035809a1874040400f8146003c15a8046804b010c04480250069013e0278710801f003c2e6404f809e32dc47382b5066630fa027c2af0662025a023c7d306920ccc769403582ea0d243e08e0c801f0d2400740258086022401280350f820a741a48dd6806b010c01280890f960d246ac402581120a6c15a8ecd0692052c7074019804a044400c402f8046267a002c0050b960b6a015c98900471c6c017802b00462c2a017c02912f100ae015802f006a07e40814035805e00ac4d7899108e6261c4e8814f0a9e06dc001805d1076194c868402f805602240018987000200640a4888101de26dc32a818a805700ac017802b003a26440fc8430805f261c4c8807513a500ae0158029000600bc4c3853d07c602a48bf402f865a007443189d102e246b44c3805d22e500ae01481d90406007400190a5000e46b400e832d000610a440883f502b20e4c4e8852312f900a600180290056019c01a8053003200bc4db4035805600a40018067121e260c4d681bf02d600d40c486f30caa1edc09f8041800e46b402f40358052243c001802b00ce26b44da802f8caa0e444ce402b8052243c01540238046275a015c71b161500a601480a513a500a601d8986804f009c6158c3b05663092013c02700d23312013c2b1057a3342003c0070006017401380070056012c01a800301c6080402080c70052086c3118081008e000c0378001037e01845064029800e000c02080c70096009c00a84250052188c01780f100d500a6001804b084a05ac0038041018e038c013802b006a17dc014861f016a03d403886670caa194c5918085021a029a014c003006a00ac025815d0112001c02080c70402009c014805317b501060258201004e00ac01a80030082057487a8019009e05ac02a8029062e2c4202ac04b009e109401380410402005431180f11621013e01a804b0056010410080e30436188c06a8667009d0106071802700321954032402f8caa0312013c0070056012c01a80030062086c01780e304020104013800113ce19545bc807d00c1009e020804b000e009c017820101c6013e5889157154a023453e4041809600d40158007000600c40178201018e0104001805717ba2edc63b80e6808300c410d800300020ac415281cb1c1a195403e402f80ba000a013c035005600c410d8623004e000a003c0030c2e001c013c6670ed1003e1998dbc800f009c00180070062012c212802b019d001e8528429013e003c01a802b00060fd40278027000e094c32b865516f209ac7a8802f00e601e4317809d00c6020c02a8040813b000c017832f06ea0d343cf87c3074a0e9c03087030142207a03cc0791b1d015640f870306862fc45ee8aa517a6006403a84d308ca) (ReplayFast.packedGroup 4 0x1a023c0038001002a000a000c00b000a000c30e807f0022002400d810f01da014400680950ace009402581f90b7a02b400b86770ce6000400980b10b960f1c00f400b800a040401a800c801300340018005235a00240038003012a05343138cc100fe004400e800e8013000c02591ad000e001404a814d016e07fc005800f00a2446403f801b0bd602b2000c0f7080e0002002c01b0066001c00782dd05c6100c001808700020064112804b0b7a1044207816516f20534013802100ee17ec01180050012050c19b86550115009e20184110002001c0018165029a02dc0ff840f02de002c00fcb79001e0b8c00b85bd003e0a3c013802a803f003c04385bd0392007c013c0050045007e0a0801700a9003600f80008017002c0064025801600b200fc00b2125005e00580268003002c000801f002e2a1a00fc0f30016000400183e116222a9c00f8a5f0862009432984c500060f84550805314fa0fe41ee8a73005207c40e08a53152a2a7a014caa100a60462012c00b0002000c1f084311542014c53e8aa70dd61c341fc80250e461a3400386ac804b002c000800307c22a840298a7d10ce1e241cb904113ce07c4529401f8016000400183e101e603a2004c21100aa0b8c0044015a35a005200ec00b0081006e0058428802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30217 : (runProg 6 (evenMask 217) (s30217,get4 s30217 0) p30217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z823 96),Z4959,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1599 96),Z5978,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2518 113),Z7193,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z166,(R (R Z4042 u62 62) u126 126),Z166,Z166⟩,⟨(R u87 Z1070 87),(R (R Z5140 u78 78) u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 Z1899 45),Z6316,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2757 u56 56),(R Z7428 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,Z4428,Z354,Z354⟩,⟨(R (R Z1224 u23 23) u56 56),Z5356,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2176,(R Z6736 u88 88),Z2176,Z2176⟩,Z3052⟩,⟨⟨(R u43 Z531 43),(R (R Z4760 u78 78) u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1398,(R (R Z5636 u62 62) u126 126),Z1398,Z1398⟩,⟨(R u45 Z2312 45),Z6935,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,Z5011,Z920,Z920⟩,⟨(R u87 Z1616 87),Z6050,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2554 113),Z7258,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4113 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1999,(R Z6402 u88 88),Z1999,Z1999⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7503 u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z384,Z4494,Z384,Z384⟩,⟨Z1293,(R Z5394 u102 102),Z1293,Z1293⟩,⟨(R u43 Z2218 43),Z6797,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u64 Z3220 64)⟩,⟨⟨Z593,Z4801,Z593,Z593⟩,⟨(R u28 Z1429 28),(R Z5686 u102 102),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨Z2329,Z6967,Z2329,Z2329⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z962 u23 23),(R (R Z5049 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1754,Z6096,Z1754,Z1754⟩,⟨(R u120 (R u116 Z2660 116) 120),(R (R Z7320 u16 16) u88 88),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩⟩,⟨⟨Z261,(R Z4172 u78 78),Z261,Z261⟩,⟨Z1127,Z5240,Z1127,Z1127⟩,⟨Z2047,Z6444,Z2047,Z2047⟩,⟨Z2960,Z7598,Z2960,Z2960⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4614 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1319 28),(R (R Z5441 u62 62) u126 126),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u107 Z2238 107),Z6857,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322⟩,⟨⟨(R u109 Z659 109),Z4873,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1500,Z5744,Z1500,Z1500⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7003,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1000 28),(R Z5090 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1841,(R Z6244 u16 16),Z1841,Z1841⟩,⟨(R u49 Z2688 49),(R Z7377 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z302,(R (R Z4246 u62 62) u126 126),Z302,Z302⟩,⟨(R u87 Z1187 87),(R Z5289 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u120 Z2083 120),Z6588,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2996,(R Z7663 u88 88),Z2996,Z2996⟩⟩,⟨⟨Z489,Z4708,Z489,Z489⟩,⟨Z1351,(R (R Z5506 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u107 Z2271 107),Z6909,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3399⟩,⟨⟨(R Z749 u16 16),(R Z4909 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1527,(R (R Z5841 u62 62) u126 126),Z1527,Z1527⟩,⟨(R u49 Z2495 49),(R Z7109 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4979,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u87 Z1603 87) 96),Z5996,(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨Z2522,Z7200,Z2522,Z2522⟩⟩,⟨⟨Z178,Z4054,Z178,Z178⟩,⟨Z1077,(R (R Z5157 u78 78) u102 102),Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z6336,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2773 120),Z7435,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z360,Z4450,Z360,Z360⟩,⟨Z1254,(R Z5365 u102 102),Z1254,Z1254⟩,⟨Z2200,Z6758,Z2200,Z2200⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u107 Z548 107),(R Z4767 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1409 u92 92),(R (R Z5645 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),Z6942,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R Z5027 u62 62) u126 126),Z926,Z926⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),Z6060,(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨(R u113 Z2558 113),Z7272,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4124 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1105,Z5197,Z1105,Z1105⟩,⟨Z2008,Z6414,Z2008,Z2008⟩,⟨(R u120 (R u116 Z2872 116) 120),Z7533,(R u120 (R u116 Z2872 116) 120),(R u120 (R u116 Z2872 116) 120)⟩⟩,⟨⟨Z392,(R (R Z4508 u62 62) u126 126),Z392,Z392⟩,⟨Z1305,Z5400,Z1305,Z1305⟩,⟨(R u43 Z2225 43),Z6812,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3255⟩,⟨⟨(R Z612 u92 92),(R (R Z4811 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1466,Z5699,Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R Z6973 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R (R Z5056 u62 62) u126 126),Z971,Z971⟩,⟨(R Z1778 u102 102),(R Z6124 u88 88),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 (R u116 Z2665 116) 120),(R Z7326 u16 16),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩⟩,⟨⟨Z268,(R Z4188 u78 78),Z268,Z268⟩,⟨Z1131,Z5246,Z1131,Z1131⟩,⟨Z2051,(R Z6464 u88 88),Z2051,Z2051⟩,⟨(R Z2971 u62 62),Z7603,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z466,(R Z4628 u102 102),Z466,Z466⟩,⟨(R u28 Z1323 28),Z5457,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u43 Z2243 43),Z6872,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3328⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4881 u62 62) u102 102) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1507,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1507,Z1507⟩,⟨Z2474,Z7009,Z2474,Z2474⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R Z5095 u78 78),Z1018,Z1018⟩,⟨Z1859,(R Z6260 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2712 113),Z7405,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,Z4268,Z328,Z328⟩,⟨(R u87 Z1191 87),(R (R Z5301 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2093,Z6696,Z2093,Z2093⟩,⟨(R u43 Z3009 43),Z7728,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z501,(R (R Z4724 u62 62) u126 126),Z501,Z501⟩,⟨(R Z1355 u92 92),Z5593,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2275 107),Z6915,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3415⟩,⟨⟨Z774,Z4922,Z774,Z774⟩,⟨(R (R Z1545 u32 32) u62 62),Z5854,(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u113 Z2506 113),Z7142,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u87 Z1607 87) 96),Z6016,(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u49 Z2530 49),Z7225,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z4076,Z185,Z185⟩,⟨Z1088,(R (R Z5169 u78 78) u102 102),Z1088,Z1088⟩,⟨Z1956,(R Z6356 u88 88),Z1956,Z1956⟩,⟨(R (R Z2810 u23 23) u56 56),Z7455,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z369,(R (R Z4461 u62 62) u126 126),Z369,Z369⟩,⟨Z1275,Z5372,Z1275,Z1275⟩,⟨Z2204,(R Z6772 u16 16),Z2204,Z2204⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z4782 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1415 28),Z5654,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2321 109),(R Z6947 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R (R (R Z5034 u62 62) u102 102) u126 126),Z932,Z932⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),Z6069,(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z7295 u16 16) u88 88),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4140 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1109,Z5203,Z1109,Z1109⟩,⟨Z2020,Z6422,Z2020,Z2020⟩,⟨(R u49 Z2902 49),(R Z7567 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4532,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u28 Z1309 28),Z5407,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u107 Z2229 107),(R Z6823 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z616 u92 92),Z4838,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1477,(R (R Z5707 u62 62) u126 126),Z1477,Z1477⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R Z6978 u88 88),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R Z5070 u78 78),Z986,Z986⟩,⟨(R Z1782 u102 102),Z6176,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u116 Z2669 116),(R (R Z7334 u16 16) u88 88),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z285,Z4208,Z285,Z285⟩,⟨Z1141,(R (R Z5256 u62 62) u126 126),Z1141,Z1141⟩,⟨Z2058,(R Z6478 u88 88),Z2058,Z2058⟩,⟨Z2982,(R Z7639 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z475,(R (R Z4668 u62 62) u126 126),Z475,Z475⟩,⟨Z1327,(R (R Z5479 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2247 43),Z6895,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3372⟩,⟨⟨(R Z694 u16 16),(R (R Z4892 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1514,(R (R Z5809 u62 62) u126 126),Z1514,Z1514⟩,⟨Z2483,Z7016,Z2483,Z2483⟩,Z3602⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5115 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u116 Z1875 116),(R Z6288 u16 16),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u113 Z2719 113),Z7414,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4308 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5312 u62 62) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6716,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3033 107),Z7791,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4736,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,(R (R Z5606 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2294,(R Z6921 u16 16),Z2294,Z2294⟩,Z3433⟩,⟨⟨(R u96 Z809 96),(R (R Z4935 u62 62) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u96 Z1556 96),(R (R Z5866 u62 62) u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2510 113),(R Z7177 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z904,Z4995,Z904,Z904⟩,⟨Z1611,(R Z6040 u16 16),Z1611,Z1611⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7236 u88 88),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z191,(R Z4092 u102 102),Z191,Z191⟩,⟨Z1097,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1097,Z1097⟩,⟨Z1967,Z6376,Z1967,Z1967⟩,⟨(R u120 Z2818 120),Z7464,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4472,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,(R (R Z5388 u62 62) u126 126),Z1281,Z1281⟩,⟨(R u43 Z2212 43),Z6780,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u28 Z573 28),Z4792,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1422 28),Z5662,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u109 Z2325 109),Z6960,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u23 23),Z5042,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6080,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7303 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4156 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1113,Z5211,Z1113,Z1113⟩,⟨Z2038,Z6434,Z2038,Z2038⟩,⟨(R u113 Z2934 113),(R Z7572 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4592 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1313,(R (R Z5417 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u107 Z2234 107),Z6850,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3318⟩,⟨⟨(R u45 Z628 45),Z4848,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1491,(R Z5731 u102 102),Z1491,Z1491⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6984,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3555⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z992,(R Z5079 u78 78),Z992,Z992⟩,⟨(R u107 Z1815 107),(R Z6188 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u116 Z2674 116),(R (R Z7340 u16 16) u88 88),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4226,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1145 u88 88),(R (R Z5266 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2067,Z6501,Z2067,Z2067⟩,⟨Z2992,(R Z7654 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z483,(R (R Z4688 u62 62) u126 126),Z483,Z483⟩,⟨Z1341,(R (R Z5492 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u43 Z2251 43),Z6904,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3388⟩,⟨⟨Z724,(R (R Z4903 u62 62) u126 126),Z724,Z724⟩,⟨Z1518,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1518,Z1518⟩,⟨(R u49 Z2490 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,⟨(R Z1064 u23 23),(R Z5133 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u116 Z1883 116),(R Z6302 u88 88),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨Z2731,Z7421,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z343 87),Z4352,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5350 u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6723,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z519 43),(R (R Z4749 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1365 28),(R Z5626 u102 102),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 Z2306 45),(R Z6928 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3454⟩,⟨⟨(R u96 Z813 96),Z4945,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1585,Z5956,Z1585,Z1585⟩,⟨(R u113 Z2514 113),(R Z7184 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z825 u78 78),Z4960,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u96 (R u87 Z1600 87) 96),Z5980,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u113 Z2519 113),Z7194,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z167,(R (R Z4044 u62 62) u126 126),Z167,Z167⟩,⟨(R u87 Z1071 87),(R Z5143 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1904 45),Z6320,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7430 u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z356,Z4436,Z356,Z356⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),Z5358,(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,⟨Z2177,Z6739,Z2177,Z2177⟩,(R u64 (R u28 Z3065 28) 64)⟩,⟨⟨(R u107 Z542 107),(R Z4763 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1399,Z5637,Z1399,Z1399⟩,⟨(R u109 Z2313 109),Z6937,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,Z5022,Z922,Z922⟩,⟨(R u87 Z1618 87),Z6052,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2555 113),Z7261,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4115 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,(R Z5186 u78 78),Z1102,Z1102⟩,⟨Z2000,(R Z6404 u88 88),Z2000,Z2000⟩,⟨(R u87 Z2828 87),(R Z7506 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,Z4496,Z386,Z386⟩,⟨Z1301,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1301,Z1301⟩,⟨(R u43 Z2219 43),Z6800,(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3237⟩,⟨⟨Z596,Z4802,Z596,Z596⟩,⟨(R u28 Z1433 28),(R (R Z5691 u62 62) u126 126),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2330 45),Z6968,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z967 87),Z5050,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1755,Z6112,Z1755,Z1755⟩,⟨(R u120 (R u116 Z2661 116) 120),(R Z7321 u16 16),(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩⟩,⟨⟨Z262,(R Z4178 u78 78),Z262,Z262⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨Z2048,(R Z6452 u88 88),Z2048,Z2048⟩,⟨Z2962,Z7599,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4616 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1320 28),Z5443,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u107 Z2239 107),Z6863,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3324⟩,⟨⟨(R u109 Z660 109),(R (R Z4874 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1501,(R (R Z5745 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7005,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,(R Z5091 u78 78),Z1001,Z1001⟩,⟨Z1850,(R (R Z6245 u16 16) u88 88),Z1850,Z1850⟩,⟨(R u49 Z2694 49),Z7398,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z305,(R (R Z4248 u62 62) u126 126),Z305,Z305⟩,⟨(R u87 Z1188 87),(R (R (R Z5290 u62 62) u102 102) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2084,Z6616,Z2084,Z2084⟩,⟨(R Z2997 u126 126),(R Z7669 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z495,(R (R Z4721 u62 62) u126 126),Z495,Z495⟩,⟨Z1352,(R (R Z5508 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u107 Z2272 107),Z6911,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3405⟩,⟨⟨Z750,(R Z4912 u78 78),Z750,Z750⟩,⟨Z1536,(R (R Z5845 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u49 Z2496 49),(R Z7112 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4982,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1604 96),Z6000,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2527 49),Z7206,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z4056,Z179,Z179⟩,⟨(R u87 Z1082 87),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1939 u102 102),Z6340,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7440,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z363,Z4452,Z363,Z363⟩,⟨Z1255,Z5366,Z1255,Z1255⟩,⟨Z2201,(R Z6766 u16 16),Z2201,Z2201⟩,Z3105⟩,⟨⟨(R u107 Z551 107),Z4768,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1410 u92 92),Z5646,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),Z6943,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,Z5028,Z927,Z927⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),Z6066,(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨Z2575,Z7276,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),(R Z4130 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1106,Z5199,Z1106,Z1106⟩,⟨Z2012,Z6416,Z2012,Z2012⟩,⟨(R u120 (R u116 Z2878 116) 120),Z7535,(R u120 (R u116 Z2878 116) 120),(R u120 (R u116 Z2878 116) 120)⟩⟩,⟨⟨Z394,Z4512,Z394,Z394⟩,⟨Z1306,(R (R Z5401 u62 62) u126 126),Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z6818 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3258 u128 128)⟩,⟨⟨Z613,(R Z4830 u102 102),Z613,Z613⟩,⟨Z1467,(R (R Z5700 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u45 Z2336 45),(R Z6974 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z979 87),(R Z5058 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1779 u102 102),Z6140,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 (R u116 Z2666 116) 120),(R Z7328 u16 16),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩⟩,⟨⟨Z270,Z4202,Z270,Z270⟩,⟨Z1138,Z5249,Z1138,Z1138⟩,⟨Z2053,(R Z6466 u88 88),Z2053,Z2053⟩,⟨(R Z2972 u62 62),Z7608,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z470,(R (R (R Z4642 u62 62) u102 102) u126 126),Z470,Z470⟩,⟨Z1324,Z5458,Z1324,Z1324⟩,⟨(R u43 Z2244 43),(R Z6885 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3351⟩,⟨⟨Z688,(R Z4882 u102 102),Z688,Z688⟩,⟨Z1509,(R (R Z5800 u62 62) u126 126),Z1509,Z1509⟩,⟨Z2476,Z7010,Z2476,Z2476⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3887,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u116 Z1019 116),(R Z5096 u78 78),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1862 u52 52),(R Z6261 u16 16),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u113 Z2713 113),Z7409,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4272,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1192 87),Z5304,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u120 Z2094 120),Z6713,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u43 Z3018 43),Z7778,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z505,(R (R Z4732 u62 62) u126 126),Z505,Z505⟩,⟨(R Z1356 u92 92),(R (R Z5596 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2276 107),(R Z6917 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3417⟩,⟨⟨Z775,Z4924,Z775,Z775⟩,⟨(R u96 Z1546 96),(R (R Z5855 u62 62) u126 126),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2507 113),(R Z7173 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4989 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1608 96),Z6020,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2531 49),(R Z7227 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z188,Z4080,Z188,Z188⟩,⟨Z1093,(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),Z1093,Z1093⟩,⟨Z1959,Z6360,Z1959,Z1959⟩,⟨(R u120 Z2815 120),Z7457,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z372,(R (R Z4462 u62 62) u126 126),Z372,Z372⟩,⟨Z1276,(R Z5382 u102 102),Z1276,Z1276⟩,⟨Z2205,(R Z6773 u16 16),Z2205,Z2205⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z558 107),Z4787,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1416 28),Z5658,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u109 Z2322 109),Z6948,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z933,(R Z5035 u102 102),Z933,Z933⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6070,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7296 u16 16),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4142 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1110,(R (R Z5206 u62 62) u126 126),Z1110,Z1110⟩,⟨Z2021,Z6424,Z2021,Z2021⟩,⟨(R u113 Z2921 113),(R Z7569 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4536,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 Z1310 28),(R (R Z5410 u62 62) u126 126),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u107 Z2230 107),(R Z6825 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z617 u92 92),Z4840,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1484,Z5718,Z1484,Z1484⟩,⟨Z2382,(R Z6979 u88 88),Z2382,Z2382⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R (R (R Z5071 u62 62) u78 78) u126 126),Z989,Z989⟩,⟨Z1784,Z6180,Z1784,Z1784⟩,⟨(R u120 (R u116 Z2671 116) 120),(R (R Z7335 u16 16) u88 88),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4218,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1142 u88 88),Z5257,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2060,(R Z6480 u88 88),Z2060,Z2060⟩,⟨Z2986,(R Z7641 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z477,(R (R Z4685 u62 62) u126 126),Z477,Z477⟩,⟨Z1338,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1338,Z1338⟩,⟨(R u43 Z2248 43),(R Z6901 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3373⟩,⟨⟨(R Z695 u16 16),(R (R Z4896 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1515,(R (R Z5814 u62 62) u126 126),Z1515,Z1515⟩,⟨(R Z2484 u128 128),Z7018,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3604⟩⟩,⟨⟨⟨Z158,(R Z3980 u78 78),Z158,Z158⟩,⟨Z1042,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1042,Z1042⟩,⟨Z1876,Z6296,Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z7415,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,Z4312,Z335,Z335⟩,⟨(R (R u87 Z1196 87) u88 88),Z5316,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6718,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3035 107),Z7792,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4740,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1361 28),Z5620,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u45 Z2298 45),(R Z6923 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3434⟩,⟨⟨Z810,Z4936,Z810,Z810⟩,⟨(R (R Z1570 u78 78) u126 126),Z5867,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2511 113),(R Z7179 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R (R Z5000 u62 62) u126 126),Z905,Z905⟩,⟨(R u87 Z1612 87),Z6042,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7239,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z192,Z4094,Z192,Z192⟩,⟨Z1098,(R Z5178 u78 78),Z1098,Z1098⟩,⟨Z1969,Z6380,Z1969,Z1969⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7484,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z380,Z4480,Z380,Z380⟩,⟨Z1283,Z5389,Z1283,Z1283⟩,⟨(R u43 Z2213 43),(R Z6781 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3211⟩,⟨⟨(R u28 Z579 28),Z4794,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1423 28),Z5673,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u109 Z2326 109),Z6962,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z958 u23 23),Z5044,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1731,Z6086,Z1731,Z1731⟩,⟨(R u113 Z2616 113),(R Z7307 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4160 u78 78) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨Z2043,Z6436,Z2043,Z2043⟩,⟨Z2942,(R Z7574 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z429,Z4594,Z429,Z429⟩,⟨Z1315,(R Z5435 u102 102),Z1315,Z1315⟩,⟨(R u107 Z2235 107),Z6852,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3319⟩,⟨⟨(R u45 Z634 45),(R Z4851 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1493,(R (R Z5736 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6988,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z994 28),(R (R Z5080 u78 78) u102 102),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u107 Z1828 107),Z6220,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u116 Z2678 116),(R (R Z7341 u16 16) u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4232,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1147 u88 88),Z5282,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2080,Z6504,Z2080,Z2080⟩,⟨(R Z2993 u126 126),(R Z7656 u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z484,Z4698,Z484,Z484⟩,⟨Z1342,Z5494,Z1342,Z1342⟩,⟨(R u43 Z2252 43),(R Z6905 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3392⟩,⟨⟨(R Z746 u16 16),(R Z4905 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1519,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1519,Z1519⟩,⟨(R u49 Z2491 49),Z7073,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3632⟩⟩,⟨⟨⟨Z162,Z4016,Z162,Z162⟩,⟨(R Z1065 u23 23),(R Z5135 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,(R Z6304 u88 88),Z1885,Z1885⟩,⟨Z2734,(R Z7423 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4362 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1213,Z5352,Z1213,Z1213⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6725,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z522 43),Z4750,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1368 28),(R Z5627 u102 102),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2308 45),(R Z6930 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3455⟩,⟨⟨(R u96 Z820 96),Z4946,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1588,Z5960,Z1588,Z1588⟩,⟨(R u113 Z2515 113),Z7189,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4961,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1601 96),(R Z5984 u88 88),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2520 113),Z7198,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z172,Z4048,Z172,Z172⟩,⟨(R u87 Z1072 87),(R Z5145 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1913,Z6328,Z1913,Z1913⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7431 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z357,(R Z4440 u102 102),Z357,Z357⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R Z5361 u62 62) u126 126),(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,⟨Z2178,Z6742,Z2178,Z2178⟩,(R u116 Z3080 116)⟩,⟨⟨(R u107 Z545 107),(R Z4765 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1407 u92 92),(R (R Z5641 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2314 109),Z6938,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z923,Z5023,Z923,Z923⟩,⟨(R u96 Z1654 96),(R Z6054 u88 88),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2556 113),Z7262,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4116 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1103,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1103,Z1103⟩,⟨Z2002,Z6406,Z2002,Z2002⟩,⟨(R u87 Z2833 87),Z7513,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z388,Z4502,Z388,Z388⟩,⟨Z1302,(R Z5396 u102 102),Z1302,Z1302⟩,⟨(R u43 Z2223 43),(R Z6806 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3248⟩,⟨⟨Z602,Z4804,Z602,Z602⟩,⟨(R (R u28 Z1434 28) u32 32),Z5692,(R (R u28 Z1434 28) u32 32),(R (R u28 Z1434 28) u32 32)⟩,⟨(R u45 Z2331 45),Z6969,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z968 87),(R (R Z5054 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1756,Z6118,Z1756,Z1756⟩,⟨(R u116 Z2662 116),(R Z7323 u16 16),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z263,(R (R (R Z4182 u62 62) u78 78) u126 126),Z263,Z263⟩,⟨Z1129,Z5244,Z1129,Z1129⟩,⟨Z2049,(R Z6458 u88 88),Z2049,Z2049⟩,⟨(R Z2968 u62 62),Z7601,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z459,Z4620,Z459,Z459⟩,⟨(R u28 Z1321 28),Z5448,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2240 107),Z6870,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3326⟩,⟨⟨(R u109 Z663 109),Z4875,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1503,(R (R Z5750 u62 62) u126 126),Z1503,Z1503⟩,⟨Z2435,Z7006,Z2435,Z2435⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1003 28),(R Z5093 u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1852,(R (R Z6248 u16 16) u88 88),Z1852,Z1852⟩,⟨(R u49 Z2700 49),(R Z7399 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z309,Z4252,Z309,Z309⟩,⟨(R u87 Z1189 87),(R Z5291 u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u120 Z2085 120),Z6640,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z2998 u126 126),(R Z7683 u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z499,(R (R Z4722 u62 62) u126 126),Z499,Z499⟩,⟨Z1353,(R Z5590 u102 102),Z1353,Z1353⟩,⟨(R u107 Z2273 107),Z6913,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3412⟩,⟨⟨Z772,(R (R Z4913 u78 78) u102 102),Z772,Z772⟩,⟨(R Z1540 u32 32),(R (R Z5850 u62 62) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u49 Z2499 49),Z7138,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4983 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1605 96),Z6006,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2528 49),(R Z7215 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z4064,Z180,Z180⟩,⟨(R u87 Z1083 87),(R (R Z5165 u78 78) u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1944,Z6350,Z1944,Z1944⟩,⟨Z2787,Z7442,Z2787,Z2787⟩⟩,⟨⟨Z365,Z4458,Z365,Z365⟩,⟨Z1260,Z5368,Z1260,Z1260⟩,⟨Z2202,(R (R Z6767 u16 16) u88 88),Z2202,Z2202⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z554 107),Z4769,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1411 u92 92),(R (R Z5650 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),Z6944,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨Z930,(R Z5031 u102 102),Z930,Z930⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),Z6067,(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨(R u49 Z2587 49),Z7288,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4132 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,(R Z5200 u102 102),Z1107,Z1107⟩,⟨Z2017,Z6418,Z2017,Z2017⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7536,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z397,Z4520,Z397,Z397⟩,⟨Z1307,Z5402,Z1307,Z1307⟩,⟨(R u107 Z2227 107),(R Z6820 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z614 u92 92),Z4833,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1468,(R (R Z5705 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u45 Z2338 45),(R Z6975 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z980 87),(R (R Z5065 u78 78) u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1780 u102 102),Z6148,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 (R u116 Z2667 116) 120),(R Z7330 u16 16),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩⟩,⟨⟨Z272,Z4204,Z272,Z272⟩,⟨Z1139,Z5253,Z1139,Z1139⟩,⟨Z2054,(R Z6468 u88 88),Z2054,Z2054⟩,⟨Z2975,Z7628,Z2975,Z2975⟩⟩,⟨⟨Z471,(R (R (R Z4644 u62 62) u102 102) u126 126),Z471,Z471⟩,⟨Z1325,(R (R Z5462 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u43 Z2245 43),(R Z6889 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3353⟩,⟨⟨(R Z692 u16 16),Z4884,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1510,Z5801,Z1510,Z1510⟩,⟨Z2479,Z7012,Z2479,Z2479⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3889,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1025 116),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1863 u52 52),(R Z6269 u16 16),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u113 Z2714 113),(R Z7411 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z4280,Z330,Z330⟩,⟨(R u87 Z1193 87),(R (R Z5305 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2095 120),Z6714,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u107 Z3028 107),Z7779,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4733 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),Z5597,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6919 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3418⟩,⟨⟨Z776,Z4928,Z776,Z776⟩,⟨(R u96 Z1547 96),(R (R Z5860 u62 62) u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2508 113),(R Z7175 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4993,Z883,Z883⟩,⟨(R u87 Z1609 87),Z6032,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2532 49),(R Z7229 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z189,Z4086,Z189,Z189⟩,⟨Z1095,(R (R Z5171 u78 78) u102 102),Z1095,Z1095⟩,⟨Z1962,Z6366,Z1962,Z1962⟩,⟨(R u120 Z2816 120),Z7458,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4464 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1278,Z5383,Z1278,Z1278⟩,⟨Z2206,(R Z6775 u16 16),Z2206,Z2206⟩,(R u109 Z3150 109)⟩,⟨⟨Z559,Z4788,Z559,Z559⟩,⟨(R u28 Z1417 28),Z5660,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2323 109),Z6950,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R (R Z5040 u62 62) u126 126),Z934,Z934⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6072,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7298 u16 16),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4144 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,Z5207,Z1111,Z1111⟩,⟨Z2023,Z6426,Z2023,Z2023⟩,⟨(R u113 Z2924 113),(R Z7570 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4546 u62 62) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1311 28),Z5411,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u107 Z2232 107),Z6833,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩,⟨⟨Z618,Z4844,Z618,Z618⟩,⟨Z1489,(R (R Z5723 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6980 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3849,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z990,(R Z5076 u78 78),Z990,Z990⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 (R u116 Z2672 116) 120),(R (R Z7336 u16 16) u88 88),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4220,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1143 u88 88),Z5262,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2062,(R Z6484 u88 88),Z2062,Z2062⟩,⟨Z2987,(R Z7652 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z478,(R (R Z4686 u62 62) u126 126),Z478,Z478⟩,⟨Z1339,(R Z5487 u102 102),Z1339,Z1339⟩,⟨(R u43 Z2249 43),Z6902,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3375⟩,⟨⟨Z696,Z4897,Z696,Z696⟩,⟨Z1516,(R (R Z5816 u62 62) u126 126),Z1516,Z1516⟩,⟨(R Z2485 u128 128),Z7024,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3606⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,⟨Z1062,(R (R Z5130 u78 78) u102 102),Z1062,Z1062⟩,⟨(R u116 Z1879 116),Z6298,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u113 Z2725 113),Z7417,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4346,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5325 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6719 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z511 u78 78),Z4742,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1362 28),(R (R Z5623 u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2299 45),(R Z6925 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨(R u96 Z811 96),Z4940,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1572,(R (R Z5868 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u113 Z2512 113),(R Z7181 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,Z5009,Z906,Z906⟩,⟨Z1614,Z6044,Z1614,Z1614⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7244,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z193,Z4100,Z193,Z193⟩,⟨Z1099,(R Z5180 u78 78),Z1099,Z1099⟩,⟨Z1996,Z6388,Z1996,Z1996⟩,⟨(R u120 Z2821 120),(R Z7489 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z381,(R Z4484 u102 102),Z381,Z381⟩,⟨Z1284,(R Z5390 u102 102),Z1284,Z1284⟩,⟨(R u43 Z2214 43),Z6784,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 Z3213 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z4797 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1427 28),(R (R Z5678 u62 62) u126 126),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u109 Z2327 109),Z6963,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),(R (R Z5045 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1742,Z6088,Z1742,Z1742⟩,⟨(R u113 Z2617 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R Z4166 u78 78),Z247,Z247⟩,⟨Z1115,(R Z5214 u102 102),Z1115,Z1115⟩,⟨Z2044,Z6438,Z2044,Z2044⟩,⟨Z2946,(R Z7576 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4596,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,Z5436,Z1316,Z1316⟩,⟨(R u107 Z2236 107),Z6853,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3320⟩,⟨⟨(R u45 Z637 45),(R (R Z4857 u62 62) u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1494,Z5737,Z1494,Z1494⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6990,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,(R Z5082 u78 78),Z995,Z995⟩,⟨Z1833,(R Z6236 u16 16),Z1833,Z1833⟩,⟨Z2681,(R Z7344 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4236,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1185 87),(R (R Z5283 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u120 Z2081 120),Z6520,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2994 u126 126),(R Z7657 u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z485,(R (R Z4702 u62 62) u126 126),Z485,Z485⟩,⟨Z1343,(R (R Z5497 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u107 Z2269 107),Z6906,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3393⟩,⟨⟨(R Z747 u16 16),(R Z4906 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1524,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1524,Z1524⟩,⟨(R u49 Z2493 49),Z7086,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3633⟩⟩,⟨⟨⟨Z164,(R Z4020 u102 102),Z164,Z164⟩,⟨Z1067,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1067,Z1067⟩,⟨Z1890,Z6308,Z1890,Z1890⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7425 u88 88),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z348,(R (R Z4364 u62 62) u126 126),Z348,Z348⟩,⟨(R (R Z1222 u23 23) u32 32),Z5354,(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2155,Z6728,Z2155,Z2155⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z528 43),(R Z4756 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1371,(R (R (R Z5630 u62 62) u102 102) u126 126),Z1371,Z1371⟩,⟨(R u45 Z2309 45),Z6933,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3456⟩,⟨⟨Z821,Z4947,Z821,Z821⟩,⟨Z1591,Z5972,Z1591,Z1591⟩,⟨(R u113 Z2516 113),(R Z7190 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4964 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1602 96),Z5988,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2521 113),Z7199,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z173,(R Z4052 u78 78),Z173,Z173⟩,⟨Z1076,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z6334,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2764 120),(R Z7432 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z359,Z4448,Z359,Z359⟩,⟨(R (R Z1227 u32 32) u56 56),Z5362,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2197,Z6755,Z2197,Z2197⟩,(R u116 Z3092 116)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1408 u92 92),Z5644,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),Z6940,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z5026,Z924,Z924⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),(R Z6056 u88 88),(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨(R u113 Z2557 113),Z7263,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1104,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1104,Z1104⟩,⟨Z2006,Z6408,Z2006,Z2006⟩,⟨(R u120 (R u116 Z2867 116) 120),Z7532,(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨Z390,(R (R Z4506 u62 62) u126 126),Z390,Z390⟩,⟨Z1304,Z5398,Z1304,Z1304⟩,⟨(R u43 Z2224 43),Z6809,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3250⟩,⟨⟨Z609,(R Z4805 u102 102),Z609,Z609⟩,⟨(R (R u28 Z1435 28) u32 32),(R (R Z5696 u62 62) u126 126),(R (R u28 Z1435 28) u32 32),(R (R u28 Z1435 28) u32 32)⟩,⟨(R u45 Z2333 45),(R Z6971 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,Z5055,Z970,Z970⟩,⟨Z1772,Z6120,Z1772,Z1772⟩,⟨(R u116 Z2663 116),(R Z7325 u16 16),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z267,(R (R (R Z4184 u62 62) u78 78) u126 126),Z267,Z267⟩,⟨Z1130,(R (R Z5245 u62 62) u126 126),Z1130,Z1130⟩,⟨Z2050,(R Z6460 u88 88),Z2050,Z2050⟩,⟨Z2970,Z7602,Z2970,Z2970⟩⟩,⟨⟨Z460,(R Z4624 u102 102),Z460,Z460⟩,⟨(R u28 Z1322 28),(R (R Z5452 u62 62) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2241 107),Z6871,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3327⟩,⟨⟨(R u109 Z664 109),(R Z4880 u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,(R (R Z5752 u62 62) u126 126),Z1506,Z1506⟩,⟨(R Z2457 u16 16),Z7007,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1006 28),(R (R Z5094 u78 78) u102 102),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1858 u52 52),(R Z6252 u16 16),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u113 Z2708 113),Z7402,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4264,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1190 87),(R (R Z5296 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u120 Z2092 120),Z6692,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u43 Z3005 43),Z7710,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z500,(R (R Z4723 u62 62) u126 126),Z500,Z500⟩,⟨(R Z1354 u92 92),Z5591,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2274 107),Z6914,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3413⟩,⟨⟨Z773,(R (R (R Z4919 u62 62) u78 78) u126 126),Z773,Z773⟩,⟨(R (R Z1541 u32 32) u62 62),(R (R Z5852 u62 62) u126 126),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u49 Z2505 49),Z7139,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4984,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u87 Z1606 87) 96),Z6008,(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u49 Z2529 49),Z7223,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z184,Z4072,Z184,Z184⟩,⟨(R u87 Z1084 87),(R (R Z5167 u78 78) u102 102),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1955,Z6352,Z1955,Z1955⟩,⟨(R (R Z2809 u23 23) u56 56),Z7454,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z366,Z4460,Z366,Z366⟩,⟨Z1266,(R (R Z5371 u62 62) u126 126),Z1266,Z1266⟩,⟨Z2203,(R Z6770 u16 16),Z2203,Z2203⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),Z4775,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,(R (R Z5652 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6946,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z931,(R Z5033 u102 102),Z931,Z931⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),Z6068,(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2588 49),(R Z7294 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4138 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,Z5201,Z1108,Z1108⟩,⟨Z2018,Z6420,Z2018,Z2018⟩,⟨Z2893,Z7537,Z2893,Z2893⟩⟩,⟨⟨(R Z400 u88 88),(R Z4524 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u28 Z1308 28),(R (R Z5406 u62 62) u126 126),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u107 Z2228 107),(R Z6821 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z615 u92 92),(R (R Z4836 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1471,Z5706,Z1471,Z1471⟩,⟨(R u109 Z2356 109),(R Z6976 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3845,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5068 u78 78),Z982,Z982⟩,⟨Z1781,Z6160,Z1781,Z1781⟩,⟨(R u116 Z2668 116),(R (R Z7332 u16 16) u88 88),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z276,Z4206,Z276,Z276⟩,⟨Z1140,Z5255,Z1140,Z1140⟩,⟨Z2056,(R Z6472 u88 88),Z2056,Z2056⟩,⟨Z2976,(R Z7634 u88 88),Z2976,Z2976⟩⟩,⟨⟨Z472,(R Z4648 u102 102),Z472,Z472⟩,⟨Z1326,Z5474,Z1326,Z1326⟩,⟨(R u43 Z2246 43),Z6892,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3357⟩,⟨⟨(R Z693 u16 16),(R (R Z4887 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1513,(R (R Z5805 u62 62) u126 126),Z1513,Z1513⟩,⟨(R Z2482 u128 128),Z7014,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3601⟩⟩,⟨⟨⟨Z139,Z3890,Z139,Z139⟩,⟨(R u116 Z1031 116),(R Z5101 u78 78),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1873 116),(R Z6280 u16 16),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u113 Z2718 113),Z7412,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4306 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1194 87),(R (R Z5310 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2097 u102 102),(R Z6715 u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u107 Z3031 107),Z7784,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4734,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1359 u92 92),(R Z5600 u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2278 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3432⟩,⟨⟨Z808,Z4934,Z808,Z808⟩,⟨Z1550,(R (R Z5862 u62 62) u126 126),Z1550,Z1550⟩,⟨(R u113 Z2509 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R Z4994 u102 102),Z894,Z894⟩,⟨Z1610,Z6036,Z1610,Z1610⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7234 u88 88),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z190,Z4088,Z190,Z190⟩,⟨Z1096,(R Z5173 u78 78),Z1096,Z1096⟩,⟨Z1965,Z6368,Z1965,Z1965⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7459,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4468,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,Z5385,Z1279,Z1279⟩,⟨(R u43 Z2210 43),Z6779,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z565,(R Z4791 u102 102),Z565,Z565⟩,⟨(R u28 Z1421 28),(R (R Z5661 u62 62) u126 126),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 Z2324 109),(R Z6959 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z5041,Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6076,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7299 u16 16),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4148 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1112,Z5210,Z1112,Z1112⟩,⟨Z2026,Z6428,Z2026,Z2026⟩,⟨(R u113 Z2928 113),(R Z7571 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4548 u62 62) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1312,(R (R Z5415 u62 62) u126 126),Z1312,Z1312⟩,⟨(R u107 Z2233 107),Z6849,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩,⟨⟨(R u45 Z622 45),(R (R Z4847 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1490,(R (R (R Z5730 u62 62) u102 102) u126 126),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6983,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3553⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨(R u28 Z991 28),(R Z5077 u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u43 Z1801 43),Z6184,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u120 (R u116 Z2673 116) 120),(R (R Z7339 u16 16) u88 88),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4224 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1144 u88 88),Z5265,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2064,(R Z6488 u88 88),Z2064,Z2064⟩,⟨Z2988,(R Z7653 u88 88),Z2988,Z2988⟩⟩,⟨⟨Z480,(R (R Z4687 u62 62) u126 126),Z480,Z480⟩,⟨Z1340,Z5488,Z1340,Z1340⟩,⟨(R u43 Z2250 43),Z6903,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3378⟩,⟨⟨(R Z697 u16 16),(R (R Z4901 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1517,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1517,Z1517⟩,⟨(R Z2486 u128 128),Z7032,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3613⟩⟩,⟨⟨⟨Z160,Z4004,Z160,Z160⟩,⟨(R Z1063 u23 23),(R Z5132 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u116 Z1882 116),Z6300,(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R u113 Z2726 113),Z7419,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4348,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5347,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6722,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z512,(R Z4743 u102 102),Z512,Z512⟩,⟨(R u28 Z1364 28),Z5624,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u45 Z2301 45),(R Z6926 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3452⟩,⟨⟨Z812,(R Z4944 u102 102),Z812,Z812⟩,⟨Z1584,(R (R Z5872 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2513 113),(R Z7182 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R (R Z5010 u62 62) u126 126),Z907,Z907⟩,⟨(R u87 Z1615 87),Z6048,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2553 113),Z7246,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z4104,Z194,Z194⟩,⟨Z1100,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1100,Z1100⟩,⟨Z1997,Z6396,Z1997,Z1997⟩,⟨(R u120 (R u87 Z2822 87) 120),Z7492,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z383,Z4492,Z383,Z383⟩,⟨Z1292,(R Z5392 u102 102),Z1292,Z1292⟩,⟨(R u43 Z2216 43),Z6787,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 Z3218 64)⟩,⟨⟨Z592,Z4798,Z592,Z592⟩,⟨(R u28 Z1428 28),(R (R (R Z5685 u62 62) u102 102) u126 126),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u109 Z2328 109),Z6964,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,Z5048,Z960,Z960⟩,⟨Z1746,Z6092,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2659 116) 120),(R Z7311 u16 16),(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩⟩,⟨⟨Z258,(R Z4168 u78 78),Z258,Z258⟩,⟨Z1126,(R (R Z5220 u62 62) u126 126),Z1126,Z1126⟩,⟨Z2046,Z6442,Z2046,Z2046⟩,⟨Z2949,Z7584,Z2949,Z2949⟩⟩,⟨⟨(R u65 Z437 65),Z4600,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1318 28),Z5437,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u107 Z2237 107),Z6856,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3321⟩,⟨⟨(R u109 Z657 109),Z4858,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1497,(R (R Z5741 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7002,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z997 28),(R (R (R Z5086 u62 62) u78 78) u126 126),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1837,(R Z6242 u16 16),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z7366 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4242,Z300,Z300⟩,⟨(R u87 Z1186 87),Z5284,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2082,Z6586,Z2082,Z2082⟩,⟨(R Z2995 u126 126),(R Z7658 u88 88),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z488,(R (R Z4704 u62 62) u126 126),Z488,Z488⟩,⟨Z1350,(R (R Z5501 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u107 Z2270 107),Z6908,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3395⟩,⟨⟨(R Z748 u16 16),(R Z4908 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1525,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1525,Z1525⟩,⟨(R u49 Z2494 49),Z7087,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3635⟩⟩,⟨⟨⟨Z165,Z4032,Z165,Z165⟩,⟨(R Z1068 u23 23),(R Z5137 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1892 45),Z6314,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7426 u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z353,Z4424,Z353,Z353⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),(R Z5355 u102 102),(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,⟨Z2175,(R Z6732 u16 16),Z2175,Z2175⟩,Z3047⟩,⟨⟨(R u43 Z530 43),(R Z4757 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1386,Z5633,Z1386,Z1386⟩,⟨(R u45 Z2310 45),(R Z6934 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3458⟩,⟨⟨(R u96 Z822 96),(R (R Z4950 u62 62) u126 126),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R (R Z1594 u23 23) u32 32),Z5976,(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u113 Z2517 113),Z7191,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30217 ok30217)
