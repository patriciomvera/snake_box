import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28937 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215409) (lf 3589) (lf 3589)) (node (lf 61166247) (lf 7262020650440734) (lf 61166247) (lf 61166247)) (node (lf 8036632798268098) (lf 7329637663262728) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245541) (lf 17624173435942) (lf 62245541) (lf 62245541))) (node (node (lf 27022135943) (lf 13424771230766) (lf 27022135943) (lf 27022135943)) (node (lf 25681548967) (lf 7895478939196462) (lf 25681548967) (lf 25681548967)) (node (lf 16245767640260) (lf 15964957591564) (lf 16245767640260) (lf 16245767640260)) (node (lf 17486886587598) (lf 8597930777802808) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4938833749578622995) (lf 13215383715870) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 24878343847) (lf 8952251355283534) (lf 24878343847) (lf 24878343847)) (node (lf 32939281045) (lf 8316175283941390) (lf 32939281045) (lf 32939281045)) (node (lf 9024756340350174) (lf 8389851421921360) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 16530959) (lf 6767377047903256) (lf 16530959) (lf 16530959)) (node (lf 17071663) (lf 16246161070122) (lf 17071663) (lf 17071663)) (node (lf 104091) (lf 8315216164049956) (lf 104091) (lf 104091)) (lf 219437))) (node (node (node (lf 83603) (lf 211867) (lf 83603) (lf 83603)) (node (lf 11980319310986) (lf 6767928951204904) (lf 11980319310986) (lf 11980319310986)) (node (lf 9816541705) (lf 6697281033626632) (lf 9816541705) (lf 9816541705)) (node (lf 60657319) (lf 7331291494119466) (lf 60657319) (lf 60657319))) (node (node (lf 11278859) (lf 14045667956808) (lf 11278859) (lf 11278859)) (node (lf 50682513) (lf 27428165686) (lf 50682513) (lf 50682513)) (node (lf 32132404879) (lf 16240641856524) (lf 32132404879) (lf 32132404879)) (node (lf 65923827) (lf 8600954434801720) (lf 65923827) (lf 65923827))) (node (node (lf 14588969297028) (lf 45162540) (lf 14588969297028) (lf 14588969297028)) (node (lf 8668024526163094) (lf 14524541333512) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 126681) (lf 6485214337452052) (lf 126681) (lf 126681)) (lf 201987)) (node (node (lf 20003) (lf 26883428376) (lf 20003) (lf 20003)) (node (lf 25954184879) (lf 16246164740152) (lf 25954184879) (lf 25954184879)) (node (lf 48671) (lf 6697971986495524) (lf 48671) (lf 48671)) (lf 222127))) (node (node (node (lf 51712645) (lf 51191928) (lf 51712645) (lf 51712645)) (node (lf 10562741395015692) (lf 23398997036) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 31327621829) (lf 7331424369671176) (lf 31327621829) (lf 31327621829)) (node (lf 29153899) (lf 8601227433662506) (lf 29153899) (lf 29153899))) (node (node (lf 10615537167) (lf 54101582) (lf 10615537167) (lf 10615537167)) (node (lf 16654588003474) (lf 7895481355115584) (lf 16654588003474) (lf 16654588003474)) (node (lf 25469517) (lf 15968178829324) (lf 25469517) (lf 25469517)) (node (lf 31780467) (lf 8177093236006972) (lf 31780467) (lf 31780467))) (node (node (lf 14955029) (lf 15420044132424) (lf 14955029) (lf 14955029)) (node (lf 31752761) (lf 31730751500) (lf 31752761) (lf 31752761)) (node (lf 23374361) (lf 8316176089247764) (lf 23374361) (lf 23374361)) (lf 206093)) (node (node (lf 15690632610948) (lf 39907352) (lf 15690632610948) (lf 15690632610948)) (node (lf 17071673) (lf 34415151172) (lf 17071673) (lf 17071673)) (node (lf 6381115388755739682) (lf 8600951750447140) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 221519))) (node (node (node (lf 43855495) (lf 14044987168798) (lf 43855495) (lf 43855495)) (node (lf 14914706987) (lf 12530330135598) (lf 14914706987) (lf 14914706987)) (node (lf 53843595) (lf 11289062546444) (lf 53843595) (lf 53843595)) (node (lf 31871310509) (lf 8316592432643122) (lf 31871310509) (lf 31871310509))) (node (node (lf 27824823947) (lf 99960) (lf 27824823947) (lf 27824823947)) (node (lf 30700053) (lf 28506630216) (lf 30700053) (lf 30700053)) (node (lf 15421267873936) (lf 34420609036) (lf 15421267873936) (lf 15421267873936)) (node (lf 13237654558650424) (lf 8317830993846334) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 79387) (lf 66658430) (lf 79387) (lf 79387)) (node (lf 25818386584) (lf 14527769911332) (lf 25818386584) (lf 25818386584)) (node (lf 63069) (lf 17624974026772) (lf 63069) (lf 63069)) (lf 205089)) (node (node (lf 7661178405) (lf 7190140077239326) (lf 7661178405) (lf 7661178405)) (node (lf 102083) (lf 12937530972168) (lf 102083) (lf 102083)) (node (lf 117349) (lf 8597653483974694) (lf 117349) (lf 117349)) (lf 217441)))) (node (node (node (node (lf 69253) (lf 203659) (lf 69253) (lf 69253)) (node (lf 24874666633) (lf 27690310686) (lf 24874666633) (lf 24874666633)) (node (lf 8036632797480068) (lf 6626087655197704) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8601235784829092) (lf 6697285597029418) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27017941637) (lf 26218131502) (lf 27017941637) (lf 27017941637)) (node (lf 32123999887) (lf 8951422426589230) (lf 32123999887) (lf 32123999887)) (node (lf 106063) (lf 11704602217484) (lf 106063) (lf 106063)) (node (lf 17486885526702) (lf 8598068216757304) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 76309) (lf 15414406987806) (lf 76309) (lf 76309)) (node (lf 25684176535) (lf 30120394836) (lf 25684176535) (lf 25684176535)) (node (lf 8599858840176788) (lf 8316450161850382) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 8989227831901374) (lf 17624989755472) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 15281266963606) (lf 6767926803721240) (lf 15281266963606) (lf 15281266963606)) (node (lf 8740695583) (lf 34418283562) (lf 8740695583) (lf 8740695583)) (node (lf 25475669) (lf 6486178557617188) (lf 25475669) (lf 25475669)) (lf 213303))) (node (node (node (lf 3412485) (lf 219519) (lf 3412485) (lf 3412485)) (node (lf 16103756350602) (lf 13216719601704) (lf 16103756350602) (lf 16103756350602)) (node (lf 14112033289) (lf 7331012052807688) (lf 14112033289) (lf 14112033289)) (node (lf 31773225) (lf 17617463572522) (lf 31773225) (lf 31773225))) (node (node (lf 53288587) (lf 52512328) (lf 53288587) (lf 53288587)) (node (lf 25815505040) (lf 30112530486) (lf 25815505040) (lf 25815505040)) (node (lf 8389164252632206) (lf 12943168136204) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8813030826419378) (lf 17624178154552) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14433815) (lf 15417628213302) (lf 14433815) (lf 14433815)) (node (lf 17068599) (lf 34415120392) (lf 17068599) (lf 17068599)) (node (lf 108183) (lf 6274520420209684) (lf 108183) (lf 108183)) (lf 218023)) (node (node (lf 87715) (lf 14039205845016) (lf 87715) (lf 87715)) (node (lf 34276212399) (lf 15971287879740) (lf 34276212399) (lf 34276212399)) (node (lf 114335) (lf 8316453114640420) (lf 114335) (lf 114335)) (lf 209221))) (node (node (node (lf 69127) (lf 34134106238) (lf 69127) (lf 69127)) (node (lf 31855040165) (lf 13767012290604) (lf 31855040165) (lf 31855040165)) (node (lf 31329723081) (lf 7331836686534664) (lf 31329723081) (lf 31329723081)) (node (lf 65919723) (lf 6627330242932786) (lf 65919723) (lf 65919723))) (node (node (lf 9505146765057546) (lf 28505337940) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 30700083) (lf 14594330372160) (lf 30700083) (lf 30700083)) (node (lf 28105874065) (lf 34409052172) (lf 28105874065) (lf 28105874065)) (node (lf 66973427) (lf 8319479992864828) (lf 66973427) (lf 66973427))) (node (node (lf 20574972553) (lf 14183630412876) (lf 20574972553) (lf 20574972553)) (node (lf 8739115545) (lf 14522663851022) (lf 8739115545) (lf 8739115545)) (node (lf 31765065) (lf 6909076073117716) (lf 31765065) (lf 31765065)) (lf 203023)) (node (node (lf 5299825684777029154) (lf 6766965536346142) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50691773) (lf 16383609986128) (lf 50691773) (lf 50691773)) (node (lf 117443) (lf 17623904475172) (lf 117443) (lf 117443)) (lf 218453))) (node (node (node (lf 9808654857) (lf 51199006) (lf 9808654857) (lf 9808654857)) (node (lf 14910508559) (lf 7894516866514990) (lf 14910508559) (lf 14910508559)) (node (lf 14651005509) (lf 12664262633484) (lf 14651005509) (lf 14651005509)) (node (lf 16317982808236) (lf 17618539415602) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 6132957785691270) (lf 66684542) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 30689813) (lf 52490312) (lf 30689813) (lf 30689813)) (node (lf 124627) (lf 34423760908) (lf 124627) (lf 124627)) (node (lf 66975467) (lf 17623911290942) (lf 66975467) (lf 66975467))) (node (node (lf 79499) (lf 10878109891608) (lf 79499) (lf 79499)) (node (lf 16541227) (lf 14522670142502) (lf 16541227) (lf 16541227)) (node (lf 63003) (lf 6907566392101924) (lf 63003) (lf 63003)) (lf 207141)) (node (node (lf 14107824679) (lf 7050089782607902) (lf 14107824679) (lf 14107824679)) (node (lf 11427678725) (lf 16236078438408) (lf 11427678725) (lf 11427678725)) (node (lf 27576869) (lf 8175715893671974) (lf 27576869) (lf 27576869)) (lf 200035)))) (node (node (node (node (lf 99973) (lf 215971) (lf 99973) (lf 99973)) (node (lf 61174441) (lf 30106239006) (lf 61174441) (lf 61174441)) (node (lf 60658375) (lf 8314937528044552) (lf 60658375) (lf 60658375)) (node (lf 29150759) (lf 6627329169190954) (lf 29150759) (lf 29150759))) (node (node (lf 27022144137) (lf 13770115551286) (lf 27022144137) (lf 27022144137)) (node (lf 45963945) (lf 45674542) (lf 45963945) (lf 45963945)) (node (lf 6020685853485732878) (lf 16240104983564) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 28627537) (lf 8317005554812984) (lf 28627537) (lf 28627537))) (node (node (lf 22292997) (lf 11979775302696) (lf 22292997) (lf 22292997)) (node (lf 25683650215) (lf 34146942036) (lf 25683650215) (lf 25683650215)) (node (lf 61017) (lf 17617724668942) (lf 61017) (lf 61017)) (node (lf 34560655552) (lf 17624191786092) (lf 34560655552) (lf 34560655552))) (node (node (lf 17055257) (lf 24467500056) (lf 17055257) (lf 17055257)) (node (lf 16543263) (lf 16246163167282) (lf 16543263) (lf 16543263)) (node (lf 59095757) (lf 8597240898675748) (lf 59095757) (lf 59095757)) (lf 212283))) (node (node (node (lf 5511685) (lf 21918982174) (lf 5511685) (lf 5511685)) (node (lf 14641550885) (lf 26887622696) (lf 14641550885) (lf 14641550885)) (node (lf 5912387943877872648) (lf 17616917786632) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31332864681) (lf 8598478654572586) (lf 31332864681) (lf 31332864681))) (node (node (lf 18422728758276) (lf 14595960645708) (lf 18422728758276) (lf 18422728758276)) (node (lf 14444051) (lf 34139077686) (lf 14444051) (lf 14444051)) (node (lf 10892384841) (lf 13493731356684) (lf 10892384841) (lf 10892384841)) (node (lf 31779413) (lf 8316593774820412) (lf 31779413) (lf 31779413))) (node (node (lf 48050839) (lf 14044580845632) (lf 48050839) (lf 48050839)) (node (lf 8739122729) (lf 28366627852) (lf 8739122729) (lf 8739122729)) (node (lf 126663) (lf 17615041877012) (lf 126663) (lf 126663)) (lf 200969)) (node (node (lf 26499621) (lf 7895475986406424) (lf 26499621) (lf 26499621)) (node (lf 34275683999) (lf 34415147068) (lf 34275683999) (lf 34275683999)) (node (lf 34553049809) (lf 8175853064191012) (lf 34553049809) (lf 34553049809)) (lf 216393))) (node (node (node (lf 10231303) (lf 15415080173592) (lf 10231303) (lf 10231303)) (node (lf 62225069) (lf 28499290156) (lf 62225069) (lf 62225069)) (node (lf 7614145052117128) (lf 8388192490790920) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772939) (lf 8597655094587442) (lf 62772939) (lf 62772939))) (node (node (lf 27821153931) (lf 17483252431956) (lf 27821153931) (lf 27821153931)) (node (lf 13388309) (lf 50393152) (lf 13388309) (lf 13388309)) (node (lf 30253882057) (lf 16244131530764) (lf 30253882057) (lf 30253882057)) (node (lf 64868023) (lf 8390123615475772) (lf 64868023) (lf 64868023))) (node (node (lf 29173822101) (lf 27686662222) (lf 29173822101) (lf 29173822101)) (node (lf 25952612009) (lf 14524544479252) (lf 25952612009) (lf 25952612009)) (node (lf 56994505) (lf 17617457805332) (lf 56994505) (lf 56994505)) (lf 211225)) (node (node (lf 24607806119) (lf 22590017566) (lf 24607806119) (lf 24607806119)) (node (lf 67470015) (lf 34421718636) (lf 67470015) (lf 67470015)) (node (lf 118467) (lf 8315216432485414) (lf 118467) (lf 118467)) (lf 214359))) (node (node (node (lf 4758337233296296964) (lf 13423695911976) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 45962895) (lf 7191379175313454) (lf 45962895) (lf 45962895)) (node (lf 5984586550283113540) (lf 11429454825484) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 33349199) (lf 17623908145202) (lf 33349199) (lf 33349199))) (node (node (lf 7259959083209862) (lf 13214578409496) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10844765591980052) (lf 28507678796) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 15725791765) (lf 8314800894396430) (lf 15725791765) (lf 15725791765)) (node (lf 13449173917023294) (lf 8317831799152708) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 58030741) (lf 6766964731039768) (lf 58030741) (lf 58030741)) (node (lf 96829) (lf 34415135782) (lf 96829) (lf 96829)) (node (lf 113355) (lf 8385310030842916) (lf 113355) (lf 113355)) (lf 202023)) (node (node (lf 14103628297) (lf 13215377424414) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336935760900) (lf 5991532002289672) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722597) (lf 8175853332626470) (lf 30722597) (lf 30722597)) (lf 207209)))) (node (node (node (node (lf 99975) (lf 199555) (lf 99975) (lf 99975)) (node (lf 6320051723) (lf 23129511976) (lf 6320051723) (lf 6320051723)) (node (lf 8106588688450694) (lf 7330049980126216) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61197991) (lf 8597654020845610) (lf 61197991) (lf 61197991))) (node (node (lf 7048439726935172) (lf 25812594752) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 45961873) (lf 25817546806) (lf 45961873) (lf 45961873)) (node (lf 32132931271) (lf 12942094390284) (lf 32132931271) (lf 32132931271)) (node (lf 49420488784) (lf 8317830188539960) (lf 49420488784) (lf 49420488784))) (node (node (lf 40184453) (lf 14178798574632) (lf 40184453) (lf 40184453)) (node (lf 25683644055) (lf 28355598344) (lf 25683644055) (lf 25683644055)) (node (lf 6165082517612825622) (lf 17623361835022) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 197891)) (node (node (lf 38671498264) (lf 7191376222523416) (lf 38671498264) (lf 38671498264)) (node (lf 33324575) (lf 34418287666) (lf 33324575) (lf 33324575)) (node (lf 113357) (lf 8316178236731428) (lf 113357) (lf 113357)) (lf 215361))) (node (node (node (lf 18098693) (lf 26894737480) (lf 18098693) (lf 18098693)) (node (lf 8199096845) (lf 28498241576) (lf 8199096845) (lf 8199096845)) (node (lf 27030030985) (lf 8175711867140104) (lf 27030030985) (lf 27030030985)) (node (lf 16042568028328) (lf 17620147937322) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9434640309031940) (lf 53560908) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 24474633362) (lf 26893914176) (lf 24474633362) (lf 24474633362)) (node (lf 21274185) (lf 34408001548) (lf 21274185) (lf 21274185)) (node (lf 32946899156) (lf 8176268602279996) (lf 32946899156) (lf 32946899156))) (node (node (lf 48053911) (lf 50405440) (lf 48053911) (lf 48053911)) (node (lf 16255315497) (lf 29980392460) (lf 16255315497) (lf 16255315497)) (node (lf 111193) (lf 8315763772384276) (lf 111193) (lf 111193)) (lf 208137)) (node (node (lf 30780246661) (lf 28494047256) (lf 30780246661) (lf 30780246661)) (node (lf 17480567057566) (lf 14527778299972) (lf 17480567057566) (lf 17480567057566)) (node (lf 17622443342032) (lf 8177090014781476) (lf 17622443342032) (lf 17622443342032)) (lf 213327))) (node (node (node (lf 52236935) (lf 51195928) (lf 52236935) (lf 52236935)) (node (lf 8468059687) (lf 6767929756511278) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701662856) (lf 17623360262152) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8812479994762410) (lf 8316454993688626) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23529857679) (lf 58769475) (lf 23529857679) (lf 23529857679)) (node (lf 16019989) (lf 14045648296008) (lf 16019989) (lf 16019989)) (node (lf 15421268400328) (lf 16795500060684) (lf 15421268400328) (lf 15421268400328)) (node (lf 13237654830239800) (lf 17624984512572) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 14868143221908) (lf 30102581344) (lf 14868143221908) (lf 14868143221908)) (node (lf 25818393768) (lf 16787447004692) (lf 25818393768) (lf 25818393768)) (node (lf 56988313) (lf 8600949602963476) (lf 56988313) (lf 56988313)) (lf 217375)) (node (node (lf 8104385361822854) (lf 7893277768440862) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 67470009) (lf 10188741416968) (lf 67470009) (lf 67470009)) (node (lf 120483) (lf 6627328632320038) (lf 120483) (lf 120483)) (lf 207763))) (node (node (node (lf 22720877191) (lf 51204136) (lf 22720877191) (lf 22720877191)) (node (lf 62742183) (lf 7262022797924398) (lf 62742183) (lf 62742183)) (node (lf 31864494789) (lf 12941289080844) (lf 31864494789) (lf 31864494789)) (node (lf 34288293583) (lf 6909080904955960) (lf 34288293583) (lf 34288293583))) (node (node (lf 54862473) (lf 20438904856) (lf 54862473) (lf 54862473)) (node (lf 5586648824694721558) (lf 34144844876) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 6128982939130169364) (lf 6485625849009166) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 34560931519) (lf 17623912863812) (lf 34560931519) (lf 34560931519))) (node (node (lf 57768090) (lf 7892864646271000) (lf 57768090) (lf 57768090)) (node (lf 50690733) (lf 14525355555882) (lf 50690733) (lf 50690733)) (node (lf 108235) (lf 6626366291203108) (lf 108235) (lf 108235)) (lf 199979)) (node (node (lf 22726658697) (lf 7895064474849310) (lf 22726658697) (lf 22726658697)) (node (lf 30791799493) (lf 17612085929992) (lf 30791799493) (lf 30791799493)) (node (lf 61196997) (lf 8177090283216934) (lf 61196997) (lf 61196997)) (lf 209261))))) (node (node (node (node (node (lf 5637) (lf 216433) (lf 5637) (lf 5637)) (node (lf 48583333) (lf 7473126884546590) (lf 48583333) (lf 48583333)) (node (lf 7473132551373956) (lf 8174062599686152) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342725) (lf 17624978745382) (lf 64342725) (lf 64342725))) (node (node (lf 20573393541) (lf 15416559452206) (lf 20573393541) (lf 20573393541)) (node (lf 23533014671) (lf 27694505006) (lf 23533014671) (lf 23533014671)) (node (lf 16247379040970) (lf 16239836547084) (lf 16247379040970) (lf 16247379040970)) (node (lf 17486886587566) (lf 17617467242552) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 47000211) (lf 13765139533854) (lf 47000211) (lf 47000211)) (node (lf 24878343831) (lf 54063182) (lf 24878343831) (lf 24878343831)) (node (lf 8600134121530564) (lf 17616919359502) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 9024756340341950) (lf 17623379136592) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 5155429569463331854) (lf 7893276963134488) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17071647) (lf 16383600024618) (lf 17071647) (lf 17071647)) (node (lf 128667) (lf 8385584908751908) (lf 128667) (lf 128667)) (lf 211253))) (node (node (node (lf 99987) (lf 213375) (lf 99987) (lf 99987)) (node (lf 16103756617378) (lf 12529524829224) (lf 16103756617378) (lf 16103756617378)) (node (lf 14112034313) (lf 7330599735944200) (lf 14112034313) (lf 14112034313)) (node (lf 119401) (lf 8175716430542890) (lf 119401) (lf 119401))) (node (node (lf 11279883) (lf 14183106911304) (lf 11279883) (lf 11279883)) (node (lf 50680465) (lf 27696602166) (lf 50680465) (lf 50680465)) (node (lf 32132402831) (lf 16378081334284) (lf 32132402831) (lf 32132402831)) (node (lf 64349875) (lf 17623372845112) (lf 64349875) (lf 64349875))) (node (node (lf 77335) (lf 12530336427054) (lf 77335) (lf 77335)) (node (lf 8668436978551958) (lf 14525346642952) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111255) (lf 6625951826855956) (lf 111255) (lf 111255)) (lf 203659)) (node (node (lf 22051) (lf 8950594840072216) (lf 22051) (lf 22051)) (node (lf 25954184863) (lf 16795920558136) (lf 25954184863) (lf 25954184863)) (node (lf 115423) (lf 6909078220601380) (lf 115423) (lf 115423)) (lf 198981))) (node (node (node (lf 43330181) (lf 83600) (lf 43330181) (lf 43330181)) (node (lf 45438629) (lf 24472742956) (lf 45438629) (lf 45438629)) (node (lf 28104297097) (lf 8175849306094600) (lf 28104297097) (lf 28104297097)) (node (lf 28628523) (lf 17623906048042) (lf 28628523) (lf 28628523))) (node (node (lf 9502945590383622) (lf 15421659725908) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 16020019) (lf 14182013508672) (lf 16020019) (lf 16020019)) (node (lf 25469513) (lf 16243057784844) (lf 25469513) (lf 25469513)) (node (lf 33354359) (lf 8317830725410876) (lf 33354359) (lf 33354359))) (node (node (lf 7656974857) (lf 26881355848) (lf 7656974857) (lf 7656974857)) (node (lf 14963225) (lf 32804497420) (lf 14963225) (lf 14963225)) (node (lf 25473609) (lf 8597651068055572) (lf 25473609) (lf 25473609)) (lf 208141)) (node (node (lf 15691169481860) (lf 17475181277208) (lf 15691169481860) (lf 15691169481860)) (node (lf 17070649) (lf 15971293122640) (lf 17070649) (lf 17070649)) (node (lf 118501) (lf 17623367602212) (lf 118501) (lf 118501)) (lf 211285))) (node (node (node (lf 52252295) (lf 15419376713758) (lf 52252295) (lf 52252295)) (node (lf 14910510607) (lf 24473267246) (lf 14910510607) (lf 14910510607)) (node (lf 54367883) (lf 11701380979724) (lf 54367883) (lf 54367883)) (node (lf 31869737645) (lf 8598067411450930) (lf 31869737645) (lf 31869737645))) (node (node (lf 23529856647) (lf 34134097016) (lf 23529856647) (lf 23529856647)) (node (lf 16009749) (lf 15420037840968) (lf 16009749) (lf 16009749)) (node (lf 43603) (lf 16386939738124) (lf 43603) (lf 43603)) (node (lf 128635) (lf 8600955240108094) (lf 128635) (lf 128635))) (node (node (lf 15899) (lf 5921852599843864) (lf 15899) (lf 15899)) (node (lf 16546355) (lf 16795915315236) (lf 16546355) (lf 16546355)) (node (lf 47643) (lf 5992772710976548) (lf 47643) (lf 47643)) (lf 198949)) (node (node (lf 5513169417) (lf 7893827524258846) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 13487288883208) (lf 104131) (lf 104131)) (node (lf 28627557) (lf 17616925650982) (lf 28627557) (lf 28627557)) (lf 218465)))) (node (node (node (node (lf 71301) (lf 211321) (lf 71301) (lf 71301)) (node (lf 31321313957) (lf 14589766969374) (lf 31321313957) (lf 31321313957)) (node (lf 101959) (lf 6696456399899656) (lf 101959) (lf 101959)) (node (lf 118375) (lf 8315766725174314) (lf 118375) (lf 118375))) (node (node (lf 22722978441) (lf 45696558) (lf 22722978441) (lf 22722978441)) (node (lf 25681546895) (lf 15416548180014) (lf 25681546895) (lf 25681546895)) (node (lf 14919441935) (lf 12666678561804) (lf 14919441935) (lf 14919441935)) (node (lf 29153897) (lf 17617735679032) (lf 29153897) (lf 29153897))) (node (node (lf 11415071251) (lf 21244211230) (lf 11415071251) (lf 11415071251)) (node (lf 33201943223) (lf 8952252160589908) (lf 33201943223) (lf 33201943223)) (node (lf 8600133718083732) (lf 8386818906552334) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34560918209) (lf 8601235755161704) (lf 34560918209) (lf 34560918209))) (node (node (lf 15281266963598) (lf 7049401782529048) (lf 15281266963598) (lf 15281266963598)) (node (lf 8740691487) (lf 14524552343602) (lf 8740691487) (lf 8740691487)) (node (lf 25475661) (lf 6626916047021092) (lf 25475661) (lf 25475661)) (lf 214327))) (node (node (node (lf 5509637) (lf 221567) (lf 5509637) (lf 5509637)) (node (lf 88621) (lf 25813876776) (lf 88621) (lf 88621)) (node (lf 14114132489) (lf 8175436989231112) (lf 14114132489) (lf 14114132489)) (node (lf 27562537) (lf 8316591358901290) (lf 27562537) (lf 27562537))) (node (node (lf 44906123) (lf 52528712) (lf 44906123) (lf 44906123)) (node (lf 25815502992) (lf 8952248134058038) (lf 25815502992) (lf 25815502992)) (node (lf 8389164252630158) (lf 16241715602444) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 125557) (lf 17624983463992) (lf 125557) (lf 125557))) (node (node (lf 40185491) (lf 47783990) (lf 40185491) (lf 40185491)) (node (lf 14970409) (lf 34418266120) (lf 14970409) (lf 14970409)) (node (lf 114375) (lf 6485626654315540) (lf 114375) (lf 114375)) (lf 220075)) (node (node (lf 91811) (lf 27420301336) (lf 91811) (lf 91811)) (node (lf 34276212383) (lf 16246165788732) (lf 34276212383) (lf 34276212383)) (node (lf 115297) (lf 8386821859342372) (lf 115297) (lf 115297)) (lf 211273))) (node (node (node (lf 3936775) (lf 34142494846) (lf 3936775) (lf 3936775)) (node (lf 31859235499) (lf 26888671276) (lf 31859235499) (lf 31859235499)) (node (lf 29180138121) (lf 17618528405512) (lf 29180138121) (lf 29180138121)) (node (lf 62248651) (lf 8175442626375730) (lf 62248651) (lf 62248651))) (node (node (lf 9505146765057542) (lf 55658068) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 16016933) (lf 28504533056) (lf 16016933) (lf 16016933)) (node (lf 30253883081) (lf 14319173532684) (lf 30253883081) (lf 30253883081)) (node (lf 64874167) (lf 8389848737566780) (lf 64874167) (lf 64874167))) (node (node (lf 24870465173) (lf 15420581003340) (lf 24870465173) (lf 24870465173)) (node (lf 16257413673) (lf 34415123470) (lf 16257413673) (lf 16257413673)) (node (lf 23368217) (lf 8175713477752852) (lf 23368217) (lf 23368217)) (lf 204047)) (node (node (lf 5299825134215644166) (lf 7048440515153950) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34544647869) (lf 34415157328) (lf 34544647869) (lf 34544647869)) (node (lf 117411) (lf 17624978221092) (lf 117411) (lf 117411)) (lf 221525))) (node (node (node (lf 9291426234108932) (lf 17476666063902) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14914706959) (lf 13217524908078) (lf 14914706959) (lf 14914706959)) (node (lf 10891856397) (lf 12939141589004) (lf 10891856397) (lf 10891856397)) (node (lf 31871047852) (lf 8177091893829682) (lf 31871047852) (lf 31871047852))) (node (node (lf 7259957204161670) (lf 10878116183064) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 10840917301282836) (lf 34143796296) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 108179) (lf 5851894829828110) (lf 108179) (lf 108179)) (node (lf 34157225194) (lf 17624179727422) (lf 34157225194) (lf 34157225194))) (node (node (lf 41760403) (lf 21246262296) (lf 41760403) (lf 41760403)) (node (lf 11052161509643290) (lf 14525086070822) (lf 11052161509643290) (lf 11052161509643290)) (node (lf 6237280849675981850) (lf 7329778860313636) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 208165)) (node (node (lf 14103629321) (lf 7190827272011806) (lf 14103629321) (lf 14103629321)) (node (lf 5839625836689654788) (lf 34395396104) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 28625477) (lf 8316453383075878) (lf 28625477) (lf 28625477)) (lf 207203)))) (node (node (node (node (lf 71303) (lf 217465) (lf 71303) (lf 71303)) (node (lf 61166217) (lf 41480222) (lf 61166217) (lf 61166217)) (node (lf 52792967) (lf 17614501858312) (lf 52792967) (lf 52792967)) (node (lf 62771943) (lf 6908804147998762) (lf 62771943) (lf 62771943))) (node (node (lf 5921439234722948) (lf 14594749278262) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 50683565) (lf 17478134067246) (lf 50683565) (lf 50683565)) (node (lf 6020685853485730830) (lf 34403273740) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 49421015144) (lf 8598480533620792) (lf 49421015144) (lf 49421015144))) (node (node (lf 40184467) (lf 13216725893160) (lf 40184467) (lf 40184467)) (node (lf 25683650199) (lf 58781792) (lf 25683650199) (lf 25683650199)) (node (lf 60999) (lf 17618529978382) (lf 60999) (lf 60999)) (node (lf 34560655552) (lf 17624997095532) (lf 34560655552) (lf 34560655552))) (node (node (lf 25443865) (lf 8949357889481752) (lf 25443865) (lf 25443865)) (node (lf 33324599) (lf 16795918985266) (lf 33324599) (lf 33324599)) (node (lf 115421) (lf 17616119817252) (lf 115421) (lf 115421)) (lf 209815))) (node (node (node (lf 9705989) (lf 26213949470) (lf 9705989) (lf 9705989)) (node (lf 8199099917) (lf 14041353328680) (lf 8199099917) (lf 8199099917)) (node (lf 5912387943877871624) (lf 6697968228399112) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31333140680) (lf 17618537318442) (lf 31333140680) (lf 31333140680))) (node (node (lf 18427023725572) (lf 15420594372684) (lf 18427023725572) (lf 18427023725572)) (node (lf 30174771) (lf 7191381591232576) (lf 30174771) (lf 30174771)) (node (lf 13040393805) (lf 15967641956364) (lf 13040393805) (lf 13040393805)) (node (lf 32946899156) (lf 8598068753628220) (lf 32946899156) (lf 32946899156))) (node (node (lf 41758355) (lf 14182019800128) (lf 41758355) (lf 41758355)) (node (lf 8739122713) (lf 28368203788) (lf 8739122713) (lf 8739122713)) (node (lf 102039) (lf 6486176410133524) (lf 102039) (lf 102039)) (lf 201993)) (node (node (lf 5263725831013024772) (lf 27688737816) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34275679903) (lf 34418292796) (lf 34275679903) (lf 34275679903)) (node (lf 9022690991124688) (lf 8316590553594916) (lf 9022690991124688) (lf 9022690991124688)) (lf 212301))) (node (node (node (lf 37556871) (lf 21917397016) (lf 37556871) (lf 37556871)) (node (lf 31859235493) (lf 30109909036) (lf 31859235493) (lf 31859235493)) (node (lf 8177095005538440) (lf 8599298724896776) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772907) (lf 17616928796722) (lf 62772907) (lf 62772907))) (node (node (lf 21378702983) (lf 30115950688) (lf 21378702983) (lf 21378702983)) (node (lf 30696997) (lf 34141699136) (lf 30696997) (lf 30696997)) (node (lf 28105347729) (lf 34411153420) (lf 28105347729) (lf 28105347729)) (node (lf 17487962426550) (lf 8601229849581628) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 29173822089) (lf 54075470) (lf 29173822089) (lf 29173822089)) (node (lf 25952611993) (lf 14526155098132) (lf 25952611993) (lf 25952611993)) (node (lf 56994457) (lf 17617726241812) (lf 56994457) (lf 56994457)) (lf 217369)) (node (node (lf 31052354215) (lf 23126890526) (lf 31052354215) (lf 31052354215)) (node (lf 50690745) (lf 16799551514734) (lf 50690745) (lf 50690745)) (node (lf 118435) (lf 17615046595622) (lf 118435) (lf 118435)) (lf 218455))) (node (node (node (lf 9293627408781830) (lf 13424769657896) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 62742187) (lf 7261747920015406) (lf 62742187) (lf 62742187)) (node (lf 28105348805) (lf 11704333781004) (lf 28105348805) (lf 28105348805)) (node (lf 33349167) (lf 17624176581682) (lf 33349167) (lf 33349167))) (node (node (lf 38084233) (lf 13764334227480) (lf 38084233) (lf 38084233)) (node (lf 93751) (lf 30118297676) (lf 93751) (lf 93751)) (node (lf 6128983214411523140) (lf 17614234994702) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13449173914926142) (lf 17620154753092) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 49362068) (lf 7048439709847576) (lf 49362068) (lf 49362068)) (node (lf 33341) (lf 14523744937002) (lf 33341) (lf 33341)) (node (lf 128733) (lf 17614509198372) (lf 128733) (lf 128733)) (lf 207143)) (node (node (lf 14107824649) (lf 25811255326) (lf 14107824649) (lf 14107824649)) (node (lf 28642218693) (lf 6624850704607240) (lf 28642218693) (lf 28642218693)) (node (lf 26511909) (lf 8598065800838182) (lf 26511909) (lf 26511909)) (lf 209257)))) (node (node (node (node (lf 75403) (lf 201607) (lf 75403) (lf 75403)) (node (lf 14373640747) (lf 6767379195386920) (lf 14373640747) (lf 14373640747)) (node (lf 102985) (lf 8174474916549640) (lf 102985) (lf 102985)) (node (lf 62770887) (lf 17616926699562) (lf 62770887) (lf 62770887))) (node (node (lf 7048439728771718) (lf 50415168) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 50683537) (lf 8950049110786102) (lf 50683537) (lf 50683537)) (node (lf 28105870991) (lf 13079533868044) (lf 28105870991) (lf 28105870991)) (node (lf 124531) (lf 17620151607352) (lf 124531) (lf 124531))) (node (node (lf 55915157) (lf 15415749165096) (lf 55915157) (lf 55915157)) (node (lf 6697699689188502) (lf 14519709476872) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111315) (lf 17623898707982) (lf 111315) (lf 111315)) (lf 199555)) (node (node (lf 38679886872) (lf 7472851201331224) (lf 38679886872) (lf 38679886872)) (node (lf 17062194735) (lf 14525090789432) (lf 17062194735) (lf 17062194735)) (node (lf 49759) (lf 8386546981433380) (lf 49759) (lf 49759)) (lf 217409))) (node (node (node (lf 18106885) (lf 27431608396) (lf 18106885) (lf 18106885)) (node (lf 14645746213) (lf 15415742873640) (lf 14645746213) (lf 14645746213)) (node (lf 28104298121) (lf 8316449356544008) (lf 28104298121) (lf 28104298121)) (node (lf 31333126312) (lf 8319477576945706) (lf 31333126312) (lf 31333126312))) (node (node (lf 18427031853572) (lf 53577292) (lf 18427031853572) (lf 18427031853572)) (node (lf 32528492194) (lf 7895343916161088) (lf 32528492194) (lf 32528492194)) (node (lf 25469519) (lf 13081949796364) (lf 25469519) (lf 25469519)) (node (lf 32946899156) (lf 8317006091683900) (lf 32946899156) (lf 32946899156))) (node (node (lf 48049799) (lf 17480554708032) (lf 48049799) (lf 48049799)) (node (lf 16255315481) (lf 28371355660) (lf 16255315481) (lf 16255315481)) (node (lf 25473621) (lf 8597238751192084) (lf 25473621) (lf 25473621)) (lf 198925)) (node (node (lf 11842341913732) (lf 8951419473799192) (lf 11842341913732) (lf 11842341913732)) (node (lf 17480567053470) (lf 15971289976900) (lf 17480567053470) (lf 17480567053470)) (node (lf 17622443339984) (lf 8317827504185380) (lf 17622443339984) (lf 17622443339984)) (lf 215375))) (node (node (node (lf 39657095) (lf 13216058474526) (lf 39657095) (lf 39657095)) (node (lf 6319525391) (lf 7049404735319086) (lf 6319525391) (lf 6319525391)) (node (lf 20748875) (lf 8601222870259720) (lf 20748875) (lf 20748875)) (node (lf 121453) (lf 8386823738390578) (lf 121453) (lf 121453))) (node (node (lf 27824824975) (lf 58820192) (lf 27824824975) (lf 27824824975)) (node (lf 30702137) (lf 27432884296) (lf 30702137) (lf 30702137)) (node (lf 14390073069712) (lf 34414305292) (lf 14390073069712) (lf 14390073069712)) (node (lf 13237654830231608) (lf 7331843934292030) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 7612489329617032) (lf 58794080) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25818393752) (lf 14522669618212) (lf 25818393752) (lf 25818393752)) (node (lf 15422343712920) (lf 17623363407892) (lf 15422343712920) (lf 15422343712920)) (lf 218399)) (node (node (lf 8104935117636742) (lf 23395327006) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17618139969720) (lf 11288257239048) (lf 17618139969720) (lf 17618139969720)) (node (lf 124611) (lf 6697697377021990) (lf 124611) (lf 124611)) (lf 211297))) (node (node (node (lf 27015844487) (lf 45172268) (lf 27015844487) (lf 27015844487)) (node (lf 50159247) (lf 7895341500241966) (lf 50159247) (lf 50159247)) (node (lf 31867640517) (lf 13078728558604) (lf 31867640517) (lf 31867640517)) (node (lf 34288291535) (lf 8175718309591096) (lf 34288291535) (lf 34288291535))) (node (node (lf 27955371144) (lf 39919640) (lf 27955371144) (lf 27955371144)) (node (lf 5588619561984091174) (lf 28508203086) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32940337861) (lf 6626363338413070) (lf 32940337861) (lf 32940337861)) (node (lf 34560929471) (lf 17624181300292) (lf 34560929471) (lf 34560929471))) (node (node (lf 29577262228) (lf 11565304664088) (lf 29577262228) (lf 29577262228)) (node (lf 50428588) (lf 14526160865322) (lf 50428588) (lf 50428588)) (node (lf 128723) (lf 6696735035905060) (lf 128723) (lf 128723)) (lf 203051)) (node (node (lf 31317118629) (lf 13765133242398) (lf 31317118629) (lf 31317118629)) (node (lf 28641168005) (lf 6625950216243208) (lf 28641168005) (lf 28641168005)) (node (lf 61196965) (lf 17620146888742) (lf 61196965) (lf 61196965)) (lf 205711))))) (node (node (node (node (node (lf 5639) (lf 218023) (lf 5639) (lf 5639)) (node (lf 44386953) (lf 7895339352758302) (lf 44386953) (lf 44386953)) (node (lf 8036082504795268) (lf 8314800089090056) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342693) (lf 6486179362923562) (lf 64342693) (lf 64342693))) (node (node (lf 22720877189) (lf 15419380908078) (lf 22720877189) (lf 22720877189)) (node (lf 25681548943) (lf 14591914453038) (lf 25681548943) (lf 25681548943)) (node (lf 16247378252996) (lf 16377276024844) (lf 16247378252996) (lf 16247378252996)) (node (lf 16455422287022) (lf 8175855748545592) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 47001235) (lf 14040017442846) (lf 47001235) (lf 47001235)) (node (lf 33200369331) (lf 17482429034574) (lf 33200369331) (lf 33200369331)) (node (lf 7755433910044820) (lf 6909075267811342) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 9024756338244798) (lf 17623916009552) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 25677346447) (lf 11977621527576) (lf 25677346447) (lf 25677346447)) (node (lf 33325631) (lf 16795916888106) (lf 33325631) (lf 33325631)) (node (lf 8811378329097370) (lf 8596691142857764) (lf 8811378329097370) (lf 8811378329097370)) (lf 212277))) (node (node (node (lf 6836920372497540) (lf 215423) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8245123388097674) (lf 24471694376) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14114132549) (lf 17616112477192) (lf 14114132549) (lf 14114132549)) (node (lf 27576905) (lf 8316453919946794) (lf 27576905) (lf 27576905))) (node (node (lf 40705675) (lf 15420049113160) (lf 40705675) (lf 40705675)) (node (lf 25815505064) (lf 14592988194870) (lf 25815505064) (lf 25815505064)) (node (lf 8389164252632262) (lf 34404324364) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64874163) (lf 8601229312710712) (lf 64874163) (lf 64874163))) (node (node (lf 8139287) (lf 13767287017518) (lf 8139287) (lf 8139287)) (node (lf 8668436843023510) (lf 14527762571272) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108231) (lf 8596276678510612) (lf 108231) (lf 108231)) (lf 206083)) (node (node (lf 84643) (lf 7262019845134360) (lf 84643) (lf 84643)) (node (lf 34276212407) (lf 34418290744) (lf 34276212407) (lf 34276212407)) (node (lf 114383) (lf 7331290688813092) (lf 114383) (lf 114383)) (lf 200005))) (node (node (node (lf 51718789) (lf 73795) (lf 51718789) (lf 51718789)) (node (lf 49633963) (lf 25814925356) (lf 49633963) (lf 49633963)) (node (lf 31329718981) (lf 8316586795498504) (lf 31329718981) (lf 31329718981)) (node (lf 29152811) (lf 17624174484522) (lf 29152811) (lf 29152811))) (node (node (lf 9505144613639174) (lf 15421668114516) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 14968357) (lf 27699223616) (lf 14968357) (lf 14968357)) (node (lf 28105874121) (lf 16380497262604) (lf 28105874121) (lf 28105874121)) (node (lf 31780407) (lf 8388199470112828) (lf 31780407) (lf 31780407))) (node (node (lf 14955017) (lf 52502600) (lf 14955017) (lf 14955017)) (node (lf 31748649) (lf 67216908) (lf 31748649) (lf 31748649)) (node (lf 31769177) (lf 17616920932372) (lf 31769177) (lf 31769177)) (lf 197903)) (node (node (lf 7394316839) (lf 34131213336) (lf 7394316839) (lf 7394316839)) (node (lf 21998972991544) (lf 16246171031632) (lf 21998972991544) (lf 21998972991544)) (node (lf 120549) (lf 8390120394250276) (lf 120549) (lf 120549)) (lf 212309))) (node (node (node (lf 6977933276680327) (lf 26213937182) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8468057615) (lf 8949360842271790) (lf 8468057615) (lf 8468057615)) (node (lf 8247326714725514) (lf 12938336279564) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31871060172) (lf 17617734106162) (lf 31871060172) (lf 31871060172))) (node (node (lf 27824823943) (lf 34142485624) (lf 27824823943) (lf 27824823943)) (node (lf 30702117) (lf 30117249096) (lf 30702117) (lf 30702117)) (node (lf 109267) (lf 16799258171404) (lf 109267) (lf 109267)) (node (lf 65147) (lf 17623374417982) (lf 65147) (lf 65147))) (node (node (lf 81563) (lf 6766277536267288) (lf 81563) (lf 81563)) (node (lf 16546347) (lf 34415134756) (lf 16546347) (lf 16546347)) (node (lf 63059) (lf 6626091413294116) (lf 63059) (lf 63059)) (lf 199973)) (node (node (lf 14103629349) (lf 24469072926) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 14311925749768) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 6697972254930982) (lf 30724709) (lf 30724709)) (lf 220075)))) (node (node (node (node (lf 75397) (lf 213369) (lf 75397) (lf 75397)) (node (lf 31317117577) (lf 28495620126) (lf 31317117577) (lf 31317117577)) (node (lf 20746823) (lf 7329775102217224) (lf 20746823) (lf 20746823)) (node (lf 29151847) (lf 8597241703982122) (lf 29151847) (lf 29151847))) (node (node (lf 27017945737) (lf 51207214) (lf 27017945737) (lf 27017945737)) (node (lf 32128196263) (lf 30110433326) (lf 32128196263) (lf 32128196263)) (node (lf 6020685853485732934) (lf 12941557517324) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29153873) (lf 7331843128985656) (lf 29153873) (lf 29153873))) (node (node (lf 22293011) (lf 41492510) (lf 22293011) (lf 22293011)) (node (lf 24878337687) (lf 55636052) (lf 24878337687) (lf 24878337687)) (node (lf 48729) (lf 17617456232462) (lf 48729) (lf 48729)) (node (lf 67501280) (lf 17623922301032) (lf 67501280) (lf 67501280))) (node (node (lf 15281266961550) (lf 7190139271932952) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062723119) (lf 14526162962482) (lf 17062723119) (lf 17062723119)) (node (lf 24422989) (lf 8315765919867940) (lf 24422989) (lf 24422989)) (lf 219447))) (node (node (node (lf 9703941) (lf 21917409304) (lf 9703941) (lf 9703941)) (node (lf 8199099941) (lf 7191378370007080) (lf 8199099941) (lf 8199099941)) (node (lf 5912387943877872708) (lf 8316174478635016) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16267907625) (lf 8598066337709098) (lf 16267907625) (lf 16267907625))) (node (node (lf 53302923) (lf 17481633430600) (lf 53302923) (lf 53302923)) (node (lf 25814978704) (lf 47771702) (lf 25814978704) (lf 25814978704)) (node (lf 8389164117101710) (lf 34406425612) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16271074901) (lf 6909218880781372) (lf 16271074901) (lf 16271074901))) (node (node (lf 41759383) (lf 17479212530742) (lf 41759383) (lf 41759383)) (node (lf 14970393) (lf 28358748172) (lf 14970393) (lf 14970393)) (node (lf 126687) (lf 6907839122527252) (lf 126687) (lf 126687)) (lf 222127)) (node (node (lf 84517) (lf 8950869717981208) (lf 84517) (lf 84517)) (node (lf 25683648159) (lf 16247776401468) (lf 25683648159) (lf 25683648159)) (node (lf 12391577405141072) (lf 8597928093448228) (lf 12391577405141072) (lf 12391577405141072)) (lf 213321))) (node (node (node (lf 10228231) (lf 13421544225816) (lf 10228231) (lf 10228231)) (node (lf 49633957) (lf 27425544236) (lf 49633957) (lf 49633957)) (node (lf 31327621769) (lf 8177086256685064) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 8316180115779634) (lf 62248619) (lf 62248619))) (node (node (lf 21378702987) (lf 55674452) (lf 21378702987) (lf 21378702987)) (node (lf 16016917) (lf 15418964099136) (lf 16016917) (lf 16016917)) (node (lf 28105872017) (lf 16243326221324) (lf 28105872017) (lf 28105872017)) (node (lf 66973415) (lf 8600954971672636) (lf 66973415) (lf 66973415))) (node (node (lf 24870464137) (lf 53551180) (lf 24870464137) (lf 24870464137)) (node (lf 16257413657) (lf 14522128550932) (lf 16257413657) (lf 16257413657)) (node (lf 31765017) (lf 8316450967156756) (lf 31765017) (lf 31765017)) (lf 206095)) (node (node (lf 5299825683971458054) (lf 7892865451577374) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 50691769) (lf 16799283079276) (lf 50691769) (lf 50691769)) (node (lf 120551) (lf 6485629070234662) (lf 120551) (lf 120551)) (lf 210263))) (node (node (node (lf 9293625257364484) (lf 17480961031198) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 45962919) (lf 25815449646) (lf 45962919) (lf 45962919)) (node (lf 14651005453) (lf 16787446966284) (lf 14651005453) (lf 14651005453)) (node (lf 31869474988) (lf 8600953629495346) (lf 31869474988) (lf 31869474988))) (node (node (lf 7259959083474570) (lf 11565310955544) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 10844766130431012) (lf 7895482965728332) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 109141) (lf 6625951021549582) (lf 109141) (lf 109141)) (node (lf 130687) (lf 17624985036862) (lf 130687) (lf 130687))) (node (node (lf 41760395) (lf 8947708622027800) (lf 41760395) (lf 41760395)) (node (lf 11056284949308458) (lf 14526159816742) (lf 11056284949308458) (lf 11056284949308458)) (node (lf 114397) (lf 8174203796737060) (lf 114397) (lf 114397)) (lf 197927)) (node (node (lf 7661177353) (lf 7472302250819614) (lf 7661177353) (lf 7661177353)) (node (lf 5840188786643076100) (lf 6624438387743752) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625445) (lf 8386822127777830) (lf 28625445) (lf 28625445)) (lf 199017)))) (node (node (node (node (lf 75399) (lf 219513) (lf 75399) (lf 75399)) (node (lf 8175441434724488) (lf 34132786206) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 60661447) (lf 6485625043702792) (lf 60661447) (lf 60661447)) (node (lf 64869095) (lf 8175441552633898) (lf 64869095) (lf 64869095))) (node (node (lf 7047339141565572) (lf 47793718) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 45963921) (lf 34136980526) (lf 45963921) (lf 45963921)) (node (lf 32132931275) (lf 12254897001484) (lf 32132931275) (lf 32132931275)) (node (lf 49421015120) (lf 17618540988472) (lf 49421015120) (lf 49421015120))) (node (node (lf 28628560531) (lf 13766481711144) (lf 28628560531) (lf 28628560531)) (node (lf 33201942195) (lf 34150087776) (lf 33201942195) (lf 33201942195)) (node (lf 36375) (lf 17620140597262) (lf 36375) (lf 36375)) (node (lf 34560655552) (lf 17624997619822) (lf 34560655552) (lf 34560655552))) (node (node (lf 25461279) (lf 13214572118040) (lf 25461279) (lf 25461279)) (node (lf 16539167) (lf 16791473536562) (lf 16539167) (lf 16539167)) (node (lf 58043085) (lf 6627328363884580) (lf 58043085) (lf 58043085)) (lf 211265))) (node (node (node (lf 18094597) (lf 26220240950) (lf 18094597) (lf 18094597)) (node (lf 14645746219) (lf 27424495656) (lf 14645746219) (lf 14645746219)) (node (lf 28104298181) (lf 6909074462504968) (lf 28104298181) (lf 28104298181)) (node (lf 31333140648) (lf 8317828309491754) (lf 31333140648) (lf 31333140648))) (node (node (lf 9434640309031940) (lf 27423207500) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 26131) (lf 7895069038252096) (lf 26131) (lf 26131)) (node (lf 21274189) (lf 16242520911884) (lf 21274189) (lf 21274189)) (node (lf 64349412) (lf 17617736727612) (lf 64349412) (lf 64349412))) (node (node (lf 48049811) (lf 15418970390592) (lf 48049811) (lf 48049811)) (node (lf 16257413687) (lf 28369254412) (lf 16257413687) (lf 16257413687)) (node (lf 126615) (lf 6626913899537428) (lf 126615) (lf 126615)) (lf 204041)) (node (node (lf 23264053893) (lf 7895888303269912) (lf 23264053893) (lf 23264053893)) (node (lf 13219822918814) (lf 14526166108222) (lf 13219822918814) (lf 13219822918814)) (node (lf 15491736383696) (lf 17617730436132) (lf 15491736383696) (lf 15491736383696)) (lf 216397))) (node (node (node (lf 39654023) (lf 26212364312) (lf 39654023) (lf 39654023)) (node (lf 16243074880676) (lf 45150252) (lf 16243074880676) (lf 16243074880676)) (node (lf 8177644761352328) (lf 17620139024392) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65918635) (lf 6697973865543730) (lf 65918635) (lf 65918635))) (node (node (lf 23526186631) (lf 58769443) (lf 23526186631) (lf 23526186631)) (node (lf 30696981) (lf 7262026287585352) (lf 30696981) (lf 30696981)) (node (lf 30253882001) (lf 15970863194124) (lf 30253882001) (lf 30253882001)) (node (lf 16271069753) (lf 17623910766652) (lf 16271069753) (lf 16271069753))) (node (node (lf 12664958429320) (lf 28491968596) (lf 12664958429320) (lf 12664958429320)) (node (lf 24878338713) (lf 15971277393940) (lf 24878338713) (lf 24878338713)) (node (lf 59093705) (lf 8599300335509524) (lf 59093705) (lf 59093705)) (lf 218393)) (node (node (lf 6415535501558918) (lf 6415534129699870) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 34544646841) (lf 34423809652) (lf 34544646841) (lf 34544646841)) (node (lf 124651) (lf 6697285060158502) (lf 124651) (lf 124651)) (lf 210267))) (node (node (node (lf 9293627408781828) (lf 13770111881256) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 50159271) (lf 7895066622332974) (lf 50159271) (lf 50159271)) (node (lf 31863445189) (lf 12254091692044) (lf 31863445189) (lf 31863445189)) (node (lf 29138479) (lf 17624981891122) (lf 29138479) (lf 29138479))) (node (node (lf 28089589385) (lf 14039212136472) (lf 28089589385) (lf 28089589385)) (node (lf 7664854567) (lf 8952251086848076) (lf 7664854567) (lf 7664854567)) (node (lf 6128138514200037396) (lf 6626088460504078) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13449173378055230) (lf 8389849811308612) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 57750676) (lf 7259545943953432) (lf 57750676) (lf 57750676)) (node (lf 31277) (lf 14524550246442) (lf 31277) (lf 31277)) (node (lf 113307) (lf 6274522567693348) (lf 113307) (lf 113307)) (lf 208167)) (node (node (lf 44388005) (lf 8950045889560606) (lf 44388005) (lf 44388005)) (node (lf 30789702341) (lf 7328538151626760) (lf 30789702341) (lf 30789702341)) (node (lf 62247653) (lf 17617730960422) (lf 62247653) (lf 62247653)) (lf 203117)))) (node (node (node (node (lf 83595) (lf 213919) (lf 83595) (lf 83595)) (node (lf 5372023466279846922) (lf 7893279110618152) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10890808901) (lf 8315212405953544) (lf 10890808901) (lf 10890808901)) (node (lf 62770855) (lf 6697972791801898) (lf 62770855) (lf 62770855))) (node (node (lf 7048439728771716) (lf 51216448) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 50682537) (lf 7191380249055286) (lf 50682537) (lf 50682537)) (node (lf 32132931215) (lf 14316489167884) (lf 32132931215) (lf 32132931215)) (node (lf 30729779) (lf 8319479455993912) (lf 30729779) (lf 30729779))) (node (node (lf 28628560517) (lf 44113960) (lf 28628560517) (lf 28628560517)) (node (lf 8668436978558118) (lf 14522662278152) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 114393) (lf 17624167144462) (lf 114393) (lf 114393)) (lf 199939)) (node (node (lf 38679904286) (lf 7895063669542936) (lf 38679904286) (lf 38679904286)) (node (lf 17062194719) (lf 14526164535352) (lf 17062194719) (lf 17062194719)) (node (lf 48719) (lf 8597653215539236) (lf 48719) (lf 48719)) (lf 219457))) (node (node (node (lf 39129733) (lf 28505350228) (lf 39129733) (lf 39129733)) (node (lf 14641547789) (lf 30108860456) (lf 14641547789) (lf 14641547789)) (node (lf 31325523593) (lf 8386818101245960) (lf 31325523593) (lf 31325523593)) (node (lf 31332602024) (lf 8600952555753514) (lf 31332602024) (lf 31332602024))) (node (node (lf 73231) (lf 27691642958) (lf 73231) (lf 73231)) (node (lf 16654588003474) (lf 14044574554176) (lf 16654588003474) (lf 16654588003474)) (node (lf 13040392777) (lf 13494268229644) (lf 13040392777) (lf 13040392777)) (node (lf 64342228) (lf 8387374836385852) (lf 64342228) (lf 64342228))) (node (node (lf 78361) (lf 14045654587464) (lf 78361) (lf 78361)) (node (lf 17068585) (lf 28374507532) (lf 17068585) (lf 17068585)) (node (lf 23374409) (lf 17616115622932) (lf 23374409) (lf 23374409)) (lf 199949)) (node (node (lf 15691170269858) (lf 15413595389976) (lf 15691170269858) (lf 15691170269858)) (node (lf 17480430476446) (lf 16246167885892) (lf 17480430476446) (lf 17480430476446)) (node (lf 52837) (lf 17620146364452) (lf 52837) (lf 52837)) (lf 216399))) (node (node (node (lf 43851399) (lf 13426109218846) (lf 43851399) (lf 43851399)) (node (lf 14910510631) (lf 7260510969424942) (lf 14910510631) (lf 14910510631)) (node (lf 54368971) (lf 17623897135112) (lf 54368971) (lf 54368971)) (node (lf 28613165) (lf 8597929972496434) (lf 28613165) (lf 28613165))) (node (node (lf 27829019279) (lf 17484854656096) (lf 27829019279) (lf 27829019279)) (node (lf 14961173) (lf 7895482428857416) (lf 14961173) (lf 14961173)) (node (lf 15421268400272) (lf 16248963387404) (lf 15421268400272) (lf 15421268400272)) (node (lf 6777679273082794040) (lf 8317006360119358) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14868143221896) (lf 17484849675360) (lf 14868143221896) (lf 14868143221896)) (node (lf 24878076056) (lf 14523743364132) (lf 24878076056) (lf 24878076056)) (node (lf 48733) (lf 8601224480872468) (lf 48733) (lf 48733)) (lf 200993)) (node (node (lf 8104935922943110) (lf 8948808938970142) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 35395) (lf 11700575672328) (lf 35395) (lf 35395)) (node (lf 124579) (lf 8175441015762982) (lf 124579) (lf 124579)) (lf 213345))) (node (node (node (lf 22722974343) (lf 51206188) (lf 22722974343) (lf 22722974343)) (node (lf 62750383) (lf 27426068526) (lf 62750383) (lf 62750383)) (node (lf 8318658068976836) (lf 13491046991884) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288291503) (lf 8316455798995000) (lf 34288291503) (lf 34288291503))) (node (node (lf 75283) (lf 11566116261918) (lf 75283) (lf 75283)) (node (lf 5588619561984091158) (lf 8951426721556558) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 29181184661) (lf 17615040304142) (lf 29181184661) (lf 29181184661)) (node (lf 34560925375) (lf 17624986609732) (lf 34560925375) (lf 34560925375))) (node (node (lf 57768084) (lf 22588444696) (lf 57768084) (lf 57768084)) (node (lf 97855) (lf 14527771484202) (lf 97855) (lf 97855)) (node (lf 108187) (lf 7330053738222628) (lf 108187) (lf 108187)) (lf 207147)) (node (node (lf 48583335) (lf 26885001246) (lf 48583335) (lf 48583335)) (node (lf 28642216581) (lf 6696318960945160) (lf 28642216581) (lf 28642216581)) (node (lf 64346853) (lf 17623368126502) (lf 64346853) (lf 64346853)) (lf 211313))))) (node (node (node (node (node (lf 4650039322884967428) (lf 219505) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 61166245) (lf 27421874206) (lf 61166245) (lf 61166245)) (node (lf 8036632260609156) (lf 17614233421832) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60132005) (lf 6626916852327466) (lf 60132005) (lf 60132005))) (node (node (lf 22722974341) (lf 23396675630) (lf 22722974341) (lf 22722974341)) (node (lf 32128196267) (lf 28499814446) (lf 32128196267) (lf 32128196267)) (node (lf 16247379040964) (lf 34402748428) (lf 16247379040964) (lf 16247379040964)) (node (lf 17486886575278) (lf 8316593237949496) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 47003283) (lf 14177456397342) (lf 47003283) (lf 47003283)) (node (lf 25684176551) (lf 15421648453716) (lf 25684176551) (lf 25684176551)) (node (lf 8600134121530516) (lf 8175712672446478) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 9024755801373886) (lf 17624184446032) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 15277104901262) (lf 23393754136) (lf 15277104901262) (lf 15277104901262)) (node (lf 8740695599) (lf 34415137834) (lf 8740695599) (lf 8740695599)) (node (lf 113245) (lf 17615046071332) (lf 113245) (lf 113245)) (lf 210231))) (node (node (node (lf 68101) (lf 217471) (lf 68101) (lf 68101)) (node (lf 16103487915146) (lf 7050091124785192) (lf 16103487915146) (lf 16103487915146)) (node (lf 10890807817) (lf 6627324605788168) (lf 10890807817) (lf 10890807817)) (node (lf 31773257) (lf 8386822664648746) (lf 31773257) (lf 31773257))) (node (node (lf 44899979) (lf 26894725192) (lf 44899979) (lf 44899979)) (node (lf 23399059600) (lf 28501911606) (lf 23399059600) (lf 23399059600)) (node (lf 7825252091006094) (lf 12668289180684) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65922739) (lf 17623909718072) (lf 65922739) (lf 65922739))) (node (node (lf 14430743) (lf 45686830) (lf 14430743) (lf 14430743)) (node (lf 94777) (lf 15352396292104) (lf 94777) (lf 94777)) (node (lf 126675) (lf 17614236567572) (lf 126675) (lf 126675)) (lf 209815)) (node (node (lf 85667) (lf 7895338547451928) (lf 85667) (lf 85667)) (node (lf 25954180767) (lf 14526165583932) (lf 25954180767) (lf 25954180767)) (node (lf 130783) (lf 8175715625236516) (lf 130783) (lf 130783)) (lf 202053))) (node (node (node (lf 51726981) (lf 99984) (lf 51726981) (lf 51726981)) (node (lf 62216875) (lf 7191378906877996) (lf 62216875) (lf 62216875)) (node (lf 31325522569) (lf 17617723096072) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 17624979793962) (lf 62773995) (lf 62773995))) (node (node (lf 9505146761122822) (lf 28496949332) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 14968341) (lf 8951012525644864) (lf 14968341) (lf 14968341)) (node (lf 30253883085) (lf 16792815695884) (lf 30253883085) (lf 30253883085)) (node (lf 33353271) (lf 17620152655932) (lf 33353271) (lf 33353271))) (node (node (lf 5047131659050690568) (lf 17481628449864) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 31748633) (lf 67223052) (lf 31748633) (lf 31748633)) (node (lf 25473561) (lf 6697969839011860) (lf 25473561) (lf 25473561)) (lf 200975)) (node (node (lf 5298136284355380230) (lf 6133646834028574) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25954187961) (lf 16247781644368) (lf 25954187961) (lf 25954187961)) (node (lf 124645) (lf 8601226628356132) (lf 124645) (lf 124645)) (lf 217429))) (node (node (node (lf 70153) (lf 42810398) (lf 70153) (lf 70153)) (node (lf 14914706983) (lf 7261198164197422) (lf 14914706983) (lf 14914706983)) (node (lf 105037) (lf 16236883745804) (lf 105037) (lf 105037)) (node (lf 31871060140) (lf 8598479728314418) (lf 31871060140) (lf 31871060140))) (node (node (lf 27829026447) (lf 66668158) (lf 27829026447) (lf 27829026447)) (node (lf 30702101) (lf 8952250549977160) (lf 30702101) (lf 30702101)) (node (lf 108227) (lf 34421659660) (lf 108227) (lf 108227)) (node (lf 66975475) (lf 8601230118017086) (lf 66975475) (lf 66975475))) (node (node (lf 79507) (lf 7047752515075096) (lf 79507) (lf 79507)) (node (lf 16016939) (lf 34418280484) (lf 16016939) (lf 16016939)) (node (lf 63051) (lf 6696460157996068) (lf 63051) (lf 63051)) (lf 202021)) (node (node (lf 7661178377) (lf 8949358694788126) (lf 7661178377) (lf 7661178377)) (node (lf 11428729413) (lf 15961199482888) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 6909078489036838) (lf 27576901) (lf 27576901)) (lf 197987)))) (node (node (node (node (lf 83589) (lf 214393) (lf 83589) (lf 83589)) (node (lf 48583305) (lf 15414400696350) (lf 48583305) (lf 48583305)) (node (lf 54366919) (lf 8174200038640648) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 17616121390122) (lf 27577895) (lf 27577895))) (node (node (lf 27022140041) (lf 17478143769646) (lf 27022140041) (lf 27022140041)) (node (lf 32123997839) (lf 8952247060316206) (lf 32123997839) (lf 32123997839)) (node (lf 6020121941324106766) (lf 15965226028044) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29151825) (lf 8176268065409080) (lf 29151825) (lf 29151825))) (node (node (lf 22295061) (lf 17475991305246) (lf 22295061) (lf 22295061)) (node (lf 33200369319) (lf 17483234340948) (lf 33200369319) (lf 33200369319)) (node (lf 45639) (lf 8598062579612686) (lf 45639) (lf 45639)) (node (lf 67501248) (lf 17624996046952) (lf 67501248) (lf 67501248))) (node (node (lf 7824008685366414) (lf 12527377345560) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16543279) (lf 15971285258290) (lf 16543279) (lf 16543279)) (node (lf 59095765) (lf 8386134664569892) (lf 59095765) (lf 59095765)) (lf 210235))) (node (node (node (lf 18092549) (lf 26212376600) (lf 18092549) (lf 18092549)) (node (lf 6051088909) (lf 7895065817026600) (lf 6051088909) (lf 6051088909)) (node (lf 5911824443228325896) (lf 8597649457442824) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6489412817325690920) (lf 17617732009002) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 13904191757451) (lf 14183643782220) (lf 13904191757451) (lf 13904191757451)) (node (lf 28211) (lf 17479207809078) (lf 28211) (lf 28211)) (node (lf 107089) (lf 12943973445644) (lf 107089) (lf 107089)) (node (lf 31779443) (lf 8175856285416508) (lf 31779443) (lf 31779443))) (node (node (lf 40185479) (lf 13769702936640) (lf 40185479) (lf 40185479)) (node (lf 31748663) (lf 28364526604) (lf 31748663) (lf 31748663)) (node (lf 114327) (lf 8596688995374100) (lf 114327) (lf 114327)) (lf 198921)) (node (node (lf 11817509) (lf 7473263518194712) (lf 11817509) (lf 11817509)) (node (lf 34275684015) (lf 16795921606716) (lf 34275684015) (lf 34275684015)) (node (lf 34553051857) (lf 17617461999652) (lf 34553051857) (lf 34553051857)) (lf 214345))) (node (node (node (lf 18616839) (lf 13770107686936) (lf 18616839) (lf 18616839)) (node (lf 62216869) (lf 27693980716) (lf 62216869) (lf 62216869)) (node (lf 8177645701663940) (lf 8317823746088968) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65920747) (lf 8386548860481586) (lf 65920747) (lf 65920747))) (node (node (lf 23526186635) (lf 17483244043348) (lf 23526186635) (lf 23526186635)) (node (lf 30702131) (lf 30115151936) (lf 30702131) (lf 30702131)) (node (lf 30253883025) (lf 34409577484) (lf 30253883025) (lf 30253883025)) (node (lf 66973367) (lf 17623373893692) (lf 66973367) (lf 66973367))) (node (node (lf 29165431433) (lf 15420849438798) (lf 29165431433) (lf 29165431433)) (node (lf 16255308313) (lf 14522665423892) (lf 16255308313) (lf 16255308313)) (node (lf 59093717) (lf 8597925945964564) (lf 59093717) (lf 59093717)) (lf 212243)) (node (node (lf 5299825684776764422) (lf 11566109970462) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34544647865) (lf 34421712492) (lf 34544647865) (lf 34544647865)) (node (lf 124647) (lf 6626366559638566) (lf 124647) (lf 124647)) (lf 213335))) (node (node (node (lf 9293627404848132) (lf 11979780283432) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 50159275) (lf 8950048037044270) (lf 50159275) (lf 50159275)) (node (lf 14649952781) (lf 34398545932) (lf 14649952781) (lf 14649952781)) (node (lf 122479) (lf 8601228507404338) (lf 122479) (lf 122479))) (node (node (lf 7259959083474566) (lf 11977627819032) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 10844766130430996) (lf 27702369356) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 15726848581) (lf 8174063404992526) (lf 15726848581) (lf 15726848581)) (node (lf 13449173917031518) (lf 8177094309748804) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 49624725) (lf 6415121007530008) (lf 49624725) (lf 49624725)) (node (lf 11056284949308442) (lf 14527770435622) (lf 11056284949308442) (lf 11056284949308442)) (node (lf 113363) (lf 8314941286140964) (lf 113363) (lf 113363)) (lf 200999)) (node (node (lf 14107824677) (lf 7894514719031326) (lf 14107824677) (lf 14107824677)) (node (lf 5840189336398889988) (lf 7328125834763272) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30722629) (lf 17617462523942) (lf 30722629) (lf 30722629)) (lf 201065)))) (node (node (node (node (lf 83591) (lf 221561) (lf 83591) (lf 83591)) (node (lf 12343851) (lf 11842330056744) (lf 12343851) (lf 12343851)) (node (lf 54365831) (lf 6626362533106696) (lf 54365831) (lf 54365831)) (node (lf 61198023) (lf 8316179042037802) (lf 61198023) (lf 61198023))) (node (node (lf 7048438653193348) (lf 51211318) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 50683561) (lf 13218598649910) (lf 50683561) (lf 50683561)) (node (lf 28105873039) (lf 12667215434764) (lf 28105873039) (lf 28105873039)) (node (lf 49421013072) (lf 8177092699136056) (lf 49421013072) (lf 49421013072))) (node (node (lf 55913107) (lf 14041359620136) (lf 55913107) (lf 55913107)) (node (lf 24608853655) (lf 66649208) (lf 24608853655) (lf 24608853655)) (node (lf 60951) (lf 8600948797657102) (lf 60951) (lf 60951)) (lf 67485888)) (node (node (lf 25461273) (lf 25809682456) (lf 25461273) (lf 25461273)) (node (lf 33324591) (lf 34415141938) (lf 33324591) (lf 33324591)) (node (lf 113365) (lf 8175440747327524) (lf 113365) (lf 113365)) (lf 213313))) (node (node (node (lf 9710085) (lf 25812607040) (lf 9710085) (lf 9710085)) (node (lf 14641550861) (lf 14591109146664) (lf 14641550861) (lf 14641550861)) (node (lf 31325523653) (lf 7331286930716680) (lf 31325523653) (lf 31325523653)) (node (lf 16042568028328) (lf 8599303288299562) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 18427031853578) (lf 27431596108) (lf 18427031853578) (lf 18427031853578)) (node (lf 32662972051) (lf 13769696645184) (lf 32662972051) (lf 32662972051)) (node (lf 13040393801) (lf 16792278822924) (lf 13040393801) (lf 13040393801)) (node (lf 64349396) (lf 7331843665856572) (lf 64349396) (lf 64349396))) (node (node (lf 41758343) (lf 25807614016) (lf 41758343) (lf 41758343)) (node (lf 7664849433) (lf 28369779724) (lf 7664849433) (lf 7664849433)) (node (lf 8670640303869078) (lf 6697282644239380) (lf 8670640303869078) (lf 8670640303869078)) (lf 206089)) (node (node (lf 30781297317) (lf 14588961663000) (lf 30781297317) (lf 30781297317)) (node (lf 17480567057582) (lf 16247776925758) (lf 17480567057582) (lf 17480567057582)) (node (lf 17622443342040) (lf 17618535745572) (lf 17622443342040) (lf 17622443342040)) (lf 210255))) (node (node (node (lf 43848327) (lf 42807320) (lf 43848327) (lf 43848327)) (node (lf 89647) (lf 34136456236) (lf 89647) (lf 89647)) (node (lf 8177645701663880) (lf 8389841758244872) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61707947) (lf 7331292567861298) (lf 61707947) (lf 61707947))) (node (node (lf 27821153927) (lf 58803808) (lf 27821153927) (lf 27821153927)) (node (lf 16020005) (lf 7895344989902920) (lf 16020005) (lf 16020005)) (node (lf 30253879953) (lf 16245742149644) (lf 30253879953) (lf 30253879953)) (node (lf 13237654830239832) (lf 17624179203132) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 14863981684872) (lf 55648340) (lf 14863981684872) (lf 14863981684872)) (node (lf 25952604825) (lf 16246155302932) (lf 25952604825) (lf 25952604825)) (node (lf 59093657) (lf 17620142170132) (lf 59093657) (lf 59093657)) (lf 220441)) (node (node (lf 8104935923207842) (lf 6767377853209630) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 67470013) (lf 34423815796) (lf 67470013) (lf 67470013)) (node (lf 120515) (lf 17616120341542) (lf 120515) (lf 120515)) (lf 212315))) (node (node (node (lf 20573393543) (lf 26216558632) (lf 20573393543) (lf 20573393543)) (node (lf 45960847) (lf 26889195566) (lf 45960847) (lf 45960847)) (node (lf 29717011141) (lf 12666410125324) (lf 29717011141) (lf 29717011141)) (node (lf 17074789935) (lf 6697974670850104) (lf 17074789935) (lf 17074789935))) (node (node (lf 54862479) (lf 15413601681432) (lf 54862479) (lf 54862479)) (node (lf 8470687271) (lf 53538892) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523092) (lf 17614503431182) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34560931575) (lf 17623375990852) (lf 34560931575) (lf 34560931575))) (node (node (lf 29577262228) (lf 7470652178059288) (lf 29577262228) (lf 29577262228)) (node (lf 17070637) (lf 14525087119402) (lf 17070637) (lf 17070637)) (node (lf 114331) (lf 6485628801799204) (lf 114331) (lf 114331)) (lf 197931)) (node (node (lf 24874667685) (lf 7191377027829790) (lf 24874667685) (lf 24874667685)) (node (lf 27567426181) (lf 8313700577454088) (lf 27567426181) (lf 27567426181)) (node (lf 64344805) (lf 17618536269862) (lf 64344805) (lf 64344805)) (lf 207213)))) (node (node (node (node (lf 99979) (lf 210303) (lf 99979) (lf 99979)) (node (lf 31587128971) (lf 23397948456) (lf 31587128971) (lf 31587128971)) (node (lf 14112034373) (lf 17615038731272) (lf 14112034373) (lf 14112034373)) (node (lf 64868007) (lf 6909079025907754) (lf 64868007) (lf 64868007))) (node (node (lf 3938827) (lf 14045659568200) (lf 3938827) (lf 3938827)) (node (lf 45437585) (lf 26891292726) (lf 45437585) (lf 45437585)) (node (lf 27836386959) (lf 15965762901004) (lf 27836386959) (lf 27836386959)) (node (lf 64875251) (lf 8389848200695864) (lf 64875251) (lf 64875251))) (node (node (lf 55913093) (lf 17477333482536) (lf 55913093) (lf 55913093)) (node (lf 8668436978558102) (lf 14523736024072) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111303) (lf 6274108103346196) (lf 111303) (lf 111303)) (lf 201607)) (node (node (lf 18979) (lf 13764327936024) (lf 18979) (lf 18979)) (node (lf 17062190623) (lf 15971286831160) (lf 17062190623) (lf 17062190623)) (node (lf 65119) (lf 17616925126692) (lf 65119) (lf 65119)) (lf 220481))) (node (node (node (lf 43324037) (lf 30115962976) (lf 43324037) (lf 43324037)) (node (lf 14645746189) (lf 44101672) (lf 14645746189) (lf 14645746189)) (node (lf 29180138181) (lf 17617454659592) (lf 29180138181) (lf 29180138181)) (node (lf 120427) (lf 17623369175082) (lf 120427) (lf 120427))) (node (node (lf 6316367371) (lf 54085198) (lf 6316367371) (lf 6316367371)) (node (lf 32527697042) (lf 27430787136) (lf 32527697042) (lf 32527697042)) (node (lf 21273161) (lf 14318905096204) (lf 21273161) (lf 21273161)) (node (lf 126583) (lf 17618542037052) (lf 126583) (lf 126583))) (node (node (lf 6564361) (lf 14183093541960) (lf 6564361) (lf 6564361)) (node (lf 17068569) (lf 29985120268) (lf 17068569) (lf 17068569)) (node (lf 31765077) (lf 6627326216400916) (lf 31765077) (lf 31765077)) (lf 203021)) (node (node (lf 8033879178167428) (lf 30104666136) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 98881) (lf 16795923703876) (lf 98881) (lf 98881)) (node (lf 54887) (lf 8319476771639332) (lf 54887) (lf 54887)) (lf 218447))) (node (node (node (lf 52240007) (lf 13770109259806) (lf 52240007) (lf 52240007)) (node (lf 8468059663) (lf 7893829671742510) (lf 8468059663) (lf 8468059663)) (node (lf 61709003) (lf 17624970881032) (lf 61709003) (lf 61709003)) (node (lf 12814616116631596) (lf 17617465669682) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 23529856651) (lf 83576) (lf 23529856651) (lf 23529856651)) (node (lf 30700069) (lf 27701320776) (lf 30700069) (lf 30700069)) (node (lf 15421268398224) (lf 16798721298444) (lf 15421268398224) (lf 15421268398224)) (node (lf 13237654827085880) (lf 8177093504442430) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 14868143220872) (lf 73848) (lf 14868143220872) (lf 14868143220872)) (node (lf 13219017609368) (lf 14524548673572) (lf 13219017609368) (lf 13219017609368)) (node (lf 47691) (lf 17623900280852) (lf 47691) (lf 47691)) (lf 203041)) (node (node (lf 86569) (lf 6767927609027614) (lf 86569) (lf 86569)) (node (lf 101059) (lf 12662652016648) (lf 101059) (lf 101059)) (node (lf 8530729332999330) (lf 8316178505166886) (lf 8530729332999330) (lf 8530729332999330)) (lf 215393))) (node (node (node (lf 27017941639) (lf 12530341407790) (lf 27017941639) (lf 27017941639)) (node (lf 62742159) (lf 7473266470984750) (lf 62742159) (lf 62742159)) (node (lf 15146256012484) (lf 14315683858444) (lf 15146256012484) (lf 15146256012484)) (node (lf 34288279215) (lf 8386824543696952) (lf 34288279215) (lf 34288279215))) (node (node (lf 13380115) (lf 12528188943390) (lf 13380115) (lf 13380115)) (node (lf 25684176563) (lf 30118821966) (lf 25684176563) (lf 25684176563)) (node (lf 32940337813) (lf 8175437794537486) (lf 32940337813) (lf 32940337813)) (node (lf 34291441343) (lf 8319482677219408) (lf 34291441343) (lf 34291441343))) (node (node (lf 81439) (lf 23125317656) (lf 81439) (lf 81439)) (node (lf 17071671) (lf 15971283161130) (lf 17071671) (lf 17071671)) (node (lf 128715) (lf 8174478674646052) (lf 128715) (lf 128715)) (lf 212269)) (node (node (lf 44387977) (lf 8950595645378590) (lf 44387977) (lf 44387977)) (node (lf 30789700229) (lf 6907425195051016) (lf 30789700229) (lf 30789700229)) (node (lf 62245573) (lf 17623904999462) (lf 62245573) (lf 62245573)) (lf 213361))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4989a62785ca62957cb2fb8d690e4d64e1e98356320839215c82067a9439332098022f4964e1e9986e1e698825f283560cf85e6180981a30783ca7d78ec640c8eda0e4839a1b280a260c814e5f7439332098020cf8eda0e486ca12b84ce60c8d12628564f5f2835632098020cf9f5617985fe18098826069f62593989a2f48c1e0f283663b190323b6839a0e480a212b84b213397de7c59831593df5618286060d5964a59384227e098a63519ee22fb820635c86c22cb8aa67d48a097e0c356320980217497ea081857e2e38b9e1088c697dfc42231c5ec73078c5d5f2c4565f29ec661b57cb320980211c97c932fcc8632f5f7b1e684f61555f7720980497dcc14205c5f6f1ee89e21f75f5f32098020cf9f5d160c3561605f6b0d58b9a2ea83ba160c02a1605f6700980360ee8b9e1605f177c598a17d7df5e0d95f6332098027d7c0665f25f5b04f81617d5c35615c8c8260082065fa835615d8d4617498a57d4de8629b8c2e31c589f2fb989d7d3caa229b5f4b2808d797d1c6021ac5f4303183b579fc08a79f5f3f3238ccd39ed03639e5f3b41090157cdcef639181dd38cce320034e3f38f8e7a0584e3b38e800d7cccc023335f2f32a8b0978bc7ba2f789e21f84eaf0d29e2d396ce5a3ab5f2b2bf89050e0c34a2fd83817c9c34a0e05f2330c8c69204c7be2045f1f3098c6d3bbceee40c8f457c6c0ba0ec5f170538d113fccc0a0dec34a0de4e4f3938ff17c4d0323b65f0f0819ee13fdc34a0238c0e0e04ee33098c69391ce463b84ec33fd8ec1251c7c202f894630d88317b5cc923258b097b4c2e22c243870d28c0a35183860068579627cd4635a4d370d29ed1320c34a34d8c82614989e7b597e97c2cede3bcd0363bc58930fa834a1369f0a0df8b862e298917c2c01200583b22e684497c1c4da1115f030d280160e15eff0d283857bedeca39d5ebf0d29ebd7bdc7be0238c0e2025eef1e88dfa38a5ee71ef808e303880d7b3c34a2fd83797b2d0323bb589f34d834a7b358930ec8026112490f2918645240c90e2b8890134dc34a127849a121989e61b97ca60c9ee634d98921ef8c0e0e0840610398527b297ea7bd9efa2039eee7bc5efb28085b66295ef31ef9ef22045ef708185866115ef30128b3223089057bbc02a20982422ac88ad7b2d85216c986d3fbccbe05c8fee3a0cfb23a05ec32a88feb2cb8a0d3d3ce7e38dd0123d34d375f2806a127989e2378bd61ee849a61b848660c9ee632184560d28d360e08b8e30298a632f8fea3918f4e1f886ce27898467b297e934dd7ca01a849e62788de126848660c8142115834a0fa840e606989a3078d3638d9ec134dd89e2f587ba321834661b8fce2e086ce34d984615f82067bac20e0b95ee705084560d2801a013808e02198925fa87ba2f588de05c8e7e3918f4e1f886ce27898466299ee3351857d320c4060d29ede6249ee20de80865fa97ca013801a00587ba0d28b8a2e38bc22fd8c02302989a62798a623789e21f88f463d38e363918eda3f38e7e320983234ec14211b8171320c44a12b84e613884da62897de6068c8230680a20d08b820e78d3a179857a6115ee310183770d283757b7c34a0238c0e0df4ecf4048ecd7b6ccae056844d7b5c58e17098466299ed33028d4615f801a0e15ecf02183760e184062e38c0a61498a616498467b2c20615f5ec71e986f57b0ce7605c5ebf15c85760068b8e0e14cdb2c78a9e2da4cd73358b8a3365ebb1288ccd077c34602884b60e541db07680260775eb73518d717a9d80261b85c65fa527f49f897e7a9527f7a9896a49f5eb31a5866a1a692dd7abc3567aac2ce15f5ea37a89e1d7a9d29225c9279524c09a307839550bd42e31594917a8de263459e294fdc35679c804a08182e94e5d56e19f933d3d8ca3a28d82d20568b09052ca3a28d814a0548b09395d01e4088f3131ecc7a4e58c524fd4e53409902a3948e563d88eaa2188a2a0a35e9f4099e9b4028f617a5cb462aa89ae2da539f0699e8931ecc56313939d31dcc7a2e18c757a4cb462728a9e29b5e8f2d1898e22e894d7a2c2ca0c35e572d29e557a1c88a21b8a6d59ccca6342566f59b967229b5e831608baa11448b30b68049229c8b228f88a579fc7be2808c062045e7b0d28c0e0e14c9f3288c9e2c25e7734f8d6979cc2ce0b4804979bcab20ae5e6b3ee9e6740e8f89798c34a0d38429797cb4e29b8dee2c24f7f3958f7d796cb4a20788ba262894d795c81e2554b672d189a22c88b65794cd4e15f4d133298451343cd122e68d0d0afcd9e1dd42ab0af8a460aa5e4f055844d792cbee3195e4719486fe790c55e17e5e3f1ee898626087d978eca9a19d8db5507cd1e3469d914dec2ae0ac81161ac52d349b92b20ca92152aecaba4f8959a0c993292aed2d250783224de4a1b2718a1a2ae89ed78dc2ca0c45e3378c867e196952d78cd32a194931d4b4c32e0ca92d178bc0860e158fb08185795ffc33e0d957c75ff806601697c55ffd8fa01497fd) (ReplayFast.packedGroup 6 0xe7c3420e7443b0d184391f6c7ba1f647df1ee87dd1f5c7ba1f547e31ee87e127cc9c627c491f2ce891d27bc9c627b49e727189e52cdcb362d64de32cf8de10c1cb420c14de72cf8de5377cb3e37749272ce8925246cb3a24649232ce89213a7cfca3a7400f404800d399d0123994fa340d8fa138ed03638e4f4b40d8f493b2d0363b24f6b4028f6928cd02228c4fab408901d3e7d03a3e7420340e82013d9d03a3d94f0b40e8f093bfd03a3bf4ad74108ad53c7d0423c74f273c98fe53d4cf263d44e9b3ec8e9939bcfb239b4b8340c8b8138cd03238c4e8b40c8e892e0cfce2e04fa73f58b813e8cfd22e04ad73ea8ad53e7cfae2b54a333e88a313a7cfa628c4e433e78a31080ce9e080400f390800d84ecc1e0e6c3420e660572cda05584dc4462ea844200d857d281caa22ca8a0584cc2ca837c25a0c44deb2cf8de978ecd8a78e60432d1a0417f5cab28375fd32d49fd57e3c9ca7f45e2f01c9e2d7c6c3467e35ea70d49ea57b8c34e7c6539f2d4939d7a2cb527a25e530d59ee1793c3567944d130d48d11200c7be200480f1ef880d354c9d235458470d49e4d0dfc34a0df43b70d383b50eec34e0ee44430d484412dccb462dc4b6b2d18b690ecc34e0ec43af0d383ad0eac34e0ea4a172728a15282c9ca2824a132728a11232c7c623248071ef8805202c7be202494f2d2894d2ddcb462dd48331f08831114c35211444470d48445113c352113444b0d48449254cb4a254494b2d28949255cb4a255495b2d28959384cb4e3844e032d38e01382cb4e382580332098010e4c392611457f0d5857d15ec35615e45770d5857563ec35663e431b2d483190c3cb520c343132d48311381cb4e3814e0f2d38e0d83ccaaa83c5f8b0d39f897b6c3527b6589312198912d9caaa2d9612f0129fea09582ad84acb262dbcb462aa8b6d849c08223f61230b282721d6831f2d4831d78dcb5278d48232088a6d847cb320ba611b00a8241845c8ba24143172d48315844e06a36d61072d3a105800c762800610f2fb8d66842cb9e31a610709c876278d61032cb823e0ba60ff17085d26ca422b0ac82ba08aa0857fecb527fe60f32d1a0f183ecbf631b60f73e28859069c19a069804983ccb222688b6983bca6622b60eb2d18e1e2db60e72c8898e23e4e573958789838c98634b4f5f4088f5d837c25a04682ad836cdbe405903f4108b3e40f8de1811cdca811601f2d4881e266a01d835cd8a36f5fcb2d487627f249eb27189e9834cb462db60cf1f39ded832c81a21860c71f38859392c00e3ec8e49830c3e660360bf0aaa0bb0ab82621ac60b729982ad3a9de9a3a960b336f8ce2828e0a24094f933f28f9182bcb462ab8b6d82ac0be0754f6f4108f6d829cb3e361a0a57fdc3527fd60a73398d2e37a9ff23fe4a072728a05828cd2e401d00a4015bab6ea9be61699acd827e08e36d463b22e8b0918dc63629a8639826c2360988aa60ac609724e81d9800caea2b6a001824c11a79b608f7999019822de720ba608704180ee01260831a0878981fc68281ecd6236d5ec32729ec181dc6de81ccf123c8d03a3c84f174088f168174f0f4108f0d1e5cb260b28b520968aae78d8b6e1e582f17fbcb2e7fb606f36d9f3b7ce8f0d81adff24054f9b4108f9a28c60673648d9a2ef4feb2d3a0261d58a6a3814f432728fe93cfcf423cf60634138f7b4028f79817cd8a1979e41816ca923138dbd801c2ca80160572a189862d6605330c8c6d813de720bc604b06f8049811cb3e36387263785f5f2729f5d810cb2226a8b6980fc1ea0ae603b1729b2580dc5fa80cd0223c5602f3ca878980acb4e1d58e062c18311809cb4e1d59e35808cdd23738bbd807c1b62534a0f2728a0d281c7e6281601b2cc899222e88fd805cbea3334fc72728a0504ecfca3f1413704d801204e6013309a00f2fa8c6d802c65a17e60072d48746800c2720c45fff0b282f14e7c26e4e75ffb0b6819a0c35ff732684497fcd04240f5fef08d82ed7fac23208980497f9c55e1775fe32198f8b3e2903a3d65fdf09682b13adcfca3ad5fdb3f18fca40a4cdb2d18cd97f5c2da0c4436701d83657f4caa22cb8a093b6c0de3b690323974c433108c3e29b5fcf3298d057f2cd9e3815f430d38c427d05f570d386b21878a6e3109f557aacbaa2ec9ea97f1d02a3aacfca3aa5f4b3019f497f0cc327efcbea31a5fbb0e49846320858a6005fb71158ccd7eccbfa3335faf2fb8c697eacb9e35a5fa72ea8d697e8c1562c25f670d59f657e7c7820c083317c1cc9a7c15f9b2ea8ccd7e5cbea629cc321008c695fac7ae1bd43930e49852320980216e85be5fa9f0e6295f930d5862230c840213a83ad7c3c3567c35f8f32284c605184397e2c4ee30c84027c65f8702d8a6d7e0c20615cc35615c5f6305184b610e5f5f2c78a0d7d5c0c60ec5f530909f172cb82f17a9c14e1388449628df123b1588305798332b882f1606c3562e385795f7c3ca606564f2fe8d690e4cc82600964e1e9986e)) (q (ReplayFast.packedGroup 6 0x2d09322087824a4959e9654f883e3138a265ca8e162dc895e26aa0f6550417f29ca2c61a8817e4f286a21ab817e080854649442030c9932105fc6ae73388468b185fa35b86a27e082121938a1a05f96120c9937105fc6ae19383be027c9c60948b42362a2fa46a937e46c8d6215782c61c8a05e7318f123c687523c29e660808eaa3ad8e9e5469fe617889f286a830605f8366017809e32762fb2c4825235889ee3e18f0e8bdc7228174a1b211941a3628a1a5084a7317e8e161ab8b268348a722dba2c673386a2084864e151921a47d92564ab8d8a0928b42358883e4a262f3078899e0744feb3fa8ae67ff62c717e87b23fa8ae61e99ffd704d54e543855e704451314484418accece39f5c131c7842e7045ccf15192bd17ec6ae1a89cce35b86a27e086ae084864e8a485fa5cacd8a361956117ee28a3588a7e86b8db62b090164068f0e7fc9e6627c87ca5ca82ca8ac956250a855e093872217e62b3378a0461cc93c98abca468344f178ac8d8a8ac8f168a4a2ae50862b38a495528abcb128ac4f1709487228b18ac23c5904a378a2ad846c01284662ef021936b3029efd3a8c7261cb87324ea4dbb005803609048472a2936920fc9c620f8f863e59e663e68e5a406828e2118db9286cd628b54843022881120fc9c628689f2210828e3a88e5a3e6902e20f484321088523e6901636e62eb80c904a811536b29f8a9a4da62e72c689ed8b8cc2e30a8a6d7f9c6ea7f962df2c6a08f82389ed89dc98a23f603b89da2de80e9cbd8b7c59e1699b5d89ddb9689d9db18b6cd8e40fd03e2cd62d72c4a1ad8b4d54e506873a58862cf08182418b2ca7e583cd622c6a1ad27ac7ce27a54174db960e0c994158b1e2b28b0d6128afd3720c99419844e11237862b329fa2be362a2b18afca7e5588d62361a1ad8aecdb68addfda2cd53273618d8a4c962b3358a1ad4acd1f248583264ac62af5888b1258a62ab0c9942589dc59673a60372cc82f1733c64e80d93815cac9c629fa276558938a362824e78e855e86b901640a972a7338b122c68f9a3aa962a57ca1aa83c8842575627729f8d8686b8db62c48b1a405901a40a9ff27998eaa37889f27fc89c68a2a0461be8b3e55495421cca0f24f2953e0c4824689d828d8a9c72681762a3358954d8a7cd624dc629b834878e29183118a5e06a811561f587936d8a2d3224e0938a3628a7e358a28980dd55a80d962d587d54a587a0378118726093855e363a0358a4d3725539622586824e362a0461c9855e80de036412628f2c18ae60ba628b844a0458a1c7aa1e39aa57e3c1221aa826279b47f71fd823e7e3503f40f8fb504ac01604a628329e8f6989fc14e012627b24e89bd89dc8423e65f333269f313acceb2249627316386dd89bc7c62c2483f20f8db989ac75233f8e0d862c72e86262673618db5898c51e342625f13c8d09896c69e3148dc1895ce361f647431d083b1894c0120ed624f3d48ed5892caae88f62472ff8809890c2da070830d88fcb268346227279a08e36b48633ea8f5e28c8dbe2188246193a22588ece9e40a623716f990d792cbee7ea9e4988cc8c2242622f3508d6988ac65e36d622703382b9888c81e252621f09882b9886c0fa885c25e0ab6213314868a370620f1449671882c11a0aa62072c08905880cc0620361ff206903984fcb1229d897a1f3a13d87ec1ae01261f7022880d87ccb3280688ba87bc80e2ff890587ac31e879c1be0718049878c1160aa61df0969ffa4e79fe9876cc0e20461d70969e89874cade0bb61cf29a82b9872cf7a3f0612f097a12d871ccde38461c33238cd186fc7ca3558fc586eca6225661b71d8831186ccf7a4138de97f8c7ce2c69fe227a61af82789ed86ac24e196828d869c91a8188ddd868cb260bc619f79989ed866ca6a0c4619702282e9864cafe242618f36787623846187361a1853accf7a3ac4a8f2a3821e79a618b3398de5861cce237761833618ddd390c9c622b88a620587ca3909e66279617f01e81293e2cf8a2794c9f38c8ec5250cc9e25088c9835c676835617b207894d85dcb267a5426b09d826985ccb32822616f0c6831629a8b063844f6b1f389ea2388f6a3e3616b3c3a05d84fe13e27a60f72c687ce83d89e9859c2ca0ba61633df900d857cb26822615b0998049855cb0225661532919e89853cc06202614b05e81f5851e08e2794d7b22e894935bcd7a2e38d6d850cb262da5e6b2c48d6279a613f7998fba2cd60ff2f497fd79acb3679a89ed7d8c2ca7c1cb2e0ba4fa73278d09392ce4a3e95ef33728de17aecd9e3815e832fc880979ecd1624657eb0e88645410d04236b54930239e79410ca26216503b22d891940dc08a20250333388919408c00e39f501f3b48e8205d501301e8082282500b09d8fe702c8a6d09ac26a0124fd70229ef108acaa608a4e532a58e513f4c3567a04fcf173a0fd0d9cbe60d94fcb0d39f053ecc3427d84faf12897e9324cc927ae4b5b0f594910e3c3420e343970d08395) (ReplayFast.packedGroup 6 0x8e1c09603563838ac81618dfce82058637b0c081858ddc09a8d8637330e83b112fc4be05184398dbc09a0e6636b02884d28d863670a280d58d8cc220e5635f2d48ea18d6c0a23078395476d1fa48d8326476635730e9ee128bc5b216e9b5917ddb6216f9dc517cc5f628b85f18d4c06a1f68f4e059634f01697fd8d2c0c602e894d8d1cc9a1239ea5898cc8e30e893a898634301997fd8cfc8867bd633b037a3373d48e718ccc74e733632f2aba0418caccee3796327206896e24763232ab82b18c7ca6a3808e0630e851a18c83b98c4e312579898225f95c956ac98256a631b25a897256b55ab25d898656a63173238cc98c4c98226195b58c3ca8625b8b35862cdca862630b09c87460c6630741390523de813a2468a1e2cd61b33389032363a1b108ecaa6041823a0ab630308d9f058bfc0822fc888e202545f3148c4e51752df1a2865e1a392dd35fcd8635f62eb1498d056bac4e6112581f08d8a09601d81e6cb9ada0f39805607daea0f083da6075aeb61583c66ee592b20d8c6550bd432314942d63ad8ea6ba9c0e11c99296bac45a117995163adaea6c5846663a5afb6be9b4a117997d6bec46611698fd64edc4264e84726be5b036c0a2ea64c846263c62eb11ba2e96c0d9866d4845e7125943650846611c9b01650d94211699058beca8a260a2b943bd0ee8be9c5611999998bec46a11f993543bdd6270e846e65d50eb311803200887be43b812622a8c4e43a62f7664845e71462eb11e9af18b1c09e1ae62bf1699ac18adc4e68a962ab8ad8dbd8a9cca6111629b04380fa0125b1b1028375655e29a6c6846211799556c6db1a11b98e98a6dc166ba847a64a62931959b11699da668a49b221709a3d8a4c5be16e9a75699dca269985d26c4628b30083798a1cb1e2a7a0d188ec98247a60233828e0e366a02186ac2ca840939e069878e0805ef33619ef1866cb162cd615b2e58bba35a606f2e48bb635a604b1d581a57bacb162608b3572bcb1625e8b35704c1ca070804969bc0860238a09610cba22eb8d09542cb8a34253270ee8d9a30e8e114aacb2e3f14f1b2b38919396c2667d89e360b2831608f826e8124ddf35a8c062824d7f36da06a3774a8f231804922ccb9a31942fb2cb823e0be42e72cb9ffd069c266069420379c9f15069c1a606ac2660c6831609b88b1067c19e06a8049066c2e62ba82f905fca4629988a9042c82e06b894d027c10a0668d6205f821e02786ae08088462c489ee799901a4aa86a278e88463588b1208789ee3e58e5a19383267998d7e0a380ce40693ca78d8a462998a8e370895e311885622b953d35fc2460939e364f2417f1ec86a21ab810a08088460668d6e4aa817e3c68d7e4c9a28e3814f1b35886ae1a8864e36d90163c393228278f1a73a826615c52ab1e7819a04286ae05f86a219392aa8a286a205f820204286ae211819a1e792aa1d5950a4c8561f2ea8d71542d50a4b5554b1ba9cad542c64e3628d62505e06e3ad52ab358821e35b9ac1066c6ae02786a206692aa1d5a2bd4aac64e8a451930948a71066c09e05f86ae1a893720c9941a4ab82ca099831606c819a0b986f2528844215c9c11042deea1a886ae05f954a4db918e464864e50582ca15792aa4e7961e1d582660c5857206c819a542804a1c7810a69b827e61054177ba86ae0809415099c2d609983117bac09e05f86ae1a89382556821e8aa82ca157a15a1e383120c5826615c9a6e1c792be06c9521027c202589820202796113c5e24e1f6409f0ef86a21ab817e080a19a86a8d6e08788461938f161e99422554809e7ba857186ac2021a89552866821e358817e1a8855e35b9a7615c820a0b5879a0c4619b1ab82024df615b0b282e50bbc2ca0bb609f157932181dce6e3f8602b24e89b9248c8b62485fe72bf8e0979ec26e856503325f88b620690313dac97e22d9e7a3da5ccf06c8315178cb221785cc7157872281d8eb55acc99e2dc55fb29f8a924cd4f073858f05544d5fa33a951146ac74e06c83193c1cc9e8348a42291a0293ace23a36f4e9f2aa89ae22b4c9f2ba8ae61d5a19a1d58e05286caaa26b8b75178c9aa2dc45df0738315080c6a21ab817e0808a1a3278a7e36285e22c9864e358855e3a7821e0938d6e5ac9a76177883e15c8f060b38f0e0bba05e1ea87222db93f93a7cd6229f8d8a1938eb23a78b1a46a87ce46ce09e2794f1b4b58eb7094a2f53a7cb262dc8a7e27185e23ad8d8a4b593562d082521c8898e81793663c6881a3a751ab2c98eb23adcb6e4d04eb3385a289327c20205f86a24ab8b2617882fa2c98b461ea878e1bc8b7283489aa2678a36327857615c8baa35380360b388ca2c24c9f335855e50694a2578872232e9cc129ce2ea8a94a1b28685464aa4a1b1ab817e28682010c1ceb20c14a1b1788b264e0821e50987228a182f9177da7617785721b882ce0bb42031a8955a1a8817e178820255345fb2c982e9178cb260b282ee1eaa299080cd6229f8b261ab86a219393ca))) (q (q (ReplayFast.packedGroup 6 0x48a650733aa5028588d29940ccea24864ff004801607464fb08b823e01264f72a48b1a1f38d6288964f322d881a87164ef3589595730c2d20bc5c177059c5673086ce7585c1793b9c4a1b19c1593bc6d21b29cb193adc2e36a9c81939c7c22738a6d938ccba34a614729fa145937cbea8ec64db506832a58464d713c84ea38464d36078aa6853a47584bca4684b64cf20b89b1932dd2a75388de65c64c728d8a520ac60bb2ac811a82ea209930c2d2231815d92fc3560d3864192eca4e274857e19060b728fa0b590fc11a90fa3e94f3c7064f3518b22b88a22fc8811461c236461918a7fa64b72ac82ae0ac81221ac64b30b3835615e8bb679c64af4ada4ab0ca921981eca7e81e64a72ac981e08d88860ab529f260896a4a760b34118f221b74f9f2718b1a3e74f8b361a0b103acf8a21640e7039800203a4db336c8a2237064a325f8c4e7f8649f29f8d62926cdb64059ff291360633618ce237aa06224864932c68a7e92460a33588a7e314a0a288464979239cc75708c4e2a48b421a095f6553881a1b98d8a0949cc62b28eb1923c68229f8b1a358a48e924cc4e1f3a1478518dc1923c6823588a7e54f94173629415922c7061b99d5e14a86f5921d81e91d823a853648309881161aa82b95fac75e36782621aa97e991fd0ce434804991ec25e03f82ad46cca922c687ce35891b191dc2363d062af0c5831a2baa2ad587cb8a5876473266a179871cd863728ce28694d933678d9215e560f2aa89962da4d332a6821e5834ad73138d31246c81a22d89c62c687ce2168f563db8ad62468dc6871646f1288cd591aca3e2da5e9f2838ad235587ca3709e9e216646709c875a78d64632678b6a28f8a462538b020c3645f2c689e9496c6fe1c29259916cc5231392e54f3c6fe1c293cd915d1d60ca91ed731c2c6731625b2a6a25979aca8a79a5fe329e9fe183dca7a83d5cb73269cb58c6c9768c64a2f1708a2d835ca9a83556b32c996b18e6cb128e646db30186d9914cc267ef631f030a31d6bacca66ba5b1b01f9b1957eca9a57e61b709ca1b50d9c33e0d94fcb1238fc92b4ca9e2b4644f372870a378644b1a982628c84de33618de12a3c956254882e2a3605781589863f0900634c5f4f2729f4d250cb0a054894121cc0b221c8831910c25a0ae9ffa821640b1ef8bb62e48b2e9025ccf0b29ccd44bc2ca8cc4fbb9108fba16d85ca6cc4fbb73e9da616f9b511d0c5421ef981e2ed8b9235d912e15087be6078bb62e48d7609887423ee8a420ac644743e8cba45d64437529b8e16b9da590fcba22e48c6990ecd6246647432ed804615f8fba2e88032878912e190874218f512f3ee8b920089efe2ed804615f9a66157912d90dc7a606664330b79b0190bc11631b5deb2eb8b92333a4293eec2121ef981e4668fba2c49dea46d4fbb90b87be4708d6227b9e663ee9dea46da39a257a3e6455a13e8c39176806918177ae32e2c9a24a45d9e963859de990bca7629f8a7a469889e453642b2cca405908cbb62e48d75607cb2e6076417905908d839c7be1f1a0e5907cc4e41c641741da416385a41e90864272a78b1e3f163ff1f18bae1f08ba2267a3fe2536423227a41a45d9dea466641f1ef87c62c889aa23e641b1ef8bb62e48a9e2c7a409227c7be1f08ba22e48aaa26b889e228811e31a5deb47491c21ef8bae2e88b92319915625f87ce3139dde26791823408ce277a64171ef8ba22e4a2861788a1a31991c24669176455a0cf313a0cd904cb22834640f1ef8bb62e48aa6902cd6a3f163ef3758b0941dcb922eb8cca1ef87c62cc88fe41d89aa42350772eb8b923328b3233386f2150819a08487be8fb981e41d91b5901c7be1f18909900c1228fa63ff06e8d06252507b26988fd41dc7be1f1907a4208a7e79a895e26088fe41d63fb6999a861629a498fdcd0625663f3102837d8fbd07e0c9905d8becb168be63eb1ef87c22ac88a96bec17e79b593b6be99398a4c35a6c08476650515f367a291451d15e259897a451515f457896e450581f2a9981d8f9c7be1f0811a2ac88a18f8cb2e28262930988a6d73fc32642a5cb71238cd1727c55e8a45b1f6c79c9e6cd859673f5c9f16285866d55b1f6c79c9e16b9cb58f7defe14e9f258f6c1a2231894d3dae0f63e18f6e3da639b29d8b352b4cb1e28246db280880d1b5c6da2b486d5144c14e14462972a6a296835635f52b8ce2527511b8e6872a8d75117445911a2ef63d730c83ea2fd837e00483b18d7cb4e2d4a39a1c7a35e4f363d356793e60c9932d5dbc44211180165db4cb332c8bbd2d6c3422d663cf02b81258f2cb9a11252c70cb92c55dbcb8a0df566f2958a5a2978a3a5db966d5c4d712117968d8f1cc320eb63c32fd841a8efc07e0df63bb037a3b739b8ed18eccb9a334576f11e976d4f6defa7c653d34f687ce4f463af1c893e98eac1428e9cc8610e63a330e83ad8e7c0ba0ea639b2d38b528d793ba1c894c98e5c07a04b639302b83b18e3c0ae0ea638b30c83b1) (ReplayFast.packedGroup 6 0x89263f791282121a9a09a0988aae0ae8b262daa3f607ca2e5402c2d22be826292fa4e64029fe98b9d2ae29f8d628b99e66406a21248e5c9751c868a73d9c2a1b39c958fdcaae892a44a08982621a9a3f60ae64f70bc82d279ca2f287663f71e883fe78e61db2e887c22eb87c68fd61af3138c52518610f2e58ba631a45f717d9d094bcca7e86b410f4bc961229f8d6204382128b99e66406a21251e85464ad60cf0988645829c48e335410f0438199822c0a6074410f4bc873e35b87ae04386a61e396125548d621c89dd9043c7ae4bc8d6e1cf88ce5848d62755868a197947a5549f8e57287ce77e880608c810e0aa5e3b1918636365857d4bcc73e949873e1e9981e2a9a4763018b2e90382360aa82b2020825e4bc542f1fda47a4bccb2e35a8bba822491b08d981e1ab82aa0488082934473f4bca10e1cf8b264dc8a7e50b8e162dca0d22db895e290934231382c624693665ac91f5246c7ce2d0881a246885a1d48f564c38f6e33a8182249542f4bca10e1cf942e85d91f550bd2f2843873e4e28d864dc9342313a4f51cfd42e2c9a1da50b8b2638587ae1ec873e78e8aaa5838b6a25792c22a6923a4a98c521a78f8978ec8ce9728c764aba5be4a2473f1ec87ae3858b2614e852e8298aaa5838b6a25792c2493873e78e60a7233a0ce972a5064a2924e313a0a5941d62297095d5876cb6e876813631da5ad876c09e96760cf25f928978ed2a678e924d818c08e8765e3b060a06150be1761518c7614d85422c988ce335942e972a5d22dca0d25ac895e29082f22c182d2110a5d61e68e069739e3a8338cba43b94ee56f830294165d731da4ca1a7947296f9461974c8ce85d8546150942e9728cd631d8e161eca5ce96f94625258c521a78cba74e65cf51c869e973542f2338cd631d87a61eb868e7519d4e32e942d973ca9a51c9622314a2dd96fcc4e1f3a5be74765cb201808a06665c73268451970c7ce2338cd652b8cba748a5bf0a0828a92864931a3a49196cc68e8b765af48e928a31680d262c659f1a38d6e755a58335892ad843e10e4df62df3618dca1cca0d9843d2f2843809e211961251e8d62087a2de884657f2e28b9a31a65670219f2590dc89a31d625b021a55d843d2f25848d624ad92f24df88ce150854633594a651e8cba314869e752a10e74e52f34bca2861eca2861e8a57e336895e8a18e16896a56614e85264b0923a96c924d774cb8a2e38dd54bec20615f52f34bc937e4be87b21e692b6233854214d8cd6529951a32e872a77452fb3558b2e1a392b623385421518cd6529947a32e8c5296b52f34be92f1680c3aa0eb80c231053237a09e4a90952fb8a187b2336895e8a18e1623387ae1e8a25a960823e08ba56614e85264c8938a4bea5b24c3532314ea2863858cda1e893221eb868e9679a029099e827508c5248e5a03149853a7c39fa6956a43618d8b862fba2ea7b89b1e6808d16742830267f659f965a5769639d026ce857e1659ca1959c8ce335a5664bf938a32e87321ba9d61959c68e4908cba1ba9cf990dde5235a86362e78d3e0ec80c218f625b8a187ae336895e3858b2e233a176267854615085360be8cd606682f20b483761109e3a32e994290c532389693228c4d1924e2625b5ca8a9a1a38db6844d0163c38eb64955f3b22190122025e3b52b949693c949d4bce43608f8212233a1124bc87a646d91ae4df820289695523ad9f3a78e625b1938b4e1a88d9e09d947a96da25a572a31295952f390d823e4ad854615092f20dd88ce967947a529835e32e9b3196ec15a11465b72099f4d968deda2c25a2f771830268b658b326844d844d37e1a3a11195cc6f2335643790da589844d37e58a8a9a3618dca1cca1115fbd7ee95c658b962a546233937e529868e32e86ea96887ae73e658b233a589959c0d295965b3314a0a71cca0a57aecb067ae5e832209e8196bdd3a31d8aa23f18ff61fc888e6cc8c6a61683c630c9bbd96acc0e3ab492f24b8b09969cbfe3258cc9968dd4e9659d55967c542335659b0218241350cd423755fa72e29fa5965e576593659302981257aece161d29eb95fbc2820a297ed680dd0e0c09a01963c49e33552f31a3868a4bc658b9518cd5961e5769556583066a57f1eba28518ac62a1898a6d95eca3a2c265772e38baa33265736a0827e616656f1e99d4d8c1c7ae0664deb22d896633ba30637a656b3268445959cc5a39465630c991f5957cc027bf61fb068a1f9956cc0a7c9651f15fa0397b0dec294765572fe8d65954cb2e2c24d331a38d31953cb2e377cdde3d0654b1719b79951c6f2066490f290890d93ae4ea71d65431cc9ef17f5e1de7f5653f06d9e8994ec75606d831594ddf8e82e65332ff88418f6c81e8f6622b362a22994bc0ae04b652b254895a20789c1219cc5a219652708d8199948c212066651f7bd8a15505c65e505651b2a9a475945cd6227b651303d88ad943c23693490120ab4f371c08cea1e28d2e4018f35924cd62924650b3138c52)) (q (ReplayFast.packedGroup 6 0x886c6c29168c7675057eb1d797ea31d8706771945b3148c4e51662131c58789882c2523ac619f2c8898e91a8d7985ac98e2da611326b8cd91cfc7f61cfa4f97d7ca8a8ae4f9f2a48b424ab92564a989c636282523e75e9f1088c757a4e15e0979e9124cc93229b4f7f3138a923ea9e9e289a059371cf7e3ce47f30ca87f10dac97e3e341233dc8212867410f048836a2ab8dc608d88ce6078b262da9f5e3019f3a0ab82620aa864e35587f2043a11255c8c4e36c90163c38eb654c61132ab8236233981e2c98b6a7d78c067ce87be1fd8aae0ab825e9254dc71fc8dc60439595731cc4e3945a2f1a2a5cd1fcc682882836a0488aae043a2121fc9a2e08d9f5e0668d561bd853e4a28a92313a1123705a2f1fca20a37181220da8aae2c98b6a68b899e73147f388481220da8aae2c9a16a1fd981e08d9f5e90387f2886a49735aa48f2eea15d85ac36a2c9a169884e20a048836a2ab8b262da810e23386b2884a48a68b899e925648b607a4d208d80820aa6213043a20a1ac81220da8aae2c98b6a7a59a2e607823622182a9882c682233836a2c981222ab8262882a50e371a21292092ad884c8ce0da8b260488aae098a20a9438dc62daa21226792ad884e20a048836a8928aae2c98b6a31d810e38788ce098a50e371895e26d95c257d8c4e1b98f36543875e922620b048836a2ab8b262da8262929a16b7a59a2f4ab8dc737181220daa24a0438e1d513cc52313944d371c10e276836a0488dc693b8aae2c98b6a257927226b8f8e55c4dc73588dc53e7c81a3ac4dc71a081220da8aae2c98b6a3718f9e26ba48d3e7ca7e4958d8a1c4825236da16a4054dc7358836a0488b262768d6e2ab8b6a2578f8e371928a267a48256f8c765188c528288cea07b94ee1d79a2d371ca7e2ab8b6a2578b427a59f8e583923a4a9a0a288488b63378cea406924e5368dc60b18f9d3e3cb1a3e361471979531208cda22084f8f1f38c4e3e360bb2ff88013e3ca923e3436b0da92b550bc682744537b2ac82361fda47a60787be97a436f3c3a5d90dae5f6048836a084823697886825848a7e2c689ee9758f950dac12204388ce8518ab2046a20a50ba0ba94d937a9788d6e38b82566b0857273a859a1689db26e586f6105836e0da881205f61470438122233a5fa97896121a0a5fe554a5ee5728b1a1f3a14651e65ff36291b257265fb2cb8aa6921a4d209890120be82aa1bd853e1ac65f7043959d97cc6e21e265ef1aaa1e197ade728c0542f6078b2e2a9823691da40e301942d979c0e63998ebd851cc5a8515aa77329aa61689b69978cd6258465df3eaa079976d01681e622729fa225394cd860b18732372a2de37890464128f223ea8dae16d85921b741230438e5204865d33918e7d831c81a83d504325fa0c5394ce5247d8e5285d934225f8c4e9768a929708b261a0a29e2a7a4f64d9881a7a78f329744f8f2798f8e7999e9a4069041976ce5285d9342313a5c21a08db240ba5d73cfa5d31c186e61e265cf3148db1970ce524cb60d7313a0d596fc60629b65af2e18d09924ca9e7d75f771f09f7527acb1a31389ea83d9e66289901a816403b009801600e8dba85762d310886c186fce7a3985e9f3ea8f5e370a1be2164e530c88e51536cd9e1d78e114c8c81a7a74f573678e01394d3221a38a9a2c9927285d9572313a49225f95962a78cda267958a2069e9e0848e523708d563f187ca2168f563dba2d214a94d9394c97e313868e39480d214f945593dc99e33664bf022a2454c8d48a1bd88ce49c86ea85d95723358cba9248c4e25f95967649d860be9321928ce1e8a163f7362866a36d536325a93618d7c8b63e762f32d6809a3b662eb2669e558b9cc4e25f8d2d8b4c96a060a50186bcd1296ea1570b48b09048c10e048608b14f86f57eadeae0ba5c972e19fa91cfc26a96d45f774085c66ce41234df8322567410f1cf810e89287b22c9812292f821208d85f67a5a2e517de4be08d8d6e8fd823208481228928e162c98aae2da82fe2338c761eb9c968b49cc286b87a207c852626d812e822882e68b85f68f78b862e282f28baa15517dcd6e35885f58b4c0ce31d8d6e2338cd60dd87a28d75c978928e16048a4be08d82321eb8c7635ba3f67e08b262ab8b6a0bf88ce0ae8246097a2d2730a1ae1e88526150a2f226da1da68b9fea0d48d6272562d335b88ce33583763ee8cba5218c6329c94ad048e3f68928e1692fa2d2318853a04880ce08488ce2468d6e33587a210284268d74da72e88bb6369a4e58d7cfba17d8cba9289495318e2d28fda4be7e08232233891a2c98aae8928e160bf82ba93d960e96b8c6214ea35d8fbcbb62eb87c68fb635f35b9efe14b8d0e2338cd63ee9b1e32ea35d96bc25e08c9e628faa04d93dcaae0ae825e08c8b2693da506813a59f2e58ba631965072e48ba231964f77988aae0ae825e08ca24a3858b262da854614ba4f626d62d31eba249231c7c62319fe917dd5c28b48c4e17d62d30bfa2d192fe306) (ReplayFast.packedGroup 6 0x37664f2f38b5a1f68f4a3b7450b053850a11465eb32a844d740dd026c89cba16b9ca1740e5ea6d6858a74065eb16185966ce554b1579549938c2aa0ae82322948a5e097a4e18f7c34a97aa3dd992cb520b2a26d727c35e72766471ba855e0d79b15990c232066663f385a2857f7c6a682642ef84c82ee1e39fdd98ec13e05a5a4369085aa6ce66370b2831598cc77e1a09e3198bccaa1115ac36b09d5616e9b9598ac9ca2748d75989c77e00e66233678e11918c1b69188ae22ba894e299830d987c25a0c6661b2fb9c9631c660b183a609985cbaa15f66130148bc6237a60f21487d9982c5160fb83a9981c0b602f8a6e0a886b5980c57215d802a2e783b96a1da7e6a185ca69065ff25fa4f132bccae11262d7197a2d596ec2ba02b83fe0ec65a738587b509dc27618f62c78b186b5940c96a940647b23aa5a5917ca7a9175f6b2aca4797d9ccae96e450318885027d99f6a11448632a4886120fca9620f50eb1f090e9080c2fa08062d729fa2d597ee5e223f61bb86e8e0d97dc40215565ef275824197ac0222ef654b9529d8d973c82a25362272a2a2254c4c68e197931194ddd2a2149d458f6c99a8f6626f273a26d945c96e52746971a5a5cd943cd6257d64e379c8b09497c986497649b6c39b9211b990d91dcd6288a62272c4a51518ecb4a18e61f329880c9873e33a1f64fdf3d28fdd7f6c8ba262a221316cd628e69fda31661a76269b720f19bf1815cc4e815614f2c082e9823cd620da4deb2c58de968bca8a2c48d628239a2d851cd628be60e308d82a93e6cdca3e660db290a1cd2b2cd568994a3325f903233888b62068f768698aca28c5e639679e617d7cbfe2045aab1a3868a4b854170068b8e15f502b85d89aa80d8b0287b46db02286d9405cc4e8384a0b282a14e2834f9b361a0d93adc0860dd4eab264a1f10dbcd8a0db8eb5390ca7e358941536dc10e4cc4daf361a4992c3cc5234b483b021a559094ccde938403b1fc803a4cb8dae5658b0e55c82528cb901655f42531fc8b0e55c8c4e3aa9532362825236b95962d0959e2c4a4ee20e4b0f1fc8eaa54c8dae565803a4cb8e427a58b0e93b8db5390c03a1fc932e2ac811a3aa9532362825236b959629f8b425678e2e2c48d6e93ba1467d79d5625786b21088e413aac7f236b959600e932e3e6a32e55f8b1a3aa9572405e4ee0da4f9b00e87f24cb8dae565959e2c48e2e3aa9572313898635ba4ee79a9e1e084a5ee31d4eab098959629f811a2ac9f8e82482ae515864e93b8212314a08e36c4daf00e87f24cb8dae2d5a32e043957d36bc03a1fc932e5678aa644d913a2cb932291d937a943957e355957292282622c5897a193a53654c483b29f89c636ba226405902a3e6813a20e8b3536dc11a26b8a7e2718aae2d082523628e4236d8c463aa4e9f2fc8c6936dc11a36d8dae1938c468248a663a7485f206896221755832d5810d3aae22640587ca3e688162284dc325a95810c1cbfe2fe8fc500ec7f20bf824a0c9959e0c1868e83c9572313a0422a7959626a913a2a6827a35ba4ee00e821e370901a40a9e663aa89f20a387ca03380d2213a01a07d94566aa8532970e11a0784ea70a38ea683243071fc8326567827a970957d060c97220681820c165e32ff8ccd3acca9a19d8d8a3ac65db1ca94dd2e6cb9a33365d74128faa36b4c5b1a28c5994dcd8a7d761272cc8b028499e71944cb020bc64db2ec8ccd0c1c72a33a8305928cff62425f8702f9f85927ce1a1ed5f777dda511925e20680d49eb25f89e991ad2ae4a287ce4a661ef87b88fd886c9aa33662172e4804987fc8ba264890583ac4f215257eb02e81d13e7c96287f43a30e88d9e1d786451fccf9e1fc82fe1a097ea83a832a92b962a46b91b65799322361a49e9364c5b3168db183ad7ea0ca83224df57eb3e7877e5fa8b2283aa2160c891f583acaae83a62171a08f9e1dfa4a25faa32e0c8938a4dc8d8692757eb1df8f9e1fc83224d58e1e8925553362866a3ac4f9f0c8832a1fc82fe3e7a4ae46b91b6579937e4c8a5e25848a7e5fa95523628252884e3f6882d0163c39e455fac32a3e782fe92b91ae46d87f257983224df93229788d6e1a0877e38b9d561aa87061b9947a3959a2d4c8e3022a9823660782d20b387fa012a0868854f9f1a083221fc877e4c88d6e2c997ea4a692ae47da0f229f8d622ab928a2da895e26392a6313881a36c8f9e405901a40982623db9e667a6a0ca03382ba0ab86aa0848c7627b8abe155891e1d7830277157eb1fc83222c986824c88d6e1df9e965faa32e8a793428868c4e36c902e3cf83228cb86e688485324c357eb0c88b267a586824c88b424d595e256d8aae2718a7e3138b6a26795de20697ea5508d8a88257eb1a083224c895e23588b267a593562ab8b6a26795de257a48251aa0a233a97ea53e53233368a9e2c7895e91a929a47da0f226382364a293224a9646b336895e2c78a9e8109e96267935656d95de08d93232a48c4e4c862bb3958db1)))) (q (q (q (ReplayFast.packedGroup 6 0x3da85520bc849a089842a0ae80fa0ff8f823678646190a4ba18a857e2e780b13e0cb4e3e0a6de07588c22c286825d14f8384c93aa50b442b09782620a49e864c984293dae59e10884260aea4e2230a12d3d9dc7a66f9b8278581422f680665ffa2b205c491f08d8d6e12ba70e247855a31d8c7a11582f21268fae122a70266f9b827859c7a0198dc7321814205c89977be8439247c5221bd82f1238c2320a58292798a12d070c87604887129a5a24a2ab8b26850940e45ca132096a70e24d868207086e61be954226d878a362a4a63cca5de57848771fca6951a5c2ae0ac869615586b20baa28e2be94da4578cfa02c41239a5a24a385812208d8aae233981e2c9a1429468c067ce82ae098825a9a4864e3558b56043a48e82f819a1b886f614893aa8ae885b31393f91a5c2ae10782b1048e14204889968928b560438aae2c98696070a7251a5d1528239195048e24a2d5810e23387129a58e162c9a14226d885a04885e619a8d8a92d869650695f684ca70e7a286fa543817a1b98dc6940469708486969c0a50e84ca70e7a286fa9b8817a9408f820b28f3e97c82f11a5cb1a4bc41231c492ae2aba24a385a6961c4885a233a14226d8b560438a7e2c68d621a582ca9c39e8a86d94c605e954692d812294046973588a7e2578b4e4f28d9e7e385564e8875e8288696337901a3849e662bd89ee29b821221da0b5216c25a09891fe2d592ae362825a09188ce29fa70a88447139a5a142257a24a3858aae2d581ee07ca32e85d899e8758f6a09182629c6871200e885a00e941a00e93fa9c28f8d216d3ee50094064f08a92313881a2ce89c655447132aba24a385a71a2c9a142257a69607ca32e85d899e07ba1d63da95ee098871219495591c4c26209787120848232470960657491be586942622d881a79ca45e0bc86e2247471306686e258195d2586942655688b629e87ce2068b1a1c4878a3ca8f2e3cc8f6e3d98f5e3e788e234588593dae4860ab82129ca95ee58195d2586881a29e8b1a3daa45d247cf863e58f6e3cf891e0c087899cac03a503a7274fea08e5066697850a24a385a69607ba1d69c5e716568648f7da8aae90287f6923a54d9c8d5a255f810e4f9671f31d842210982a97a4caae7a466978928e1649c639702ba395857c25a0c35e9360782367a487fa85782ad070cb4e0b2a132096830e0708df6072a4e69a5671b85d8aae08d9e92066a08a82f671700e93e547fc7f247f671308c82e99c3c76684c4dc737187899c2e702358810e578643b90e91c19c1c15207567035098d6250666ff11ea6fb407a6b99bdcc5655b53ab1c186fe1c093a93d3cf4e05c66f3214a3519bbc03a51f515f2d3915d9bacc564a166e756487ce55b55b30978fe5516d45a51f8c5656c5e932c9a1422ab8236946a54e404a4d27258d3e2639e91960c8de8d44b9b2e18b9993be5824af483393b95a102cc87602c88317a4cb262ab981e902a54e40488722ee9e91857c25e85766e3358950d52cd3ae1c894b19b7de867a287697a1c262096876924bc30a24b4c2b30a9e8631d5d8b762a6db5079d823459d85762dd8a7658d2276866d77419b5e0f09bdd975cd86975a5419b4c74615e5a8776c8daa7674fcf0f683ce6b245f76a18fce17d5b131729b119b3c59e7405c93724859216f9b15724db2a1699c919b2c40e7b366c71a29d45731ca927314fdf0158bca21489e21f78fde31766bf0a6a6bd628c05a8db98a25ff5cbb1019cb99b0c49a6c666bf01e841e079a5917d5da021869f559aecbda11ea34185acb2285a661f100a38982cca4283460ab3098d062e28c69800c55e82ca045745c7921eb87a67455fd37f28b0686d49372ab82722d18d9e1d8a1b6800a61e7f48afa2da8a6e24da0a99adc0c60ec61432aba1419acc27278d40ff09780fe79b66af76a9b5e1189c513e6c72e3e65f377cd8fb1141c50630c9ee132cc9ce2748af22bd8cb19aacbf220344bf32184bd9a9c8d221387d99a8caae2dd4cd31158cd17d0c2622ac882172ec49a0de5b5b7d083b60308a6d6c8c79a1555a77128855969ac026005812d68fc29a06645c768f85c669a85ca1659a7568fda3e6c89b5a16a9b156c8c59a1739b2168fda3e691859e6925a6b1719a6a1699a9d171c5d217185a272e5b03009801604959436c0994211f846a63963b7017a3b6037669f0519f1a0638e9a3be669b0e5800a10e64431bc9ffd177c74e17761b326a902a80d819a2c0808a23f473b1cea1b140ae21a40a42d709682ba91081ea0b5830d918c99e91866977fa82e91eac7aa1e39cc99a4e51a6078c0608d8b2e2a982aa7ce8cd99a3c2367d8668b1e386b59a1c5fe15c6683498920a0ca929599fe67e16e85a2729667f6a2858a69e645791591e199ed87e2149d7d99dc02a00d81d599cc23295163b78ed83658aaca8a8aa666f3fd9f262fd88a999ac14e11463378cd87d9999c25a80962170d2a2167c9666301f8381997c14e110665b3518575995c096994c052) (ReplayFast.packedGroup 6 0x91d4f131d382ee54349631e7a24921dc25a1d39e8a1d08876441a1de87885d795185d521dcaae80fa1411eac25a824874e21d87aa3c4910644294ea54089623e394f53c4c876096a0921d3898625d94e521dc25a94f47ab096a0921d3a32e21d94f91cdc2ca80d45d71d387361ea85d60d5834a437a6460d283561e39c9d1eac74e1cd8b9200890e20df87920118bb69b4a645175c5d6877879206645d70b2874e1be873643d8d8e43ea1024c3943e54386ea157865a1ea835e0878f1217550fb1e483760b2874e1cd9f1643e930e50f950e1ba835e0879a4543ec2ca7c58376179874e1cd8dba7e0844215798e943dc74e1d595293d7cf5e69f828a5f94f5f0a0827e6134f1b1c988673638865318d04e3de8f9d1a6c81a25c8ce23c6a181045c73652181164bf8c624e9869a529832e80194891a6d4aa84b8a921cd948631893a604592fe801a466841948a52094ae1a68c4e3e64c6304592fe0c98322529948a490a12e52a8a92043949a31385e23858e5252b473704592fe1cd93a60c98322529948a490a12e52a8a9219d810e5268c4e1788e168b794ad25ec9c63ac47371cd94a652a8d8a84b81164bf824e25e948a88281164bfa0d652a497b1cd94a652a81164bf824e3c18c611cdc1164bf90fa43d832e52282ca490873652ba04a84094a2087a2d91cdc2ca8cc948204592fe3638736219e046412a0321eac24e157a009045d242884948a1ea94860459fde5284117884948a1ea94861a9a24e529937a5258a86045949a25e87ce84fa39a08494aa3ef82aa8788f5e033886650c4117276a21252287aa52186a64de949689394a652a81160aa821208c9e6a3aaa515045e24e52990fa43d80ee045810650ca1720849a2d1ead4aa179937a52793a6884948a43e90f639094a23e0a51a4c8a642996a48a1c8855e1ea537b89b8212884948a2ac811a8ae948689394a643d937a528a2db52aa2d73588d8a8b562bb1a9a21d89bc11a52793a6884948a43d82aa19386a652a94864de836e528549f096a212522949e80994ad527e212522825a46a94821cba24e52990fa43d9e8a7f5a53e05e9496527896e52a624f465a12e52a8c4e2a4877e9a5879652b8e524e95e830229e81218c8624126163206896233aa2e68589039884c77e46594a61bd90f643e832a4e9a1de0665023408816186ec4fe154618f1d99ccd85fc4fe13ea63584bd49685d924182dd6b234260a3323a5ae870607769b936903aca7a1f3896220680e9816c4e2997605309782b97f9cb4a29b5fab1579ca13c4cf0a3c44def0178ded7e3cfce6045f6f26989057cecb060c45e93146a3a1798c60e8e85e5f01e8241793c08a2014e5b1d38e590a5c2a20a58a6d785cb9e31c5dc72c98b71736c4b602881de71ec1863a68ee5716c4f28dc5be70a180560385bab0d181460258e316e0c8520178cba9935ab301c9f6d69dc09a30783d60e65a1f100a05166fcf5239c80e15fac41e0a686c15f1c07e8fc57a74be9fa9554c082891554701488d637b54db1e9842269d542f317a07603854072359279500c4ee5fa53c32f987de89383654c9e17e0ba4f873e1a45d4bce1b62c1a18d3edc1b28484de379e8a6d2b3c6a636786452afcdca8b6496f2a2896e2afa3263db8f7a3ed904e2cd8ac23784abf2a28d862b38abe40f42ef2cb82362a982ed3e1cf863db8f9d481dfe686e51ff2c8898e23f4deb01f82a91c6c71a37a519789291730488e1d457c7a271451532cca4413e5e12e0ae4f8f2cc82ca87782e93e0d3224dea4d13dac93a3434f672cca512242487b29b887a0ae4df71cb923d37bcbce98349373088c8a12ea699247df127b281de2df8fb1238ca5628f8a66292a2e2109887a31b487725f896a539485b2169ad60f5a1a5216c35a0f8a1a51c4c05e5f1469776b9c5212e9bdd18ac7660738e122bf8b062568a660c7442b358868e4bc412304887124af41c3355a51a93b412321d81c204882ca18aa51a9c0842918ae1422688aae35ba06e08d9e922eea54d10acaae9a58876892a1422c98e161c481c2268898e04882ca1b982ce2c1842a0b786f61a5a71e126826215c862a2169b821689cd918adab2313920510ac19a08c842a31da5063da442b2169d99048caae892a1422c98e169a5871221d81c2268898e04882ea08c822608d8d6e10a8af62bf8dee37c9e4e84ca70218a8d6e0bc8fae1bd848a24285229aa8c7a71e9cda1b49dc518ae1320ba823608c855215581da11583be0bc849a3eb848a901890a057880e9aa88e22e58f667979fea031864a4ea9dce37d9be510acaae892a1422c98e161c481c226382ea08d8d6e9a58876268812224782f21b8842a9c0a13224d86fa8a8866a362878a3cc8faa8168d62570442b0ba82322d3a26e1558f6a15482f21228fae12683be1158f6610a86aa0fe9f8218aa13207693aa6ea9dce37dda1e7168c1e3219f3518acb4e37e8df69b7862a2c2a60623081d518ad79a34597a510ac2ea08c8b4e89b8556)) (q (ReplayFast.packedGroup 6 0x3b98e9a06354a37bd883a3f154972379771341cb862e28d05501c8da5de53c3272a5514e9c03200f81d14bfcb3287b528349e89824a0518346099a677988da77c5243213940524fcb4a292893e2c251ef2bc8949474dd3676385b678451834609e0a23599cd460c8d223799b528bc14e07445f717d918228b9a4616f9a9d472d1ca7249d01472e6ce4e9518317d8a2e16b85b669242bf0af876945bcc8a12ea3767c28439420c3fe420451718885169805167175a131458c8521f7514f131a69d451d3aa52c5143017a64d3c5c0763c55127014a38503acb1a03a512301d93c12b3c2622b3511f2f5a6a540acb2240a47e32f987e1124c4927cc510b1469e61440cc8e80550eb17f85751c4c0ce1c450e72f79ab1436cd3e5f250d3876836d430e3fe0db486701f886532bc15a32b4b3f839836d28ccb3e28c4ea72a58ea5402caee40250bf329a1ad27aca7e27a50bb2c6a28142ac6826aa47e301d87e108ec25a08e81a5427c286038509b2cc8b2e20450970508f4d3c5cbe63c58365420c0ae716507b08189fa41dc08a090451f147a35541cd0728aca6b941cc0662368169419c20e79445a316885aa6e549bf26da41226f505f88e91ed40fc26615f503b0de83762e280161134fbf99784420b683153ddcbda8d34eb366d9e0a11e9b7937cc18635cce8a39d4d0309c9e39316cb8e842462b33f8629289c10e4594a233dd904a1a64967313a2a9227c89e42e48fb2598b162888a262cda1ca40e489f0cb9099218cc5683248471ef87c626a8b2223f436f0db91c11d0cdca861457b1d5a0dd0dbc36e15e88461d0857a218810e41d9165211c32642c474315ea416218436f15e886290587be607886242387421aba43e1a9864e15e918246d919a0db90e64488976316478f105a56515ec862273857a2d18b264348f0637c457b434886200f80321e388461d5a63615e85463ef457b21888468098a6a1d5857a383a17e610457b2e48ba231a88622118d021d5a02635c80462eda00615e87be0088032227812605f89be23e927e3ac9dbe77f9cd61b1a4461bc9d813accc5243a489f218884634087560118bb6801857a2eb803e44b84522274d032eb8b923329152333489f218a42a150a4461eb9c15211cba22118b922d48d722eb8d022ed82ca273a3ee9028d662cc889d211cd729028862474854621191823ac803e00ca6363efc52e0754eb31be907e25d9096361903e2c492ad35cc8622eb803e2e88032291a0267a29e36340874e075854635c4da7291a0260b28b522738da535cc2ca2d489ce35c8da72cba3ed35ce4220b292fe227cb922e88c6a2eb8e1a332a43a7a8478f0118bb6218a00615e8b521ef80222e4981e84c825a44287561d08da6027878e0a89f2635c85c5218c8623ac91b6227908d3acc86244e8eb23ef905e2ac9066525505f0cb905d3efceb2470913a218949a41e8a8a1ef981e04691028fa8c461a090723ef8faa36c8dbe3588d8a4495073866a39a4584eb344e88620cb90723ac90b141cd146525506700f80322d4825a84c9e8a36987660754eb32aca48290f48634708bb62e4886244e8e2e3ac8d669419156313a43a7874eb32cb911e90390b125ec24e3ac48632d189ce2c9897a2188df30b2a3ed218c97a44e9182218914e47290ca490904e3de90320c8916e42aa32e42048632eb8ba225e8d02941918221890be43689723138ce293c9e0243089aa419486344e897a37c803a0c891824178c4e25c881a2ce87be2ab981e42592ae9138d86271886137ccb5604391420c8909e8cb907125ed15644e897a37c91c200e90d141adb92673845e7214df3048a41a2c9a64a0088046090a28d25ed18220681222c98b3a00f80325289146992a41a37c81d61d99e36091905e42092ae41a8c4e25e4df37a2a6362918df288f54a3048905e0c89065527c1b2857549b0cb90b1525c32a419548706ca1d52b4cad28bba425060c2c606051134449a6616485a6690507b1ef87c62cc90794bfcb5227392fd41dd07690a543f8a49941442c25a44253a774093a66c49c914e9dd0216d9c914dec2de7b4510b00f803244252ff2cca3ed474cdca47452431c28de5451c27200f803291981d67a24de73728ce237948fb1ef87c62cc88f9447c32e46d5113699a3fa16385a26ce510f106a661442e1327a2874e0755103257a3e645150ff63b992e118996943ec70254750f75638cea53750e31268ff1437c4ee7b84f8f79b8ab283b4f13237999121dc4865f14867104a5591eac49e9b2479729fa475175c74e175924d1d1de4e0ba45d7175874e4c387561d3952a1d186fa21947471d1874e53145d73e3825a1d1874e1d586fa17594ca53091027a2a53e7f5879605e94ba52d896e52f45d73e38f121d387561be88765498d8e37290de2c48a7617587aa40f45d71d391121aba1de17550df1d3879654548771d3875654a8dca1e68d8a3c48a7e1be87aa21d8b1240f4f8f3c487461d3875644790fe4438a7e811a06a) (ReplayFast.packedGroup 6 0x2be89d659e963259d884e4528542335968223495b5452d13e260914a55aa31a56e81b687e93f20c8a7124ce513f55995ae44f832e0ca93324fba1de0ab54832d38b4a343546f014a2f1328cca2241542f2caa115501cbf61038c6d129cc021298ead4ecc71e4ec537717d92fa472535f75a9cbe1b49c514cddb3e1639b253f6cfda60443a31a883a14bbce1682b52172fc8bee3f1520f2a28a76586510b006812d3f6cfda6f4509f2a98ddd0e0c0860e04fdf97e8cd53f6c3e26b2431f09c81b20c74f8b263a115146c51a52597893a7d6e25b283c65944e2b17986bd2f2c3ee442451b23594050eecc3a14683b9274e37e3be49cf12b8555167cf523a18175166ca5228d82b90e6c2ba090405727396b627489d6015849a5bb839a10196ea15f85865b9439b27489d615f89ce5ad805612696ee5b989ce5ad859a167969e20e9709049cc322fd8c69015c9ce5ad8bca3fc812658e89ce5ad8bca8bb969e01583be0fa840610396d25ba96fe0268c1e38a96f6214909e3979f120e685e617a83865b94e2b27394925ad4bcb04989ce5ad970a38a8e9e0ef83ea101840e5b496ea5bf8bca36aa5aa5bf8c1e58e809a5bd805e2148c5e3f68fe27c48e6e0e6865a0384e9f2738eb65ad4e2b27396b62be8ade38a96ea3a796fe2fd9cba0bd4e9f5a789ce5ad8e2a5ba84067b796f627881262948a360ab8a4a28d812631188aa58e96f621489ca09f933538ac12658e969e01589ce5ad89ca2948a3619382860ad8e2a0ef83ea10396d25bf809a3078bca36a8fde5bd9ee620d942d38ac12658e828627396b62bd8af22728a4a2939ede5bd89e24bb83ce0f996d25bfa3d67e284f293597062569376338935d049c9ce5ad9b1a27396b6102812620e970a38a96ea12685b65bb412727396b62be8ade3a7969e38a96ea27396b601f840a27297c68f09ede30296fe5bd970a2788daa51b83d25b4a4c60494e2b27396b66c689ce5ad8e2a2be8ade3a7c49a0bd4e2b01f89ca275829a0904df70209f5d277cafa87449cf54596ea2739a4a56349cf58e89de5a480960168df620d89ce8ee94c1273cf8a27395165ba84223a74df754596ea7a78f89277c9ce5be8f8a58e805a7e296d20f1809a5308ed239b80d6037827e20d884e5a796f602294c5273d5165ba8f8a108963a0168af629389ce07b9f8a7de96d25bc83c65308ec67c4948a15587b23818df648849cf54596ea27387b25c349cf58e8f8a54596ea10889ce15589de52b49cf58e96923e295165ba8422273852a597813e38a83c65b4a3c618096e616994e938ad63a01689ce115a38253049df58e83c65b495165ba8f8a10889de2bd8a4e155a4d638a970d3e2d6fe58e805a0f894c23b48e6e3a089de273845654596ea48396fa3e2970648580de025809a5a496d20fe851d485c8365979216233816a04f969207ba279485d63a21496f620d89ca793958d3e2d5165ba963a01683e25308ed239b920e5be8ec67c492163e28d165c0521748396fa037809602696925b4970e07b948a0fe87b2155520f21580de025809a5a496d20fe851e347970541dc0de002816132cc09a03749df58e95165ba8cb227783be10883fa5bf96d2026805a5308ed239b89ca27580de21496f6035827a09f90765a74f8b272883621496f623ca0b932ccade28d87b283449df58e95162be8af62bc89ca2928a4e294948215594e625794ae0f883c65bf96d20d38c327e2a4d613c84ea31d9fc232c96920c3895a5bc88822fb83025bd970a4ab9216487920e2778f8952bc05a2be8a525308ec63b49f1239b948a5a4830e02591fa52b9225530c9ce11594c1539d63a01689ce1158e9e53994c353097fd539d6fa2bc8a4a3b18ed27c48e6e5229692253809648c8972037548b12b84fe13b97068dd96d1520d65e58e948207b89ae26a969204f948a0f88c765bf548b01689ce11589ca8df8ed25ff83662f088025bd54832b78a362da4e9f58e8a4a28d83e20f196fe5b48c7630c8e9d273ca4a28d994268b89ce0ef948258e83e20f196fe5b48c7630c855a26b8e9f3a788a1520c9ce0ef9a2e650855a2b78a3607c8b69273d5165ba89ce016806e58e9a4a5a749cf63a89ca93b9a6654596ea650970e68b89ce5bf9a4263a8be252294325ff841e0fe85323b4963a5b4948239b809a62880de179870e21596f25be81ee53996921349705699da2e5978a3611e97028108cd5273cade1088c767a58559049c9ce275834e02b804a2be8af204981e60575a4b27289d6691c29a7975a433078c1a5b497060fea0e968bd94238b970d450c852450594363a95165ba87a617296ed63ad70a2728d6d610cc8e34257e70a291255decdaa51f558f2be8ade0ba54eb53a9709545c9d216e858a5a792fa5b954eb2fba629539c4fa1e88dfa1db54df2be8ade0bc54cb27489d615f54c72bc89ca2b7a1ee20154c32f08be298a97090e3c0a2132838d52eca3695e54b72cc890552cce7a05954af0c880d552ac916529e36a))) (q (q (ReplayFast.packedGroup 6 0x3e2462b11280160df41ab1d9862a099836e06a462b1d9862a0738a6a0c6519f2908a467ce8e053edcb9e3ed50c31c09245413c1f22404fb72ea8d091cec9721ce41cb89081ca0124b632b9a0b1251c76209c8d9e2d389a286d92f20c68afa2c189467f28b6229b4f7b3de8d0e7884f9b32e81153ded5123388ce653f4e5b2e98bb23424de794a89b9363cc4e8a54a97468919e0124a93046a42d28ccdca58845cf16c85ce8994a2b256836d16bd1d27639d3616b85b26de883a6ab4a23518947d22dc8b62889b4e11f9901288c47611e998122dd9ba6df847276447432c78a9e79292164b8423b336899e98fa21a8448742574962e57b960608e93822a58a225568d8e22d4a2398f962e88695ee336899e581a11257490323de904e28894263eda18a5484a23336a112574899e581a63e58ba21a57b90323de904e218c732379473b2a580d2218423b1d0a63e58ba21a57b8cda267960684495d20b590c28a18a9e08e94261ce9fde55648b70938a311e7da6e528a55a7b04743844a21a0b58b1e98f90c2336899e8a18a9e2d587421e795f222d938a0bb8923043942922de63e886a1122a78b1e8a18cda26790c20b587421e795f22d5810e54994291e7cc4e2a4895e1e78e521a3955e3df8f9a3968a225414743336899e257a63e886a1122d595d656d95be338874222da1c64138a2a3de8a72248953e05ea30a04393f91e7cc4e2a48e52557823a4d5a5fe4d942d72e5a15a4b8423b08e879e0b5555f503a5fe504552b2a7a5960c192e1549cb2644b82ca0bca0061b886f254a955e549865a1c79d1554ac116558952a093855e1c7842e817a0721b556f702f8a4a2c2893e9c145c70d5834a17156f30f29bb15bbd87e6d783e276756eb6649daa11b9c515b9c46e61656e361783d66f050ff42a867e19e92f51a4c69270b90fe1179b315b7d0aa78c53ab4ea9ca66c985be73a56d32e39e154ead3aa6cf85a675556c32b88aea05756bb1f087c6252836d354cb3a8d7456f2ee8d96012856e35441ab87981a95add6b609f828260a56b75f8828a695569f110a65e055830d5a4d6926959c3216a9c095a4d692697858e70656931708592694567b3ab8b8e4be565f11184422e29f013f1e0763f1533799f9336693564b16496b9591dac258ed63a16f85c2693563b6a285d26cf563301f837542ec8b642e55af5389431191cc328e486452b3c74a2b3556b22086d9191c26279b8c7509dc63630e82750b6cd9e09c82da1914af72bda6210b6d2f21478319075c0a607681d60b6a0de6c054633139461559e2868928241545cb022baa4a148bc98248b42770eb83b2367827553ac0864be8b8e7c954e773b9b4253985be16e9d667c39a8d539dcee6d0858a72a54e314e854248e54c704182a9530cafe37f895952bce1e2dc54970b2a10135fcac235f548f1aba29a0aa53ef175a0dd4eac58a1649b954c7d846968507311e9071451d3aa451871e1ca93bd3a7ce9e4c79af611b98f54c7c47a11899353a7d99a6d9845e71546633a79eb2198469343f846e11e9aed198c692198931d4cec2721d6a1e94b8e42640da491452e456452832e0c89211452d26a0c9920144fcbd601a87d93a7ce9e4b89eb24bd4e9f3a7944219d94513a7c6667ac9445146cc0212797c623c9339067ca6e939851a3a7819e44f808a563513f2be8ade4fb82e9067c1e607b8ade2bc89d60ab82ba02294c644f88ae241914a0679689452cafa2b7948d3a7c51a29b8ade07b81e62be8af2272a4e645288ce241a346015933a563808a531883622b93ee09e82ba3a7948f12882f13a7df8a07989d6067965205080523a7948b52c8e613a7ce9e039419f10887b2152a10e06753ef272a5ed4cec49e7b99ede10388ad462cbd20f897fd452c51a29b8ade07b81e62bea19644fc9ca46294c5234c09a0f180dd228cc8a12e8439146c1e607b8a6e2bc8ade93988a223f88d24529772592913e14d8546150933a5e188524fb851a56d53ef8d180565029ee25b783d64fb94325e4845e8708c025b0540b2e1a3b14fbc3d612e946d4cec1ee07988a21518c7544fc1e607b8a6e452964a5dca4e62348af22b788fe2288b6a4ce913e214978607981ee5929f8a5b7977201a8af22b788fe22893ee5e4940a5e28c760ef840e9bf96c1502df8a5b7a34601593f25b0849e93794054fcc1420f1845e45b53ef30994065b083c69bf978a2faa1c214f8c6d4cec1ee29ba4e62348af22b788fe1468afa2b7a46e0bc514b9398a6e23481ee2bc8ade23f81e62288b6a2be89d64ce914a4fb897e07b8af22b788fe261a31a55d95da06e894a06d94f650287165da9eee5e053ef235884e07b8af22b788fe07989868c6957657681ba25281b653d940a1c596467bb96514cee4e629b88d207b8af22b788fe07988a22da8afa4ce93ee5e0533b07988d64ce96522be8ade4fbc7ae0bc533b15081ee14d8af221395ae538948e56a81a22529aea10b8055234c1ee2bc8ade23f81e62288b6a) (ReplayFast.packedGroup 6 0x258e3292f9d7d38ce58e61f885261f9b5e370a3b624ac45633547d766490361988216767987e38c88d624a87d675f4e3301481663478e7e76b8ece38d954675f9ef62ff9b5e870845644f4663050813e1989c51085d87e014811e2d58bea72d9a1e7149bde050809a0859d8e27089b207b891268684b60638e8e39e9f5a115845e50294066d74217047898261f8bea6879bde0269cb671481420d180520598e7e39d8e36399821675fa0ba1f5c2fa891421761f87ba21387d638c87da03780da0858bde3709aa276c849e8bb503761f99920478b5676a91ba4599d8e26c81ee244819a686927a4a088de75f9ef69729e7e40d822e2e3a51d4a0dd9e04f987e0258052047816639f8e7638d8e663a28dee0629d7e0c99ef65bb912549ec11e46e81ee6868b5626c891249e88de7a09d7d49ec13e61f8096014811e0598e7e39d8e663a2818a0c991260ef8c75459ddaa45992533489d9d459c11e56a895e76a9166115847a11b9b5e71494068169eda9735167236805205d8e7e3b38e364479d7e7bd8bf26d79a1e2f691668d051bb2d589c276388da441c98649e50fb23688d676a955275f505f23688de763888675f4dc361f9b5e5bb83c62fa9a1e6f7438f17b838d36dc5ee84e4a1b180a03925acdb64b3492b23688d661147673ad8199198e34668645df24ea20d156e44e4158f3e82043bb06c87668ab433711585590c7e67a767411f28682ca8688a1a0ee85de5e4833619897928638dc276382ca0c7836e24a8d720479fd625a81e661f93520a2853e5854dc32e9834e0d48bb24418d0a1a5411f0bfa1d60474d738c695ba25f95d925ad3624d3492b37095750cdca1a0b285de5e483360c7c31e86d8969198cd7225a4337177979207b85de5e48a1a26c83ba0bfa1d624a811f20d86620ef811e61f83360a295990cde5e60cd492b0ee959d177ca1a0b292b694f81b629998322538a1a4ad81b60b2831694f82720ee82fe24a85de35cc52a4d4492b2669a1a29a8a662449766530a31e3809bde24a80a24f0a5ca4d49d7e115999201a813e0588d720624feb4a5897e4a045df1db9d6a43e871e1cb94d10eec5de44b83ba3fa896b3439dae25a8ce6540496b5808cea54743bb177912e4e7a0060b281b694ea636434896a26683ba46e95ea080a5ca5739d7d25ac1b694f8a662538ae27ff45df5e4896a8018fea1779d8e41792524ae45df3fa82ca177a0064ae83ba75a85d71cb95550eec5d63399dae24e9a1a0c3826e0ee9bde12d9c528ad84861e6978653852533c69251555c72652f471f555871e54751670f19bdd25ac2ca84c9166096a1d615e874e4ada53e3439dae07b9d8e25a95ea33b95d925ac96a33996015e4c9ba763929e4a54db736d933d492d24a0349221198c662585c6be74155cf58587ce57351eb47c810e47a559b1ad9d05564c45e664545b4209bdd4dbcc9a7d99fa21144d537aa8b09286ca1a4db8d52286a24a4d485424a593df0439625354ca1a354936f8929421354ca1a8928d523c4c03a5894d534a5810e4b44a1b2868f12354935215092113c4ca1a3548f121509353335977276a4f134a5810e4ac4d535169791286d36e3549422286a2869729d7e50393523c49da94d4e286961a70276c4d53354936e00e83224d48ab9354d36e5648d524f755934db8d5255d810e566536f4db8c63486832231891f14dbd14a8a1936e84aa5ca5f8536f498a28684aa5ca75f810e9b95353286a2869729d7e4cf93521f3936d354ca1a8a1a5ca5649d7e00e8d51611ddaa82e9d7d564ca1a8a1a5ca75f956e55e87ce56457e33549d7d516ca1a08e85421518cd65169da95e4e28684aa5ca91a9d7d516e5ca31d9d7e7678f12516578b7d99f2d5e1dd066d7a6d60f6908261f57733e695e54f4dc8273786d27734dd72e39f9932accaa37552cb00e92c9354d3d24f548633728d5241188615dad95e6ca845e708570f6579b2a11e9cf953fc30653f5503338950158cd6320dd80860aa570b32e93555c1e29e4e057036d4858a72c4ad36d5998a1179c4d283caa62b48a0d5bfc90607d88c28214f8b2c884a23e254cf3398ce2533531b443987d4c5c36e06d90d1430c6fe4304ffb272a5b69338a6d395d3161f393191a6c97231386992b5c9722b5466b19a8e568fd469b3388d2e3fe8f6e7fc86995bec3c662855073729505402c29a4024a8f5ae8a8d43fc77e43f42db1d882d9198c77e19855631ec8e2d458cbce458507304f9071462c1ee80a513f01691891d6c8de44f431f1d6831d447c05e447555f02ea609549c4fe07ba095544c0523b6487b2ac887924bcb4a24b55071c9a001402c29e40250fb1c290f9427c146736485b033885910ac21e10a4c631fc91d52b4cd464274a2b5248ad1199d38219995591f0c7c21f18a2923eccee318a3291c6ccee23e871953fded633354a33388f85518c25e03b82b935ec98e35e52f329b8c429ad52472c884aa24289062689ee5485cbea68751d332e95ed468cb22)) (q (ReplayFast.packedGroup 6 0x76a847a5e183be30988ce13996720749a1a79680a204f8c6e05c8bf239f807675f41d3139967222e9fce07980a6177814e15581d2327890541dc11e13086966f799923099daa0869b5e2fd840e501862a7149076106d87e106888e240507704788ce026805241d8e7e34e462b12184e6329862941dc836399a651086c11e6649daa233847a019a6f901dc0760864e33016a34e3b48e6e1ea4a1b10895ae15547ab026a3651a5c4c2309811e13c84020ec802631a8b8a2fd8d0a22ea34a344899212a854d130c11e2339dae28684c23d3987e1ea9d9e38c9bde0f5999219880524419a1a8d1869641da375441c0524414e331ea9d9e28684c23d3849e04788ce0fa9ede1f8d99275fa67a1988e311eaca1a1ea84c32869b5e13087e2686a3468bd47e36d787e276792ce6f783ca2869dae04788ce8da8ede39e9992198806605952cf6d784c28bd9b5e4b38a1a04784da7fd8997055a035234dd9e04788ce61f96ee234885699e88f276347e31309b5e1f8a2f5130db5e04788ce2659d9e2f4934e71484c26f783ca664859f4a0a2b28d044c328692ba61f9dae32292ce04788ce0ff94320f79d0666486624a08e767b29f1a10e9a1a12b84c2167a39d4aec11e233913e4ae8ed14d3db5e2659d9e2f48a1a76ba3466868fca6f783ca8da8ede3b2a34266449976d78a1a76b811e23387e27148c8a4d38696664866226592814d3ddae04788ce7e29a1a7c68efa4aece824ae47e32869b5e4b38c9a805421b38d833e1ee87e200389da07e821a6919aa14b3ca1a76b811e233845612399927148662322928239f8e763b39eca10e9f1a1a584c26869d6a7e29d9e2f4913e8d0987e0ef83de0799f7a7414a1b286845676b934e76aa6ca4b3534f2869daa6d7931b11e9991286ddae76a8a1a4b3cd1676752bb66492830199f71286ddaa286931a6649dae04788ce014928210384867b35283714814205c8e767b29f1a8e99a1a7e28695286ddae76a8a1a61f8426346a43676352531098c32136a391407c42690d4a1b6d78bda76b805a664901e6f79f8a2869a1a71493da7d6501f016811e23383c6407a34d286db5e0169f8a10084da30c9a1a8f19f5a39f8ece9ae83da31a9d062fb8a19462c45644051078da9077974816537dcff675f43771158375310c0a6441441b2268419234c05204f948a99548970169281187cbd6960459f1839d69085c61e29b411f1679d7e0478bfe0858c421679d7e0478bfe6649b5e234859e75f82168bf9d9e0478df62cb80821ef8bd26648066198816239f8ece5ff83ca6f7834e02ba04d085c59e75f8216047849e52442171679d7e0478896085505f014905d225d99261f8bfe20d88966d788d31179cb6714489766486626d780520588e7e39d8ece3999eca44f9d9e2259a1a7e288d26f7489772d9c52664a6567c683be3b89dad047c59e75f821676a811e221a2fe4949d8d047ddaa085859e75f9992225811e3c5c456524411f1679d7e6648216225987e0478b5641d9d8e2209d9e3c5859e75f8c0e0239992014821620d9f5a39f8e6699583be7c950771679d7e66482162258c0e023987e0148836236817639f8e667c983be0faa6520269bdd417ce8239b9075225db5e11e987e014811e2d588967638882767913e3b48e827d68f17686918a4ae48976d7847a2f6987e01488da346817676b8e7e3b397fe0ef96ee2fc8ee1167c59e3c5889676a8f4f3008c4312797c5225c59e3c5821620d99924178896763889a7678c421159b19310cbd60478b561f68d1604f9dae4629a19225c896115846e5f1a3c27148b8a7679ea668689d304f88e1225cbd61f68d1a050813e76b9c5268686331218511167d9920858f161679daa6d78632117a0a6714463366482163c5859e76a86626d78be601a88360478b561f688d6763889a2259d9e8299c523d39dae18c9a1a2749f1918cd7625d980a618c83be0f783ca7419bde43784ee0ea861a310463332297625d983663b19f127b2893610e9bde12b84c20ff90de8e79d6a18c8c413d3d18a4209a1a6f783ca2478ec60d947db01a8f4e1f6459f6d7806a20d905e1d6847a16752bb3459dad3c5cf169638f1661f999201a821620d9daa237875a3d48e8639c8176115846e71498926f792ba76783d69959a1a345851276b52bb2fd840e0df927b02181993c5d87e664806a08588366d78be63c59daa24a866249e9d9e4a0e38244f527b198816239f8ece8d383c67e59bdd459c8d68d44f176d7987e01a88de1d6847a3c58f525bb83c63a19bde7d69f8a686510707a812d106cc26106a0f943ec9824414ae32b8a51140dda3e04d48e32129035085c216664811e2d591ba76395aa43e916676a910619881e6066a58e01e9b5e8919d7e2f9a3522129d9e1098bea80488e225551bb07c89c1459c216664925204788da44181e6686813e8bf9d7e2f589868d450372358e332f3a3511f5cbc6237a6f1085d87e664811e2d590360859d9e1f59d8e27081ee0669a1a) (ReplayFast.packedGroup 4 0x1d9d9e0c284c2147987e4209bde074821a0ef811e76a999223381f207585de6869c5204f84b611ba3a63be8e8205b451f08683be074811e1309daa01d9d9e66488ce01483d60f99bde741851e6248bca6869c5275a846e34e9efa12f421b07484c276a80767679992086987e4209bde307830a4209bde10281f20759a1a1779c5218acc8611b9f35177c486139854d075c1f213f893a5498f6a1558756075421b76a8076767821a0c2cd22763421b01d9d9e0869bde307811e130999201481d2233830a686813e0598e7e3918b5a07784ae714841b121a2a50c2c4c20479daa01d9d9e664805207488ce5d8976613f95263da86327148d3a39f8e4638d8b5a37b84b275f9d6a23988ee0c28dfe2c2421b1309daa01d9d9e66481d20fa851e6249a1a71481461f58df5074c07676784c26d7821a5bb83ca516417303384f230e83ea0ec9ede0249d7e99e8dee017a33901dddaa130811e309999241d8076501841a13083be2fd862a7148c26501883604788ce0148d3a39f8e361d68df501dd0760ef811e1a59bde6649daa2339b5e11e83c661f807671484aa32181424a08e767b28fb28e99a1a12b81e615340771a59bde41d9b5e0f1987e04784c26648066))))) (q (ReplayFast.packedGroup 3 0x13080760479b5e07483be086987e4209bde0f2a452767421b6d78c8e03383c65bb8dc26f78c267e29e5a89741d36d78076130811e23381d261f821a7149992019845e4a08e7e3b397fe0d98bd275f9d9e109888e804421b01d84c212384e695a41d36d784c201d811e23380ce01681d26f7809a0869c52664845e4a092ba39f9d9e3998bea309a65220d87aa7df9d05086c076130848e8d19a1a664910223441d78aca34d074db5e03384c201d811e13c8c3a61088ba074a34a0ec84027678fca71495924ae41d301d84c230e84f2610811e898898a6649a1a48588d101dddaa) (ReplayFast.packedGroup 2 0x11f20d8c7101dc4c201d81d23d3849e300987e9b29d9e04783be0f5837e6f78012716411f1308076074849e9b29d9e3d3987e04788ce664866201481726f7809a08688f27638856059a1be037421b04788ce01d81d21278f4e9b287e276741d3)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,7154040715702963204),(14,25807876639),(21,55399466),(29,67205180),(39,28504847017),(44,15833585258121),(57,18151616032777),(58,4088545417140809),(63,27026076295),(66,14321487258247),(67,16265550367),(69,88108),(71,16042568011849),(72,66962073),(73,31316856485),(74,7047339142091398),(77,13766483845257),(78,220001),(82,17209454042763),(95,15969947823752),(96,5438648892950),(102,96404),(103,4439367833957769871),(105,6838846670840452),(106,17546997218948),(112,40181877),(114,1912738515754624294532),(117,9471473955654153),(118,14179607584911),(119,10351220562611727),(128,14663336150150),(133,2051487104609281724054),(138,1968079522238501036682),(142,30254924433),(148,25320866486829),(153,49888915),(154,6838365632402564),(157,2356272008341423217832),(165,4439367421650088597),(170,24736245896),(175,16999530716318),(181,15490524221603),(182,17548210688159),(185,55933087),(187,28639051417),(190,55933061),(193,16317309628629),(195,21381065870),(196,25543128214),(197,25543128206),(198,25543126158),(199,4619862287038059068),(205,25813917741),(217,20075359784997),(218,8330648263241),(219,105667),(221,22591899693),(222,30646816933),(223,15691170269828),(224,31316855445),(225,16860746438821),(227,10348542382067215),(228,14311925769224),(229,10351220965264902),(230,1996073896697064394884),(231,10351222040579590),(232,8985302349468310),(234,12530342776454),(235,15829952975015),(236,15828877659782),(237,15829951401606),(238,9024752966254225),(262,32123737765),(266,8330918537753),(270,10492233332577802),(272,23399061130),(273,31452649643),(274,16103756617354),(275,31452124810),(276,31452649098),(292,62215845),(297,31859231381),(303,10492441772709391),(320,25682597543),(321,16034633436815),(322,31457105551),(324,32123213455),(325,25682595471),(326,4277026867214125733),(342,8743630961724),(347,2310247085608601717892),(348,47802002),(349,63532211),(350,17549412349081),(351,63530642),(352,32528492167),(358,28368253576),(359,1804116892665793037),(360,17624978187797),(363,9021518187155536),(369,32798492308),(371,13238067542391317),(373,7893829679890495),(376,34418825873),(380,10911423485731878),(381,16792833575060),(382,59061396),(391,7500104735242),(394,1967161203803037197),(397,13081444705446),(398,8811239547181722),(401,4203841376235900569),(409,12527377351225),(410,2183829662864013367),(420,8316179056717869),(422,17077411401),(437,21586252948522),(438,32935873173),(452,26349670917),(454,4475091667943983),(455,4583551051088052287),(461,53835935),(462,22550610727449),(463,1163753587530411975191178),(464,16041893009608),(465,7755157821557402),(470,22279759104525),(473,25278107813),(483,16042288302741),(485,50497628727),(487,3970782161138700453),(496,62490254),(501,3842321367176201),(502,1804118820301838858),(503,11406619797654020),(508,31752735),(509,55939717),(512,15696548434117),(513,14595962014340),(514,15695473642116),(515,15696547383940),(516,15696548432516),(520,4169151857939541654),(524,28504549952),(526,32927468181),(527,293118359199224309131521044),(528,15696548432533),(529,30252828305),(534,4186670233060135433),(535,5911824375046506504),(536,4474267034205722),(537,32931924617),(540,15833180768905),(541,30646553225),(542,2273154701307704062614),(549,3697387695772681),(551,6874167943152158),(552,10492576661261834),(553,15970888681608),(556,31602362568),(557,8319480007544877),(561,7297136859622022),(562,16108059989642),(568,7226434787850),(574,2292126543291644975),(576,31730014916),(579,14937676148390),(582,14664679641753),(583,13689750181400079),(584,8947705131089997),(585,11759150178274318),(586,62232621),(587,2309813579994122501775),(588,2273262788112292355734),(589,5378642594998538279),(591,8811239142405263),(592,2310156276534588028047),(593,8987504870256287),(594,16383207118022),(595,14321487285390),(596,16383207117966),(597,16383207115918),(598,16383071587470),(600,15487836451481),(601,2183900653712085560),(602,3681985048455712792),(603,2292092596138572814),(606,2183407864999603737),(613,27564005003),(623,9022070767325328),(627,25813917743),(628,7226434788877),(631,55408788),(633,11970670340647492),(634,4263160532201492),(635,11970670340647444),(636,11970669802981396),(641,32805067465),(642,3970782161138690180),(643,15146920260244),(644,16796599290004),(645,16797136160916),(646,8210695191549992),(648,26887639592),(649,7895344325378079),(650,30254913701),(651,6133853018201734),(652,34146940500),(668,17077399062),(675,4294759441364491396),(676,8213794818171529),(677,2346560696264755838036),(686,15418974089336),(687,2291247828820851767),(690,13246177254617144),(691,17549418646681),(692,4294053211561031725),(693,25305036136009),(696,104124),(701,17555465796791),(707,25305036660777),(717,24202299093072),(719,31734471363),(726,20217631100425),(728,34425663201),(729,34418825929),(730,30256771280),(731,34418833609),(732,34418833616),(733,34418831568),(736,7011619336587609122),(742,62246572),(778,4205497726623109270),(784,7367300248048260),(790,63820456),(792,21246320705),(797,61182120),(798,13766485398046),(800,14315832778760),(804,33750894781),(808,8425314324685005),(810,34157225131),(811,27291900075),(812,9293627412713988),(815,12814615305017387),(820,16317982808109),(821,62232748),(822,59091664),(832,6697699686039186),(833,34154072750),(835,34154060974),(836,32123737738),(844,8330916698649),(845,32930355365),(846,9436912354597380),(848,34157226730),(852,4511883240118260915),(859,125652),(860,7895482993000529),(862,16385488820934),(863,2292093905974636600),(867,8743633055257),(868,34290362002),(873,14940766044831),(875,4476745904325176),(876,25854794059832),(877,5299931857844981254),(878,28494080651),(881,1966246616825076228),(885,63822508),(887,16659698002580),(888,595841864647958121852769412),(889,4295322534408691854),(890,12666569828485),(891,22279223282185),(892,9467761218294790),(896,17626477227246),(897,17626477227198),(898,17626477223102),(899,17626476174526),(900,17557085609150),(906,13219013931063),(908,1803448389193189897),(909,203589),(910,7081983121665035268),(911,27012663350276),(912,16262655519),(913,203559),(914,276136600307031751799606276),(915,208749),(916,8743641198623),(917,1885177189232777915416),(918,32132127907),(921,203529),(923,207625),(926,201485),(928,207629),(930,199439),(934,207631),(935,8316591373581357),(936,12530340134463),(937,491865409691184547768328),(938,7473339381654148),(939,30646815381),(940,9023445011570733),(941,23129574037),(944,204577),(946,201509),(947,203557),(950,10384342939601924),(952,32139233448),(955,166699),(956,201515),(959,213805),(961,34284602015),(962,213813),(963,211767),(964,15418970652703),(965,51726893),(966,33320473),(967,211771),(968,213819),(969,208745),(973,1876317632331804719),(975,222017),(976,32805857940),(978,201541),(979,62212745),(980,208709),(981,17626477223095),(983,6627326236325913),(984,17209454057099),(985,31729223868),(987,211791),(989,10281332988987913),(990,2365767216764267583572),(991,3887010409665827738168),(992,7507624616862340),(993,3876132708717076),(994,15489719171757),(995,8177095001846408),(996,219989),(997,1995749638349062213764),(998,45144653),(999,22967089928777),(1000,7083676930625537058),(1001,2208537054542600690842),(1002,215929),(1003,67492541),(1004,10492233063878159),(1005,32677665966),(1006,8601229867436140),(1007,13080099640991),(1009,7755433906362533),(1011,3392558803611570697),(1012,6415879905289354),(1013,1116585245166032083297414),(1014,2143214871364120891942),(1015,8354806125139116),(1017,4439367835568378503),(1018,7895345002496081),(1019,1007260601924973761540),(1020,32928518309),(1021,51728549),(1022,1163772196933147022142599),(1025,217969),(1026,8667952042027657),(1028,15147331818117),(1029,25305036669513),(1031,61186697),(1032,609536385474181467140),(1034,15489446257284),(1036,22969371630153),(1037,7049818553786505),(1038,23130362021),(1039,32530589343),(1040,5912387944550011462),(1043,16245362598537),(1047,14254624414374409),(1049,64317083),(1050,9023439911311405),(1052,3840668213714445),(1054,14938614345877),(1056,62738057),(1061,11440149525961220),(1062,30659676804),(1063,3591766269508623),(1066,13216728019513),(1070,1948551218833166868),(1071,4512023977606601899),(1072,12530336432703),(1076,34142510222),(1078,64875241),(1079,30914203279),(1080,32932974757),(1081,22280832846357),(1082,32530854579),(1083,8316593791073325),(1085,4582918419585228352),(1086,14045654598225),(1087,22588457529),(1090,7048439057683078),(1091,61164169),(1092,16792295131284),(1093,8530729332988974),(1094,29978352703),(1095,22279761463817),(1096,2960444330364965),(1097,9291426235685385),(1099,25949978257),(1103,20080191621641),(1104,3699591022661129),(1105,13218612853823),(1106,15418974089360),(1107,3910831337905670),(1108,27565316767),(1111,6803734510729258),(1112,11406963394220548),(1113,3524013168269834),(1115,2001149307240846345),(1116,34553036953),(1120,17623916054605),(1121,4040618732812812372),(1122,32140284461),(1124,17077399071),(1125,59080857),(1127,17626468547743),(1128,31734472397),(1130,13286388870289),(1132,4265429349732920),(1134,15421267873929),(1138,16792833582244),(1140,27411929645),(1142,7892865466310696),(1146,7188076619120152),(1147,16383610035910),(1151,15489719178436),(1153,9024754719489166),(1155,55624281),(1157,31870783655),(1163,7189176131035688),(1168,3681984076846471689),(1169,2180776513563897453226),(1170,3609013346851369481),(1172,31317642889),(1174,17479212499519),(1175,7050087910122048),(1182,49367685),(1183,14183645126737),(1191,15420849431117),(1194,32805857988),(1196,15414409109624),(1201,3031988538779652126),(1202,3464334109464363032),(1204,15418974085240),(1207,12529533252153),(1208,8600685085300936),(1211,17553723327129),(1212,2272956331814239162006),(1214,63530645),(1215,7473408101683332),(1220,6767926818668601),(1221,17480965242513),(1222,9020133161851429),(1223,4511848055746156715),(1224,7508384828437137),(1225,3970215149742133894),(1229,17616928852116),(1230,1792636978496113550468),(1239,9020281235002428),(1242,32928516740),(1243,4511953608862424235),(1245,16800082391204),(1246,8811376984816277),(1253,7050088989888569),(1255,41755271),(1257,13423693340815),(1258,17624983495844),(1260,4041358217446190622),(1264,17209721459866),(1267,17479216169535),(1268,4403829828762527852),(1270,18500448966159),(1271,30089976351),(1275,13284240077358),(1276,3908425483557385),(1277,7753917499247748),(1280,11497396838026),(1281,31333126309),(1282,31870261420),(1285,60122757),(1287,8319479993639484),(1291,16246439517901),(1295,16243074091053),(1299,7050091137651264),(1303,7895065823597152),(1304,14868143219335),(1307,1894048284760873481),(1312,62766766),(1313,23529861777),(1314,18220865295364),(1315,1792816911374168958090),(1316,51730597),(1317,55918213),(1318,26212352577),(1319,12047289496209),(1320,4474267034227220),(1321,1025201040409753293830),(1322,1025255083605281739782),(1323,17485003858112),(1324,27016958317572),(1325,31730014922),(1326,17209454072986),(1329,12664957903493),(1330,108211),(1331,7261198177066560),(1334,16317838357136),(1335,108220),(1336,50682408),(1337,6697974697589820),(1338,24069098133),(1343,2189946124637596899482),(1345,17061408282),(1346,16454885153966),(1348,10384342940652038),(1349,16245355268763),(1353,32132906127),(1354,8354187651160264),(1361,11406962991569417),(1362,7331292567858733),(1367,13150294198927),(1368,67485881),(1369,17622424167556),(1370,16867599420053),(1376,30230747679),(1379,108180),(1380,9020126581249573),(1386,14183645102673),(1388,4439367835569164935),(1406,14595412521561),(1411,30256766665),(1415,64345812),(1420,12667513293465),(1422,17616925173877),(1425,17624983488660),(1426,7436156620010020),(1427,64349421),(1431,23399061157),(1435,8318861773920805),(1436,16454879108267),(1438,24070146709),(1444,8597655108790314),(1447,11980319309462),(1452,34418826897),(1453,6485626675287065),(1454,62496963),(1456,29706755211),(1460,32676090024),(1463,13218611277881),(1464,2253823276285522374697),(1465,2180035238952417630728),(1466,9023442328778797),(1468,1737314440083822105125),(1469,2309849959943228694671),(1470,1840990801943611913),(1471,571653829645508573959627406),(1472,4258024964297357369),(1473,28494064152),(1474,14039202945560),(1475,4258025376601632813),(1476,17622161185317),(1482,34139075191),(1498,3393192548585467949),(1499,11980319314085),(1500,15420588350048),(1502,11560603120168),(1506,4241209726848292506),(1513,63551667),(1521,30646815369),(1522,64349417),(1527,1921456566119264700936),(1529,9292596614273545),(1530,25818376841),(1531,8316176096614425),(1535,10280714513697284),(1536,14311925762056),(1537,4185825808144715817),(1542,30783661714),(1543,55937177),(1552,16455824940206),(1568,12942119083147),(1572,44912293),(1575,64344755),(1577,61196455),(1598,32528492181),(1610,31333140553),(1614,7331291516149805),(1621,8315766739854381),(1647,5857215542374697988),(1664,4006810749039628455),(1679,25281507977),(1690,13766481745545),(1693,20217633197577),(1697,4620286973400348729),(1705,9020279889143870),(1722,32123213450),(1726,8176613294420616),(1728,11565311006345),(1734,45173385),(1735,8386824561576046),(1736,13150296035472),(1750,2273100658525699920039),(1760,1967268544432590345),(1770,7009926146103710212),(1785,4758338403678032390),(1796,3735817413582200452),(1797,8316593793225836),(1814,32122162822),(1822,10382554892604422),(1829,125671),(1835,24202298038857),(1837,31869474987),(1840,57768075),(1841,17077408287),(1843,25547325073),(1855,13420730565151),(1890,8390129546786876),(1905,67224272),(1908,66713317),(1914,53839532),(1931,22280833894933),(1932,13218607067193),(1933,49888918),(1934,6697699686034578),(1935,11406621544843780),(1936,10915272582000150),(1937,21318892547606),(1939,14595962014357),(1940,64317074),(1941,16383207117454),(1945,213845),(1947,13837351070856),(1948,13353362459780),(1949,64875236),(1950,6836922120737924),(1951,32936921749),(1953,13219820810903),(1954,41757838),(1955,15489719176334),(1956,16449638322343),(1957,30256763537),(1958,217929),(1959,61182137),(1961,31452124815),(1962,61695643),(1963,63530651),(1965,32943220915),(1966,17553716244123),(1967,24474638501),(1969,6489412817049899047),(1970,199467),(1973,8354875116201114),(1974,53303467),(1975,26486067365),(1977,28506688165),(1978,47270113357),(1979,34556723391),(1980,51304526398),(1981,27432946341),(1983,30646815364),(1985,55915668),(1987,64317077),(1988,199463),(1990,20493313791503),(1991,16455287541928),(1992,31332585639),(1993,30645766788),(1994,17280321822925),(1999,32140282028),(2000,8142873914863257),(2001,13219016822951),(2002,64326293),(2003,8670639898856598),(2004,6625265192346756),(2005,2051487104196962504871),(2006,18422729284100),(2008,55918228),(2010,27017947271),(2011,8318657665536657),(2013,561963533549475467448880772),(2015,16042568028345),(2016,47802005),(2017,8670640303840903),(2018,61165199),(2019,1736990112672211292710),(2020,31322891943),(2021,62247591),(2023,19799679971343),(2024,4511425704497862283),(2025,125675),(2026,8597655094587447),(2027,32944540840),(2028,32945591468),(2029,31871060013),(2030,14311925772808),(2031,31870799016),(2032,31870767271),(2033,193305),(2035,17486885510315),(2036,34426678943),(2038,31998188233),(2039,28639063705),(2040,1876493624525727752),(2041,8670227180915862),(2042,6836921314907270),(2043,28637738137),(2046,21380014731),(2047,57768095),(2049,50687647),(2051,16317849112744),(2053,31871062700),(2054,27836909713),(2055,14252096437905),(2056,4620674419198098594),(2059,28321164851256),(2061,53835930),(2062,17624984544420),(2064,30255717009),(2065,100204087),(2068,14868143214727),(2069,8329577674825),(2070,45176463),(2072,28507736741),(2073,8989020060222626),(2075,125635),(2078,25854794574392),(2079,13237654822890049),(2081,3500503712831706249),(2082,25819435665),(2083,16262666825),(2086,28636704409),(2087,24467498520),(2088,8425379147635884),(2090,17486886296744),(2091,34418833561),(2093,4620111194643324049),(2095,7613041099483272),(2096,4617465615406617124),(2097,1876493624795238932),(2099,8668436978551961),(2100,34418833624),(2101,25854782762521),(2102,33200091784),(2104,28636689032),(2108,59087561),(2109,1876493624525753364),(2111,10281058111080964),(2113,66940575),(2116,30254928529),(2117,16247379041997),(2118,28494080647),(2119,53818516),(2120,24607800974),(2121,3754221039612924550),(2122,67224265),(2124,49888921),(2125,24070674603),(2126,10351428197436934),(2128,59089049),(2129,4265430962444856),(2130,27955367951),(2131,57775764),(2132,56966798),(2133,8811378329097355),(2134,125603),(2135,21381067406),(2136,8325680108079),(2137,57753236),(2138,30255718093),(2139,17555460275854),(2140,7226149638835332),(2141,59085457),(2142,14321487286926),(2146,100204079),(2147,34271477393),(2148,17280321821380),(2151,32002907853),(2152,59078810),(2153,2143575159334322085929),(2154,3843905938436734609),(2156,15491464001681),(2158,16449769906319),(2160,16455824414892),(2163,923708835994003573764),(2165,41759374),(2167,6836922121267857),(2171,3970641080187719812),(2172,8701967509033095),(2173,15696547383957),(2175,16247378778769),(2176,16864778488452),(2177,16247379040923),(2181,5922332856618116),(2182,30254930577),(2183,14868151087752),(2184,16383207118025),(2185,23380887906836),(2186,25854794051639),(2187,65923812),(2188,16247378249867),(2189,17614228451852),(2190,7188076619407896),(2191,67224280),(2194,67224217),(2196,15829951401605),(2197,13975077886396932),(2198,31854774933),(2202,9024755793232559),(2204,5660817894047757333),(2205,7754814358917828),(2207,3500820990655270020),(2209,67224277),(2210,31854776485),(2211,128660),(2215,14588961942040),(2216,14592988473910),(2217,32123738283),(2221,62740651),(2222,14869359047304),(2223,9023986684676628),(2224,15421658443860),(2225,28502748312),(2226,4265429349724180),(2227,14592593963652),(2228,31323157144),(2229,8328098115092),(2232,8213862748890262),(2234,16383071298190),(2235,32928516757),(2238,4265433515727416),(2239,31326309001),(2240,55915673),(2241,67469972),(2242,25952075406),(2243,24202299088457),(2244,8947292125806104),(2245,32140282060),(2248,15486618512532),(2251,30252806801),(2253,9330740770671108),(2254,11439874102266884),(2255,14389802781321),(2256,10280714513697293),(2257,62215823),(2260,3523669570886154),(2262,10351427123695119),(2264,10351839440555526),(2266,20218434833935),(2267,10351222039006729),(2268,16447352950406),(2269,10351839440555529),(2270,9504115968971782),(2272,20140715676676),(2274,16035036089990),(2275,12530342776457),(2276,15828877659785),(2277,7048441743351945),(2279,12530342776463),(2281,10492439491008010),(2282,10492439491008013),(2283,4582423495455047223),(2285,1299467443392221702),(2286,10313974195424260),(2287,15691170269833),(2288,31317904009),(2289,16036111405223),(2290,15897598187146),(2291,5922471102452356),(2292,15418974089280),(2294,27835835019),(2295,8530729332998821),(2296,29046966420),(2304,15969947570841),(2306,56732355),(2310,59091651),(2311,13770105614953),(2313,32808217284),(2314,61971139),(2316,4257390682329872429),(2317,31327604873),(2318,55674485),(2321,27431622765),(2322,15487834337940),(2323,51304526401),(2324,32140284584),(2326,7048439722725912),(2327,23376050819604),(2328,30253334161),(2329,48062111),(2330,14595961987141),(2332,14252096430734),(2334,62232261),(2335,5569182390880286),(2338,14664681484441),(2341,16247379040956),(2342,9023439911279140),(2343,8952249627277496),(2346,21244199489),(2347,30106263617),(2348,12531010440324),(2349,7085277397200020),(2352,27827707019),(2353,28368253588),(2354,9023443406199352),(2358,31869458595),(2360,1182624660796196881248904),(2362,2254762350482360162346),(2363,55648373),(2365,30254931601),(2366,7507624615810182),(2367,11978433175173),(2370,13766481736297),(2374,64072345),(2376,96277),(2377,55933081),(2378,4295322396969738382),(2379,7048441742037636),(2380,16315023723157),(2381,4619862286484664329),(2382,8986265760117905),(2383,27824827537),(2384,51304526367),(2386,9021518181867541),(2387,32537422484),(2389,32946903764),(2391,31854774916),(2392,20438893087),(2393,30645766805),(2394,31855302827),(2395,9023443004872760),(2396,31863177917),(2397,63822540),(2399,61723304),(2402,31854777994),(2403,62232741),(2404,5921439236297348),(2406,14590714915474),(2409,8987502718843064),(2412,4476744293695001),(2414,4150924149333504662),(2415,2272956331817464852147),(2416,1959071970865026768522),(2417,31855302282),(2418,14595962014396),(2421,4476745908531231),(2422,4582424594966674975),(2424,31871044268),(2426,33733826186),(2428,22015616777272),(2429,16037453581968),(2436,11407241090701833),(2437,61695634),(2438,32944525480),(2439,31318429318),(2440,17557083487415),(2441,19493323295),(2442,64342227),(2443,33734351019),(2444,24467505721),(2445,49888910),(2446,9434640309557764),(2447,34284612289),(2448,49361541),(2452,9293627405898246),(2453,9293627406424585),(2454,64318643),(2455,23399061135),(2457,34276195993),(2458,31452649103),(2459,3898195765886259332),(2460,25949450885),(2461,14179604701327),(2464,7895343932448844),(2465,25684174482),(2466,13150835797144),(2467,55918233),(2468,15490524213401),(2472,34418827417),(2475,4620002472362014765),(2476,49901215),(2478,20080727443981),(2479,24869412489),(2480,49629833),(2481,9023166901178409),(2482,61167781),(2486,8319482698194492),(2488,14591914732078),(2490,13763254211113),(2491,13216726143007),(2493,7050084690985001),(2496,28495637022),(2499,34271477401),(2501,25811296832),(2504,14044584525888)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28937,get4 s28937 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28937 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x313868e7a282463a9467755fa17655c959682395a10a3c6661eb86aa55f827a2c9814a0338b565688e1e9c8a10600b95322aa86763628b6a2218d32565a3e29098212355828d1aac6661eb814a40ba17688689aa21186aa01e8eaa85d8b2652b957256595a29c5958a2068c4e271a1062ce897a54c486327c93810a3c24e2a6828e7f1a2291aae11e1aa8b0200492fd1f2c7ca4e046ab8478b02849801e4bf42b309886aa0ac412b3618dda1a0900246c812a28c95f654388fa578412b361812a34c842a33b95dd04acd3253e402f0b2802e00c932500bc2ca4c9812a004802e02987e110aca9a361842a3588d7d0cec07a8b341770b18861052c14a3cba1761eb81761999196387874284190563e2868e4e5897e0ce899e0a29fb90ced1961d0a10685d90561a3833a1bd414b3cb87ae2c9817619989aa8cb94ae07d8f3205250f7569959655c958a528957d0b5c2d64784f3384187413cbc7ae05d86663cb91961a391e13cbc7ae199926d3aed2da04393591d0d31278c4497514803a4e442d71a3926d05dd02e85d8f3204887ae19981762a7a40a886a7164e7a18e84194961ad86f60b587420698dfa14f848a12683aa1258f2e56844976159d3e6599c2a6cb93f26ee433b4f8956e561824a060852a535417740ba1763cc81221eb8b261998b5620c8d6e43d82fe0b2a1061ad985e0ce8eba39e92021d186f67498456017996e05881762378142752849670c520323386f665b845605b50f719987ae9c5902d415d2ca4ca502f1eb866649c472f1cc872e4eb4faf7b6844e2428b8a87d48b32e288b13e7d4ce43d4f8b55e803a4f54ad72b5a3ae54d4f7f27294fd3cfc7324804f331eb8e1d2b5c7322b54f2f14f944d2b5c7264ef414b88689aa8108b261bd8fae3e2852a51694d20ba814a970473b09c876d199c6661df9195199cad61ce86e2611a10655686661bf92be85da46286395d25819522206897233a878a3ca8f6e2498f9e05e95ee26a97e536cd2c23cb90563cf867e36c4f2f862a0465ef4db31c2a5f12b5cad61ce98292b5c73a4e0461318486b527ce1762d5935627c87c91cec77e3878b261ce86e21a08db22b582ca8418f2e85da4620db8f362a78cda0b5949625781a61be878a3ca8f323c38f7e63a953d3cdcf3636286e20ba8212400a0d640b8f3e1bf8789400d5b68b295c13cdd53e550a08e5534f2f2b5868236ca1061b89256362824e79186fe3c3a02d2b5c6822c9877e318a17600e940e4fe897e823941a2a7a4f63df9412400a1624ed852a3e68ad536ccb564d587ca47da17627ce46286393424d9a1624c347cb4d5810e4b5473b61186822c886e21ce8a9e81087ca0b2a0f2336a16a0ba895e08f928a42192a631381aa3cd924d1f2c73a2a7a042318473b1df98461a08b221b8873a0b2a10683c82ea1ad9f8257e821236c98a226a98321be8fae1e289023ca8f2e1f28f0e79998ea553a2a227c58eb362824e79058a335b925693b9fa936ccd6e8a7a09e728473b1df86f61a0a0f262883229c093fa4868c4e36c90263e2853e7a694121ce93a1628d2d698991f5611c77e38757bf495a46649351b34d0937246c93555b9d6e65ef582b0c894255b9d6e660a58332c99e362918b695f9cb268548b6956ac32248651eb4a180d247c51d747a91d5498c9824984fdb326848e1368696333461b3f695a9085c61a08557e32338165131db5667684c66bc579367d845e676561758597c1458c05e458578704f889538fce3e39857672cc8fdd5d8cb4e37f90bd5bbc20a15c55ab760986e2149d6d35cd5aa35c561760b845e5fd560364699825f0914265e55eb711845e6d355db01f9f251dcc2ca1dc412b00981290adca520ad4043007804209055cf6d399821179c4556edb4270e845e65d4eef3bb87591a5cb862e286960ec55af01f80ae18c9f4204b559b29aa1f13ddcf76026a3b93f9e36a3b98e6e5f940ab02a8fe5555c09a994555338d9e2d547c3ce73e55032219a69477ccae3439fce14491dd534cae67ca54c32b9a191516caea8815433149852e1d9542f2fd9f1d4d8d82e4d4d8764d3c46e5f052cf7308d114aedbd64a0c3c273e524b7089cfa1189b29477cc3625351074419f8e6ec510744183c63f39b29441d7f60f0984d1eacb861ea51032cca495439d24a4774fdb3f69d72215986941dc1421f64fdb212884e61c4f6b3da8fcb6d397f60f99b293dacf6a0f683de61c468742a90fe1a193293dadcf60f8984d2f2cbca3f64df74f08d75378da12632847a6764dc311e9975327c3aa0eb80268f24c7398b8e0131be62e3824bcb2f283ca0f597f52f2db4e61c83c66f4498b7619b4a11e997d1f5c13e1f5493b3099fcd24ddef650b9ee5239c45611148d32d48de11f8de7a7a247ab84683b11a5c026112466338d90e518cc07e8f3416f05b800605d45df8a19ee63d94417105a566066451f2c9a24a06682f28a184c30b382410c2e24a84a8135086deca24d41d33068c226f4417320d8809) (ReplayFast.packedGroup 6 0x3aa41cb072824e15e853a38692be35b92de93b9d5515ec6f209386721ed875615e467307286f20668d6e09387a215e8266090808617d457b0728cea4ac42ef5b89d41072c53a99c86f2093852615e8e1a1ed877a45482ee875825a35b85f60d28ff61279f260668b9208981ca26e91824a6457b999824e1bc867215e8ced19cc6f2093a036066863a08d8d6e17d438b19c9d126ed838a9b8457b946a48a7fba15a81b85792a6d78a11445f74729f8217d40fb03ea0511c7d51a58a8e1a3148ce6751a0aa75445d7175871d29cc3c26034a576e19d460f698b1258c1364398c7661547f72b380fe2aca3722bd8a551aec87a31d464f68199ee0f099e50b9c64e4b582e64f2464f95892b515ec2361fd8db10b9cf1a50a424f25882e6093915215e91c246f947e027a1aa4af457b0b2a0060ef86ba84c82ee15e86fa55695ee589962e2c589824838abd0b9c9620938a72454a0061bc82e60b2a00619386ae0bb857a51e946a51c972a8514a7309383be80186ba1e6a131258c24e25886f2093a0060b9c2e68b14963258a131093c24e15092bd1a8d42204395e5093c54209386a248e824e29c8ea62a68b561bc921a0438c524a68e5280d9eba4b04a7329c824e3a9c6a647d4d7f47d8a732b592b5093c5424af85424958ea63aa8d7e093a63e29c92c135fcd7e4b58ea698f8d7e8c44eab4ad8ad635f91f53a9cd7e8b14dcf2b591f535fc6f29498d7d36cdf6a79c4d7f1508cef4af8ceb495921a39092ad318e15a17147231c893c61ca94bd1c8c7224ec4b4373286ce7174a833ae938527bca8227b45830eb83aa2e785812ced4224f795e52b5c3264864acb4e990d1295c2622d38d9e4bc8acd28cc02a4424a0b1e89d0527cc07e88549eb942a6e9271c64e2b2497b26089764d249672618965251da86741492f1c28f3d0fdc3f6049450f14397611a1c3be1a14923213916523eca7a410474398c8741218c0527d6485f03a8e2d211c0ea96946330fc863120fc0ea40a474f03a81991cecb1e54a45e31789245191c6468f1472f11b909515bcbb615b468f29596f519dc3d651b451b146a06118ec49e545457729a9e8638143bb1c2872d0e8d94a11e9b0d0a3de8a1cea635092d24e07392a5091cb3218e8fa5060c76284c414b0cb92d504ae2a65a78a6a31c40eb0a386f204581820a386f21788cd604aa63e35b814a84aa24a09183a209293664d0937203a9381092c14a04a828e1bca63e35b85e23358182091824a4749e250e8e23e2908b265aca26a0ee924e32e842e720424b052828e84a9dc62d5812a98f8f062578182043941a48693fa50996b2313821e8319411091e63e892a4ee5c1a63e32e96b2771895e84a824a574961a0919605092cf0698f95829c0418304a828e98f85e2578814a771895e88f8a463c1a12a89295ee503935656d929a1a3821e3588b420928c4e5ac883e5778d8a0608ea655094fa03483a251a43bb110a62e3d840eb31380e90a3c67656885e204a814a892828e15d83ba1d386770ee85e22d5a7220ee814a0a3857635ba24a1fca7021a09d5682286c10eec14a0a385765aca1762c9812a17882ca0ee82ea0848676574960657b961a5488cea3e14677052828e04aa24a7f48d6e19d8682052a24a0a3857604a85e2218814a04a9fd20b2a1762c985e23cd457715d9272052a24a31845774af8b26178812a0529fd2771a12a26da23e4678a362919e8a24b8dce15da24a1ad8d6e211867720c8675211c682628474f60a88611d1d7825e788de5a246ab62597d623798b906cc3ca609412b05285e204a81b28a196b285d962e1d186aa586474789293811aad5ee087960652895d106cd2be04ac1b204a424708790b906cc14a8a18d6e88f8a461bca12a89285e22d581b25aca5721aa8246575a08e57c46ab578810e3e69e269c091aa3de42478a18d6e36181160918d32358970a78942474d5824657741b34ab92c2361929a34c91f504ac14a8a1812a1788b5606c892257c41b304a814a89285e22d581b285d803a9c595fa1a0a70236b41b347595aa49c412b0b28b26052a23e0ba82122aa85e22a7812a57c95a61a0962227a95d504ac2ca2c9814a88f86aa0ba82125ac8aaa2a785e243d86aa0b28b26052a23e291830e0ba821206c96b20c486fa2aa8a9e89285e204a46ab052a23e0b28aaa1788b262a7874635ba4ee91a9df9199c27e21745e30528b2282b814a1788b220528b661998b72257898e47d814a8a1a4ee4aba23e29186aa4af921a4a292a62d0824a313868e08782460608ea620f92c249380d2362923a0e892551aac14a8a1a23e291a0060b283127a2a68a1d3a67615c92be1a398a1199d27247d8c62052a23e2a79dc61aa894635ba4ee19946ab36c95a919de2c61d09d55199c6b698c9d5510ad3ce2b5428f052a285091c68e3388429052c7ae199814a45c932d07ac99e778414b1aa86662c987ae05280ce55f828e85d957225f86762a7a4f64048cda282958a07a8212568a716)) (q (ReplayFast.packedGroup 6 0x2e98b9616882ca01091160cb90ae5279085010c1761c085c644a804246f855a47345c7875817a09687021b98652157878a3ca90863c38f1e3dba53e17c86d645f84ba25d892628786dd168d0ce0ca801d05dc32e42b401f00791ad010cd9e0d383561d88272192401f00780ea04885a20bb834a0d5a15a01091ca1ad8122171832205d45c72e5a106418a11288692e1168c2ee168401f0bb801e168d1ae1ca85a1010cbba2e58d7601085c5168d0b641b803a44c401f46b872a433832246b801e85081771fc90a5007d1ae16882ee0078b961ef899e20fa176989880a45a90a645e981e05d918d1efd196416455b1b985591a8c0ea0bc45a30bb91ae1ca90d6471803a424436f168a2be693430b753858a6e442ef856834a0bb87a60d58bb21e48b9603e81160d48cce6558e9e1a4859216286d26c242ef03e81160d483560db86ea2ec834a2e582ee0c29b161188cce705436f03e81161e886ea0d283566d79cbe162879a282430b0bb80fa04586ea0d286d253987b275a42ef03e81161ba83520d283567039af21629c221ec935d0b0c7a21a842532e19509011c0220d4a27d00fc4726bf403381190463c8872603e81161ba855e00c86d60b0842e4fb40331ba9505008c032094a41a008907d00cc03e00c82520db87be607a40a9068a4694f889d00fcbb60119dea15fa06e90a803e128849e80e403f094a41a38b803300880fa094a41a0bb9dea27c4023094a40a1ef981e42c8a460db8022011803e00c908e94f832691f42ef0948da690242530bb82522e48bae2588cc90bbc2522cf82522d58022011803e00c91c245d810e1caa47d094c25244e830a33791b64708a8a0bb91767ba89823f090062c38d2e40590f2311915690094990c2d1c209487c2423836e008804600f803206d803a91f42ef0db87be80687c690e91c22ed8b923598ba2319825238ba41e78742530db82520c282ee27c912e0b2a53a4c5430b41f82534668b1248380fa045908e47082ee91191768159eea26091563f0830a4018251227c9f2281803a2274a0773f90c927cd1a628990c5263ca8672b47c70db87be1f18b3289d49630db87be1f191fd22fc30242744ab12a943e04547071c187024ee466b1b98d6219a485b0be8f811cce44e4128faa361a07d173cd8629d8dca0b1873295090464128f227998faa889a07a173a2711fdc0ea868477b2b38e191d5c3c26f446df3ca8f3a3c7813a2cd8ac62b086dd1cacb2603a9ffd1c7cb2603aa1b11bcce266c346a39ab86a26e4846a6c346a31168476721469f62c83c66fe46733688b9e4be864119bc85a86997de600463b5c496cd17ec5fa630847e67845fb11d847263345e3639992e0f7993d150c8be241453b5ad97ee11a8f5d149cb9a2fa8a91143e2b698ba6210e2d4923f1436b6e59e2611e99d103ec54203e430b0db899a5ae42ef1efa01a0db424f43e8fe9072cc5657440fb03ea00648681ca09380fa0bb8b564af92c2043929a83c9cc64a242ef1d28845072d2be03ea00607286a22b591f60bb94e231480fa80181ca1a88a8a7f7921a4b0a4ee97542ef03ea00607286a209394e214e8c520bb89c243e8c761a29d2d0bbc0fa1d2824e14ea00607286a214987f637341cb09381ca0bb81ca03e824e149a0061d294e214e8c5231d830a09e869e2589d0a1ca92190c2c24e03e830a82691f50c2c6f209380fa1d2a0362c18d9e3848cde5388c52066853a149827653a8afa2cc8aee42f84aa32d8d263ff9e6608492b688992ad0bbce1a538853a3148c769b141cb03e824e149a0060728aca538853a0bb91f61a78ad61c742ef1bc8b32730a0362bb830a0b382ed072c6f2066a0362c18aee2be8b3203e824e1498d9e1d281ca5388e1214e8c5209d90be53a84aa91491f61a79d0a73d86ca70a430b0668a061f9a15a3d9873e365964d0bbc24e99c82622ac80fe0ae8d6e27c93f647241cb0988ab240282b903ed2560728b261bc9ffe4af80fa0728b56486810e4a6a0f20bb928a36392c103ec6f20728b26730824e0c291be470938299c8aae850850e3e5895e9a495ee033961a0da80fe09780fa574a32251f8c560849fe10dadfea178430b072824e0c292d6143940e9a4941a0e293fa9c083690e2c1220e2430b0728b5604391920728b560c287ca04895f10c2c1ca0c2850e4e245f7948a45d178c5fa3189e710e2c24e9a4a6721bc8b26730960e03f836e178838a0899fea15c8d6e0d291c90e2c24e9a48aae99c85fa9319e7285685260e245e317882267fa8a9639090d5178c5fa79ca4b20d2a15a444450f1bc819a08d8d6e143438b2d1824e1de8ea214e94e26808389143c6f280d824e14e863a17d430b1bca0362c18b022be8b26093a63e1498e162119dc688f898e2908e0214385e2127984272585f50bbc6f2072a0362c18b0283c824e2c9a63e1498e162119dc688f94e214e830a2638a4219b8c763809e924b385e26109c9693b82ed15edbc660983da6b941cb0728b2e1bc9ffe) (ReplayFast.packedGroup 6 0x40c87ce25f80fa0458cba08e80ea85d871e9728cd607a9605097de6617d422308e961a1ca823a2d5810e50641cb85d871e56d872a85d93fa2d5810e85d95d103bc0ee288415f916933e31592f503bcc52072403700d86ae03b4037057803651f415f00d815e03b86a6512415f00d815e51e8aae88f87b203b415f2a2865e362827a03e81161df815e2c487968b58d62259901a088a2fa3c29e6627986ea1578e4217683320d8a2563af415f007815e00d9471057c0224c8801621640ef00880fa03b823608c801e057825e79ca0363358536151963212a84462e28baa35d9375097c0ee08d8d6e009815e03e8536151844258c84aa3759375057c0ee08d803603e81160578026097946228d8a3a2908d6e14d85461eb82e61108eb61ae869222f977a0da415f00880ee0079fea0b882de08c823608980fa14d80160b9815e2309f6e52ea1ee07ca4e103bc02253182aa03b819a005801e85c47572e5a4d9191c47e6cc9ade0f39809149c476149985a0f09821149c3da0f19bbd112c44a11d97d20f69969112d7b663883ce63b403700d864611287b201d444b191844a00d83be03e811658c85260d78fc9191c0fa1ba8115178c0fa1d945270efa57e03ea6ca00d85360458526111943d149c0fa805444b00d9a3e14d803607c81e6112864614985e23d383be03e8b9a8e4898a1d58a1663b83d26384a170f783ca645498b26283de5bc498b6b283d26ca475703e811611984721d59ad66759ac62748c9a9789ad11d5c0fa0f4a56a6bb45e31e885e1149c64603e8525178cf4e0ef827a03e81161df85e2262875611c9b626b699de13280a20c0813e06183323b08e95262c0fa2e6a391178c3be6609902659845a0f085e23f6991d1d5dcf61d59b4d191c1f285081f200d9102191464f3158c52571464703e811600d81f215681a614d943e32b81e60468d728ad8951069c1a6262455b03e9b19112c03603e81161129b1a171444b07c80361ed80fa3d3822a11297663268789112c0362b8422b03e8cd5069c55a11d847e63f403714d83be03e87a61eb963200d83be15e8646041ca5604183de0f89861041e0c26cf40371e982e600881e607c801e0058a16008801641380fa1e983be58c801e1e4810606981e604687ae14d811600d825608aa202203836a2e18b8a9c0a392112864e0c08e9d285cb325bf415f008801e2bf8b0653494c207b808a012a62e0574a0b1e982e5281cdfa34149f7195868a54b45cb6cf85ca75549f36ba84a9258c47611f98ed0b0c0fa0b081150eec3ba97693e909dc6360e98275249d0aa43f945118ec63a5d2489f497926920fc83e5af9746169971520fc83e59296c520fc58a16f97251bcd74a5b3858a5cc463b5b385be5eb45a338986f26e5990e6db9b7a60381422f789210c1c5be77e99d262f9e127238be605089210b9c0fa2e68dd600587ae1e483068a28c0212983ea8f785a21518c923238c963828b321b782ea20f82ca18d80ea0b9430703e8dd60c1a5561eb93aa4be96450c1c0fa37580162ca83062278dde03e94921eb89f659143070058b2a1eb80fa375811612982de0c189fe4be93a90c1c3063df8cce326863922fd9c26e1845e71f489f2ca964e285483f2cc87f35328d511f1c05a0f18f7515ec57a1f183ce29c47c761883c66cf478b1e8879203e878a04547c36c18472651478b1e287c211695911f0db5e119990d171c5c66d7990e11f9b91171c5c64c69da9171c476171478b1e8879203e81166529b0e11c915d171c472673455b6dd847266b401717180160a0c0fa156401700587a61eb80fa171878a03a81165dc83260a0a0067af863e157865a72942831e280fa17c8115005c78a03e811600587a6171a6ca9b0949203a970a58c981e6be854693b89c20939c6e11b99b1005c0221e285c600780fa0458ff28bb936a005801a523970a95c85c61e280fa3fca2ee4da807e03e81161e9852e59796b611b82825b9827e63442830a0828a5ec47bf21486751e2c0fa171a5721eb878a95b47631d887be72685aa75247bf1d885c21639cdd1e2c78a789a2ee34d9abe1639ce11e2c5c21649abe59e9ce11d8daba69c85926a046d730788bd18fccba55045c717180fa18fa13603e811618f9eda95c80ea1eba05a8ad86d51b7cada2bb82e918fc5c695c80fa04587ae92680fa04587a61a487ae16f85ba1b7863e41987037c18d6d1b7c0fa0459f0e0da463f697845e63645c703e811695c85c61eb99561e98692162a499171c7a61b780fa045a5728ada05a1eb9eda03a86d603e9eda1e48702816a2b618f85c611084460558b8a2ea8df518fca5e296863e2d2a57203a80fa045966e446853637981765e3847a59f470303e87ae7b686de5b393365b293791b7c0fa8ada05a1eb9eda95c80ea045a62e1b5c53694a8de605d8eb117cccba50345c71e987ae4ea45a31298dea957455b597852e40e41774a7817625d929505dd29e4a44043008939e7fea4f9007c2ee44d801e2ee8bb2))) (q (q (ReplayFast.packedGroup 6 0x44831a14b80ed044c31a31181aa14b87b203e8ab20448f8e6be82da23c8cad044c1aa04487b203f834e1eb80fa24a83b72cc8eb90c6c1aa0ed81aa136852e1ec87ae03e92160c682aa00f859b30080860df43b77e58ab213687ae03e831a03e852e1ec8b9a0b6431b3d3803d0b6c59a0aea0da8ae8a5e6d641ab13c84da14b85361ec87ae03e81aa0b68b9a24a9fc283ca19e37889ea3de831a1a291ea60d84665f3431b1a6947d09be30a0c6826e0ed469b48f869a0a298ae33892311a6d2ea1a692e527ac9ea942947d0b6c53635f84ee1e8a63506ac52e14d87b203e8e162e68d7e0d381aa0b6a2513dfcf7e64f847e71d4f7f11a846666e4f7b70a9cf6119996535ac0fa03a8d6a3de87b224a8f313dec0fa03a822a1714b633838b623824f33258970d00fd5ce00f84663cc4f776bb992e11c9c213ced9060f0992135acf3a14b80fa24a80ea2c98d6a12a82f213982d23dc844e32ea57e51a8c5222d4d6b2c98f3a14b80fa24a80ea12a82f20b4844e2e28baa95f8d6a22d8daa3458f6d3d7cb2603a8b463d784a93dcd9c676884726e24f6f6e399ca11c9da53d8c28a61d4f5f0bc8f5b2be8f1d3cfc8e612a49b726d8f3d3cec0fa3ce8f4311081561fd4f3f49f81a53cec0fa24a8f2d3cdd8c6630845a6324f3311699013cbc0ea12a49472518f2e11f846693a4a2b28a80f9258c96265a84726cc4f2f6528f2b11a99cd3c8d92e11698ed3c7cad62bf9fa21104de304d80ae8e5a44a0ed464783c8929112c44a441403f00f993d17ec5fa37845270dd837a0069819112c44a14986453c4c0fa33ecaca066459f117859d09dccfa09d49eb0ef89e93c3c4061784db70f48db5088c22212a4f0b1bd84a132acd4e32a4ebf11380f93aec25e0bc43570d58d4608e4ceb2e48ce93adc01e3f5424752082453accba603e4eaf072a49d0e9c3a656b4eab0f298152a3d24a2a39aee11d9c2d2a3c45a11a9b3128cde5628c8a8d3a9d72216396ad2b3d95a16398dd0adca360ad49277e98acd1a1c6862494e9f0b5868247c4e9739e8861394c2725bb4583188858104cc83604c4b533b1a341208cb522084e43214884a6144e1b725a39137dc9fe35b4deb7d88d6d368cda247e4ddf6e19ab61749e1d375e3825ff4dcb43a903d36cc6021604da72a98d6d169cda636c85a6707995a61293f26eb4db372399d270193f262f4da773985a678a4da335d9225367d4ca5cb96ca16997a920fd4ca20f4d9708c836a56c85f5352cd4a4be49332d28931260c9824f992d60cb80ea508498303a8d764cb8326567436f0db9b2673a85d269e489f2608d9622749832609269365cd9e3659fda4984d9f55d9fda365d26a25d9265363dc2a74e846e6594d8b29c81e935dc32a1df80ea3c492b51aedfa6113423f08f89ca11886ae02f86b9359cd56946a70132fcbd632f4d532cf82e934de14e2424cef65698de16a99d11a8cb062b986a125ee23a06d897927cc1ce05d445711589f11d5c4567cf450f11587550e2c4561434117115838903ec0fa045412b11581292e6c4562e64ceb1158fad339c4564774697115869531bc45631b4c731158c71335c4568ef4c9f1158c9d1d9c4561d94ccf1159771331c4563754cc3115a1c128ac45628a4caf1159409324c45659e4c63115965d2efc4565a74bbb115931d2edc4563ef4baf115a0152e9c4568164ba31158fdd2e4c4569624b3f1158eb52cdc4568284b2b11597c52c5c45686e4b13115a6c92c3c4563fc4b03115a5e92bfc45698b4af7115a65d2b5c45632b4acf1159fb12b2c4568964ac3115a5692afc4568f04a97115976d2a4c4568ad4a871159ae9144c4561444a7b115a28929cc4568bb4a5b1158ead295c4567a94a3b1159edd289c4567b64a231158d350e1c4560e14a1f1159ebd285ccc2045449f1278115279c4567bf44a31288115126c49a04544871218115123c48e045448b12281150dec4560de437f115837d152c456152454f115854d110c4561104553115855114ac52a045444f115844d259ccc604546f711586f514fc53e04545231488115208c27220848fb1188f41234cb862e398fa098a5ba1de48bf4658e2d216dbca6199d5a7579b82758481b73e8daa76447e36c086ad086df1208647cb0f3a375008c02221647970089c111cfc02280846bb00888d11abc0221f846a7008948d199c0224ce45f70088f95176c022938455f008873d118c02293e426b0088269080c0220804447008a1dd0e8c022821436b0089fe90ccc022819425f0089e7108ec0222ef404b0088049088c0fa04587ae07ad06a92684620e841cb1c781ea57c81ca08e871e07a95e229e872a2d5803650387ca57b8c4e96c41eb072872a08e80ea85d871e9728b5603e811632e897e08887ce0978f5a0cc8c4e23e881a0438cd607a94110ccc0ea07280fa0458cba088825e3d687ce25f823a85d871e97280360cc93860da960a2678cd6778436b1f38a7a25f80fa0458cba19990b90ccc0ea0978f72) (ReplayFast.packedGroup 6 0x2c4835f12689dd099cafa2b7824f9b082f5089c2661198f75072c2266bd8472072422756e8466072d5ba64d845a63d415f1399fcd042cad21f08466116990903bc07600dc03609387a21ec87ae3ab403709381ca151822603b87a21ec87ae03e810a00da57e239403700d80fa2b088b500dc0fa2ed8ad62d3854600d8ac22398afe110838a3cc8156327a0364f082da587815d0b6c5f25c28326333415f3db8daa0f9947d042c7a209381ca151803608980ee1eb80fa04281ee12a892a2e6899226998427ef803e057a16e31e415f0578326517864e51d410b04287a2093854608980ee1ec87ae03e84aa2e6984203e84aa24aa03603e84aa2e69fbe00f8cc664e8b06988819a34798fa6c7410b09382261eb80fa12a892a14388ba042819a80da01a022825d093c24e1eb82261ec80fa33182da4dd42673c8995d093c0fa03b82261eb84aa2b5824e0998f5e04d8af6379434f6d9999a11c9d61099c7ae03e822612a8ca603b8f3d093c0fa03b87ae08984aa2b581a609985123398e1604d824e85e8175099c2261eb80ee09942ef3488d1e3dc426703e81a612a8f5e04d8eb203f422703e87ae0bb834e10287a209982260d7983a60b847e5ee435f03e840a4d480fa11a86ca62242271eb87b21e882ee0d38226099844a0fa840a0ef80fa16685b211a846664880fa119846a233809a0ed835e12c9142668435f0d785b676e45b316687ae1ec826603e85b2175dcfa11b995d16cc26603e87ae0bb859a1e8834e089844a0fa840a10383be16c9bd611b991916cc28a23380fa02685b63c580fa75d9d5a11b84b2580459b1eb87b21e882ee0d38226233826611283ea03e859a7089b9e70e809a36d8ede3c58f4a37b9c3d166c0fa09982ee1ec859a70b847e64b459b03e82660bb87ae1e8834e08988ce11283be16c859a43b45b72148dee01799bd16cc0fa09982ee0d383ea6e8847e644459b03e8c1e17ba36e3b785b216d8f4a3c58dee6968a72718444b10380fa1128f7e711444b03e844a764846e660444b3df80f90edcf1603e426f2158e42746422708982671eb8f11089c34e0fa840a10382ee1e887b21eb80fa089853a29c826609b846a11f992e0a297b909bc26e73b828a619426f09b9bb273d984e70884b26e08f1673c426f0a2934e60b42670998f6273e426703e826609b828a62d435f743828a622426f03e85b6099dc2e1199969089e3060d383ea10287a21ec80fa29c8086089863624382068ae8f164aa8241089c0fa08982ee1e887ae7e082663858cce70542671e882ee03e80ee08987ae09990ee1ca85d5099c0fa0d38086089826627980ee1c88ea2102834a1ec87ae7748b262a08ae22ab85d9099c7a20bb80fa1eb90ed089cb560d385460bb834a1e887ae03e927a089826698da1321e5897a5c289ba66b826e76142270d38546089891a373422703e87ae0668a721e882ee49e8b560d383ea102840e15180ee1eca06208982067e08242296890e23442270ed82260d743b75c29c150d7c6362d582420709afa4f4824e270954a18f41cb38581c90bbc0ee31880f904de0360b4844103fc95e05d9e5609340ef03f87a204d80ee14d87ae98d873627c40ff03b813625787a260c40ef03b8136257853603e80fe32e929a83c8b224a28b6a25c8a3e4a98d7a13f9e8d03fc2ee03b85364af868a14d81362578e164af92c23618cda4ab8a7e3148dbe40990063498cde33892a686780fd0bbc52e14d923903fc3b635a40ef04d852e14d87b21eb80ee47682ee08c80fe48a898648d423348b923503bc3b608c813603b85361e887b21eb80fa35f877a1128d1a495835e1958a8e1399b35112c44a6cc9b666b785ee495444b4ae84723ce8f3108cc44a08c42db24980f903fe64203f423314d8d7d04dc23203e87ae178853624a873635f87ae08c80fa14b82da25885e203b85361ec859a04d923a27a9805291cc9a7ed498b49e837d258c23214b80fa2e69fbd1a6cc9a2eb46472e6a00d178c232112c0fa1ec852e11287ae066823617880ee331877a95598fa47245e31ec87ae03e87f6331a5567ab91c9166c64603e444b3d3859a0aa42330ed82310f7dcfa0f49bd50edc52e0d3c7ae17842331a6834e13884e603b852e14d87a21ec87ae03e89620f783522cca63680d819a476815608c823603f8ce9032ca3e29180c903fc0fe0ed43df0698f320f7844a22d49631a6834e1eb84e2139853603e81a62b88de51a6c52e1a6896214ba0f231d947e14b853694280fa1eb88b5258cd6a51f469b1eb80fa06980fa03b87b21eb852e0d3844a139869a22d444b90d84491a6c98a25883df0f483de6b78d166b843e70f483de6b7434f1eb84a90c6dd9261d83e673e40ef03b87ae136943212a426f1199c6903bc7ae0d380ee02b80fa24a81ab066a03601e825d03bc4ee1e881aa30ca63603b41ab1e8852e13b826e7e580ef1eb80ee13b84da14b85361e887b203e81aa0b6c59a06641ab56e8f6a47e8302044d7923cd40ef)) (q (ReplayFast.packedGroup 6 0x2378fed0fbc03610886b100ecaba00e939a4b184950c9c6020fb85250b1c0ea389836d099c3260b140cb2148c1e0328c5d087c26635d821d09ac26a192444b1e9842e03a86b61b0a46614c914910dcee63a6a3790f4ded6334411703a851d013c6fa9889145004c1162c980ea0bc8ae21ca9cc21d39e964658b46004804e0be927a01e808a14f86c231d83d231ea6ee31d8f6a1b9944e9bd43d314f86861b08b066599d1e0f49c2a11487f258791c90f4db2e2f9985614f8142058892239f8e7674b8ece7b281ee8d099fe6019f1a8dc9d3d045c0ea2c982f20b3874e465824203a8115072c1ca56e439b0f48399045e21a2c79e960078202009873a2a78b1e045a4264b89ef62e2843612a41177e9843612a811614f879d10dc44e14a845110cc2ca199442f08d8d6d0f9c33238043d30f49be20f198850f4c3e23aa439b0e69b610edc4e212a439b6b383d65fe434f0d3839a11f847663d439b3709b41089c2265da438b0e2867a1a08652511438b27d945219794410e1db866b983d660343731fc8bb90c9ccee11b9e2673885aa6af42c77079a6216a9c8d099c03249d421f00c921d006c692363821e00696e69b0826664b846a657426711b847e708401b08783261a48266006846e6e683ea0de8b8643787d667c401b64583ea2c38b3e0de837665b98d22e3801a16a857e6534267087832601787ba2f186920d08c1e0269b820b19a76179837264b8c8610c8a1e099994d0dcc21e0c9809a0f58852017a33a1d643271a4832611b847e709847270843271a4996264b847211a85d50b1cede3d28cba37b421f1a49c2e65a84660509cfa9b084725b99d2221480521ee8bce0879d4a43883be0fa9bbe02695120268c1e0d19a762d685e610d838672682671588566392421f1199cfa11c9d222f38d560878b3e0de83765058761087c8521ee83460ef83ea6ef8c1e0328c5e3588d5e4588f467c48b8210d8b59032c8523f88e6e555405701580fa0328a2a0278b3e1d340cb032805603e80ea1e68b628a1809e12a824a1398a423668b7659c899e15340cb08a8b22015a0d2290879a1a88e05015c21e0328b8601585362e286a282d8e01015c84603a824a09984aa1d2875209980ca09280fa015854e03a8bf630289461028372287825614e969210b9309095d5660b387f5015c0561d48b962e28b863c180fa2ab92ee9a88ae63808d0a549854e24c96c20dc825655986a5099c24a0328c0203a878a07140cb00780c9093de2636a9e19032c0ca2d9826603e824e03a85dd099c24a03e8f2e093dfb61d58dd238040cb032822a03a84aa092c0fa2a48e0e1d48c71032c0ca1a88e01032c0fa2caa23e3c180ea2c98b721fd898a49e952609783ea032421f290a23d071c0361ed41bf841914905ec0aa09740331b8824e00c82c6541925500cc24e495921a05e80323c691f500cc0321bd417b3c691f603ea046414813a1b895062b18726093821e0078dda096a132875876e12b81ce07181be0daa4b605e92a28c3928505ec17a087824a25b9289093c24e49c821e09992ae29d82f71cc92bd099c24e099a68e49c821e0aec32e47d4267093892e486821e35d926e2a29ef20c9904a4788faa94689c6826424f087a00648692be17383264ab9fde47d421f03a92b5015ca5228d851201582ba2be8ade0ba89ca275a599015c55a0158afa1fd405708780562728af22b782667b9890a5788e2e09989ca7b98745087c21e56340575638056087caca1274057532851208797425c880561268ea61648a725e6405708797222b78afa5d5824e01582f614497421218a7216483e5093d7561b39721087c9ca0999ee6144821e0fa9892015824e11283b60e2974e5c685865ce438b62480560d7c06a237835d093c49a2cf90e211b8389087c24e0e6821d0edc4b259a439b021851227289d62948a360e6424f0878af22b789ca0999ee6242840a2cf85129b0840a09389ca0999ee612180560ed87d21f383d20d784b10f4c83a27282667b9910e0f4435f34e82b73a18e4e32f424f20e89ca0999ee64438459087cade2be824e2bc8ade27282667b9890a0d785120ad8a4e294864227282667b98b12163973a59996425a8973e23788520879331163c59a196858e16c9661163c58e17a969916cc9ca0999ee65c6963e5c788de2149331166c9ca0999ee616685b2087858e395971916cc9ca0999ee65a996aa58d88de2149539166c9ca0999ee659d965a0878e5501cc7ba01c91626ea8f45144d4de101849a2b78afa354444b112975611b96690f9d68611f9799099c2660f984733c584990f9c266272a0622bea0350edc3e65d383b659a43e711c83e612cc6ce59844731b39719116ca4e29486425df973a5c696da5dd85ea36a95590f4d74e5d797365d4966a5b588de36a83d2519444b11a84665a043e701a88de1cb87590edcbd623790750e2d65a5a185aa59842672be8ade099a6c20bc426709980862928a3622a840e99b42672928a3609988aa) (ReplayFast.packedGroup 6 0x5856203f81ea10994da0b9833503fc562128803a9b0842603fa43631d888e460890203e855613f80ea06f86b2848a68103fc0fe00584a210980fa00e8562155a43631d84ae20d888e240918205d82b671c417703a889e05d8d7607392090adc1427829de63bba3a503fc016128842600e856203aa43631d883622380fe7829e0e779875a38d9c723bd9f1a68a40af02ba61d00ec56200e82b60b1824612881f214f81e614a9e0a68d841278889164538092028a38a6ff441309184a200ea6c214f80fa0b18c267eb85626e49e2617485be6af97ea75342479b0801615882450b1e6c200585620b1824709181e90b1c2b600ea6c215884a207c9b9278681e67828bd268d8d1e78890826ff83ca2478b510adc03a005856272182472828f0900ee6c2005856207981f20ad803a6c399fa71c90723469c8a4209ba60f283c271f9c362fc888e3099f7d00ec2b6020a6c20058cb615881ea14a81f2079853e08880ea09188ce236a2fe6de9e065e59a2a0b19bf68e3a3922e1880a2048aa2046882200e42c70f285b1091c2b69b0801632d856207a852a07c81e61048e767b282c668a96963468d2268e9a328bf8c26534945a09142c7321852a07c853e1589f1a12f8fb20b19dd67008e1a01042c707c85624209bea6fd80423488c060b19bf9104e6c20058cb615881ea05b42b79b0801632d81f2079856207a9182104806a0ada63a05a814267e42b70058cb615881ea14f8e7e38d875a20d82b671c884a31d9c7d104c5629b0801632d81ea7199b6e6898c86019a63a39d9eca7c68fb277d90826fb43a315898de17099710cec41257642eb04f82810b1c88e7c742c3158964617f836d005c01612242830198dd5099c562364a6863814263055855d092c83235da701054cd6e43686c298686b2607826221b9f4d005c01628286f5005c6f6092826605488e611081560058b3288c82821b682e90a0c7e658741531bd824a09987a614d852e0058b320a0a62a1ae8a26055843e88c89060ba815228086da5408a5e79b8db90a0cb8a301a232113424b1bd87922e98a92289801e158824a31b8e0a1cf920629085362b98b02005a23224187ea26f42671e9828220f8562099863a0058b3232a8339099c7a60a085624ea4257430927108ac56209941c714f852a03e9436004a63650e832a4e341832b081c9056c4062a541531138d422899fa1045c19a13082f1027c09e03e80ea0458a5a066411700da28635b803603aa03a03a80fa045822a3318b22166411703a803617180f9027c036027874e0218255027c116027822a2e38b2203a8599045c09e2fe803603aa039027c036045a2862c980ea5378d6e0278c11045e2862c98b6e03aa5ca1ff8115027c0368a18b6e03a8b4631d809e071815a0b04043054801e1e4856203a8182128848a126852a06f863a36796464ea82de0b8820616084767e092fa19c8b8e2ea8d4e4de82c61dda53e010939e7fe88ca3ad89010b1c01e8418f560918fb6250a4c207d83a21a1803a75141831e486f5054c7921ac860e17f86161b08262158a51a0b181821d7854a122849a16d851e0a682de0b882a26e581f61698dfe2d381510b1c7921b086b217f85620b1854a13d84de065836e0a681f50b1c01e1e4849a14a82c6111877516dc5620db45b3307862916ac89660942671da91466a9403300c92c1065c56229e8b3e099419300d8e21056cb8a3af815605680fa3c78b0a1d49dd1002c1920028195168cdfa343459b7ab82f1052c14a508458f7ad90667c1453b2b68ade7d540ff257890203f419f4f68861032cbce03241530678a4a02f8b0a0548539010cb2e010a165161e71649c456f355a51a147455f7aa845114ec1e224f9fe5149c4b61ef403b2ae8c5200e437310783350ceca260dc423f0b298821ab4057385805506fc1be15b84a203e856200780ea1bc93aa5f28bee79d9f4a98aa22e35b981e4de89fe161914a08f81522309e8a09c8742932929906fc56e1589f0e18e81be7c3a51a0b882de53292fa3538b0a2e78b8e3529f8203e801e03a85864528e520c381521578c6506fc48a06f4307007833a0a78d9506fc56e7c3856218e94ca4be8d4a06f84260ce829214e41bf15b92fa1619f0e158863a3538b9e2e38d4a7e080fa03a830638181be11d85b50c1c56e4be84a21619f0e158863a3538b9e2e394ca35282067e082e20b780fa03a859a16a85b211d85260c3a4661a38a6e16d8ab641e8892163830616845b7532887a319452711d80fa03a8776452852214945b303a8d02833914916adf8203a9f9218b840278d8526476459b15b92fa0ef8c59163dd566cf9c3665ca4ca2f8859d161cb9e2e3853e31a457f6cf912274a456f158964662785624cd456703a81be1ad456300d885d156c0162cc8d35153c4220cd453b21e96d1149de6e0aa96d24be451f3598d7620c451305480be15b44b3009802a985844d0b5c2d619f8e9d125c68e0c3447718996ed11ac052035445b01a8bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x7b817612a834a0238c0e2b8819a42689068188aa2010840e7c9417b003828a09f9cfa6a68406959417700384aa05d9d764409ef505dc00e6619c4a05084aa76188d6238a352764819a2f7840e20e9da5054cf1675d41070038836214880a75d40ff0038735032c00e17140b300d8e2d010c00e080822e0099f7500ec00e47240332ba8f5900bc02e721847e652402f1198f29005c19a003c016003804200387a600380fa3c5802e29c80fe156402f00380fa0058b1203f801a00b83760de9416065402f00c800e03e803a1588b123c5802e0ef83ea02c80c903fc2e6003403300387a600c8562674810600380fa65c83a216480fd041c0320038562674990e1e985be65c403300c800e0058043282822100cc00e03e856229c8b0e28884062b39971003c01615880320038f0a01099d2362849a010800e15880326749f4a669842e7c3995a3c299ce5a2968e00b97d6643858a65c844a37da2d267088521f199260fe9f55010cf0a00380320058562041815207a804205e9f4a7239b960508bda0a083be0f683c67559c061ac81761839cea1b49dd905ec5620058f0a05481ea041803205e9c8e0d79df905ec042003815215880163c281ea7c3842e05e9c666db9cd2050858a74a88968b49ded05ec5620058f0a05481ea04188de05e875a3d48e8605b417b158800e0058f0a05481ea10b9f0e0108106214835e6c39c1e71f858a8b49c35010c56200380163c2815207a810600c802e60f965659498be60381427c39f4a0198bda61298961aa80421f6858a16784ae20d98620efa61a37d98b27d583ca16a41530418f0a003803200b8016158815260f98be00e81423219f4a1169895054c49a041800e02c8b3d041cf0a00380321589e260418a72126410700b85623c298ba0059c860508106003803278981ea6e49f4a0f19df22f98281041c00e00c801615897a27899bfe7c39ce204190e207a9b9216288967538152786410715883fa0fa8309003c6f6126800d010c4a200b8016158983e01098b903ac91e39d8861010c6aa371400f1bd84a2003803200b8016158804203a9c8e62f99d20db9e260508bda0a083be0f186b21809c0503ac0ea041817a37a914905ec6f68a3802e1588d6e7d88aa608782ae82f852215d41071bd802e14f8106369a0bd041c6f6041800d010c6f6003802e158980e693827e01091f6041c53e1b0404315886f612880166c3802e6439a4e01881420588e767b2804212b80326e58d6e2cb8a0e7d88aa608a82b282f400f1bd84a200b8016158849a5919336794802a0039a625fc9a4e6af98de01481c1003c56212693365919e5207e802a06f802e00585ba6c3990e603834605080620a1817a67980962188e7e399800e035908a0ef857a041852a8e2417b06f849a00b856216e980e64380166c3933659181ce041817a158849a4cd9646794820a419802e0aa8312260417b1589336591a65a17984a21458179073cbee16341bf00c856275586f612681bd070cbda0508282058857a0418e769879eca12ba3a506fc5621289d4e6cf8bda4cd801670d9972050802e1638bee041828100cc6f600c40ff00b85621298b3e324984a73880b2656403300c801615880fe70d85be1269b0d03fc03200b856203f986216f849a60340ff1288032355802e15880fe126963a4ea857a7e085e605ea23665c417b05080520588e7e3b3817a6ffa6ba6b9417b014816239f8e66391809a8db846a2de828a0a09b3d03fc49a00c8d56158963a4ea9f82188a6b203f41770fe9f45010d90e8ea9b9100cc0321bd849900ccd561bd81760b780fe05e81be0c3803207b853e0104033070856600c41bf096861105ede3684c82721ad41771bd8d56158836e05d817a14f803105ecd56158836e1ac86c20b0860678d856d05de28e099820e7c1824a84186b214fa4ed03fc56e26040cb62e9df278699ce6ff824e03240b311c8016158849a11b9c662c49c7e9848f5239c88520ef83ea5559ba500ec02e005856260f846e62e402f9b0802e00e856265c990e16f85ba16299d26379f0e656403b02c802e158841e1e9803a0ce88663fd8b8e6748cee1b082a63728a12092403b00b80b215898de64385d267487a6107803902cc29a10787a61b0402f09180fa00b97ea091802e10780b203e803b00786c235b82a6272a54e2cb90127c186de34f817900bc0b2091803a9b0856203f933605d9f4a00b4177158933603e80ea10b914900be6c215880fe09180fa00e933601e80b20b8842e05d802e35b83be20d89da0b5857d05dc01e03a914a96487e103fc0b24198d464be870102cc2469b080fa03f803a15880b210797ea1ac86c2377836e17fa13203a8da231492d102cc24612880fa00ea6c2007856203a863a59193aa01e81760a782920b7823636792fa7e08d4a2e78d4e0c180aa29b937a231887214488c202c91820c3a68105dc20601e80fa00780ea452a2ce0b78b2e4be9f823528e5200b8d4e10c84967d340ff00ea6c2) (ReplayFast.packedGroup 6 0x764815e7588f1e07d80ea023415f02584ca0c09c7a2d640eb00380c661d80560029d920109a12661813e37e8b5e76884d201c87be19d891275d883623b89b1031c00e015801212a8042684998604f81f276180c60ff853e6f581ea2a49da1031c00e07c9d86015801212a8042684998604f80c66f581ea76880ea05e815d03ac00e00484aa0109a12661813e01581f276180c66f581ea76884e603a8d0e05eddaa003801212a84e60158042684803637e854a75884ca07140eb0038c362b8894d031c00e07c800a0734057003800a76480126d483e20f298766f581f2073400b00380126d497565d6800a03a8b86015987605e9bd610083ae0ec80c607083da73e821631d8aaa5589da9070c00e00280ea05e9bd6100804200484aa1a58bc26619b520ba9a1105ec00e015987600280ea2f08b8a66180126d484aa0f1817a3b288e68d0417b003804268499860049b52019805661d83c60258e62037912620d828a7a79cf902bc84e235a3369954057003800a0049b520109a12661813e07c80ae7619bd60159da207a817a4a040570038042684800a02b9bd602881f276180ea2fc904e1099d762f099860049b5201984aa094893a24480561329d622819da9015c8d604f818e3a48e8e38d8e7a78f816a53d8056152417b003800a03a8bf275d998607c9d8623580ae6f5904e0109a1233784d224594f28ba9e9d002c00e66180126d4806612a8042684813e12b84e61379da2758818a61d81f27618302245800a3a38e7a05988ce2358179062c00e0109a1200484aa1369bd602884de75884e676884ae6d4998604f81270f184368dd40eb003801212a98a66f580ea0ef853e109842261d9cfa0499da2309845659ca3da319412700380426848fe666140eb003804268498a66f580a20049b52661813e03a987607c9d8604983c273e8ee27688c2213489160638e9276a8e4600d9e9e0e7811a38a412700380ea61d81f276198a66f5801212a8042684998604f81ea7688c267c796722b8a47103ac00e0109a126299bd602880126d4998604f83c63b89da2134a36a3b98e6e3a6912606183020a283227589cfa1e6943501cc0a213494a5004c00e0048bf60fd80ea6f54013003820e07f8126661801261d80520109a1202581c26a6808601c9d9206280ea6f583ea0df820a75d821e0378836041893623ba1fd087c13e38f420b014813e2148e3e995418b003820e07f820a0109a1200498760258072661813e3038d0675d88529958e5e3a2818a76a830237e9d61083c00e08299860049876014804268480960709a9a021807204f84ae14a8532063837e28e8e922fd9d763999d9221480dd082c00e0709a9a021891204981fe14a85320dd41ff0039da20049876661804268481fe6f580ea1348c0e2fd9d761ef9d9107fc00e768801261d99860109a120fa98927129daa00d854a067412700381c26a68086049825203a9bd60fa9f2503ac00e004987601c99860109a1207f848603a9c4907fc00e0708a5a6a64127003801261d81c26a680866618042684852a14c84e613c8a3a0df9c4a6f59d762fd8526764401300380720109a12661813e07c9d860499bd607a9da208281fe244820e712801214a84fa2af9d621b59d91004c00e08281fe2448042684998604f807207c9d860499bd607a9da2102825225d8cd650e80fa004420f21d84e62e19671082c00e0109a12661813e01c81f276181266f581ea76884ae12d841a71241ff003804268481266f580a201c998604f818e3a48e8e3918ef20e58b7e3079d922fd8abe21d843a71241eb02884d252a412700381f21028126073d08276241c3003a52101cc00e066800e01c9876443800e07080fa01c987607c9d867648d1e76890825fa83dd070c00e01c987607c9d860ef99860109a122af8a3a76489d275d4073003807276483be0499bd60f39cfa0038bf61054073003998601480ce0ef80426848c460f5831a6f59892712807214a8db272c8ff675d87ba2f3885207087de3d1856a6ea41c30038ff675d87ba14a80426849892712975a03e97567d58db272c83466618052025813e27681c26a682a21eaa565070c1fe40840730038a3a2c38b3e75d9da66a689e201c81fe0c99cb106fce2e76a419720d8c7505ee2fe75d417702c808f0039da9010c00e76a800e05d808e6d48042138998607b9d86079987605e8036764854a21583e244f905e3b4417b00381760239b5201081e661d998601485066f583c605e80fa31d88365558e5e3989f123b297fe2dea36e17983ee0e29cf905ee57e29541770108ba614f41530039d89023c00e010998607b9d86079987662484866f58a560268b8a054800e05e805221380da3988f4a5519d921038989010c00e6619c4a05084aa07b9d8607998760108836213885675d9d920238c0e0fd840e50b837e6f59da245b9e9e54740430039986712814212a81e661d805207b9d8605d804275d88a623583f62fd9bd605e809a52280d9010c00e)) (q (ReplayFast.packedGroup 6 0xc002002806200380120019d86103941d000c00e010801200297565d6804661d807e0009bd60fc863294b90de2ac84ee0e99a01000c00e004804661d807e01099860019d86000800a121840a712a5920868e7605ba1422338231011c00e0119bd60038012121806671240470109f8a00380065079d85010c00e661800676180020048cde0029a1204f891601c9bd60109876025914e01b40430d2807e0fc8041001c00e004800a01184860019876102806303a8335001c0ea003801201198926f5809a12180020028336101840e73e9d920a2806212b84e213787ca6849d623b9815e39b800603540630248485011c00e712800e018804661d8c8a00280ea0cd998601481420588e767b289ce10e4067003800245b8142661406300380120119876000800a101840e0fa9cfa0749bd60a2809a12e83963b98e6e47d80d6039a0e201788367b99d75011c00e004840a661800a03a833601f8002066883a76980466848c429af889a206947d011c00e05080127c68efa3a08065000c00e004800a0ef8046684806203a8336661848604f9c4a7c68efa3a080027618067058816e01a88ce8cf9d75000df1a3be8e8204f8916058800245340630038012018806601bc486712406700380120119a1201898760679985018c00e0ef800a0cd806e2628bf60c64047003801201198760188bf67e29bd60f3806673e406f0038f0d019c78e0054063003804661d80120ef9d920c683d66f584ee624955e36c9c15011c00e0ef801200297565d68066003998600480460ef800a03a83361219c4a0509d8601f80a604b9bd62288efa3a080620f79d922239d7601a88d605a4063003a6be6a680620584047003998600383be004800a5d5975a03a83361219c4a0508046019c4ee43783a68e7404700380120ef800a03a83361219c4a029807e04b888675d889a76488366f583de22888669af8ef676986626a64013003801201183be05e4047004806e0198046003808e024c00a15440670038c223068125011c00e01b80660049b5200280927649f8a2869bd673e80463b78eca0d98fba16e9d7655a9a99011c00e73e801212a814e01b804661d800a8db85e617a9cb23f482060a282aa47d409300380fa00484aa053806e01198760199b5200297565d68bd244f8ec63b59f123c980ce31788362149d7604189c223b80920b28a99024c00e053800a28b94020249bd68d8a13a13385e61da9d61041c00e01198766d4913e3b19f1200484aa053806e002818a468872a93f8a2e50081060249bd62e2a362133850a758418b1ca81d9033c00e03e804661d9b5244f8ed239b80ce00484aa053800a0629bd61ca9401062c00e6618c4e55540cf00381bd01bc00e0ed8011011c00e004804600380ea01980126d4800a9af841e0dc9a9a01b855613b84e26f59c4a086a4363b1a0fe764406700380120199876033841e003817b12a80ea00284e215541277649f8a6f540cf00380120199876011dcfa00380a66d4970216e9a9a01e820601184a9019c00e0049b5203381260199f8a05e9bd673e910638c8be2769970216e9f0e6a6417b00381260049b527e29bd60f1818a05e9c49062c3c603e805a031827a8b4417b00284e2286412700480662e9800e6d480127e29bd60f1805a0029c4a031828a73e842205e40c712ea3763b98e6e02680d5019c00e9b640130039a126d4998612a801201980c661d808e003800a0498552155a5f60ef9bd68da8e963b74127003809604f84ae13784da75881266f540c7407806700384aa6d4800a76480660ef83ca0629bd5019c00e0319d767649b5266184aa002806661d8096214a6568ed8e5e7c480ea8da9bd61368551019c00e12a800a01983fe062c4da03a8555019c00e0319d761ee9b527649986019813e0cf800a6f580a28da8ede3b28e3a83f81fa03a837273e8fba794970103ac00e02340c70039d9200280c603a9876221841e40d40eb0039b5200283e203a8e5e3989f123b2a36a44f9bd60fe817b023833503ac00e6d483e2661809601980de20d800a04f80ea6f5a36a01c8ede2448eca39e913e5f889b503ac00e6d483e212a800a0fe84da48884d66c89d61031c00e6d49cfa16e9a9a0039cfa3ee9f0e5c0405720d86d9004c00e3378012762404328c9231004c00e004987668499867618916019813e4949bd602881ea13483c20639cfa3a38e7a0109d762358165010c88e7a740130039a127618916661813e3378d1e76480120039986761800a75d890249088d67959291004c00e7618bf200483be0f19f226f540130039a1207a98a66f5400b00380c661d8042684800a76499860049b5204f889600380560319876062854a023c03676a405700380420319876015998600484aa684808e6f583fa73e828a4498e6a3b097021409f9e758408f003804203181f60239daa003975614f80c661d818a00484aa5d68f1e1518b5e389408f003975614f80c661d818a00484aa5d68042684998604f800a) (ReplayFast.packedGroup 6 0x10b8fda12b84de049819a02883020618e92391826a29e836d01dc06a00185322b0406b0018162000847a07381660ef807600c83a201a800e062989204981ee023813e345821e08184ca066801237e899e0fd420702880328d68ee63a68186063830224480120c6416700c816200083a201a818a11e81ce624842e12b84e6081406b11e81ce624812600c823601a840e10b84ae13784e2066808e028813e0c08df2059426b12b84e28d6808d00cc0320014157083847a07f403300c808a005403300c843a20180361c780b100ccb2e0df844207b8326005838a067801e3c58aee90c815600c825e13684b22a184de5668346384826a10a444333683b50dfc44224a87fa2ff837e11989e60ce4467110892a1f981221fe88f623c8bfe91e8b9a0df846a501846511ac9e60ac885600f44432ff84427b9880223c88f623a8a46119c1220ac833a2158ba222c803d033c0ce11782a5110c44200da0f202c444394c801510ec03685d80b1107c44200d40eb08c884e03a437f2ff8a45018c06224a432f2fa89a63344207345821e0819b8208840a7029885208c401b074840600642f70418852093414b052837d0aec332064414b05283220ae937d0a4c12608a88520a4400f229800e04842bb0ca8149095c3068074103007825d01bc102048400701b91f611392b6107a4ae9a392ae29d80060bd92c101bc41e0cb806d001c41e00192bd01cc81e048406f4ad844e11991f5001c07211a92b60ae800601b82562a292ae19a925501cc46a841a4ad01bc4722d5832e0ca806e47d86829198d6611b406f2d58472064832e47d925a1b9806e10ea30293b8d6e01c447392aa70e0ae446f484921e2a28dad11ac44e47d841e119c72a56a43c32aa812109bc26e74b439374b83c26fc414f600814e1658391019c0662c542570198255116c06614e44570198585013c066013444f0199195112c0661a1444301988bd0eec0660ee428f019828d10ac06610a443f0198f9d10ec0661dc443701991450afc0660af443301988310cdc0660cd442f0198549109c066154441f0199271106c06655f44170199455104c0661b0440b01987750ffc0664c043f301993e50fbc0661af43df01987690f6c306241411b04681210f2e0f2048438f22e825b88881234a281224fe801e0f7825a1ca83d9096c38e4d041230f7832a09695ca04883de0bf832257283f2479425b019825a0f783ca0ff95c90f2c25a4a3825a45683de0fb93fe00584460f243ff46593460c8872a4ff43f70198e2600d43f31c78969096c3f2019825a46583de4d083224fe43f31ca825b09683dd0fbc32a0f7c06655c425b4a295ca0ca83de4fe948603f825a94f95be53b871a56d43df572832e4d043db0cb95c90f2c32e4d143b70198e2e00d43a723788520a743a308d88de058439f01996dd0e3c446005438b2b98b06067437f019a3d10deca3a29e82c5003c00e18641830038181045c00e045423f003823d0ddc00e1d942fb00382f90dcc00e4d841130038111042c00e042436f0038bc9089c00e0894367003960100fc00e00f41ab00381a90d7c00e68f434f00385f90d1c00e0d342ef00382ed0cec00e585413700381350c9c00e7ff431f0038cf90c6c00e2164313003831d0c3c00e730430b0038455069c00e069402300380210c1c00e2b842f30039375072c00e07242eb00395e90b9c00e13142e300388b50b7c00e16b42d7003935d0b1c00e3d942c30038fcd0adc00e95242b30039939080c00e08042af003a0390aac00e7d442a700399190a8c00e6b2429f00399810a4c00e6f44287003998d09ec00e75742730039975099c00e65e424f0039a09092c00e73c42470039d5908dc00e61a42330039c3d08bc00e75c422b0039bcd088c00e75e421f0039879086c00e765420f0039989082c00e68542070039bd907fc00e6d541fb0039af107ac00e63c41db0039b45074c00e12a41cf00397f5071c00e63541c30039a9106fc00e654419f00382f1066c00e619418b003987105ec00e76641770039cf505ac00e65f416300397c1053c00e61b41470039a9504bc00e67a41270039811041c00e68340fb00399d903bc00e63240eb0039c41039c00e67d40cf0039b9d029c00e711409f0039931024c00e708408f00397d901fc00e6574077003987d01cc00e76c406f0039d69018c00e018406700380fa1ba80ed018c9962e4405b11f9e0900bc00e00b96e9011c8c28554043003a03500dc00e01d401313e85a1002cbd20f29ec5001c00e949400300380060009da276a8dfa00d8e1d001c00e05d9d6200280060279271001c77e003800a1e09cfa001855215583be108841e0fe840676498766f59b52307809a016a0fe2f48ec65be9f121c38395001c00e0009da212b84fe13c84e66849bd67128302028814600181863a48e8e3918ef23ec8b7e1bf839d001c00e0009da20028b1668485521399c4a05184f26f580a212b83360ef909e0618c1e3a49d92391854e0e39cf9))) (q (q (ReplayFast.packedGroup 6 0x963805e14f83ee0e088a60488d72320839e09b405f2bd86ea028403b03f802e863803201da1060b2819e2cb801614f803a0d484460fba66a2ea961e0bc403b00ba18e84180fe00c807614f82ca0678b2e00581d2017a57611198fa0fba55600e407724a8af607440330b287f60e2802e7a28a6a00c80b2380403300c802e0b28316857a18e0678b2e00580fe37e825201da3160748dba344403300b82ca0c59e8a29983062568dfa00c807700ba18e005834a021823e04a848500cc2ca1fd802e0c583067a28a662568dfa253819e2cb825603f91ba33c8cf60059e4e857a106863807614f80320748dba1144033048a00e0e783ee00c402f00b82ca1fd828e0678b2e06d807e35b8d0e064843210f9e2900bdcce0b287f603f819214a84de24a802d01fc2ca1fd86e60fd407724a80c901acab2048406330b8c26255405301483b9017cb962ec8cc9014c70a1c1403394d9861003c30623f400b003800607d8076014806201a800600c81da017800a00f885202b400b002806a003805201d80fa001808e14c806204f809601780321c48092042807e089828a0268e5e44980da0b08836485409b12b80967c48e8a1f281860a8830213a81c901fc05e001807e24a40932fa8c8e0cb9f1d023c052018800a01a800e01d80fa07e813e025805e10b83be023842210082260a8828a12d91263979f123a281de8da818e30581fe2449841023c42e0ef8052018800a01a800e01d80fa00181fa04f809600c81da017803e14988520a8812299583fa26989ae266817e397822679b8b363a2828a0b981864c1832a0ff4063018805d01dc05e018807501fc9a67a74077002805e014806a01d83e20f182ea7e580cd01dc05e01d88ce24a4077002806a0038052044845e00c8712025807601f809252c8e6203788367a780a501fc28a5229125003c00e019c1ee001400f017806600c800e2fa800614c8b9a31a4067017a346002806a00c80521c4842e10983be07b800e0ac8402462842204282260a2806607e80c60a840670d8845e033823203a809a235a1cd002c03202380ee0029f8a13b800e07b8425002c05e02380ee8d1809e00c826601481ea2f9833e1ee806a1c482a602683c601f800e0a781ee2148c1e109806612b820e8dd83663228ede3b98eea3d28fa239b8f2645880e20028d8234c407f01a805207a82a60f1809a017808e03ba34602780320998712462820e30884ba0e58ee639b80d60cd842201f85be16e858a0a181c67c381bd035c1ee037884e05a408f01a8032099805207a805e1c4800602380e605e83be0258122214829e2fa921610882a601f828a0358e5e7c4a36a16f820e0a1858a3238c260d581bd039c032099805e01a80e620d8852191829d039c00601780af05e8121023e14a001405f01a8032014871200081d201780e600381a6447884e3d48e7202b812e0d38096041808e037412f1389f8a10b82a60ef8cb102bc0024478f5239c884e074847a02b834e1389f8a10b82a20ef955502bcbd634680ae05583be139842d041c1ea074800212b84da13982a605583c63b6a375039c3b60398052074800626b8f4214c8c75039c0320148002017806a0b88852048812600c80520b8806a000805e214812205f81d200d8162136842e10983fa2699e6e2ef82d9023c3be10b405f099847a0764053051803201480e6041800d014c35a0518cb601484823c08f9201a808e0a9809a0d08032099805e1ee8c020cd84260ef840e10184ae0a7807e0d98b5a2148c1e2f388ce3b78ee63ba8cd23d28e6e3c98c7e45880e26f98c5e3e88b1a35689ed039c95e0d6814632d80521208efe3ff806a02382a60268032099805e07b80ee041829e21483d60378e5e7c4a36a34a4053051806a023805203981071038a79039c03200380e600181ee0bd40e7300812200181ee269824e041812e72d8cc21ef80e612e8209014c06a00c8b1205780960148146300808e0628122029829212d81c205981760a283ce0358e5e7c4a36a1d58219070c09621483d68d68ee639b80d609f8aca070418b00180322c4800e051817b2698929059c40629e415f1248147023806a00c80020288b1200380360588292026815e21483a6001829e07b810604f816610b84ae137831a0c081862cf8b0e3a481465548179059cb1200c806a02380020038036058815e214829e00181ee041813e0e9805e0a4809a0ef840605d828a52280d5057c06a02380322c48002028800e00d81620a4809a099822e01483d600181ee093813e0578246137842e101824a0a280d63979f128da8a920884163058826608a822e001812207b899a19d8d1609384ca08880120914163048800607b899a058875a3d48e72059810604b83d6555416704f861d058c0ee0a782a66e08d16132820e0048271049c9ae00140a32c4800201a803202882c60a2841e5c240a30068375023c3ea0dd407704f8142039406b01a833a0c7837101ac06a1a6816201aa346023813e0628076) (ReplayFast.packedGroup 6 0x2d280160c1821201d894a2548a3e2988816044812283d80fe00a8b264df402b2daa2c24288079002c07e02c8007007802a25f80220018306011806d001c01e00c802a25f809a002801e00a897e026802204b800600591823fd81220498bf202b9f4a01081d20d488f9011cbea011402b007802266d802a7799182016849e1238bea04b9b7a71c98a62f981426fd82820f182b60b7814e0199aad00ac0222fc804e0018016048812600a8041008c01e00c80220bf807e01c809a01a80e5026c112017c30605940230088b56113810e023402300c832a0c8801e25f937e46b802258487ce025812e005947a0178c56777409700780320168cba000c6ee0004093007897e31580d2626408f0c89381018c062047408b29291ed00fc01e76d9dc2237999500ec32200cc02e115401f00f802e00c808a0c8801e1138039022c32a00c408702c808e00d407b27282027e18005017c08a017406f0318259019c29a104400f0038109017c00e03a405b0038929015c00e17c40530038b39013c00e8bf4047003a315010c00e210403f003841900ec00e4d54033003940d009c07a005400b1bb8009007c00e57940138b8811d003c012003814605d4013058800e00b80320578066051803a00780120648051004c00e00982c628589660e2815a0578012610803d004c00e00982c62598a160cc803a04b81460108b320058aee2be838a00b8032057815a0338b9e5e9801200fc0b20f9401330e803e01386fa0048086011404f30d82760a5814900fc4360f7803e0e6817d011c31237e803f066827900ec00e009849e0b140330038032033812e0654033003815e00c803a04a837a02c80c900ec03210b840e04d81d100cc00e0338bea061400f2cc83da0038032058812a2cc8bae2e68bea325811e23f809e05d400f00c812a0588b3200e800e32383062e8400f2cc8032058812a00e800e2ff8a3a291803d00ec90624088c228e830a00e81a500ccb320f6805a0118032060804e10b8b32005830601588fd016c306016804e2cc88fe0058176015405b0138b323d3804200583060b488fe971803e01540472cc8bfe00340332cc8032028800d00ccb320f683ca2cc800e23a80da035804e00b8b320e28042005805600c8afa2bb82ce143842e011806a01b8092001851a7e182be041404f00b8b3201380420c1805e51688fe3238bfe0358ba201a805a001817a0258e5a06a405b04b8afa52081120268101013cb3201688ba84588fe3238bfe2e880a604b848e010804e005405b2cc8e5a0948fb6029805a30998423288239029cb3201080160c1945a1d58169016c0b20298252396805a010801606a82d25168d1203c8c8e013405b0298252233803602a98aa78199b63128c5602d875601640b706b816e0759b7902ac97226195fd029cb32003408f1b983f101dc82e049894d015c02652d8bfe00b808e01d8b32058838a0c380422be8aee4db812e013838e0158006078806a026c0be02d80e630a8c6901ac06a05240570368b32022811a045404f2bb8afa022802e01580ee94689fa007825e013800606c80a9023cb32005830605a40772cc8a16150402b0078461009c0ba01d80ba03380a6037809a06b80160229e7e038812e05880f6009a21e11280b21728035009c0160ea83ae009802a0308c3e02382420aa8aee3fe40f7116819e2be8aee0859a01038c0ba03880de06b812e02c8036021c08605f4053102805203d40bb06b8162005808a06281d205c830e1148b8a02e417323b8b2e03a40bb06b8016022818a074805605880ba05c804209881a1062cbfe06240f76da999e6889dca5e1988d02ec0ba2ff88f205c82fa03d40bb2c981ae0578162074830e00584520228b8a05c404f02e9f860af82ba013818d06ccd4a0af82ba06341af04b8ff5066c19a2148245068c0b20ab418f06382d5042c92a069403f042803e34782b1063cb421b286c6707404f532802a02f80b615c804e78e418b23c8171061c196060d92a2e6812d05fc6e610540ab02a813101fcb2601f405f0f0805e2da417b22e816505dc6ea002416b0578cda2da890623f83c2259808a03b416701c894d001c1f600140cf0338005031c0c600140970258005046c11a001416314a8005057c9aa001415b2648005055c99e001414707c800504fc1ba001412f14f800503cc0f2001412b14c8005049c1ae00141230688005044c1e6001402f00b8005041c1820d140ff113918503ec15a12140f720d880103bc83620340eb20d8805039c8ae04840e32208121037c88604840db1f98121035c7ee04840cf2698121031c99a04840af2228121029c86a04840a31fa8121027c88e048409b21f8121025c0f604840932098121023c01e17d40230088005021c3861a783e206c407f0489e9600140770498121017c9a2048404f182a5bd012c3926dc4047012804609783d100ec2ee0b84033013805100bc02e841a18e0b2819e2cb80161fd80fe00c81b600e834a818844607b81e6)) (ReplayFast.packedGroup 4 0x96002844e000802e058930e00e93b5000c02e00080520018086000c00e00494120558001004c00e0048015003c44e2d5800e00e9381004c012509401701f800b02c800a00d4013858801d003c10e007400b1b98031001c32a00c4003000807e00b800643380420178003007897e003803200b8006002812e0168056000400b002802e001830601d9c5a004805a12793a2007897e315866e012835e0098131004c01e002830601d9c5a25f80123159dfe32e99aa2379dde06b866e01280820d78131004c02e00193a1002c00a0c18951002c01e022897e0018b4a044813e04881260c1894a20a800a004800f065812e103800d004c01e00c897e044802e0548786004812e006805600380fa74c4013005802e43393a20da80924b5400b007897e00b805a127812e0ec800a19b93a1002ca6628f8bea00440070088006016812e9148029001c01e0088c460bf800a25f802a3378d2e403813a263810e00f91ae00180430488126005836a052403f00c844e023400700c801e008800600a800a311897e3378d2e403813a26381927bb8cfe54687167708cba04b803e2fc806100ac00a00c801e25f83220ca802231182fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3121:=zu 60 0 [62,44,28] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  intro h8 h16 h26 h29 h56 h62 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28937 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 55 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u88 Z1022 88),(zp true [14,37,38] [] 0 0 (by decide)),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1778,(zp false [3,17,39] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z177,(zp true [22,26] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1185,(zp true [22,38,47] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R Z1992 u70 70),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2834 u120 120),(zp false [27,29,57] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z429,(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),Z429,Z429⟩,⟨Z1388,(zp true [38,47,62] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2201,(zp false [6,27,53] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3258,(zp false [39,51,54] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,22,31] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1574 29),(zp false [20,53] [40] 1 0 (by decide)),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨bk109.1.2.1.1.2,(zp false [17,20,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 21 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 6 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z1089 u93 93),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1841,(zp false [3,24,30] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u88 Z1241 88),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2038,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,⟨bk113.2.2.2.2.1.1,(zp false [27,51,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1410,(zp false [3,27] [40] 1 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.1.1.1,(zp false [9,17,27] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 0 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1603,(zp false [27,53] [40] 1 0 (by decide)),Z1603,Z1603⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,29,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u124 124),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1121 u24 24),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1875,(zp false [3,30,39] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z320,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z320,Z320⟩,⟨(R Z1306 u93 93),(zp true [31,38,47] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u56 Z2063 56),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk43.2.2.2.2.1.1,(zp false [29,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u26 Z1426 26),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk43.2.1.2.1.1,(zp false [9,27,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z933 u90 90),(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u16 Z1631 16),(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),(zp false [17,51,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1163,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1163,Z1163⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2770,(zp false [24,30,53] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z341,(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u124 124) u126 126),Z341,Z341⟩,⟨(R u26 Z1323 26),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2101 u120 120),(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z3078 u64 64),(zp false [30,39,53] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z618,Z618⟩,⟨(R (R Z1465 u90 90) u124 124),(zp false [17,39] [40] 1 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 15 3 (by decide))⟩,⟨⟨Z991,(zp true [14,26,37] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(zp false [18,27,57] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 47 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1029,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1029,Z1029⟩,⟨Z1782,(zp false [3,18,29] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2574,(zp false [20,24,30] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z182,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z182,Z182⟩,⟨Z1190,(zp true [22,41,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1996,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,⟨(R Z2838 u120 120),(zp false [27,30,57] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z459,(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),Z459,Z459⟩,⟨Z1392,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1392,Z1392⟩,⟨Z2205,(zp false [6,29,53] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3263,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z773 u80 80),(zp true [11,26,31] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1578,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z1578,Z1578⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 62 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1094 u93 93),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1853,(zp false [3,27,39] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2646 56),(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2046,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨Z2942,(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),Z2942,Z2942⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1414 26),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.1.2.2.1.1,(zp false [9,20,24] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1607,(zp false [29,51] [40] 1 0 (by decide)),Z1607,Z1607⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [7,62] [16] 1 0 (by decide)) u8 8),Z88,Z88⟩,⟨Z1128,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1128,Z1128⟩,⟨Z1880,(zp false [3,33,39] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.1.2.2,(zp false [24,27,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z324 u8 8),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u26 Z1311 26),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2079,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),Z2079,Z2079⟩,⟨bk107.2.2.2.1.1,(zp false [29,51,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z593,(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),Z593,Z593⟩,⟨Z1430,(zp false [6,20] [40] 1 0 (by decide)),Z1430,Z1430⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 6 2 (by decide))⟩,⟨⟨Z958,(zp true [14,19,31] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u88 Z1653 88),(zp false [39,54] [40] 1 0 (by decide)),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z161,Z161⟩,⟨Z1167,(zp true [22,31,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1955,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,⟨(R Z2783 u120 120),(R (zp false [24,33,63] [] 0 0 (by decide)) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z347,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z347,Z347⟩,⟨(R u26 Z1327 26),(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1477 29),(zp false [18,20] [40] 1 0 (by decide)),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,18,33] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨Z998,(zp true [14,31,35] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1746,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1746,Z1746⟩,⟨bk49.1.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 48 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 8 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u88 Z1033 88),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,18,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,27,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z187,(zp true [26,35] [32] 0 1 (by decide)),Z187,Z187⟩,⟨(R u88 Z1228 88),(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2020,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2020,Z2020⟩,⟨(R u56 Z2852 56),(zp false [27,33,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u26 Z479 26),(R (zp true [7,19,22] [] 0 0 (by decide)) u8 8),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1397,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1397,Z1397⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1584 29),(zp false [24,53] [40] 1 0 (by decide)),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1102,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1862,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z1862,Z1862⟩,⟨Z2670,(zp false [20,33,57] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(zp true [37,41] [32] 0 1 (by decide)),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1257 26),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2050,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨(R u26 Z2962 26),(zp false [29,30,53] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1418,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1418,Z1418⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u26 Z901 26),(zp true [11,38,47] [] 0 0 (by decide)),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1617,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z1617,Z1617⟩,⟨Z2478,(zp false [17,30,51] [] 0 0 (by decide)),Z2478,Z2478⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,47] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u88 Z1136 88),(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1885,(zp false [3,39,54] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.2,(zp false [24,27,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z330,(zp true [41,62] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R u26 Z1315 26),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2086,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2086,Z2086⟩,⟨bk107.2.2.1.2.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z607,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u124 124),Z607,Z607⟩,⟨Z1444,(zp false [9,27] [40] 1 0 (by decide)),Z1444,Z1444⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z967,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z967,Z967⟩,⟨(R u88 Z1660 88),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [19,22] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R u88 Z1177 88),(zp true [22,35,37] [] 0 0 (by decide)),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1964,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z1964,Z1964⟩,⟨(R u56 Z2795 56),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z352,(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),Z352,Z352⟩,⟨(R u26 Z1331 26),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2175,(zp false [6,17,53] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R Z3234 u64 64),(zp false [33,39,53] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z716 78),(zp true [11,19,31] [] 0 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1519,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),Z1519,Z1519⟩,⟨bk109.1.2.2.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨Z1005,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1756,(zp false [3,9,20] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,30,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1045,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1045,Z1045⟩,⟨Z1833,(zp false [3,20,39] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.1.1,(zp false [20,27,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z191,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z191,Z191⟩,⟨(R u88 Z1233 88),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2028,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2028,Z2028⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(zp false [27,39,53] [] 0 0 (by decide)),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1403,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1403,Z1403⟩,⟨(R u43 Z2225 43),(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(zp true [11,35,37] [] 0 0 (by decide)),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u29 Z1588 29),(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,27,53] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1112,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z1867,(zp false [3,29,51] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R Z2678 u124 124),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u56 Z2055 56),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [29,33,51] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1422,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1422,Z1422⟩,⟨Z2242,(zp false [9,24,53] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 3 5 (by decide))⟩,⟨⟨Z925,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z925,Z925⟩,⟨(R Z1621 u93 93),(zp false [33,39] [40] 1 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2485 u80 80),(zp false [17,39,51] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1159,(zp true [22,26,31] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1889,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),Z1889,Z1889⟩,⟨Z2731,(zp false [24,29,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z334,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z334,Z334⟩,⟨(R u26 Z1319 26),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2096 u120 120),(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z3074 u64 64),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp false [9,57] [46] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z985,(zp true [14,22,47] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u88 Z1669 88),(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,27,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z173,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z173,Z173⟩,⟨(R u88 Z1181 88),(zp true [22,37,38] [] 0 0 (by decide)),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1981,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨Z2827,(zp false [27,29,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u124 124),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1381,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1381,Z1381⟩,⟨Z2179,(zp false [6,20,27] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3241,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3241,Z3241⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [11,19,47] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u78 Z1559 78),(zp false [20,30] [40] 1 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1018,(zp true [14,35,47] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1771,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),Z1771,Z1771⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 55 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u88 Z1026 88),(zp true [14,37,41] [] 0 0 (by decide)),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1779,(zp false [3,17,51] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.1.1,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z178,(zp true [22,47] [16] 1 0 (by decide)),Z178,Z178⟩,⟨Z1186,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1186,Z1186⟩,⟨(R Z1993 u70 70),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2835 u120 120),(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1389,(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1389,Z1389⟩,⟨Z2202,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),Z2202,Z2202⟩,⟨Z3260,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z750,(zp true [11,22,47] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u29 Z1575 29),(zp false [20,54] [40] 1 0 (by decide)),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨bk109.2.1.2.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 62 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1090 u93 93),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1847,(zp false [3,24,39] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2628,(zp false [20,29,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u88 Z1244 88),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2041,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z2041,Z2041⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z512,(R (zp true [7,22,26] [] 0 0 (by decide)) u8 8),Z512,Z512⟩,⟨Z1411,(zp false [3,30] [40] 1 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,35,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1604,(zp false [27,57] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,29,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u62 62) u126 126),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u88 Z1122 88),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1876,(zp false [3,30,51] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z321 u8 8),(zp true [41,47] [16] 1 0 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u26 Z1308 26),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u56 Z2066 56),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk43.2.2.2.2.1.2,(zp false [29,39,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z579,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u124 124),Z579,Z579⟩,⟨(R u26 Z1427 26),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 5 5 (by decide))⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u16 Z1637 16),(zp false [39,51] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1164,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2779,(zp false [24,30,57] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z343,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),Z343,Z343⟩,⟨(R u26 Z1324 26),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3105,(zp false [30,51,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(zp true [11,14,19] [] 0 0 (by decide)),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1467 29),(zp false [17,57] [40] 1 0 (by decide)),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨Z992,(zp true [14,26,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 47 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 59 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1030,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1030,Z1030⟩,⟨Z1784,(zp false [3,18,30] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2575,(zp false [20,24,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z184,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z184,Z184⟩,⟨Z1191,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1191,Z1191⟩,⟨Z2006,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z2006,Z2006⟩,⟨(R u56 Z2841 56),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z463,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u124 124),Z463,Z463⟩,⟨Z1393,(zp true [41,47,62] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2206,(zp false [6,29,54] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3300,(zp false [51,53,57] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨(R Z774 u80 80),(zp true [11,26,35] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1580,(zp false [24,27] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨bk45.2.2.1.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 62 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1095,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨Z1856,(zp false [3,27,51] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2647 56),(zp false [20,30,53] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R u88 Z1252 88) u120 120),(zp true [26,47,62] [] 0 0 (by decide)),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z2047,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨Z2946,(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1415 26),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1608,(zp false [29,53] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨Z2435,(zp false [17,29,54] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1130,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1130,Z1130⟩,⟨Z1881,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.1,(zp false [24,27,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z325 u8 8),(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1312 26),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2080,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),Z2080,Z2080⟩,⟨bk107.2.2.1.2.2.2,(zp false [29,51,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z594,(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),Z594,Z594⟩,⟨Z1431,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),Z1431,Z1431⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 6 3 (by decide))⟩,⟨⟨Z959,(zp true [14,19,35] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1655,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),Z1655,Z1655⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [14,62] [16] 1 0 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1168,Z1168⟩,⟨Z1956,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [24,39,51] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z349,(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),Z349,Z349⟩,⟨(R u26 Z1328 26),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u29 Z1487 29),(zp false [18,29] [40] 1 0 (by decide)),(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R u45 Z2312 45),(zp false [17,18,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z999,(zp true [14,31,37] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1753,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),Z1753,Z1753⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 48 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 59 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u88 Z1034 88),(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,27,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z188,(zp true [26,41] [32] 0 1 (by decide)),Z188,Z188⟩,⟨(R u88 Z1229 88),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2021,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),Z2021,Z2021⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(zp false [27,33,57] [] 0 0 (by decide)),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1398,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1398,Z1398⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R (R Z3314 u120 120) u126 126),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,26,62] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1585 29),(zp false [24,57] [40] 1 0 (by decide)),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1103,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1103,Z1103⟩,⟨Z1863,(zp false [3,29,30] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zp true [37,47] [32] 0 1 (by decide)),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1258 26),(zp true [31,35,37] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2051,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [29,30,57] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1419,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1419,Z1419⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z906,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z906,Z906⟩,⟨Z1618,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z1618,Z1618⟩,⟨Z2482,(zp false [17,30,53] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1139,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1139,Z1139⟩,⟨Z1886,(zp false [3,39,57] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z331,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z331,Z331⟩,⟨(R u26 Z1316 26),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2088,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),Z2088,Z2088⟩,⟨(R Z3047 u124 124),(zp false [29,53,57] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z611,(R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z611,Z611⟩,⟨Z1445,(zp false [9,33] [40] 1 0 (by decide)),Z1445,Z1445⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 11 3 (by decide))⟩,⟨⟨Z971,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨(R u88 Z1662 88),(zp false [54,57] [40] 1 0 (by decide)),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨bk113.1.1.2.1.1,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [19,26] [32] 0 1 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1178 88),(zp true [22,35,38] [] 0 0 (by decide)),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1970,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1970,Z1970⟩,⟨(R u56 Z2796 56),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u88 Z385 88),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1360,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨Z2176,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2176,Z2176⟩,⟨(R Z3235 u64 64),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [11,19,35] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u29 (R u26 Z1520 26) 29),(zp false [20,24] [40] 1 0 (by decide)),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨bk109.2.1.1.1.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 18 4 (by decide))⟩,⟨⟨Z1009,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1009,Z1009⟩,⟨Z1768,(zp false [3,9,29] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,30,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1046,(zp true [19,22,31] [] 0 0 (by decide)),Z1046,Z1046⟩,⟨Z1837,(zp false [3,20,51] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.2.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z192,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z192,Z192⟩,⟨(R u88 Z1235 88),(zp true [26,31,62] [] 0 0 (by decide)),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2029,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2029,Z2029⟩,⟨Z2893,(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1407,(zp false [3,9] [40] 1 0 (by decide)),Z1407,Z1407⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(zp true [11,35,41] [] 0 0 (by decide)),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1590,(zp false [27,29] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,27,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1113,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1113,Z1113⟩,⟨Z1870,(zp false [3,29,53] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [20,51,53] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R Z1302 u90 90) u93 93),(zp true [31,37,47] [] 0 0 (by decide)),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u56 Z2057 56),(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [29,33,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1423,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1423,Z1423⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 5 0 (by decide))⟩,⟨⟨(R Z930 u90 90),(zp true [11,41,62] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1622 u93 93),(zp false [33,51] [40] 1 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R Z2486 u80 80),(zp false [17,39,53] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1160,(zp true [22,26,35] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk45.1.1.2.2.1,(zp false [3,53,57] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2734,(zp false [24,29,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z335,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨(R u26 Z1320 26),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2098 u120 120),(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z3075 u64 64),(zp false [30,33,39] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z615,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z615,Z615⟩,⟨(R (R Z1462 u90 90) u124 124),(zp false [17,20] [40] 1 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z986,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z986,Z986⟩,⟨(R Z1674 u80 80),(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,27,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z174,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z174,Z174⟩,⟨(R u88 Z1182 88),(zp true [22,37,47] [] 0 0 (by decide)),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1986,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨Z2830,(zp false [27,29,51] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1382,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1382,Z1382⟩,⟨Z2195,(zp false [6,20,29] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨Z3244,(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(zp false [20,33] [40] 1 0 (by decide)),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨bk109.1.2.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z1019,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1019,Z1019⟩,⟨Z1772,(zp false [3,17,29] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 9 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u88 Z1027 88),(zp true [14,37,47] [] 0 0 (by decide)),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1780,(zp false [3,17,53] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,24,27] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z179,(zp true [22,47] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1188,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨(R Z1994 u70 70),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2836 u120 120),(zp false [27,30,51] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1390,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨Z2203,(zp false [6,29,33] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3261,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z764,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z764,Z764⟩,⟨(R u29 Z1576 29),(zp false [20,57] [40] 1 0 (by decide)),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2328 109),(zp false [17,20,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 62 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1091,Z1091⟩,⟨Z1849,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),Z1849,Z1849⟩,⟨(R u56 Z2640 56),(zp false [20,29,53] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [35,47] [16] 1 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R u88 Z1249 88) u120 120),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2043,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),Z2043,Z2043⟩,⟨bk113.2.2.2.2.1.2,(zp false [27,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,22,35] [] 0 0 (by decide)) u8 8),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1412,(zp false [3,39] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,37,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1605,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z1605,Z1605⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,29,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u62 62) u126 126),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u88 Z1123 88),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1877,(zp false [3,30,53] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z322 u8 8),(zp true [41,47] [32] 0 1 (by decide)),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u26 Z1309 26),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2076,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨bk43.2.2.2.1.2.1,(zp false [29,39,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1428 26),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨Z941,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z941,Z941⟩,⟨(R (R Z1647 u24 24) u64 64),(zp false [39,53] [40] 1 0 (by decide)),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z139,Z139⟩,⟨Z1165,(zp true [22,26,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1939,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z344,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z344,Z344⟩,⟨(R u26 Z1325 26),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,14,31] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1468 29),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨bk45.1.2.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z993,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨Z1731,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(zp false [18,29,30] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 59 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1031,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1031,Z1031⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z185,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z185,Z185⟩,⟨Z1192,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1192,Z1192⟩,⟨Z2017,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R u56 Z2843 56),(zp false [27,33,39] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1394,(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1394,Z1394⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [11,26,37] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1581,(zp false [24,33] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨bk45.2.1.2.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1100,(zp true [19,35,37] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1858,(zp false [3,27,53] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2648,(zp false [20,30,57] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [35,62] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z2048,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),Z2048,Z2048⟩,⟨Z2949,(zp false [29,30,33] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1416 26),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,20,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z883,(zp true [11,37,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1615,(zp false [29,53] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨(R Z2456 u64 64),(zp false [17,29,57] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u88 Z1132 88),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1882,(zp false [3,39,51] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(zp false [24,27,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z328,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z328,Z328⟩,⟨(R u26 Z1313 26),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2082,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨bk107.2.2.2.2.2.2,(zp false [29,51,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z605,(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z605,Z605⟩,⟨Z1432,(zp false [9,18] [40] 1 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.2.1.1.1,(zp false [9,29,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z960,(zp true [14,19,47] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u88 Z1656 88),(zp false [53,57] [40] 1 0 (by decide)),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,20,27] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zp true [14,62] [32] 0 1 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1175 88),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1959,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z1959,Z1959⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [24,51,57] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z350,(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),Z350,Z350⟩,⟨(R u26 Z1329 26),(zp true [37,38,47] [] 0 0 (by decide)),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2155,(zp false [6,17,29] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3211,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z3211,Z3211⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,14,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u29 Z1488 29),(zp false [18,33] [40] 1 0 (by decide)),(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1003,(zp true [14,31,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1754,(zp false [3,6,29] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 51 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 59 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1039,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1039,Z1039⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z189,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z189,Z189⟩,⟨(R u88 Z1230 88),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2025,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2025,Z2025⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z489,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z489,Z489⟩,⟨Z1399,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1399,Z1399⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R Z3315 u120 120) u124 124),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1586 29),(zp false [24,57] [46] 0 0 (by decide)),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨bk109.2.1.2.2.1,(zp false [17,27,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1104,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1104,Z1104⟩,⟨Z1864,(zp false [3,29,33] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [20,39,53] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z270 u8 8),(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 (R u26 Z1260 26) 29),(zp true [31,35,47] [] 0 0 (by decide)),(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R u56 Z2052 56),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1420,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z1420,Z1420⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 3 3 (by decide))⟩,⟨⟨Z921,(zp true [11,41,47] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R Z1619 u93 93),(zp false [30,33] [40] 1 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R Z2483 u80 80),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1146 u70 70),(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1887,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,29,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z332,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),Z332,Z332⟩,⟨(R u26 Z1317 26),(zp true [35,37,38] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2090,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2090,Z2090⟩,⟨Z3067,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,(zp false [9,51] [40] 1 0 (by decide)),Z1447,Z1447⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨Z983,(zp true [14,22,26] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1664,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1664,Z1664⟩,⟨bk113.1.2.1.1.1,(zp false [18,24,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [19,35] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1179 88),(zp true [22,35,47] [] 0 0 (by decide)),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1975,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨(R u56 Z2797 56),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z386,(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),Z386,Z386⟩,⟨Z1362,(zp true [37,47,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2177,(zp false [6,18,29] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R Z3236 u64 64),(zp false [33,51,54] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [11,19,38] [] 0 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u29 (R u26 Z1524 26) 29),(zp false [20,27] [40] 1 0 (by decide)),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨bk109.1.2.2.1.2,(zp false [17,20,24] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u88 Z1016 88),(zp true [14,31,62] [] 0 0 (by decide)),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1769,(zp false [3,9,39] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.2.1.1,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 7 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1065,(zp true [19,22,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1838,(zp false [3,20,53] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z193,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z193,Z193⟩,⟨(R u88 Z1238 88),(zp true [26,35,37] [] 0 0 (by decide)),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2032,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨bk49.2.2.2.1.1,(zp false [27,51,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z500,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z500,Z500⟩,⟨Z1408,(zp false [3,20] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(zp true [11,35,47] [] 0 0 (by decide)),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1591,(zp false [27,33] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,27,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1114,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1114,Z1114⟩,⟨Z1873,(zp false [3,29,54] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [20,51,57] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z300,(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),Z300,Z300⟩,⟨(R Z1304 u90 90),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2060,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [29,33,54] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z565,(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),Z565,Z565⟩,⟨(R u26 Z1424 26),(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 5 1 (by decide))⟩,⟨⟨(R Z931 u90 90),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1624 u93 93),(zp false [33,53] [40] 1 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1161,(zp true [22,26,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2750 56),(zp false [24,29,57] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z336,(zp true [47,62] [16] 1 0 (by decide)),Z336,Z336⟩,⟨(R u26 Z1321 26),(zp true [35,38,47] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2099 u120 120),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3076,(zp false [30,33,53] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp false [17,24] [40] 1 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 15 1 (by decide))⟩,⟨⟨Z988,(zp true [14,22,62] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,27,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z175,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z175,Z175⟩,⟨(R u88 Z1183 88),(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1990,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z1990,Z1990⟩,⟨Z2831,(zp false [27,29,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z406,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z406,Z406⟩,⟨Z1383,(zp true [38,41,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2196,(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),Z2196,Z2196⟩,⟨Z3246,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1572,(zp false [20,39] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 20 4 (by decide))⟩,⟨⟨(R u88 Z1020 88),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1775,(zp false [3,17,30] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 55 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1028 88),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1781,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z1781,Z1781⟩,⟨bk113.1.2.1.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z181,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),Z181,Z181⟩,⟨Z1189,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1189,Z1189⟩,⟨(R Z1995 u70 70),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2837 u120 120),(zp false [27,30,53] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1391,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1391,Z1391⟩,⟨Z2204,(zp false [6,29,51] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3262,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1577,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1577,Z1577⟩,⟨Z2329,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2329,Z2329⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 62 3 (by decide)),Z35,Z35⟩,⟨(R Z1093 u93 93),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1850,(zp false [3,27,29] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2645 56),(zp false [20,29,54] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2044,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1413,(zp false [3,39] [46] 0 1 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,37,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1606,(zp false [29,33] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,29,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u62 62) u126 126),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u88 Z1125 88),(zp true [21,35,37] [] 0 0 (by decide)),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1879,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z323 u8 8),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1310 26),(zp true [31,38,62] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2077,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z2077,Z2077⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z589,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z589,Z589⟩,⟨(R u26 Z1429 26),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,29,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 6 1 (by decide))⟩,⟨⟨Z957,(zp true [14,19,22] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1652,(zp false [39,53] [46] 0 1 (by decide)),Z1652,Z1652⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z141,Z141⟩,⟨Z1166,(zp true [22,31,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1943,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [24,33,57] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z346,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z346,Z346⟩,⟨(R u26 Z1326 26),(zp true [35,47,62] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.2.2.2,(zp false [30,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,14,35] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 Z1471 29),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨Z997,(zp true [14,26,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1742,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 48 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 59 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u88 Z1032 88),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z186,(zp true [22,62] [16] 1 0 (by decide)),Z186,Z186⟩,⟨Z1193,(zp true [22,47,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2018,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨(R u56 Z2846 56),(zp false [27,33,51] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1395,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1395,Z1395⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,30,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z776,Z776⟩,⟨(R u29 Z1583 29),(zp false [24,51] [40] 1 0 (by decide)),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨bk109.2.2.1.1.1,(zp false [17,24,54] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1101,(zp true [19,35,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1859,(zp false [3,27,57] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2652,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z2652,Z2652⟩⟩,⟨⟨(R Z244 u70 70),(zp true [37,38] [32] 0 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2049,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨(R u26 Z2950 26),(zp false [29,30,51] [] 0 0 (by decide)),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1417 26),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u26 Z894 26),(zp true [11,38,41] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1616,(zp false [29,57] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨Z2475,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2475,Z2475⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u88 Z1134 88),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1884,(zp false [3,39,53] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.2.1.1,(zp false [24,27,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z329,(zp true [41,62] [16] 1 0 (by decide)),Z329,Z329⟩,⟨(R u26 Z1314 26),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2084,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),Z2084,Z2084⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z606,(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),Z606,Z606⟩,⟨Z1433,(zp false [9,20] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 8 1 (by decide))⟩,⟨⟨Z962,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z962,Z962⟩,⟨Z1658,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z1658,Z1658⟩,⟨bk113.1.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [19,22] [16] 1 0 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1176 88),(zp true [22,31,62] [] 0 0 (by decide)),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1962,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),Z1962,Z1962⟩,⟨Z2787,(zp false [24,53,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z351,(R (zp true [7,11,22] [] 0 0 (by decide)) u8 8),Z351,Z351⟩,⟨(R u26 Z1330 26),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2169,(zp false [6,17,51] [] 0 0 (by decide)),Z2169,Z2169⟩,⟨(R Z3232 u64 64),(zp false [33,39,51] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(zp true [11,19,26] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u29 Z1489 29),(zp false [18,39] [40] 1 0 (by decide)),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1004,(zp true [14,31,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1755,(zp false [3,6,39] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 59 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u29 Z1044 29),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,27,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z190,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z190,Z190⟩,⟨(R u88 Z1232 88),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2026,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2026,Z2026⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(zp false [27,39,51] [] 0 0 (by decide)),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1400,(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1400,Z1400⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,51,57] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1587 29),(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,27,51] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1105,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1105,Z1105⟩,⟨Z1866,(zp false [3,29,39] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2677 u120 120),(zp false [20,39,57] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1296,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1296,Z1296⟩,⟨Z2054,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [29,33,39] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1421,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1421,Z1421⟩,⟨(R u107 Z2241 107),(zp false [9,24,30] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 3 4 (by decide))⟩,⟨⟨Z922,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z922,Z922⟩,⟨(R Z1620 u93 93),(zp false [30,53] [46] 0 1 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R Z2484 u80 80),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1148,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨Z1888,(zp false [3,51,54] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.1,(zp false [24,29,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z333,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z333,Z333⟩,⟨(R u26 Z1318 26),(zp true [35,37,47] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2093,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2093,Z2093⟩,⟨(R Z3073 u64 64),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,(zp false [9,53] [40] 1 0 (by decide)),Z1456,Z1456⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 11 5 (by decide))⟩,⟨⟨Z984,(zp true [14,22,31] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R u88 Z1666 88),(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z172,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z172,Z172⟩,⟨(R u88 Z1180 88),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1980,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z1980,Z1980⟩,⟨Z2807,(zp false [27,29,30] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u88 Z389 88),(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1365,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1365,Z1365⟩,⟨Z2178,(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),Z2178,Z2178⟩,⟨Z3238,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z3238,Z3238⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [11,19,41] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1530 26),(zp false [20,29] [40] 1 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk109.2.1.1.1.2,(zp false [17,20,27] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1017,(zp true [14,35,37] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1770,(zp false [3,9,53] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1084,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1084,Z1084⟩,⟨Z1840,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z1840,Z1840⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [35,37] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u88 Z1239 88),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2035,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨bk113.2.2.2.1.2.2,(zp false [27,51,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1409,(zp false [3,24] [40] 1 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.conC 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1592,(zp false [27,51] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1115,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1115,Z1115⟩,⟨Z1874,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z1874,Z1874⟩,⟨Z2681,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩⟩,⟨⟨Z314,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z314,Z314⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u56 Z2061 56),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2999,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u26 Z1425 26),(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,27,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z932,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z932,Z932⟩,⟨Z1625,(zp false [33,57] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1162,(zp true [22,26,47] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk109.1.1.2.2.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2759 u62 62),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z340,(R (R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u124 124) u126 126),Z340,Z340⟩,⟨(R u26 Z1322 26),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2100 u120 120),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z3077 u64 64),(zp false [30,39,51] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u62 62) u124 124) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1464 u124 124),(zp false [17,27] [40] 1 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 15 2 (by decide))⟩,⟨⟨Z989,(zp true [14,26,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 Z2521 113),(zp false [18,27,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [22,26] [16] 1 0 (by decide)),Z176,Z176⟩,⟨(R u88 Z1184 88),(zp true [22,38,41] [] 0 0 (by decide)),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1991 u70 70),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2833,(zp false [27,29,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1387,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1387,Z1387⟩,⟨Z2197,(zp false [6,27,51] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3252,(zp false [39,51,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z724,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1573 29),(zp false [20,51] [40] 1 0 (by decide)),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨bk109.1.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 21 1 (by decide))⟩,⟨⟨(R u88 Z1021 88),(zp true [14,35,62] [] 0 0 (by decide)),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1776,(zp false [3,17,33] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk113.1.2.2.2.1,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 55 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
