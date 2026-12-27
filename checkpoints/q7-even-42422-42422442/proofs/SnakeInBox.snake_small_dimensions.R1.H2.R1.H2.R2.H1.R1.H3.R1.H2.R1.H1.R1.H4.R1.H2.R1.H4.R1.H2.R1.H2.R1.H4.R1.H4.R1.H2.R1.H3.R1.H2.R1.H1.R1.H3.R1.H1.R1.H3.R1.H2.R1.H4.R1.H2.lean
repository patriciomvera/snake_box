import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s26428 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 1116998268757737500) (lf 12550758539) (lf 12550758539)) (node (lf 99740291179273090748661770) (lf 738665109437841416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 7231979464182001549372) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 123158389325852) (lf 11476787339) (lf 11476787339)) (node (lf 7852204083) (lf 927833887449923624) (lf 7852204083) (lf 7852204083)) (node (lf 1728659) (lf 8781496933888400261134) (lf 1728659) (lf 1728659)) (lf 1085498367919587536)) (node (node (lf 6715326495144419672198) (lf 1008916280780783688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558541550600218) (lf 1080987063388209198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 614427) (lf 1098976176351641650) (lf 614427) (lf 614427)) (lf 1007727)) (node (node (lf 1368227) (lf 8265042148516679974936) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 1008922871206674508) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 846767993437749286) (lf 6778560549) (lf 6778560549)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 129754989936804) (lf 1080980466318344220) (lf 129754989936804) (lf 129754989936804)) (node (lf 12322920481182758551566) (lf 8560081958509419560968) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175177957) (lf 8707908152260916215888) (lf 16175177957) (lf 16175177957))) (node (node (lf 113259295359110) (lf 878301994170105896) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852040213) (lf 8855301938875533361192) (lf 7852040213) (lf 7852040213)) (node (lf 680007) (lf 6493992585651732906004) (lf 680007) (lf 680007)) (lf 16443662549)) (node (node (lf 972861642219094152) (lf 711652306021744664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 1080963973643862070) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1071986464424575084) (lf 1810525) (lf 1810525)) (lf 3219847)) (node (node (lf 127005875298439) (lf 954849988058529820) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 87970863013908) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 7010609518202224869418) (lf 16040927463) (lf 16040927463)) (lf 3506491))) (node (node (node (lf 1105927) (lf 105564055560256) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 1008893184392413214) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 7674728314962298044424) (lf 1712209) (lf 1712209)) (lf 131957436235982)) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 864791188308672558) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023623) (lf 8560090972305744085012) (lf 2023623) (lf 2023623)) (lf 2039929)) (node (node (lf 10478164998020038606868) (lf 8264852997332330070040) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356211743) (lf 954865381221695546) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714764496) (lf 8781442902787499622436) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424537)) (node (node (lf 57727112241161) (lf 102258474074140) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 116010288349232) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 7231970450385677025328) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 10939121692) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174817457) (lf 8265006123018195828766) (lf 16174817457) (lf 16174817457)) (node (lf 7583965257) (lf 792711603501269006) (lf 7583965257) (lf 7583965257)) (lf 7584194641)) (node (node (lf 116558232961156) (lf 1116994973108994106) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362543129) (lf 109956263641134) (lf 4362543129) (lf 4362543129)) (node (lf 14564368585) (lf 855774099891798052) (lf 14564368585) (lf 14564368585)) (lf 2056435)) (node (node (lf 8191210140077751713934) (lf 7084369463003828371480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 1116998268757835840) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990891) (lf 1098968476816965668) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 128104984289447) (lf 1080963973643681820) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 720657313366704136) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 1071954575231483954) (lf 132506789159081) (lf 132506789159081)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 12685025451) (lf 1008916274136809500) (lf 12685025451) (lf 12685025451)) (node (lf 5167996997) (lf 6494001586253917896712) (lf 5167996997) (lf 5167996997)) (node (lf 16846250155) (lf 8781505966376422457404) (lf 16846250155) (lf 16846250155))) (node (node (lf 909820593553129611) (lf 136352529055772) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3422855189) (lf 6863008542915004121128) (lf 3422855189) (lf 3422855189)) (node (lf 102762089264516544363790356) (lf 738678309751390228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085497268139327664)) (node (node (lf 10330573011789929414664) (lf 116559171977292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399648939) (lf 837769591349788726) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810643) (lf 127554087092280) (lf 1810643) (lf 1810643)) (lf 991329)) (node (node (lf 10773348921001831055364) (lf 1080947480969445400) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557105825) (lf 1117015860944044108) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241445) (lf 7231970444888118886438) (lf 15638241445) (lf 15638241445)) (lf 3506485))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349391) (lf 1117024657037197340) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 846751500763332616) (lf 114912858300559) (lf 114912858300559)) (lf 7584211023)) (node (node (lf 122889) (lf 1008913530189774888) (lf 122889) (lf 122889)) (node (lf 31339772796967) (lf 8265042157312772997160) (lf 31339772796967) (lf 31339772796967)) (node (lf 974871) (lf 7010501419716539875348) (lf 974871) (lf 974871)) (lf 16443547861)) (node (node (lf 2080612379) (lf 837753097467166744) (lf 2080612379) (lf 2080612379)) (node (lf 4362575901) (lf 864793388137316410) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 6936723459416915230756) (lf 6241820749) (lf 6241820749)) (lf 3326211)) (node (node (lf 8486322021408760414342) (lf 92362064068636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 950363984912433172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 801737494453698608) (lf 16577847527) (lf 16577847527)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 878301993096364056) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 7084369466302363254814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 9002947931467330224136) (lf 5436465229) (lf 5436465229)) (lf 7584211053)) (node (node (lf 7748434236364146507923) (lf 1116999922186387510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 1008906378532012078) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 855765297222058004) (lf 1777753) (lf 1777753)) (lf 8121032761)) (node (node (lf 1288063580369010702) (lf 7084306412609045069848) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 34638576148527) (lf 8265096210403906191418) (lf 34638576148527) (lf 34638576148527)) (node (lf 843877) (lf 7010564478907416199204) (lf 843877) (lf 843877)) (lf 3375389)) (node (node (lf 31338833158153) (lf 113254932529180) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 116011093688376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 8781496952580097933360) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457357))) (node (node (node (lf 110512261111943) (lf 102265520603164) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959873587) (lf 8265042151815214858270) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353743) (lf 8781442890692871716878) (lf 132506252353743) (lf 132506252353743)) (lf 7584161841)) (node (node (lf 1677910023) (lf 107215269232704) (lf 1677910023) (lf 1677910023)) (node (lf 8120639513) (lf 1117002666804314158) (lf 8120639513) (lf 8120639513)) (node (lf 16711950553) (lf 91270202982438) (lf 16711950553) (lf 16711950553)) (lf 16846250171)) (node (node (lf 123708011454617) (lf 7084387477402337886232) (lf 123708011454617) (lf 123708011454617)) (node (lf 864796144299327646) (lf 9150593972437638709312) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1597603) (lf 8560136017098110894116) (lf 1597603) (lf 1597603)) (lf 3326245)) (node (node (lf 128104447385737) (lf 102259682131996) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 6936642379230459625480) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 9002857882564526833714) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 12685025445) (lf 116553870311452) (lf 12685025445) (lf 12685025445)) (node (lf 7315529805) (lf 7674593206973476683784) (lf 7315529805) (lf 7315529805)) (node (lf 13429734148749317144652) (lf 8707746011679214305340) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1207006483456278532) (lf 878307491057238046) (lf 1207006483456278532) (lf 1207006483456278532)) (node (lf 4094107669) (lf 7379535391378320605224) (lf 4094107669) (lf 4094107669)) (node (lf 134704470204565) (lf 801728704534691860) (lf 134704470204565) (lf 134704470204565)) (lf 16577880243)) (node (node (lf 10330573028832560971784) (lf 136352529055820) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001528610987) (lf 8265006136212335362102) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827019) (lf 1044938478381236284) (lf 1827019) (lf 1827019)) (lf 794689)) (node (node (lf 1026913085091496068) (lf 756691601501437980) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115489988768) (lf 74772361183240) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443547845) (lf 8781496947082539794470) (lf 16443547845) (lf 16443547845)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 61027123601455) (lf 7379454321087469649950) (lf 61027123601455) (lf 61027123601455)) (node (lf 113813078204559) (lf 1098953083654176776) (lf 113813078204559) (lf 113813078204559)) (lf 7449731119)) (node (node (lf 5435940873) (lf 107214597963822) (lf 5435940873) (lf 5435940873)) (node (lf 93696104730989123407855638) (lf 1080956277062467624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 6567833605142233874452) (lf 1777863) (lf 1777863)) (lf 8121147447)) (node (node (lf 3959676955) (lf 927825091356753944) (lf 3959676955) (lf 3959676955)) (node (lf 1548475) (lf 8855301948771138011194) (lf 1548475) (lf 1548475)) (node (lf 1843421) (lf 6567806592340562624548) (lf 1843421) (lf 1843421)) (lf 3178765)) (node (node (lf 31338833174565) (lf 900812289282998300) (lf 31338833174565) (lf 31338833174565)) (node (lf 954873085387358340) (lf 122608298491966) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 9002812845468741419056) (lf 15503777959) (lf 15503777959)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 954870333587488792) (lf 11208351879) (lf 11208351879)) (node (lf 4362477615) (lf 7084387480700872769566) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 846764700405825550) (lf 6510223439) (lf 6510223439)) (lf 62129856913489)) (node (node (lf 5704458261) (lf 900827140340645946) (lf 5704458261) (lf 5704458261)) (node (lf 3825655849) (lf 1008908577555300398) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 7231970434992514236436) (lf 5973385241) (lf 5973385241)) (lf 1121531563521933528)) (node (node (lf 88521357582479) (lf 8855193843688383250456) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 900825483691229248) (lf 4228341807) (lf 4228341807)) (node (lf 1892581) (lf 8707664933691781955620) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 57728186064937) (lf 136347495284764) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259970569) (lf 1062965523153518652) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 9002947953457562779696) (lf 136904835915945) (lf 136904835915945)) (lf 3457359))) (node (node (node (lf 900803497552822404) (lf 109962102112284) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 133603213631667) (lf 1008893184392658974) (lf 133603213631667) (lf 133603213631667)) (node (lf 131955422773448) (lf 846754799298215950) (lf 131955422773448) (lf 131955422773448)) (lf 132507192107241)) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 94300641436780481776779288) (lf 131948912148526) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 16711884953) (lf 846773497706807344) (lf 16711884953) (lf 16711884953)) (lf 16443613373)) (node (node (lf 123158188531870) (lf 9150422813661565763608) (lf 123158188531870) (lf 123158188531870)) (node (lf 1581121) (lf 1008916274136842312) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 8560226089090658467876) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 1044928033423917192) (lf 1080966172666970140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 8707529810309797806088) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 9003083062545895768114) (lf 1925227) (lf 1925227)) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 103365905563812) (lf 954876376337989660) (lf 103365905563812) (lf 103365905563812)) (node (lf 44535523139599) (lf 7674611221371986198536) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639371844329701452) (lf 8781587031169715273788) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 5301985295) (lf 1008913529518686238) (lf 5301985295) (lf 5301985295)) (node (lf 7852204053) (lf 7379562412976084877352) (lf 7852204053) (lf 7852204053)) (node (lf 9003002017000365523092) (lf 882793497827508244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852679253)) (node (node (lf 119307817394313) (lf 1117009268907638868) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227824150620029098) (lf 8265042165009354391606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 1098982773421408318) (lf 2056403) (lf 2056403)) (lf 7584096321)) (node (node (lf 88859811120685952419553314) (lf 864777994168942620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 1004417075240370184) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 9002812842170206535722) (lf 7449944167) (lf 7449944167)) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 9150341752166807830558) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 8560136001704948105224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1080995317913796814)) (node (node (lf 663601) (lf 864791194952532022) (lf 663601) (lf 663601)) (node (lf 105015642841239) (lf 8855446054063609479208) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023635) (lf 801722101290909716) (lf 2023635) (lf 2023635)) (lf 16712130743)) (node (node (lf 12550627475) (lf 1116976278524887064) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244527) (lf 8265042167208377647162) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826975) (lf 6567833613938326896676) (lf 1826975) (lf 1826975)) (lf 3457297)) (node (node (lf 26940786663433) (lf 1008898681950502940) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 950362886474530852) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1044931877552980016) (lf 66528037642281) (lf 66528037642281)) (lf 3342661))) (node (node (node (lf 1122313) (lf 89620801110044) (lf 1122313) (lf 1122313)) (node (lf 7583834161) (lf 9150422816960100646942) (lf 7583834161) (lf 7583834161)) (node (lf 5436448841) (lf 6936723447322287325198) (lf 5436448841) (lf 5436448841)) (lf 62129856716849)) (node (node (lf 83572884127876) (lf 1008913531397734458) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737953558553) (lf 927847081589604398) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 747687708834709540) (lf 8120901705) (lf 8120901705)) (lf 136905708339416)) (node (node (lf 105014031999119) (lf 954846689523777560) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 927847081589702720) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 855774093315080228) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 97318121824421) (lf 100060658843676) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 639585917635510280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899561) (lf 846774590507515954) (lf 136904835899561) (lf 136904835899561)) (lf 3424597))) (node (node (node (lf 900812294652502148) (lf 113262784528412) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1089973376418857106) (lf 819747494782418984) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696403) (lf 7231970431693979353102) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 1117005965339246638) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 97867272749106) (lf 761883) (lf 761883)) (lf 137455329837244)) (node (node (lf 319523) (lf 8265006119719660945432) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 8855446071655795523656) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 6936768496512700645414) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 10994520702000933650442) (lf 927847081589604380) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8560262138234951729288) (lf 882793497022201864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 1062952873400696888) (lf 7449960491) (lf 7449960491)) (lf 3514795))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 109956263641116) (lf 15772115115) (lf 15772115115)) (node (lf 15772278987) (lf 6936714436824497684488) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 7674701321951836094524) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624270987) (lf 131952334995484) (lf 13624270987) (lf 13624270987)) (node (lf 4094058533) (lf 1008898681950552104) (lf 4094058533) (lf 4094058533)) (node (lf 1744981) (lf 8781505941087655018510) (lf 1744981) (lf 1744981)) (lf 1085498367919587504)) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 1117015860944044078) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007643) (lf 103364830920760) (lf 1007643) (lf 1007643)) (lf 909375)) (node (node (lf 1400995) (lf 9150485864056349065240) (lf 1400995) (lf 1400995)) (node (lf 106115691421873) (lf 1080980466318344268) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906709733) (lf 855775192826708006) (lf 15906709733) (lf 15906709733)) (lf 3211569))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 129754989985956) (lf 1117009263874179100) (lf 129754989985956) (lf 129754989985956)) (node (lf 12322920481182758518798) (lf 6936777487219280986120) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1974509) (lf 8781695128555888640080) (lf 1974509) (lf 1974509))) (node (node (lf 113260302033034) (lf 878307491728326696) (lf 113260302033034) (lf 113260302033034)) (node (lf 11363716799950966112276) (lf 9150449844055423057960) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 679959) (lf 6567779561946705330196) (lf 679959) (lf 679959)) (lf 16712114405)) (node (node (lf 972865490711134344) (lf 756688302966538264) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362575931) (lf 1116992771199696950) (lf 4362575931) (lf 4362575931)) (node (lf 6510321749) (lf 6494001601647080685604) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 819747502366670982) (lf 1008893184392282140) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412128261) (lf 116009215361044) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 7674692304856976687146) (lf 16577798375) (lf 16577798375)) (lf 3522875))) (node (node (node (lf 2617319431) (lf 89620398440472) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585063) (lf 1080950779504082974) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523156041) (lf 8560226073697495678984) (lf 44535523156041) (lf 44535523156041)) (lf 131407344877774)) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 900819985864507438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1630359) (lf 8707664924895688933396) (lf 1630359) (lf 1630359)) (lf 8121131113)) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1008908577555447866) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764448) (lf 9002803831672416895012) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473689)) (node (node (lf 31339370061861) (lf 105557411610652) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 122607358115888) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 7674692308155511570480) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457353))) (node (node (node (lf 79791760605869319544422404) (lf 13086605340) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132504104607913) (lf 8855301933377975222302) (lf 132504104607913) (lf 132504104607913)) (node (lf 7584096337) (lf 6936768483318561112078) (lf 7584096337) (lf 7584096337)) (lf 7584194609)) (node (node (lf 116558434312324) (lf 1116999922454822970) (lf 116558434312324) (lf 116558434312324)) (node (lf 8120705081) (lf 927851479636181038) (lf 8120705081) (lf 8120705081)) (node (lf 16711885013) (lf 936838893184614436) (lf 16711885013) (lf 16711885013)) (lf 2056427)) (node (node (lf 106113677910169) (lf 819738700165857304) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911309471) (lf 8265096213702441074752) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 7010609514903689986084) (lf 1925315) (lf 1925315)) (lf 3227941)) (node (node (lf 128104447402121) (lf 1116992771199516700) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013061) (lf 6272559592575707807752) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835670185) (lf 1098976173398360114) (lf 136904835670185) (lf 136904835670185)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 15906250923) (lf 1080973869248479260) (lf 15906250923) (lf 15906250923)) (node (lf 7315497035) (lf 747672308692598792) (lf 7315497035) (lf 7315497035)) (node (lf 15772246187) (lf 9002866895261339729980) (lf 15772246187) (lf 15772246187))) (node (node (lf 237579) (lf 107212987285534) (lf 237579) (lf 237579)) (node (lf 7852154917) (lf 7084369471799921393704) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726248130400632852) (lf 747685509006147604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1990771)) (node (node (lf 10330573028832560988180) (lf 116561319460940) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399648923) (lf 8264979114614571089974) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810635) (lf 134151156957240) (lf 1810635) (lf 1810635)) (lf 991297)) (node (node (lf 11342749829) (lf 1116976278525280280) (lf 11342749829) (lf 11342749829)) (node (lf 106115624304816) (lf 1117024657037197388) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443613413) (lf 7674692302657953431590) (lf 16443613413) (lf 16443613413)) (lf 3522869))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 61026184060971) (lf 756691601904173086) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967751) (lf 855758700152291336) (lf 131405666967751) (lf 131405666967751)) (lf 7584210991)) (node (node (lf 401423) (lf 1080956277062172707) (lf 401423) (lf 401423)) (node (lf 34638441930791) (lf 8855337967672552390696) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557378146326) (lf 9002749779680795328532) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 1117027414004498644)) (node (node (lf 1946378259) (lf 864774695634042904) (lf 1946378259) (lf 1946378259)) (node (lf 1423172670715281436) (lf 7600923351756606799930) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6241820701) (lf 7010510435711887654948) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 1035927981061849222) (lf 819747494782369820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 122606553661476) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 6936777509209513541680) (lf 16040911047) (lf 16040911047)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 878304192119652376) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 7379517371482252951582) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 720657313769357326) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946257)) (node (node (lf 1220629) (lf 864793393975787578) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 1116992771199516718) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288981) (lf 936830091722686484) (lf 6510288981) (lf 6510288981)) (lf 113643491687329514818043960)) (node (node (lf 1288063580368977934) (lf 756688305382555672) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638576148511) (lf 8855446063959214129210) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 7231925407792333471780) (lf 876645) (lf 876645)) (lf 3391773)) (node (node (lf 57728185999397) (lf 116553870065692) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 127558314950712) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 8560226095687728234544) (lf 136905372803303) (lf 136905372803303)) (lf 3359055))) (node (node (node (lf 92919001325701) (lf 107214866432028) (lf 92919001325701) (lf 92919001325701)) (node (lf 3691405331) (lf 8855337962174994251806) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353737) (lf 801718802756026382) (lf 132506252353737) (lf 132506252353737)) (lf 62129454063665)) (node (node (lf 3691192343) (lf 954868685058244672) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 113254932774958) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 846768000148668454) (lf 15101272217) (lf 15101272217)) (lf 16846332141)) (node (node (lf 105563922088088) (lf 837753098675372056) (lf 105563922088088) (lf 105563922088088)) (node (lf 105565935583390) (lf 9150666030031676768320) (lf 105565935583390) (lf 105565935583390)) (node (lf 8929278100447367282850) (lf 8707709969688055742500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 128104984289417) (lf 927843783054671900) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 7231790284410349322248) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 9002866889763781591090) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 15906250917) (lf 123151745384476) (lf 15906250917) (lf 15906250917)) (node (lf 7315497029) (lf 8560036922513145774088) (lf 7315497029) (lf 7315497029)) (node (lf 1639371844329750628) (lf 8781532987974186729532) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1171471) (lf 107212987531294) (lf 1171471) (lf 1171471)) (node (lf 7852236857) (lf 837761894768394280) (lf 7852236857) (lf 7852236857)) (node (lf 9003002018649834406084) (lf 87970862792724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315699)) (node (node (lf 88520954929301) (lf 1008919579315667022) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816351084699) (lf 8855301946572114755638) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 1062952876890751036) (lf 2056415) (lf 2056415)) (lf 8121098337)) (node (node (lf 1368103) (lf 86864505847836) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 950362884595482632) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 8560226090190170095654) (lf 16443547813) (lf 16443547813)) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 756691603917439006) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405532717199) (lf 7010609499510527197192) (lf 131405532717199) (lf 131405532717199)) (lf 110620845065368920025317422)) (node (node (lf 5436219407) (lf 109964249595950) (lf 5436219407) (lf 5436219407)) (node (lf 93696104703966975552176150) (lf 1116985074618302504) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023641) (lf 792714902036152340) (lf 2023641) (lf 2023641)) (lf 974903)) (node (node (lf 10671579283) (lf 954846689523630104) (lf 10671579283) (lf 10671579283)) (node (lf 1581245) (lf 9150449853951027707962) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 765702100364902436) (lf 1810645) (lf 1810645)) (lf 3244301)) (node (node (lf 22542605918217) (lf 92364077334556) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 134155385176180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 846773490995888176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178821))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 7583703087) (lf 837756397210255390) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 6567779558648170446862) (lf 7583965263) (lf 7583965263)) (lf 62129856913457)) (node (node (lf 5704491029) (lf 107214866579514) (lf 5704491029) (lf 5704491029)) (node (lf 3825655833) (lf 1080966172666970158) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 8560136008302017871892) (lf 6510288969) (lf 6510288969)) (lf 136905708437736)) (node (node (lf 105014166282391) (lf 9150341748868272947224) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228341791) (lf 7822320312737077985344) (lf 4228341791) (lf 4228341791)) (node (lf 1925349) (lf 8781451909986754379812) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 57727649128457) (lf 837769590141796380) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 1062972120223285308) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 8707908134668730171440) (lf 128108608430249) (lf 128108608430249)) (lf 3539279))) (node (node (node (lf 900812293645844612) (lf 109964249595932) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 837769598262853778) (lf 1080950779504328734) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131956429430990) (lf 855761998687174670) (lf 131956429430990) (lf 131956429430990)) (lf 132507192074449)) (node (node (lf 10268893319) (lf 1080969474624847936) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 136347495530542) (lf 1531963) (lf 1531963)) (node (lf 761939) (lf 1044931881311469616) (lf 761939) (lf 761939)) (lf 16443482301)) (node (node (lf 123158188531864) (lf 7379562404179991855128) (lf 123158188531864) (lf 123158188531864)) (node (lf 35738356228145) (lf 1080973869248512072) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258181) (lf 9002947946860493013028) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 1044931881915957384) (lf 1116994970222805020) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262142083443769540) (lf 8781316786604770230280) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 855787287454646328) (lf 7449976939) (lf 7449976939)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 1062952877965000868) (lf 1080977167783411740) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 61028197556239) (lf 792708304966385672) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177963) (lf 8707908141265799938108) (lf 16175177963) (lf 16175177963))) (node (node (lf 43433863667727) (lf 1080953531370700830) (lf 43433863667727) (lf 43433863667727)) (node (lf 4093943829) (lf 864783492532666408) (lf 4093943829) (lf 4093943829)) (node (lf 729159) (lf 1044923084413141012) (lf 729159) (lf 729159)) (lf 8121131093)) (node (node (lf 720660063086346376) (lf 1080987068958376032) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227824150620029082) (lf 927841584031563830) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056395) (lf 1071964474192019524) (lf 2056395) (lf 2056395)) (lf 1729448235124916288)) (node (node (lf 88859811084653856798556166) (lf 900806791724777500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 122606285078542) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 846770192461004842) (lf 7047274535) (lf 7047274535)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743823) (lf 819741997224280094) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 8707709954294892953608) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 131957436268774)) (node (node (lf 5436219401) (lf 878307492667850806) (lf 5436219401) (lf 5436219401)) (node (lf 100617327796375) (lf 9150593959243499175976) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 6936777493816350752788) (lf 1728663) (lf 1728663)) (lf 16577880247)) (node (node (lf 12550627467) (lf 6198817661073102192664) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 8855337977568157040698) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 792723698129174564) (lf 1843297) (lf 1843297)) (lf 3522833)) (node (node (lf 57727649128487) (lf 1080956277062172700) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 1044957720103157796) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 1071953475719856176) (lf 62129453998121) (lf 62129453998121)) (lf 3342663))) (node (node (node (lf 2751668233) (lf 107212987154460) (lf 2751668233) (lf 2751668233)) (node (lf 11216124835161333678120) (lf 864777994974527518) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510223437) (lf 7010510423617259749390) (lf 6510223437) (lf 6510223437)) (lf 7584194665)) (node (node (lf 954846693886673028) (lf 1080966172666970147) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772715033) (lf 1008911876090232878) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 801730904363253796) (lf 5973286937) (lf 5973286937)) (lf 136905574121688)) (node (node (lf 8191075032088930599054) (lf 1008889885857529880) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 954868679756578880) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 936838887815708708) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 92919941079177) (lf 927841584031383580) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 6936615357632695353352) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 855781789896474674) (lf 128108474212521) (lf 128108474212521)) (lf 3473749))) (node (node (node (lf 352267) (lf 116559171977244) (lf 352267) (lf 352267)) (node (lf 4094107699) (lf 837761893560336424) (lf 4094107699) (lf 4094107699)) (node (lf 1745107) (lf 7674692289463813898254) (lf 1745107) (lf 1745107)) (lf 132507057856689)) (node (node (lf 10671546503) (lf 109964249628744) (lf 10671546503) (lf 10671546503)) (node (lf 94902964506261946789871642) (lf 1008922871206674478) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 680011) (lf 846774597218435122) (lf 680011) (lf 680011)) (lf 137454792966332)) (node (node (lf 352291) (lf 8855301930079440338968) (lf 352291) (lf 352291)) (node (lf 4362575929) (lf 954876376337989708) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 8560081975002093977638) (lf 7315693605) (lf 7315693605)) (lf 3244331)) (node (node (lf 10994736881380318601250) (lf 954868679756480540) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560262142083443769480) (lf 936836692550746120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 1071960072789655608) (lf 16040960235) (lf 16040960235)) (lf 3539297))))) (node (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 927851479636181020) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 7674584199774221926408) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 8560145037491505184828) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 131954482479132) (lf 11476885643) (lf 11476885643)) (node (lf 4094058517) (lf 1080956277062221864) (lf 4094058517) (lf 4094058517)) (node (lf 64327135043605) (lf 7674728318260832927758) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919390896)) (node (node (lf 31337759285257) (lf 1117002671837872200) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559987) (lf 1117024657037197358) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696388744587329562) (lf 104464342564920) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 1720442135784570942)) (node (node (lf 1466531) (lf 954846689524023320) (lf 1466531) (lf 1466531)) (node (lf 106115691421857) (lf 1117009263874179148) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443580645) (lf 1044926379994841126) (lf 16443580645) (lf 16443580645)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 1080987063388209180) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920480632667160590) (lf 7674647250169005228040) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941733) (lf 8781713142954398154832) (lf 1941733) (lf 1941733))) (node (node (lf 113260302033030) (lf 900827139132686376) (lf 113260302033030) (lf 113260302033030)) (node (lf 11363716799950965997588) (lf 900812289551695912) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 974919) (lf 738671706507608084) (lf 974919) (lf 974919)) (lf 16712114389)) (node (node (lf 972865490711117960) (lf 83565970948120) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738222026781) (lf 8265069186607118663734) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321741) (lf 6567788577942053109796) (lf 6510321741) (lf 6510321741)) (lf 3293443)) (node (node (lf 1035927981128999074) (lf 1080950779503951900) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926090784102505085681668) (lf 950356288330924052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 8560136020396645777450) (lf 15638257863) (lf 15638257863)) (lf 3178813))) (node (node (node (lf 2617368583) (lf 107212584484888) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 1116979577059917854) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 8707800026287440527368) (lf 53331750412365) (lf 53331750412365)) (lf 1974385)) (node (node (lf 12013723795) (lf 1080963977066709046) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 100060658843694) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023575) (lf 9002812830075578630164) (lf 2023575) (lf 2023575)) (lf 8121131065)) (node (node (lf 1288046537603203086) (lf 756688303369289752) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362592303) (lf 1080966172667117626) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714698912) (lf 801730897383931940) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490073)) (node (node (lf 26940786647049) (lf 109955994992668) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 950362887279837232) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 8560136023695180660784) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539273))) (node (node (node (lf 92919001325703) (lf 100066497314844) (lf 92919001325703) (lf 92919001325703)) (node (lf 131954281685160) (lf 900806791993557022) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573321) (lf 7010555459613533536270) (lf 123709085573321) (lf 123709085573321)) (lf 62129722499121)) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 954873077803057198) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 1044925284241702948) (lf 14564368537) (lf 14564368537)) (lf 2056379)) (node (node (lf 123705863954585) (lf 8264961083723387158552) (lf 123705863954585) (lf 123705863954585)) (node (lf 864796144299327646) (lf 8855392024062220468288) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925283) (lf 7231970443788607258660) (lf 1925283) (lf 1925283)) (lf 3260709)) (node (node (lf 97318121808009) (lf 864793387331960860) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 6493920521460625080328) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 7010609522600271380530) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 12684976293) (lf 1117002666804314140) (lf 12684976293) (lf 12684976293)) (node (lf 59928820162629) (lf 6936723444023752441864) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 7674728343549600366652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 237573) (lf 819744752982736926) (lf 237573) (lf 237573)) (node (lf 7852154901) (lf 8264961092519480180776) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771093) (lf 765699907515662356) (lf 134704738771093) (lf 134704738771093)) (lf 7852679219)) (node (node (lf 84628054252196339615170568) (lf 123158389325900) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911276715) (lf 864791189114060854) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 882808891795603516) (lf 2056413) (lf 2056413)) (lf 925793)) (node (node (lf 15369314469) (lf 8265096191712208519192) (lf 15369314469) (lf 15369314469)) (node (lf 106115624304800) (lf 9150666047623862812768) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 8560136018197622521894) (lf 15906676933) (lf 15906676933)) (lf 3359031))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 6862945487022662680606) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 936823494652919816) (lf 114912858267791) (lf 114912858267791)) (lf 62129856700463)) (node (node (lf 663567) (lf 1080956277062393896) (lf 663567) (lf 663567)) (node (lf 93694038668630720082395158) (lf 954855485617045544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777875) (lf 6567788569145960087572) (lf 1777875) (lf 1777875)) (lf 2023543)) (node (node (lf 1946378251) (lf 900803493189877784) (lf 1946378251) (lf 1946378251)) (node (lf 12953559227) (lf 7822284280641524072506) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 7674593222366639472676) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 1384489) (lf 837761893560287260) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 122607493185586) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 7674647272159237783600) (lf 16040911015) (lf 16040911015)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 819741998700740638) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434569) (lf 6936642382528994508814) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946225)) (node (node (lf 1946361877) (lf 878307492936286266) (lf 1946361877) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 864793387331960878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 1098959680723943444) (lf 5973385289) (lf 5973385289)) (lf 136905775554793)) (node (node (lf 10551816850382935736334) (lf 7822176175558769311768) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228341815) (lf 9150593969139103825978) (lf 4228341815) (lf 4228341815)) (node (lf 876647) (lf 7674647265562168016932) (lf 876647) (lf 876647)) (lf 3440925)) (node (node (lf 57727112224777) (lf 123151745138716) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 1044951124644003900) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 8707800048277673082928) (lf 132506789404841) (lf 132506789404841)) (lf 3408207))) (node (node (node (lf 110512261243017) (lf 105564055535644) (lf 110512261243017) (lf 110512261243017)) (node (lf 63225610002451) (lf 9150485867354883948574) (lf 63225610002451) (lf 63225610002451)) (node (lf 1080987069898670280) (lf 6936777490517815869454) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 7583965233)) (node (node (lf 3691241495) (lf 954870336271843392) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023593) (lf 116553870311470) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 1044926383753330726) (lf 16711885001) (lf 16711885001)) (lf 16846332093)) (node (node (lf 123156108132504) (lf 8264979098121896673304) (lf 123156108132504) (lf 123156108132504)) (node (lf 105565935550622) (lf 927851479636213832) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 8781496945983028166692) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 792726454291169416) (lf 954865381221548060) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668971721) (lf 7674512142180183867400) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579047833768) (lf 9002947954557074407474) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 15906349233) (lf 131948912148508) (lf 15906349233) (lf 15906349233)) (node (lf 100344827939109294114947140) (lf 765686707202113544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144652) (lf 8560226102284798001212) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3154370575) (lf 954870333990141982) (lf 3154370575) (lf 3154370575)) (node (lf 3825508373) (lf 8264979106917989695528) (lf 3825508373) (lf 3825508373)) (node (lf 8117540287063797563540) (lf 846764700808478740) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9224480056519836713138)) (node (node (lf 88520954929289) (lf 1008922877850550356) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001260109995) (lf 900819986133090358) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 1071960076145508412) (lf 1826971) (lf 1826971)) (lf 8121098305)) (node (node (lf 30239724216359) (lf 819741997224149020) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 1004406080123928584) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 6936768498711723900970) (lf 15369543845) (lf 15369543845)) (lf 3506487))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743847) (lf 8264898036627138740254) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532684431) (lf 7231970428395444469768) (lf 131405532684431) (lf 131405532684431)) (lf 132507192090831)) (node (node (lf 401417) (lf 13086851118) (lf 401417) (lf 401417)) (node (lf 93696104730989123407757334) (lf 8855364989270316662824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 6936768486617095995412) (lf 1777815) (lf 1777815)) (lf 16712130803)) (node (node (lf 10671579275) (lf 1008889885857382424) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 900822185156345914) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 6936741473815424745508) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 57727112241189) (lf 927833887449874460) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 1004399484933111844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 855780690384846896) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 11208417415) (lf 1080971123154092056) (lf 11208417415) (lf 11208417415)) (node (lf 4362477609) (lf 8264979101420431556638) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 6936714440123032567822) (lf 53331750395977) (lf 53331750395977)) (lf 7584211025)) (node (node (lf 117108257235091) (lf 954870335869190202) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639543) (lf 1116994970222805038) (lf 8120639543) (lf 8120639543)) (node (lf 8120967257) (lf 8707709960891962720276) (lf 8120967257) (lf 8120967257)) (lf 136905708437720)) (node (node (lf 105014166282383) (lf 819738698689396760) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638307647519) (lf 8265042170506912530496) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 9002812838871671652388) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 57728185999369) (lf 864791188308672540) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 1071979320820219984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 8781695110963702595632) (lf 136905372803301) (lf 136905372803301)) (lf 3375445))) (node (node (node (lf 7379454317793297612932) (lf 10939367452) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1089973376620322978) (lf 1116979577060163614) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080987069898670280) (lf 1044913185855307790) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192074417)) (node (node (lf 12282175639) (lf 1080971125838446656) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 954876376337989678) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 1062946279820984368) (lf 761931) (lf 761931)) (lf 137455329968348)) (node (node (lf 1335331) (lf 864774696439644184) (lf 1335331) (lf 1335331)) (node (lf 4362592313) (lf 1117002666804346952) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 6936741474914936373286) (lf 7047258149) (lf 7047258149)) (lf 3457321)) (node (node (lf 1044931881915941000) (lf 900825483422728220) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7969930299079227113608) (lf 87970057486344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 936852081955274808) (lf 7315742763) (lf 7315742763)) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 129754184630436) (lf 1117005965339246620) (lf 129754184630436) (lf 129754184630436)) (node (lf 12322920481182758551622) (lf 6936768480020026228744) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941739) (lf 8781695117560772362300) (lf 1941739) (lf 1941739))) (node (node (lf 86871016292486) (lf 1080971123556745246) (lf 86871016292486) (lf 86871016292486)) (node (lf 7852236837) (lf 7822284270745919422504) (lf 7852236837) (lf 7852236837)) (node (lf 974937) (lf 1062937482922655764) (lf 974937) (lf 974937)) (lf 7852564565)) (node (node (lf 7969714099905612644488) (lf 1117015865977405536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227824150619963546) (lf 954863182198439990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 1062977066146562152) (lf 2056347) (lf 2056347)) (lf 3162371)) (node (node (lf 88859811120682653817520134) (lf 86866519113756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1004407180038225934) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1044928579018096682) (lf 7449927719) (lf 7449927719)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3211649) (lf 13221798021) (lf 13221798021)) (node (lf 61027123585067) (lf 837756396002197534) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125265038) (lf 8781496930589865377800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1080995317913796814)) (node (node (lf 1225023082331226120) (lf 900827140072210486) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135801968418983) (lf 9150666016837537234984) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 7010564470111323176980) (lf 1827015) (lf 1827015)) (lf 16577781943)) (node (node (lf 837756402512576650) (lf 7084261376612771282968) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592315) (lf 9150485882748046737466) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401323098192) (lf 6936768495413189017636) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375385)) (node (node (lf 31338833174537) (lf 1116985074618007580) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 122606687027238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 1098975073886732336) (lf 66527500509225) (lf 66527500509225)) (lf 3375433))) (node (node (node (lf 4899151881) (lf 92369915805724) (lf 4899151881) (lf 4899151881)) (node (lf 12953460905) (lf 7600923336363444011038) (lf 12953460905) (lf 12953460905)) (node (lf 7583965261) (lf 6936741461720796839950) (lf 7583965261) (lf 7583965261)) (lf 62129722695761)) (node (node (lf 116558434312338) (lf 1080966172667043898) (lf 116558434312338) (lf 116558434312338)) (node (lf 66524279136281) (lf 1080969471201902638) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 90170691354660) (lf 8120901657) (lf 8120901657)) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 1080947480969199640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405495) (lf 1008911876090331200) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 1044925280483213348) (lf 1892547) (lf 1892547)) (lf 3522847)) (node (node (lf 128104447402149) (lf 954863182198259740) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 7010402333927667777544) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 936846584397103154) (lf 136905372803273) (lf 136905372803273)) (lf 3490133))) (node (node (node (lf 2885804043) (lf 116561319460892) (lf 2885804043) (lf 2885804043)) (node (lf 3825623077) (lf 864783491727212584) (lf 3825623077) (lf 3825623077)) (node (lf 1728707) (lf 8560136005003482988558) (lf 1728707) (lf 1728707)) (lf 132507057660081)) (node (node (lf 12282224791) (lf 927851487487967304) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665770) (lf 1080980466318344238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 679963) (lf 855781796473192498) (lf 679963) (lf 679963)) (lf 1126034063100707004)) (node (node (lf 417827) (lf 900803493458673688) (lf 417827) (lf 417827)) (node (lf 4362575921) (lf 1080977167783411788) (lf 4362575921) (lf 4362575921)) (node (lf 7852564549) (lf 801731996895559718) (lf 7852564549) (lf 7852564549)) (lf 3326251)) (node (node (lf 10994736874783047434250) (lf 1008911876090232860) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262142083443753096) (lf 6125057697579801018376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1098981670956531768) (lf 16846266603) (lf 16846266603)) (lf 3162467))))) (node (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 11879669925) (lf 954873077803057180) (lf 11879669925) (lf 11879669925)) (node (lf 59928551710789) (lf 8560027915313891016712) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 8707718990081450033212) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 136350381572124) (lf 13624500363) (lf 13624500363)) (node (lf 7852236851) (lf 1116985074618056744) (lf 7852236851) (lf 7852236851)) (node (lf 102762974726248130400632900) (lf 8781587005880947834894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367650955440)) (node (node (lf 10330428896601853558792) (lf 113262784528460) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105016045559963) (lf 7084387493895012302902) (lf 105016045559963) (lf 105016045559963)) (node (lf 1827037) (lf 114359947362360) (lf 1827037) (lf 1827037)) (lf 991345)) (node (node (lf 1351717) (lf 1008889885857775640) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 1080987063388209228) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 7010609516003201613862) (lf 15638241477) (lf 15638241477)) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994347) (lf 1117015860944044060) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967755) (lf 9002812823478508863496) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 8781713156148537688168) (lf 1957999) (lf 1957999))) (node (node (lf 927828394254614662) (lf 1008898686447255592) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 6936714443421567451156) (lf 581655) (lf 581655)) (lf 136905641205973)) (node (node (lf 1269787) (lf 819738698689249304) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 7379562422871689527354) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 747687701855387684) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 1035920284480454790) (lf 1116979577059786780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 116008409301012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 8781496949281563050026) (lf 15638257831) (lf 15638257831)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 89620398587928) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585039) (lf 6863008537417445982238) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843434573) (lf 8781587002582412951560) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946281)) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 954863182198259758) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002143725928598) (lf 846758097833099284) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528306077753)) (node (node (lf 1288063580369010710) (lf 6715371531134182948888) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592287) (lf 1116994970222952506) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976446263456) (lf 6936777502612443775012) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522841)) (node (node (lf 57727649128485) (lf 5100650524) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503777927) (lf 1044957720908464176) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487591464) (lf 8707709976285125509168) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342667))) (node (node (node (lf 110511187370119) (lf 107214597963804) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466419) (lf 7600959365160463040542) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 7674638246268285353998) (lf 132505178595529) (lf 132505178595529)) (lf 7584161873)) (node (node (lf 2080579607) (lf 105564055633984) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 1008916274136809518) (lf 8120639529) (lf 8120639529)) (node (lf 15101272265) (lf 1098968479770247204) (lf 15101272265) (lf 15101272265)) (lf 16846315707)) (node (node (lf 123708011454623) (lf 8855256894083166552088) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565935583414) (lf 8855446067257749012544) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990851) (lf 7674692301558441803812) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 128104984289445) (lf 900822184887795740) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 666607515399782408) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 8781496953679609561138) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 15906201765) (lf 113254932774940) (lf 15906201765) (lf 15906201765)) (node (lf 5436448837) (lf 7010510420318724866056) (lf 5436448837) (lf 5436448837)) (node (lf 1941613) (lf 8560172059089269456956) (lf 1941613) (lf 1941613))) (node (node (lf 630813) (lf 878301993499017246) (lf 630813) (lf 630813)) (node (lf 4094107685) (lf 7084387486198430908456) (lf 4094107685) (lf 4094107685)) (node (lf 134705007206549) (lf 792721505279934484) (lf 134705007206549) (lf 134705007206549)) (lf 16443662515)) (node (node (lf 10330573028832560988168) (lf 131954482479180) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911211163) (lf 7822284278442500816950) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 936852087324147772) (lf 1810587) (lf 1810587)) (lf 925761)) (node (node (lf 15369281669) (lf 8855446045267516456984) (lf 15369281669) (lf 15369281669)) (node (lf 106115624206496) (lf 950340894362599432) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676901) (lf 8707709970787567370278) (lf 15906676901) (lf 15906676901)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 7084306415907579953182) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967695) (lf 1044909887320424456) (lf 131405666967695) (lf 131405666967695)) (lf 7449960527)) (node (node (lf 3288457225) (lf 1080971124227833896) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407855654) (lf 1008898681950797864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827033) (lf 6936723450620822208532) (lf 1827033) (lf 1827033)) (lf 991351)) (node (node (lf 3959660571) (lf 83567984214040) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 8265006138411358617658) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 8560036937906308562980) (lf 15101305045) (lf 15101305045)) (lf 3293449)) (node (node (lf 26940786663461) (lf 864783491727163420) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276696404162) (lf 10738098232) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 8781451916583824146480) (lf 16577781927) (lf 16577781927)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 107212584878104) (lf 10134610055) (lf 10134610055)) (node (lf 3288719401) (lf 8264961087021922041886) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 87970460139534) (lf 5436465225) (lf 5436465225)) (lf 7584211049)) (node (node (lf 46731190542357) (lf 900822190994817082) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543159) (lf 102259682132014) (lf 4362543159) (lf 4362543159)) (node (lf 8120901717) (lf 7010609506107596963860) (lf 8120901717) (lf 8120901717)) (lf 136905641238745)) (node (node (lf 88521357615247) (lf 8264898033328603856920) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576082975) (lf 9150666026733141884986) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 8560090981101837107236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 31339370061833) (lf 131948911902748) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 1044957721713770556) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 8781587024572645507120) (lf 136904835915977) (lf 136904835915977)) (lf 3440975))) (node (node (node (lf 756688309476966532) (lf 107215269134364) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 102816619585683) (lf 954849988058906654) (lf 102816619585683) (lf 102816619585683)) (node (lf 123159329751240) (lf 9002812826777043746830) (lf 123159329751240) (lf 123159329751240)) (lf 111225344864161882050265136)) (node (node (lf 10268893331) (lf 1008911880586788928) (lf 10268893331) (lf 10268893331)) (node (lf 66524279021593) (lf 123151745384494) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270233) (lf 846770199171924010) (lf 14564270233) (lf 14564270233)) (lf 16443613405)) (node (node (lf 1008911880453079192) (lf 8855274908481676066840) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015844192414) (lf 954873077803089992) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315726437) (lf 9002857874867945439268) (lf 7315726437) (lf 7315726437)) (lf 3227943)) (node (node (lf 1044931881915957412) (lf 1008908577555300380) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119311039013001) (lf 8559955857719852957704) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052578913616040) (lf 9003074055346641010738) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 15906349221) (lf 136347495530524) (lf 15906349221) (lf 15906349221)) (node (lf 1695823) (lf 6936741458422261956616) (lf 1695823) (lf 1695823)) (node (lf 1639370194860933196) (lf 8707800054874742849596) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 5301854223) (lf 1008895937332641822) (lf 5301854223) (lf 5301854223)) (node (lf 7852204069) (lf 8855274917277769089064) (lf 7852204069) (lf 7852204069)) (node (lf 9003002018649834406036) (lf 855771900063236116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007157)) (node (node (lf 88520954912905) (lf 1080980471888609364) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010609527555859234970) (lf 7600959378354602573878) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 1098981673909780540) (lf 1728715) (lf 1728715)) (lf 8120967233)) (node (node (lf 88858040197222780681601030) (lf 837756396002066460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 950373879711924232) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 801734195918815274) (lf 1892455) (lf 1892455)) (lf 3178809))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 8855193846986918133790) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 7674692286165279014920) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192058063)) (node (node (lf 663561) (lf 116561319460910) (lf 663561) (lf 663561)) (node (lf 105015642841255) (lf 8855392010868080934952) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 7231916391796985692180) (lf 1728711) (lf 1728711)) (lf 16712130791)) (node (node (lf 12550660251) (lf 1080947480969052184) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 7600959380553625829434) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827023) (lf 9002776810074652622884) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 31339370061863) (lf 954855485616750620) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026937276495052932) (lf 122606552809508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 936845484885475376) (lf 66528037642313) (lf 66528037642313)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 1116999920173121560) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 8855274911780210950174) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 747675607227482126) (lf 62127843418185) (lf 62127843418185)) (lf 7584210993)) (node (node (lf 117108257235077) (lf 1008908582051905594) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558569) (lf 105558217064494) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 9002857866071852417044) (lf 6510288921) (lf 6510288921)) (lf 1121531563521933528)) (node (node (lf 105014032031887) (lf 83567984361496) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309039) (lf 8855337980866691924032) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 846766893926121508) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 89464347826477860678565896) (lf 900819985864507420) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135164195684672269221896) (lf 5460875831733246869512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 8781713125362212110384) (lf 136904835899593) (lf 136904835899593)) (lf 3391829))) (node (node (node (lf 900812294652502150) (lf 13086851100) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1089971177395601554) (lf 9150666011339979096094) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131956429430984) (lf 7010609502809062080526) (lf 131956429430984) (lf 131956429430984)) (lf 132507191877809)) (node (node (lf 10671546515) (lf 1116998271643877440) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 1080977167783411758) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 1071953479075741744) (lf 1007709) (lf 1007709)) (lf 137455329968316)) (node (node (lf 303139) (lf 7822284261949826400280) (lf 303139) (lf 303139)) (node (lf 4362592305) (lf 8855365006862502707272) (lf 4362592305) (lf 4362592305)) (node (lf 7852630117) (lf 792724797640802342) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 1400875) (lf 105558217064476) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 846764700003172360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960523) (lf 1044938474622779448) (lf 7449960523) (lf 7449960523)) (lf 3440993)))) (node (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129754989985962) (lf 1008922871206674460) (lf 129754989985962) (lf 129754989985962)) (node (lf 12322785372643846045710) (lf 7674638242969750470664) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16175177957) (lf 8781713131959281877052) (lf 16175177957) (lf 16175177957))) (node (node (lf 927828394254614662) (lf 1116999920575774750) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852236821) (lf 8265006128515753967656) (lf 7852236821) (lf 7852236821)) (node (lf 729111) (lf 1098966279941685268) (lf 729111) (lf 729111)) (lf 16712114419)) (node (node (lf 972865490711134356) (lf 1117024662070427760) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9224218816401005428890) (lf 1008906378532192310) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 1071984265401319528) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3187075)) (node (node (lf 127005875314855) (lf 927828389891653660) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 1004417075643023374) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1098971775351849002) (lf 6912794663) (lf 6912794663)) (lf 3440955))) (node (node (node (lf 882795696851320965) (lf 3244417) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 61026049810447) (lf 864777994169073694) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 7674701293364533772296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 131957436268750)) (node (node (lf 10134659219) (lf 107214598144054) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 837769590141796398) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 7674647256766074994708) (lf 2023647) (lf 2023647)) (lf 1117028513516142774)) (node (node (lf 4093878293) (lf 7379409281792660979736) (lf 4093878293) (lf 4093878293)) (node (lf 35738356211759) (lf 927843783054819386) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709890896033) (lf 8560081973902582349860) (lf 123709890896033) (lf 123709890896033)) (lf 3408153)) (node (node (lf 57728185999399) (lf 100059182383132) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 1004417077522071594) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205487820872) (lf 7010609521500759752752) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408201))) (node (node (node (lf 4899282953) (lf 107213658325020) (lf 4899282953) (lf 4899282953)) (node (lf 16174686377) (lf 7822284265248361283614) (lf 16174686377) (lf 16174686377)) (node (lf 6510223433) (lf 7674611224670521081870) (lf 6510223433) (lf 6510223433)) (lf 62129722695729)) (node (node (lf 954846693886673028) (lf 1080971125435793466) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543145) (lf 1116998268757737518) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 846766900637040676) (lf 15101272277) (lf 15101272277)) (lf 1007675)) (node (node (lf 8191210140627843072142) (lf 1116976278525034520) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691405471) (lf 1080969471202000960) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892515) (lf 1071946878650089508) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 97318121824393) (lf 1008906378532012060) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 7674485120582419595272) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 1062947375842525234) (lf 136905372803241) (lf 136905372803241)) (lf 3539285))) (node (node (node (lf 10403045515) (lf 123156241842204) (lf 10403045515) (lf 10403045515)) (node (lf 3825623061) (lf 92364077383720) (lf 3825623061) (lf 3825623061)) (node (lf 1990867) (lf 8707709957593427836942) (lf 1990867) (lf 1990867)) (lf 132506789224625)) (node (node (lf 12282159239) (lf 954873085252239432) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1117009263874179118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007691) (lf 936846589766008882) (lf 1007691) (lf 1007691)) (lf 134156258083004)) (node (node (lf 1351843) (lf 7822320290746845429784) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 1117005965339246668) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 7010564480006927826982) (lf 7852564517) (lf 7852564517)) (lf 3457327)) (node (node (lf 10994736881380117200906) (lf 1080969471201902620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 6567779555349635563528) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1098992666072973368) (lf 15906726091) (lf 15906726091)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p26428 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fb4189848d014a306417b8c3700f6085c62285f5185a0be461f818b031a04fc60f817f172e2e643cb876b03ba310c2b7865f0c2a202c38f877703fa08a41158bdf188e01442d681ab057e0b041bc87a50d561b6427880e28f4b1a242b0863a8ed730642fa8e4303fa1ddc38f87811d0512361068c370ed61234612472b8e56204a3b5c76b018620423b5c313014a0bcc0bf8e90862b20a43b5431382fe05ec0be8c19184a1e94616818d041a30dc148829317da31240618e710d1e0804101830d062a0c4c74647a582f63064107837381220dcc62440a5814a05fc3d2858f0322085c01c8c3710233a245f647a5814a1654620839302fe31140488c490aee0e941b98c190f4a0644010803917da01ec2098e670e6207fa3d2c0a5012231241b98c19074a31142bb8595188204fc60f85891886197c39ac07b082639940ff459582fe00f42ca81908e4f15dc30bc4130c2d0e960488c49188a17d460c8373841a0dca048cc45027e05fc2c98191004200f401c8c4117da0e9404885f51ce50e967478c44812331142bc84130726185440788110e461c9c3db87350752034c048807b1ce5029609f8c1f035a029461287a5185a09ec13f8281074a30dc5f68c491832062c10b8e81188a1ddc3bc85f50e3e1c843c0880b0eda1e5c749825b0c2a0b3c2a4856f0332310c0ee8c109d2704fc747c663183d3a1640586148edf1c8c3b747a5814a309409f8c1f091a306472181dd185a310c13d827f050230dc5f68c490072085c622807b0ade197c2fa81ff0eee1c7c40586150f2f104c72e8c40891b30b41d2c27b041a30da1bcc48d0922131c1fb839b00a610d42d583c886e73a3c61b41fb8bea07ea052cc2d1d363a145f6817f014a38ac3478c4905260cc461b40a59d2630640c68e8517da030c01c81ad027e307c1538e971d021ddc38f87810f2e1e943d98373042e30dc14983791892096c05286c105e2040c06c437d8bfa17fc28f40a58c8a04fc60f8b77090612441be8c41011e02341c986690cae0e946218c47079602921b9ce93183204fc74b8e810eee1c7c3c08e9b035a307c6228e9f186e0c1461f83731d393a7e62281ad027e307c1bc8e9d8cc6096a74bcc191d2e307a74dce9318323a145f680c3027e307c0bf8e7104e631246168293186e085c622807b0bea07fc3bb87790e3e1c843c0876d0d263a5e7218227056e30fa349cc2d018605fc13c86930ace09cc01c81ad027e307c74b8e9983ba0adc6218c3f0cbe0dcc12d4e97854e2e5c5cc8c11032e0104022801f17be020c03f851f0a660382749ce8517da030c0bf820d186e3a4c748ce711d213a4e1068c37031a0c3418a83130402080c749868f1d213a563b588290f013a4e61b8e8d1d233124747c29318593a360bf8e2b018600e45cb8b991d160e7428f848f01c13a2e2b5801f034215ac00f86bd01fe0b2a742ce851ce730641068e729d130a446164e87802e080413c437d86fa0caa742cc2d03ee04fc60f8291186e085c622807b0bea07fc3bb871f0f02202c74181dd188615bc32f86129d0706b460f8e430cc60dfc12d4e8180f607e273fc82b0ef139f63788c449cf71cc43d24e79873200f42ca83b29cef0e6401e8595076939d61cc803d0b2a0eda398c8290eed04fe1098211040e311461b8c19027e1cc46208c2d1ce62fb473a80e109220a4c6244e75818609ec6124e73985a0a4461b4e6982aa05aa399c533092d1cc60168213188a104c2bc8393042230dc1038c19027e01ec2fa817b02fe1cc40c885550b26312430b880b101e1c7c39187770f6e07fc1d482f305ee12146128e6917d91cc61098c45082615e41088207183217d40bf81d903ce30446168c430b361cc438f880b0c2d1cc66228579072601ec2fa817b186e1ddc3fe81ff0a9e0bcc17b868b184a09e4061829117d904fe03d85f502f605fc0048021007a00e46208bed072615e4209813f01221cc4399871f0e461ddc3db81ff07520bcc17b8485184a3124738c68f04f139be1c38bfa9cdb203c40f87629cd7030c347830904f139a606182789ccf1cc43d9809101a60ea2732c6150eee20a44054e6388262d82720c73716fb20c43a940a58b423902051c0a3001e02925bbc68f0d552db65be8b6d16e611245bb4b6d88ba114c5b64b7d88c211642278b7c9cc317940f385830441397e25784ad00fe020c28f4a6d8102180410245ef8bde28c453685b914d51f0e40e87c29c87304460f8225183117be2f78a390b6e28da2f7c5bb0b7a29da2f6c5ef0aa217b21f4c53508f6137c26343dd87d20f74263463d8c0e18f2374ce5b0c710ff637486e70ad504d67218161026a007a1fbc3fd09620fda72ec399092216441db4e5b8c0a180c28f4e5989de048272bc4ef024539563fa85c9905a1f5a2e3c5c90a92171a729c7d9104a1d32728c74b105a1fd2727c6b70d6a1b8c2b54e4d82d22662725c6e50df930266048c1b037e3082320c607040918fe32085590c7d39260878e478ea620c439e483989e2048a18cc75b0ff220e2092c12f064e0bfa08dc125096a046a18bc3190a3a0c5a722c5f50c25390e07b813302c139062c285e49c7f04a47174e3d8c3a18942b54e3b826e057271cc2cf066e38de13482b09c6b13042598e3380da0fe2718c26906460a8a717c3411c5b03b40a34e2b818609da714c1770311) (q (ReplayFast.packedGroup 6 0x3a26255873d10621f82622c28710621e341584753988a1d4a743c4d702623a0e03c81469d0308fc6e44e7f88f6125a73ec47b092539ce0978325028139be0a08e698e5a1cfa733c12901ce185c0a340799c8e042a03bc077000a01e2732c5310df1397622d81889c87034c3bd4e3f819e1dee23c877a8eb709a43ad81250ff21e82624c4f1023d311e16982b0988b20c43f94c418a720d8407e815c987f13c43b64b9789a211e45cb4c2d8d72309627685dd0db120be418882e983f17743444c1981520422608c10f05220422602c36301fa38ea3cbc5350f2d2fee19d8131028d2fb61ed87d78fae20b43df477789e21dda5efc0d302811f6641287d8973320b44194b978916042c40fc7d7105a1cfa409c7d7105a1d523cbc4e90e3d1dee24587d9104a1d340a0477782c603c408f476d81ea047a3b5c6d50ec71a7c351856a8ebf1fe43ad47459ca20502396c82d0e951c7e29885428def04a471f8617828215c63a988310e91159627186d48313135c29e4031806206222a5c5b10b5e131a1eec6070c750d962b886c30b810af62b285590096069a15bc7f90e89089e010871f184908562c185e683f71d8c40f880f0c25008610a8c2d0122301401082b7183100be2d386f680431cb41b28c3f005e307c11382f3005e307c0488c05185a070c0bb8295052e2fb46248021057a06243af88290eee07ec73e42bd81220af46024365860a1cb2184c4ed098d0bd62788120857b160436d8c40856f0c243b642798d221b5210acc2d0122301414a829717da1234624402f8e5a082460c8091180a05dc10a8c45005615ec616802f1886072c0c48763103e203c2a5402f84f21cb41048c19012230140158215188a17d42bd802f185a05dc5cb8b99057a0c141c182b7182206c40c48763103e203c1b283dd0c2e310215bc185056e169c0f081a4857b1cb41048c19185a061461f8bfb05ea304411d876a84f31cb41048c19005e30b40c284b3098a1a4409080c304f238ac18282bd17f630421b2c0f105720d921eec58707320f741d783b309ca00ec090448d830a12323b5c72317bd09ce0c28e87040907fe2fd8220827f17e411f807d03f900be0178c1104e6014409f8c2d012230140ff876c8e47169c0f0818e827f30b40c28091180a06b40e5813f034d07fe3b58c1900f60244602802b042a31142fa857b185a06140bb81890ebe20a43bb81ff05e61e5c7388297189109ce0178c110ed630640c28bdf0ef608ec11f8c3f188e0adc2d681ab00221c8c61b830504e51dee3b58c1900fa30b40488c050eda00bc608876b183230b40488c0502ee085417a8c45056e0e0c2bd85f5005607f43bd881f0ec6062416f82d1158100be3b58c19185a024460281b117f6204c5ef807d046e011414a8297051e2fb46248c370d1e00ba5fdc091180a30fc11a876d05eb02446028177042a0bd462248139cde39a45fd4811818620160c282728f67168431d47a5830a09e23cbc091180a30b4061829517d91de629784968edb0a3c61b476b84121cb661b8723812230141478c2c8e431cc43af457f862a1d7a17ac5f500f60bd439881fc8a97196c72241978c8e152a017c0c3030a024460281771c5609e415382f30612065c60c876d1cfe07e2010c091180a0084018802f18822fb424880c301c1152e2f9861285eb01ec0488c05005630fc0bb875f0afe07f40fc854b0bea0bd47148c45186e08543d2457f8afe30443bc87210eda1d7c0488c05005630fc0488c0502ee1c8c714854903320aac6164723812230140d88c2c8e3b1384263457f8ebe0244602802b03021c7462185a70e3e30942bf8e290e4631043b58c450e5a06b40488c050d1e1e5c33d87a5983e070c61647978b06179c2f486cf07ea0e6c71e476b87260244602875f005638a40d6880b0f6617d405284130e4e19141d38c49079616142f44723812230143918c49185a0a545f680c30e8f00ec24880e08e4702443918c048e5b3124391c297185915fe0488c050af615fc2c08c451892310434783991c791c7e0488c0504fa30b238ec75f0122301401585751c52072c61646db80763972369c6d309661b6a37fc81f100904ee09d8139003d1bde02881aa8d271c7400142318462096a0acc159013915b640f880e890b1cb43a343b78b121a221d2c6f70a1a1bfa1b9c057098d0c4e2d085e885f316842f342f787320eda052c5f502f601ec20980a4831f01440d3413f8b4e310a052ce6503f902460bf8313014a0bcc17c818f0322002409f8c49012239c41078217184a306417b8c36827f0be40bf818f032200e45f6802100121654620839306260294179813f0afa0a3414f8c25186e09cc10682171d2e306462283a500f6104c0fe87311ccd063e17c858f06e6306409f8c1f0b12310c622865f0b2631241d2818f0ada15442ca8c4107260c4c0bf802d00f6104c30a880b101e1c7c39187770f6e07f41d48e43090612140d38bed06f3004407042f9985a0be46128313014a0bcc0bf8379188a085c61b829105262fb4624848d818639c21bcc2f9184a123460c8313014a0bcc09f817f0bea01ec1bc8c4905322fb406182731d2e07f43bb87790e3e1c843c0876d0d250de62468c1905f2309403d85f5035a0c4c05282f3027e307c0bf868f04ea3a5c0fe87770e3e1e0474c8e8285f330b41408c4904fe) (ReplayFast.packedGroup 6 0x12c0f74f7d89ce11ac2a34f7b8dca1bea7bcce9710613dde07582dd1d5d2fb61d0852917da3c0a7bac3531e253dce073809702123cce3a08f329ee3177c3694f6f8776025c7b78f329cc339842454f6f8f820f622a1c4e70a853db61cf80cb09293dae253810e9ed3067c35e85b29c87390c0834f67809201c27b2c0711ec7004406c4f618fa21d627afc0d1172d3d7641683f89eb7207c0834f5989561f0c1ec4f57880618d421b4f55826e05827a9c01701b10f6e1ed87d78fae121a799c7570f9e3cca7a8c3bf08713d3e76e8f4d9e1e1be2406c0eb05a6043a07fc0ff10193d2e27485409e93039c0948144883b3acc20e4f4787423c0c20a87c90fb53c6629483a11e323c0a7a2c4df0e3d3d0e0ad813706cd3d061d08c989e7f16d436b4f258b220eca775c5310a8920a629680cf1d5e0e8441447e78e4a1f9a752c5870765398640f81089c9b14bc26f85409c871b142454e3f87fe1072718c1dd059120c62938188905b130436c482b80760eca414c81f1e05209627685e307f2130436b4823877e0fca40ec033006e125240cc0ff009b013426348178b16163436884c107e5203607c801e9013172c75247ff9cc217b239ac5790e691ff62958e428ff314ac71f41358a7204d23f8c6b31dd51fbe1678e308b030a7c79240318b0200c20cbc56f032d1ec60b28e4c833705e40cd419982f206620fec17b03f907e60bd81f8874f0e4c1d343a987260ea2245c4790915121e23c84868f471ec43d1478b8f621e2a3f2c7f90fc91d3e3fc874e8f6b20ac3da476190561d823f6c82b10191f2640e87c88e73207439c4775903a1dd2394c8250e511f8e41288228f8f20b43e347a790621f8a3cdc8310f3510063d38400877b1e9c1de47eb8f4e20623f4c7a710111ee63d387b88e5f1fc43974799902e1e622a7c8290a9d1a4e41486928a9f1ff42a747e78ffe153a282c7ef0a091f963f685048fc71fa428247c78fd61412255c7e509551eee3f384aa8e531f8c25544018f8e10021dec7bb0779000e39480029e7b166c0cec17903393cee078815c875714cc1d54f0789e23c1a017c181005d04fe0bd813e831f06040c74a6d830629b25bbc59316ed39c60c28e708c83060c320419182fe06421d7c399075d0ed61cc83b48d2b11fc34a40c9890203220d4c181035106ae0c081aa8a8b14d42a245438a6a150a2a0c5350a81069e0c081a6834b06040d241a38302068a24cc47b0931125623d8494880b0e7420243b187320ec21d9c399076510e629b84388a8f14d42a343c987360f22102c183040910ee29b843a886f14dc21b443d8a6e10f221fc537087d09de0c2827684eb061413a4e2b830a38aa79cc0f51071057e29c815e82b714e40ad415d8a720572768c3631da11c8e0c087229e6f1b543698edd0d6a3a920b0c53902c13cd61e084c69e670514798c501083d3cbe26b810f1d2e0622743c0e71d0d3cb627685dd0da13cae2ad85e69e5303ac15a43ab88f61aa41d54f278a6e0efc2634f2585320a846ab43e187c2131a791c2db01d62e5a3dbc335063515b62b687b69e4316d478fc6970da53c762c485e89e3703d40904f198fae0f52410c8210d953c5e73781069e2b05946024f1381ce051a788c52b019e39ca787c6e30dc215aa3e0c8250f81122623c80cf1ce6394c2444f0d80c20bac7844f0b8ad61d8c35a86d09dc3187c7704efd9ce63bf41c047518f621d42784c52b019e041c7348e728e9720b43a58ece9df714c477d4ee18c3615aa5ccc5311d6d0b5e16b8ee08f3b2e643ce475b825e1d6c3ee4f078d721b62782c6df069a3ab23dec1110f793c0e23c84889e030334295869b172d3bfe066852b1ccd3bf639687aa9df714d40b585429df30eec1ec4ef782221cda399c4e30e651dee295877a9deb13c436a4ef38db21694263472580061fc43924ef18b0615aa777c0e70215125e23d8533092d3bb602d810e8fbb0d6471647cb8ff21f7239dc7b10e75044641887ca820f044424f81069dd70d5c76a4ee98a623ae629a81651d713b9e28184f702813b963a087ac8e6711ec3994ee388f2133c069869b0a56122a770c24d067e0e0240dc81d10353b7e25a84c50da93b7635b85cb0da1395672a853c8927131c36885dd07910eae1d584929db705cc6024ed9819a2e5a399c6a50e653abe2688eae9daf10446c74c099af607546044ed5832a0ad23bfc81d0efd3b4e734810a9da314e407e813702c13b3e0978327019a0502766c0d5003d3b2e350856a858b034c295869b0ef50b0e16184c505893b260738b969d8f03d4272811e9d8b1434287831a980b14e46024ec38a6a3ae2760c42f014520862e488209d7f04c415882ff0f1f1e3c75ec82d0f393aee23c83a1090d1e36418878c9d7313ac2a147e190621f84255449789ca125a75bc53508d6139c2a04eb5850633723d7c7b10f5d3ace41b87d1903a1f42758c05d021d3abe067810a8e3f14d438f4e378d620b5471b4ead84d20492755c29902113aa62d385e89d4f1ae436a4ea58baa3a842b54e8d865e3a32751c05d02113a8630d86e30de938ee29c8e3a9d3f134c22f853c9c770d7c71d477988f61de23aec7b10eb93a766818d17052e337a74dc51d0df13a663ab82b10f2320943c84e978fee1d0641287409d271adc35a856a9d230ffc04b8e8f8776107a746c6e50df1))) (q (q (ReplayFast.packedGroup 6 0x437e0c28183063d4376025806ea1b7411c2e04bb186e22ec286cc5a70349435e3888aba9e2704c478950d58a261be2869c9dd069a27b2868ca130e12285a867c9fd0e1228025cdc097173502962bc80a4a19b17d40fe50cb8a7242f41ad835114a1432651290c78e1228a2862c5ad0349430e02881a2a17b0d1485e4af78a6e14e4521809715ed430604b8ad8a17f17cc30a50bd8a720cf41a38a3ca17700cc03950b98096069a85bc04b034542d602590b38b4e069a858c5130a0e40ca540c62b0c522a02857c70913710c6618c8704976342bc5d84b5389a62d4a523c34706860cf452350af8a6a42b629c8170a157068416450a98e2226e2853c539159a0d4c51f50a58a720daa84dc0432135428e2d681a6833b010c0ce50a18c8a18fa84fc049014d427653d83531455426e2ce819aa133181c2d68642a12f020432050958fe63f562658fd497971c4451a4bc78fd21dca5dbc5ad031d0abe1578bcb1786071c5db4bbb89e21b625dac291052a35ba157c2af178e072c5da42af838607445dd42ad855e12a4156407589da13c403a5093804e38a2015c02b1c5115361f38e788a9315242a686149973424c65c829b1a89424e1428283194942461699014a11f242c484801ea11b1a3c13b508b852a09fc69c40c5818a0ae413b508988ee10da843c4e30a661a9473e50858c6e0f1421b4d21818201fc00f4d1f8936129c29e8753028d0ece01b858707d60eca67bcd2119ee197c68f5083832a0d5c6c14c07a106357469781bd180d420e84181b10392304a841cc2f03663612840c53305ed41fe2c68591074941f650585b9136116de4dd85b713610f361e68b72a0f726ec55c8ab71562116c0698e54a0f314cc3555077836a06ec69e42158ce2085283ac14f00fe0272489c11700dd113648d8901089a244a72ac4cb1ca905760b1815ca017132c8055073864e1ff2838c1690e3d41ae34d906aa0df3fd42f3506d815602e47ce8144a0d73b8c06987df0f160a92834c9f304d2278a833cd0504fa338281cc4d72071419600b80e0a0c7418c8328d550532328a832c297052a3312831cde319720a846a242c5899e0b12410c69b10413e7e2d68f9ea0c3418438488d8a0c31c2446190151101417e22d846313114176299861f0d521bd282dc42109eb13d429e47298d1210bc34142b3807200f424a417d82f205f415944fb8eb21f443ab809707761ca427d841ea0b31374085505789be14bc827ce7d209e39fa82ace3d0df5414e09b816ca0a339fc73e80c3209f00ec06c504d8a1a143c18e504b86ae107631883bb07fe107438250499e1e1bea7bccf791d5d411e3f48768a08b0d7c09b831a898712d426183f88aff15fc0cd45618ac21aaa821c2850561410609980f702b940fe35982b0a07b132c293875516fa17243f98f03081e14f281dc22f0e091ee604687b8a07303342938ed39da63b3a81bc42f08e540d61ff8420a067188c37d4e379c6e3fbc7c35031827209da622cc450e7940be07580e713293d661dd8f5889571f0c2554821899e20842454ed98a5603ac76c502d82523c4a815c623074938de0768e36a053101428f4fef8ebe1e527b9cfef029938de1a58e3680f303b403c8e2c8f130eec7b942a389161e2415150278c46088a812c70915a12afe7fa85e50ab61aaa51dd02514760d6c1a88a46947728ec1a98abea04b0d5c1a6835914793b262918ec89d0f0d4c7434e8381ce3a0a4b3c70712cd3dce02e8f72a04714a424543ed87da0f7c26350218b4a168c2634bed8a46122a22bc45717d9407e2c986aa9feb16147fa501d81d638da80dc0eb021540661d08f02a02f11a42a247cb840615aa3c4c7cb0f114056075878f84d20d343598f050f1e0ac27fbc32f1fed3f960668fe4a0271b742e687052023189c341500f81ce3dd43ab86c50e823aba806c1410e9e1e82805c7531fa9402617780e380b6041a06ec0e300120372803c4ed0bba0fca802c5a70355400e2748ea6a003039c09484d1019e14ac730848b0faa2df405481449fff1e9c3a44f47899a3d1a7fec1471026122a3dcc08f01160e9c3dc80029ff7020400f4ff988c614f27fbc35d07153fd62c183a49fe7094c05e4ff18bc611da7f7cf6108453fb606882d3172d3fae0848c11021e09fc17f4fe980b2064c0f94fe781a23f96169810a9ddb0bbc7764fe385623f863c6873c9fbf00dc17b4fdd873a147a7edc26307153f663f480029faf017c05e4fcd86b63f327eac5230a793f4e5be87f31d3d3f4634b8e8c9f9f0d547e6c09502953f2e1a781489f93039c06882d302162e5c39e84f916fa1f722edc6270b65174e2e985db0ad53f1e5be8f749f8b162c2fd856a9f07025c7c184209f87178c36c4fc1812e05127bac1311ee93efe2c683b29f7b1ac416a86ca9f7704a43ee4fb98252051a1e4c3c9098d3e267c481449f6f2df40a44fb58b220eba7d9c0f502453ec61df84369f5f04a40a04fad80ca03cc17a4fab87fe1e9a7d4c4f11f463e9e262811e9f4b025c0a44e3f877638fa7d1c4f11f43177c36c4f9f80a206aa742c54f1d093e763a9853c9f3709c434a4f998bb215aa7cbc0f102e13e5622d853c9f2713bc6128f91898a048a7c7c0f10245395672a848a9f1b39547814f8b8fea14f27c4c4a7083d3e1e1a58f85826238b27c1c50102893e061df84729eff) (ReplayFast.packedGroup 6 0x1df288dc5dd1e0d13e60a58149093e13e27c1c11116fa3e0a7ebc2551fad3b263ac8ec90fa2126c211481789da205a5f6c4cb17d942f609c911aa0c3132c8c04f9b8d763e6a7e7c4cd1f9d0476277811c9cab42f472a460b8c1644ea249cedd0925412e174906089f7113c27d441d888610727e4c6b320950f6e26683da905313444144e6189a23f2239ac4d11cc105ee0bd87349e5f0b9479744f586a604c404b845109e93e962e786d089eb3e9468f84f4a353134c8d444a5894a1c128d4c45f012e46a28d7c4e3235d46c62f183f8a35f1a94753482d896220b257cc097012a2be28d6c5ad07b942568d29094a2cb025c8b28420a357078413251a9877613d28d3c5d50dad46962288f309ae30b4c6b851a381a22ed28d0c6b70db1467e006856a954f0174553519d8b9e1b628cdc305059544de1389136a333177c0fa4eab9d56043a633c0b518cd465e240847f04ed209602c8824a32b1c345b547f185b61fc28c9c05b05b6043a8c8c01500320e6c04e8438a31f17543694f3182222df404b814b0292129c798434f869e2c1a8c6c24f01793f7623e8fdca317045c0f9518988be118c5ab518781ea458a8c2c5570ace1aaa88dc26f2235460e0338e58a303148c243517f8bc20fca8bec7b510053e0e04b8f83094e108a8bdc0951fe5364e0988d92a2f3017c1ec505b80ba02f227ac75916fa1f443f984f5083d3e562928f9489f313e429e4fcb87fe3e2604b8f889d931d645be87d10fe6416a6c9c0951f9535c60688ec89887310c6b881b31b253e461e284c6896712cc7c851778c5227e2780c0cf091539fe07382e91e011386005801b01b1126673f849909c239e28bac709153d45ce01c80e08fd70e844864215807608523b9c7eb0ee53c9624a8f251cfd20563f68814a2e303b41a0814a875b13bc06b83aca2df1a847cd516d8372426a8b5c18503060c5a8b4c0391f01459e1dd844307ad3b5607683551da945963e9875d028939260738e490289458e1b582c6a2c304c47d2515f80a202721d6c3ad103a0acc01f4e3f888638fa7dbcfb70f513a6612a89a896770ffc74c4a91952216e459d515d8d7a3cd28abc09707fe455a8adc81d024116362c683aea2b311a472646fd89ce1bf28abc14b1ec23a62202c60b080945562098e0c9d33112420f4e9188b23a423bcc4df0ef10efe27383bf08ca0fd23b8c73701791c961ff8097089244740a284a10f8e1d5237ec4650a8118b639287708c3f1aa430f86fc80f3039c03c8e2d050a3a62223c447013618b28a9cdfd0536358265cccb91aae37641448cc6a2a3152c0d446bf8aba159c35f907c8bcb155c2ae85e4805f07b401781f4a22715741cd8563073a444a8a7c0490139453616582c30d761e924a6c05f1299452e12e8390a2930f9c1f28e7503e90ec61d883af1cf200dc2c381f4a28f00e40c8514581861e928a1c6bd0d7638f28a0c1a3034a01542a5513f89be1de479283b4a27b069c02a82c6a277021c10243c387861c7289cc17f0306086289bc18504de3a2a89ac3ed08ed44ce201851ea26336cc1428da89d4b0f94752504d84164132897c4290a3d44b62c78190a25709841c84069878601a41fc5129812e107a893c04900dd03e616182cb01f21e92892c253159112be257851ea247080418e4f818b260642463c8c703e93dfe130838a918f3dfc03848c5918a231c00f43f787f23e041fb443b887610fc1df8476a2430d6c4ae45618aa61582316c62d2069447e0028007013944761ff8097028a3d8420f507d873611f426345b7a0fa16f42db511b81de03227d3c4b31f4d432e0c281810591429e3d282c8a03311e429487c69fcb21ec43e801e911f219c432801e8faf1f5c1ea488d911a223c00f411d81e6019c08e4f1981a23c627e7c52920313ebe0758fe49ddb13747764457899a115a7c9c06d1f253c662668f18902f160c40b4e55a196429a489c03312252ed62918e5488030a645da43bd81da3f3a1cbc5271f5d0e561cb840085fb0e541de42158b220bf20bbc5a104290576078815c806305dc0184e6b830a39aa7c6c4cb0a463e3288bc0f1222d0ed626f83b4a0e313ac83851198a623d2a1d5c4e10755445e0b18e3a8e3b11ec38e4ff380ba3fca458c34b069e22c2711c4df0a5e39f2710ce211b9619347115115a0c6333413e8caaa22718ec21f51118a3a1bea887c399073613bc1fc510d8986395a885c2630bbe07ca797c05b1e5d3f1e7e387d4a213098c1c8430f861e147a883c4cd0ff938ce2778399073617847194ffd8a563ff2882c6e50a3d3e961a98fa491fb11048039105088a115447e5105920e112c47d50e78e22439a803c3990736401a87cc70d21f1440e278847d07361ae407a84c6a20303c462450ff864e04bc0a04e519062394476750fd81a2033443e500ba016051a7fec0d302523ff237bc3290ded43ee1cc9086a1f343d42b550f7a0a6147a87acde7110143ce2768fc29bcf023c48646f781a614ac37b4de184260e926afcde11bce357c1418dfa9bcf09f413d8d6c9bc3354c6f0828f1bcd43c612e8190a1df23a41d088ec9047119c41143b58a5e125217ec49107690bee17e850305f53e662e88f988ff313443fc50ed8b42180c2b550eb8b1a0bda874cb5d08b22d52873c70911f143968718b030e0e2c02871c7090e1a2c12870c5130df5)) (q (ReplayFast.packedGroup 6 0x14f292dcfe11d61496626d83bb09e53bee2748efaa4af03b48ab525586fa1bd2225c44b1fa90f3620783cca4a72b743888b0087a7197436383d303aa171a5e3c59b037e011411b8bc6804b04140128062a4a3139473e4ea99f4e2eea308c1e11d5115b62b68610a49f166c5e3517da2fa171a3dbc68f0f6d493602d8255020e3b967728380906720cc3aa835b1f9a48bc31584a90a061c127aec4ed1eb93f0e27686b91f85492e39186d2a48349047e75249866640ca897c0ed0d660d6489752478776113c2115245819e3c0a921c5330e661a9484386f500763efa920c7d5022238fa71dc52b1e0112d60b38e3b096a48f291fc3310df148f60b3871ea46b388c3bc803b0a5e137c91a8540a47718c43824fff8a5611e40978f110dbe3ffa91cc5330a3d48de27585310a821a94843873301ae48d675286d2a4672df47dc4fcb88923f2a918c6b70d6a38f2917c095245b0d6c0a44b21862e0c7409c908c93c32c844f04f9d9b26116c7ce4b21811e2c82915c0d11d0548a62c386d09e4f13b4793522781de3122912c3510c621b7c382522389da0fea910c42f0c7d46f61a8835b14590b0e0c28181058515ce2b991bc800316742fc8239000134b66d28d8d046e31f2621d2211a5a07046215221830e07346214bc783362f1c2e0521f8c46480272bc06d1cad0926127824880c30bac06780611eb537be13e8deea37311fc3d25153809642ea897c4fb02993fae12b8b5e9e7f020c050404d81e60132560cacd147e0d2c5604dd982ae44ba2f3c5310a8113f61dd84db08f2033c295873502121a5c39e87430fc21f0c3568f3f1df113ce0758faf019a0ca439e873f0fc21cb427e84f302810c262f485e70d720c222dcc4e30a66168a141c335070e0e0c2dc8dd915a20d7c1ae8a4115921acc076825d150627347dd87570f220b441588d0305060a1466e916919253ce67dd857117bd376612e8a831bb22b241b08a4122a62c0c1c38f3912b6039c36f81310b720cd402d8f130eaa1d5c3528ebd0e822bec2688fea9bb30bcc8a98b030b720e0c153869f04ea09a412e8a8305a2376419389cca2a71c1c1308b00a24706f45fb4de1839206f46944ae79b1606c46b34581a37216048a945b987060e1c2dc83831bc20e0c6f18ae7050e0a4c6a2c29d1a8937f61438de28b7316e44bf4ae787062b9c618cc3105020a5c6a34c319aae0a2c6ec4ae787062b9c66b8de30b7316e490e4ae7880216046fe45b995ce2c0c2ad8555070e09741308a831602179c2dc82e71a112b9e34786910daa13b477a895b0da6156c2aa912315ce079c13085e895cf1a44347856515f63bd44ad80d10daa13b457383832372030c06f803300ba30c4600829d185148760618e2b06ba1e92891c2e504ba2a0a09dc01f0276448a1edc45907420f6a7b9c3bb089e025c7b94bdf8a562f7a2a3c1650a8d486e2788fc2a433055405152178af600aa90ac22f0c653d661dd84dd1eb21eec36484851d61484e35c82c6a4230b4476a51d9a3b2057a907c1670f2d48360708120a41718d4237520986663dfa903c0111ce1481602b81a68b471be436986d50b463c3a901c0eb05ba042a900c6e506621bea769c0cd05c23b4a8ffc52f103a44fa8fec5830da50d9632d8364954f169c0c7497f92fe325468b82991a0525fe4bf8c930526327a4bfc291053e342a4a6c94d00b62a9a4a6c94d12fd47ee1f283ae8a8f13ac2a34b6996d21c1c8f74f4381ea13bc8ae4de99e860db26b7c6570cda198c7124cc59ade37a48fd829d050633126b7d1fd23fe35bc1468d46a3ff0a1414f8d54a3fb328c6538287195547ee6f48cbb0516335a6f4c2a105360a246f451f9801e001c03751f79b8235940d78d888003066c00081fc9ccf0d1c733501b85b2406a758c4db1d6139762928e5ca3eb04cc0ad4ec382d23b0a7adcf5b1f9d47ce8f883f708ed47c627684e908ed2e36008801701412da65b4870f0e222e328f7c70b0e122d9a5b4d19516d10476002801101c204728f6c0c1027947ae383891aa3d30ccc8a551e78a4614942938a10a3cb05fc0c081eca3c7020410251e1a3be2af43868abaa3bf1c243838ab8a3bb07d40f791db809606aa8ecc4f11a43048c08f8049006634828ebc03523ab16240c851d3890211ec07051d18d1e09d28e7ceb30845417609880ed06960532765c53320ba3b2c37a51cd8ade166c1e9865d0b85467e05a8bf6a01f001c05043d9893e129c1ec4fc789a214ac8078fc71e01378e8cf8d551bd20a3c6f1519fa33e35bc13e8dfca33f09ec1418d609e730d7479c4d7d82fe467c878459185a206541348d7c85ef00dc2c886a505ed09260ca8248a31f1adc35a856b0ec6463a2fec6010bfa0c728e5c03521e1472669d8d5d0376349a652cca5051a35828e3c54b07910ad635982b4a38b03347335129894e44a27d5c5251f55470e06080d89fe711847f9505b88be416a8e0c45b1f3a0ef2212c14b0292129c25485010a0610947598704a37f469476484f98fe613e28dec3d1074d07e603e81f8a3770c343205189a3122d542308b66a373331c666829d194946de29986a51d193ce627880f51e7230fc35c8f071d4e12340f590b5059141ce0979072a36b033c741513d8586156c35d913ca3671c345b24b138e1a2c4a45cc8b9230303d435c90caa2770b3c1c04395872a) (ReplayFast.packedGroup 6 0x24341ff852d1e0a0b3c3d0878f09461f92452c845011e213a44ac1650f2d1fae4498573811e216a1bdd0871129042e43c837b207214e408580e5093e03ac47e871111862b8c48384ed122a240429587eb0911042e0858f4f021621e41bd90391eb2135c2938ed288970e6484389168217159c2b485570ac6157443c837b207243e4268810b15c613b447e8325025e1fe478880cf0a5615cc34b874d0e5a122417587410fea1b4c08488a50bbe246c2258902914b22a445283cf1fa923f638888808217134424185670ad2155c2b1855d10f20dec81c90f9001a007400c80151cde438c440888f05b223f47ea87f70e8243f408550e3864a04bc3fc85730d2e0b641758f71114140e608184e915c639b481c90e322221c3c737c8851cde2782888c70f122d438e2748ae301d61c3c4f05039820639b42748ae3201e409481e80eb05b240e281ec08f117d40e6006801d003200542b9808f211d4096006801d003200544478fe510ee21cc07582d909a23ac402e83a10e861f0c8b3500f88d6401a222c44524b90dee08183710e220dec77d889886f7040c1b88efb0e2222041bd8f589eef0e6447d908707fe406447f4f598732421c48a4f4f8732003400e8019002a421c7f24ec580ba1322737c2d90ae539b61cc800d003a03641da4d61825239bc7774afd8d722bf25d7c6e5175d241e27186b920f921e643c808f120d2ebe29c81371fb92bfe831911504fe0a246b04afd8a6a13a483e4af5a1f6003491a4aeb83d2475a572d03d1f752b8e35c853901fa41f2570c5190a26131a565c5070a124082563c18f05952b162f9857b0c2639b48494ac38a1e44424aac6e512a927162938e5092bf195432b86491b99255676286fa89670e2c1c884ab82aa453a141c35f06c212ac141816702c6255425989578e1a2782259c4b30e1a2572259d0390e1a273a141c957095612cc141895b8e122c02259c95b12ae12ac25990e3160512ce84386a50aca1b4c92a83b30965256e255835f06c20a0c4f08ad315fa49944e742838e1a0a0c4abc4ab12ae2566578808f139d255e3cb870715e6023c4e844ab86be12ac567410d899a04347e74925938a271c1d089ca8f7b0384002900e8957211c83884aa89930eec1d083ff22ce1ef420f44ab908e059c7a28f7d06c21e5c91e8531202e13242a28441095624940478956895725644e889bf138a271c4e586af139203ac02e83a108f20eec255916692b325645638aff0d5e2b9457a80eb05ba01745d78f5892b304bc4ac8ae915862b8c5708f770dbe0ffc80c873e92b301740478af30d862baa423c35f06c244ac0b1884712ab256c5684847a256058c1af8361159e211c4af91b5204a2b2a423c38502c60d845628955108e24947a78958958b0d8494689bf011e2b12946c4d7070a03ac84888610d663d3c4e5928d1fcd2b3e56789c092b7256c564495f8e12257a946c33525171cf4944c78d188d44ae199912a9e9f43ec7a7528788ce0bda567c08f159d2566932895885070a0c942c33307214a0e2ef86829e9f138c7a750398e1a4244569502581d614ec169903920494a060668c92a04b409456a5235803a0382565c709159546d638489d092b7256c84889cca23b300c0dc8d28a00b07b480281f4a0cf177c3444e3f906e1f4471f4819903220740374f3380ba3cca7d0c1b11b713dbe26690729c871ae47214f018d723e82623c0eb04d2311a721c4e91f4136768338cfc89b3017426c80e71ede1b246ce46c3819e14ac26c8e431df21b243618107103e3c02721c7bf0f8a17242428e429fe71a9491a4f3385c23d6a250c52d02520ffc224911d1f82459425087550e021f1a751c4692231399e26d8ea286f714ac06783471cce0dec8da4d9d812e113c1dd80e71e663ac20a6c0e7012a3fcc0a64c759b3a36e411282291b0a3e7c63a44fb89f645c28e3c18102fe07ba27dc0ed09f50dce1b991c68faf13341d0844307761f5a93fc2d91db146a609487f89d4b00ec752500d864e04bc8068f048ae304a41cb8571028d0fee265907285ef13c461285dd09821b4c1f982f707f53f161f884768f3b1acc36f8f050f3a1c1272cc0f505920d742464ced8d1e38aa286c50d0c19336667681cb19b113e604b91a9234a13e271ac6b70b961b62343c6b70d6a1a1a36dc4c51c6a01b436d8e588d0f1a247e286868fe303ac3f8527d8f1a38e293dc17319254956299847b210e1a9439986d30aca0e642c3803b09c212fc35b86b5238615ac78792549d6b33e475a8d02a4f3156c35e92778f4a0b1a7b2c0331ec93fce7208ff2a4eb0cbc1ae838c9e6f14cc27186a51e6d49ce1708c92a38314948e0527185b203ac2b9cf111cd23aba014c0290ae53b967728eb0a4df36140e38d76a4db3784606526b828a1fcc24f853ca4d335e463182371b2935fe0ca8d7e9eb703447ad51b5825213448da519389ae3eba7f7c0eb23253d3e84386a50a6641fc7a74ed59daa3fbc1de475f8ebe3e1a6bfc269069235fa933c019003a04f47ee4fb188ce3ec2932cf05025e0c9c3d0874f17bd498e02f83da9043034c41043db8a520f6a930c05b1e2d208629588209f6f3edc1c0410d903e043292fc05b0262392227ec05d09f93afe35980ed06820c8c36f82691d7d3a0e0948e8285f72f7c3a4872d0f1a1e6c3d582ad05f608941c0525d8a4a)))) (q (q (ReplayFast.packedGroup 6 0x23c43547a5813618c41ad91be8e4b18a42288703212a112a35fc0970f4917962ef8f1e8ae70cd47dc4571813648b228ec0cf2035125678a86be888b18c41ab8c82872f149c0948451012e3b247c1926a84c7209444440df8ac6159c2b4855d0aae037c1318397123e43e443c80df04c60e5c48f888d088a227c31485630aba18e491e816709ce24147a289190732346c1d08910888b037c1318397123e158c2b385690aba155c87c888d01be098c1cb891f10f241c442b810b1ee90e5e131888d01be21e428e839710ae1b7c7ba875916fa1f443f98445123a39b45cc888b1221111626b844512210e5e838891d11120d4c36f845102620e5c48c84791faa1fcc7d58910872f149c1cc853309ca125419380cb072e15c4396849f1f151476446826301be21e444f85390dbe179483880f1123a11442b988c90d7e13bc482851d108e3f24488451d82ba143c28e45e584c6037c44688570bca1b0c464451d8a3a4922361c3612411179606f826321222222131c70904c6223406f88790e4a41c43838855110a0e64006801d1cda14c406d89171f8e22740b385450a8611042f28903019e326464d83d10d851c968f5826384c61c24486870904c6023c440457386c222c2131c88d20e2098a252cc411185098e4528263094a223443c87250ae6224e006801500e20e6400e80191e8a023c4398fe5074201745fc472590ee224c47d816700ba113c7a286c31215129629a82f310f2050c73689150dba129447f8725011e21f247fc8771f8e242a445c7251d2223fa252c4a5109d1e9604c888a84c70e64006839b002a139c131846b0f49240604b8fb691f30e64006801d0a66036424a48c381e21afa446c74b01be214e429870b1111214e3858825811e24423f2c74b0e16439c48e47a580de0fd23bdc4dd05de497a27ac6af0839114e38388f88847023c474426387320e6c273846b22fd06a602e81a909da23920d4c3990736016402e91b111c904f604c918c8217025c36f84530279037e00e82f30ace1e9421181a9001a155c08588531eb2120c26880d101be22040979091064e1dec46186970d721d1476f86d31c620642085c87908a206a41cc9087021621442918845025e034c1938262821721e422884230216225427a8e5110dd13d62288399210e1f9400e82f30ace1e9422881890fe620bc26b84f5001a007400c80151ca243f48d1885b104a039425480eb244a223c1419212904b1a5c0c487f70e82135c1cc8f2f1cce3aac42f882510e51f96006801d003200547288fe48e8b2bfc831828105163292131c7451fa906a613181a902c62bd4880437ba10e03820d4c1a9084621e41bd80ed069a1f94446888108a2402c7a7488d911a0dea450c6230d0522367c387551d7a3c121bdc85b24ca0dea3b8d0f911091ba62b185670ad215742ab90f9113913e66f1844d1a8a30c2226cde3052630c2131c10b035221bc1cc908724ca23b20d4c4f10846042c43c8019002a06a445d910315c6224404f8171173506a6278842305e621e42b180190aba00540d486e904c6440c35c8ae31f46027c10286430ee211d427c845108991dc603685e3221d13e65ea8b9f177e18a411f8af684c7158c2b385690aba155c4618bfb10f2114419a800d0ac6007400c855d002a177c7198263117a13e444681632212477432182170d051ba60d4842305e621e4006801d0032005437488c308a21dc471988b1117a22341a984f88ee3108c1798e6f0dd3159c00e890083530bcc2b3801d0dd222c4480855d002a22840d487709163006400a816301e202840af47718846230c43c800d003a006400a809f111a22c404b845118e6316c8d281bd036e1dc2374cafd1cb2003400e8019002a1ba272cc4f1001a157400a80f50d7230b47538073034e39640904afd88460bcc57e4e6f8ac6159c2b4855d0aae2fea57ec5630ace15a42ae855715fa2fee87c89e095fb159c00e855d002a03d435c81a7214d240607a86b924ed22a614a8cf886f70e641bd4895912a22042958f58912b149c2918f4e8fcb04c4097885a8847042c43c84230fca22a444a8890915314d488188bb05e60e640a18131012e41743ae90870a6221bc93388ed0dba11e4295850507fe23a23f2d0710847108c085874b0fca1e5c2b9c1670ae5212635987048fcb108c085874b09d248f4449474b91d2023c437442390f2108c2988399210e04c40a1853505e6499c36e84a50e4a3d3c29684a28e4b04c429484a2894b0ffc09888a910a1128e073872488470e64843813110f2003400e8019002a213c84780e71f8221dc3aa852b0e9504f63ae883b0eb21f443148353094a108a085c3990216128c3f581310fca04f44808849210e2bf442880e517f60c8c3aa872d17be2112480c13d0fca14d4006801d0032005488186e9a07a223a09ec87909461fac3f282a702620dc41798399001a007400c80151202421c1b4813d012e243c807908f11f61334897413d8a6a0bcc29880150032027c00e813d067621e423e855d0c8a1ba404b862919052406480870f1c5f023c44249018a6a04c41798e2f12021b7448ac53124cd240680781310eaa1d647bb87d11d211f9625187eb0e2221e43f28f590dbe0ffc09888a9a0321d548b047e58e2224323c7d0f91235128e388810b10f2229444a86df0a72440c4618881025e) (q (ReplayFast.packedGroup 6 0x27ea46fc2e901a21a6c666475b91be3a9a2c3c5870b0a39f21a5c34b0eb5241614a8d489207002403948ff8a4e3a7a47dc15518e1237e2c286d891ab2a341348a94919323246c648d380724752468c237047e36423afc2ff0ebe1e82466cc1d03823712464c1cd1a51120624091b8918b13c475344bb82aa05c2163c4b909760b1a461c58723f5193632685f30826185223fc18308fe11f43008ef0917b003c32047218e42433245bc1db217122d623d848122e522ce117916c916300dc87544af83be42d2256c4ad095d18ce3b98632915339e48b48e7c8a7f0a5c6f744318aa2154c31d442d88be118c5b94307802a006404e407f82aa0e1c1b586e5085a05541c3843100fe05ac90c817108d209941b682c106d612e429f84290a6e147c83a830700ca07c410986fa885b05541c3836d02aa0e1c03f816b243210c40b8846904ca13ac29f842d1d8214dc07a8f69219641f4263836b08fe38f490047ff899647023a9c4cd1d7516063a98d928a8311742318b70886305541c38540880314dc25b84310a3d01fe1c3815500fe19fc2a041138b02044c2008ca7052e335a188c3111862378a2a0c26302e101fe03f8331116113e6008801701390c466fe84f883ff18ec1ee81fe861f161435541138b0210041478293195501fe1c3826503d648640aa816b02e213ac03f81210976013c83a809d010622a203fc38702aa447c90c811300fe020c8e988a882270e1c0aa816b022622c40b884eb243202740298011223e14dc07091d307d214bc81083110a8214dc2148465061e1ffa458c38702aa0daa454c1710a6e14c428f86e506d50c4635c836c861f0c44187472583be1c92452c25104b22c02450c3af1f6a48a2431c863011e22d244fcea30135224e33b9036911b291c560488b89ba480a255c08109551f5e29487d6813f136c04f479d869a1e7243cc2cf1d7d21ae268924490af137c8ff485189a238ea412c531202d1b9e1ce88248d771b9c35d4405a226026a043c0870809124e04d849280f30b4c03c484b85863a2a3dcc3930f710ec68a483b0908f14a47a3417b8bea05ea412d19101351aee35d916e8fd714c4819461f8a66187a3f0ceb3248d1e3e0f190b88f131adc2d38bba86ef1b9c7cd423186ee08c2392c04b21451c061b3828306dd0c2e114807d2199031e18580c71ce11ba66ae81c11a4d1afe35f86e9181207440e78c128dd31afc6058d7703a6361235fc6bf0dd206e40dd8c2e8dd31afc60d81c11b711afe0db81bf037a30822b6c6bf0ada47240db81bf1a7d1afe35f926f0386072c6bd46bf9a4e348c0e88d2e8adb06bc0da8fa08a8b417c4c7845d130d12962bd9092875315e42b683a8894733dc251864d0ca63472251ccf50c8e33ca250d1df1579125614488a8888b03f48a643f98f06096a0ccc25b1d2a06621cbc5551e55037e27881631f1d027e22787888137026c06f809f0e12220204fc09f013621e41cb80df1bcd0e5e26a852708a214f43f983970e06469206fc825014e037a131c5310a8a179c275816a81bf111406f809b0e0e23d206fc09b0e12209419786e5013e037c48d853120e21be47368855110a1a5c800891681bf1c1c04d409f81be1fac04f826307f2236422288cd02ce14c42a1884b1126234a222c70b01350fe604f90f50dd21faa131c7eb0a72026c36080f104c60fe4275849487f31fac1319117013e026c38588f084c71fac04f80df11b2037c04d82630e162332131c53909d6059436084a50a1e3b0a04fc70901370fe43f5809f0a62026c250809f04c613a42a084410d7e23b4251853507f221e404b84451df6049c88188bb01da1c0447446bfa1f6098a250c09f10f23b0c73686bf10a2039c43e84a112151afe131809f09d215042208ec310f21afc42284d1012e21dc3928629110a403c76288728e4b21e41ff80e7013e128c8b2812708891c061ff81450eaa1d6480c87d10e0240d235fc09f1d86128c047884f1fa24002251c09b013e14d41fc80df10f22334435812920e2212c73688d50a5614c493386dd0946234a04dc263013e026c1fc8535220618e61b88efa888b14d41ce847d0a62441204dc263013e21e4006801d0032005404d84450e1e2312222c8bf201e22f41a380971d221f4c3ae8867029304a40a440a78a62487a04dc2630136218c1cc90870dee22da04dc87901360dc400a855d00320fe405388790ac6190c1b6844486330d6435983191f75027e04f90f487f3027c87a83f904c6037c43c86bf0e4a05944528e6d09d22b8c3c7863911091e3e2748ae3207a1e3c37488de8f1f39b4807885701d60b64359847909a23abc39e87e107761ba446847258e1e0fe2374c531175d1afe3cb82628c73403c81243f984c60fe4274923d0e950fe604f80df11b223c41af832d1efe027c2b185670ad215742ab878e813f098c4238639002a006404f853b10f20e641cd86e908de13b42ee83f900b21afc3f58399210e11443928f4f10af023c48547259faa1fcc3fd8f830e76189c05e824b11411ba61cc8451200e1fac04b8c850732421c3d288b7116a0e8445946398a7611cc00a8019013e21e42b1855d0c721c9404b86e88e4b114429d85630ace15a42ae8557190e43e4392889c908f159c00e8019002a209409b884706be1b94197831b01423b4413b48478e221d2a412c0df11a6) (ReplayFast.packedGroup 6 0xb45c0809f02ba28440a28a6f06be445c602898501ba2c740668c9706ae2bb20a2c02d170228444808129005a2e040ae8145130a2bb49178b7d0fe623fc5b7832f24ea3e4c2aa838c828b00b45c0815d09ae039c0a2919324ea2c720aec15d06332d6c016849882bb05741ae82f7805a2e043869209170505760168b81163a1acc576835714221c445ad82f714de04dc1af815d130a03ac37283330636099c1698fe323250bde0168b8114221c245c28fbb16fa1fcc0a1816d11fe2dbc3868b8305ee110423387a516f5027e3888b5a805b22a44c2802d14de0c645c18b9916de0dcc5c2911908d228445bd80cd013d12de22784d886e722a44c2802d14de0c645c18b9916de2844073837307531d5c3a082e91d610dce094922f15d90c660168a6f1152261418c8b6f14220dcc5764319915226140168a6f07522d6c07385311216242427386fd0bce28445bd844102523f04314810b22ca1c1c5a084ff170a379c74683190d3e2c748a1919d1c7900b64a68b8509d248f45ad84b7129a2e14274923d16b600b458e86b3115226145089119173211a45b7925916f525364a6870b16b525363838b8317322dbc357853102ce12d47759017168211045bd83bb15da48943188099239d22a6774907114de22a45ad49018e1a2e0a454c3a909331c445c043a98e1e2e0c3858b85142204a41a3802d163a03b488c8b9908d22dbc5bd8f730c622bb2016c4991dd226143858b850d7213a488c8a1101ba03343878b831732390c23488a1155a01dc4a68b7b04aa2f945f586770cfa00b45f98bf10c5e0ea224cca6f068e2844094870b170a44641948499096f1c3c5c144999c8611a45568b7b05be0954480437388c202548bd8e411e910b060da8c0a857f0afc1608372888b30142224401856622a47c0849880a7014c25b851f08023cfa662c035225924760c2817f1989243648e890d125539463b183a49c7f366c11b8c70928f38fc17082cf128d38fe54582d312910a266648d590512376a62bc2250452315a71dc70b21ad38ce04d85371fb92a8e8ba8aa29c63369c1198c5c863f1b9418f4e2987360e7421b809a9c17488c45883f29bfb3a4c36c4def8e122e126f3c32f1ef537963a08fae8ae7039c42887d507162df42b947538a521d4a6e8c36f071532ce34285a10d111a8629986e10d421be2409c98b170a285c53a8851102640b2658cdd1196232ca6e8d131196332c41488dd0996332d413d8cb09bc7146c8428f0e9ba309fc6d54dbd845a35d26d6c0dd09c236b2673c29919cd006e23d92388017002c00d80e09b7338fc3824dad9e1e3b2a6c2c4f11c6a1d8c8c78ef49af7004400280e09abb34bc8f64d499d261b52529c08f14a535160478b088f670d4c77f46718bf619c43d9472180f61c8490b4d438e1a28a254bc70d152d34fe2788d3b8d2e3a9a69ccd391a7632cc1448da89a770a5413e8cb09a7334ec8458ca09a5f001c83240d980660362693c0f52425348e2e587629a3b288c3848a1e9a371c344e64d1781a21152683cd07126934263868a1e9a0f1c3449b4cfb93a60d5c4e04ca98e122732482cca9120a32f2654c27d04fe32a222ac3a108aa3e3267cc8c50d2133ce38489a699d3393429784df08f614d440e80710dfa0f9c1da8ce59232470c8144cd999ca33646744ce599e634240d88ce499e706d40df8cdc999b340c5fb81d51a2128c602e8a3092ff2a24666835d070609742aac2870aaa341c4bf800921191556143921d19da15548a38cf2999b2a241c1825d05270a1c1498cf3091a33da149cccd050f0a1c67c8cfb1a360a3c1498cdb22d2340267cc27d050209ec13f8d1719be45a464a42879a0633e475a8285050e324c8b48d0a9a3733e467d82911921341e4bf8f8119ed33fe57586d299ef33d46818cdf052a325267accf519ba0a6c6494cf5851e0a446444cf39d3a33cc14e829319b933ce685828f19cd338e6718d0704fa33fa666cccd12fe39c40048f80999b00e48a28555032132ae6f98d6319560a5c14a8e0b091a333a655cdf31ac609f46f24a8986660e32222d04101fa057c2229279031d29ee8de909c94f32a2453c834d14f52a261a883571511329635987570f22311a642c0f32305051629381290e7a1d045be87f7028a02b429e4c318aee3a12610c16301e2476479d469184ea47443488ef48f7b2e343de488d911a0bd2523c121111b3e5c08d42c582520b121a7ca47111a0d3c1a4835514a10d3e1a78a489837306c6108db104fa350a610c297050234e260dcdbd1a760a2c6d44c139b5a36dc1408dd0981312e472d8e9297f73e643694bf99c4620ac3bc4bd58652034c5ef8e531f9d2efe26d87c10e823dac1eb4baf809210bc5814b9f8c8e42fa1d3c579005a0e9a581c081014117e62ba81cd1c5107f62fc823903f9206e5a8871116e11a5634f86948e2b2b6c5208afb15921bdc4e6466f903619ba389c71315b62c0438a8b0297370b849404adf8b12079c2f44159809e0562389c71315ba1c5c58247138e261c6456f4aff89da0fd257ec113228a0c4257bc4df209d2bd63a4849f24652b060028f628ef702543bd4abd819a0b9493045818b0223fa30bc12f0c2e364a460d181118123264648c0c923f067c165491d81a603344bb4919800e3d4a48bc0f506e60b3248ac4e30b0e1a9c368490d81a2))) (q (q (ReplayFast.packedGroup 6 0x8245f8817b17c50496046808f019e4464234844109d22e64295812516122c54097832500ba0b8478b412581d649c459a84fd167d011e2ee882280070234023871100060494135c6b9184a21ea0bec24b20210496001896d24ca2592030c3251df9000e38880cf0652000c34b88510ff21f7c09787af0f16121407482e1054a041c1c0818700b207140be40038006120c06e86230d721344067852b06e23cb47b8812500c23ffc244840702e63272030cb3900c22a520bec24b23322a52092cb4316e23c345574003865213442958003163e2c2c0978fff09122f541ff839f16322c942ee84ed1045000e93880031685011e023871106e23b6c3fd832901a6120c06e8124808f1c441b88edb011e09aa001c4d1019e14ac23c927f01d6147416c86b3068620a4508873d0e7e12143dd83930afa0e8c3c6882f0e5a0ac415a817d02823b9c34680470b3e04b4095870500061f9c31782fc84d72c7c46e8aee824b0cc466340e9868a0cf4568408d8e1e02340748125068a0ca413589e1118a1a5c3c3819a824b2c7452140e9811a18e45c1408d8e1e2e0c274852b09060dc477480dd01a61a74046834506520bec4f086b901fa0944074896f0dbe43fc3a4872d0f361eac092838104ce0b7c16486d912a207748d58d3881d30ca429582e107021eac3d6872d0b921d047888bdf10a221ac757810711b603a217dc34505f623744b7408d92ba2b4c268808d16b641ca34ec70f17063ba4069848301ba14c427485350dca2e9c4f0869d11ba0eda34ecb8512b903a6095869d01d21ee25d3c1370d7203f41b18ed100a6131c5d48375174d2e16372853124fe1a5c91f4b838e221c3c5c0c08f170d2dee5e091411aed23761708329019e0d14359851d01d61cf439f87410f1a20bc39687ad056a3b9c81d913a8c5b118c05e44f3811e2d0a135c6f70337023c539408da4ca0d0c359896f11b62374268851d05b203ac27983290e7a1cfc3a0878d0e5a1eb415882b517be2dbc135859f008e04b404682550c5a066a58ec34706522c725b7c34322752d6e34b8ea713c12c7637b8b1d0f0d2d06263854b24091ee602e87b888af16d422b4b1d9a7e278228ec4d10a3920a607582d910512bd60478a7495db0cc48154ac7811e2d1a17dc269025e0b3c19482fa955b023c5c44a6fa48e3bdc181487d82de21f2508c52b1d5e207c435498798c63a046ca49859586437a1e4c01101de0f224c0cd0306fe33c2485c225014921f624180dd0fdd21ee4b68981130e20ee0978bd48ff70b3c4b247ef819e49ca3d2c3290f0f04a45ef8af50ff91dde2668b188a0f09a43f782a30f0e127c24e927c89ab363432d8d8e89a7032c78d43b7811e26221bcc6f712c90c0e02e844f017907de04c924682b706bc6b340df876e240443e887b03ee2684078816306061ddc06f803306f228846c280e1002203040ad8b8d0c6a100c7d891e921750de648087fa83ef240443d887d076e00b48388a1f130a116c0fb832f0606361430d89cb1bce1e9428385090a1628641bc863513ba3ec48e084d3140d0c0e48083b720e234720fbc02d12020edc8388a1f130a116c292887b10fa27b409884d514463614371861b1216277486980ed1f0e09a468f87550eba1b7c35991571d7a20ec38283031432189c0fb84030c19242e48084d5144604c41db9071143e26140168525185a272c1b98a0689ab24041db9071143e00b429284d5121526164808a210ff70edc8388d0889eb080c10f437989e238d407a835d0d723f6c26392050595048e019837900e503ce079812289b3440c61044479d223d848b043b78ff60edc25a89010ff60edc0b384471efa281c01689ed0dbe272c1a88797104a288c27a8a18888f24043fd83b702ce28843cb84d8876f24043fd8447076e029c4f643b792022684223802d0ff62e6450384591266017443d887d1396364c04a87590fa21ce474880bd1432092c23483330fd6188c81383b71bc5111e3fd8531120224cc4d080e7005a28844e589851f9a281c3ac86fd0fa2111c50c4985805a1174480893301ce45ec4a6c73716fa3f323fdc02d129a240450f893309ae0cbc68e870d144239743fb87fb0e821cec508835f130a3f6c4ee8fef136d28460168901143e24cc72e87f316fa26840738fcd139526161af8ed101fa1ae404982cb0716092c391905b0db213b450340e385ca038a21dc43b08e525360168901143e24cc4f6894d0e1a288472e87f30f1a1b0c4ee90d30d66311a4a6c901143e24cc26b802d0a4a27b44d0890b9f3a272a484c50b0a361be23f8cfef1fc21fc2480c08f005922a608591608fc3489431880990fc116060668e6689cf0d841c544d98e0e288a0aec2c902ba00440d34499800e08121c7c79b1d590dce7e9922e86333e8c7688363158d05762788e351f46057217bc5890b261b5a0aec1a7217200149064145887e026a04fc711236500b618c814514de00b458e836105ed00b60a28a6f005a058c4c2815d142100b60168b811bde0514537890b12120dcc4c28c2106c22c743bb80cb005a2e048f38a11013e40345a04373805a2e046f7814514de28440ae8b1d013e0d2e07e83610d720b2c9098c410266057c1c78e712495057604f90911681051604f8b410dbe00b45c08a110e1a2e0c6f7834b163a30b45b7858115d9027e0168b811bde) (ReplayFast.packedGroup 6 0x1ff61a3835316511fee3e387550f9a3e223f7cb5707422d7a0afcd2102bd1f9e541825315711eee146829905611ee602e805b15311eae315862915b11c5635280dc87fb0ff438a44d986c20b0c29c84d88f53023c54d47a58d7a247a3c9cd15047233ba35dc1711d8d0f3e60e8dc3079e370230fc0f50dca11ec27286bb0c3e140c2b5478d9b4a381411a8d8c8f1730743c3c0a918c51dfe7df82228eef37cc47d8d028eb71dfc3c943798a560de2131c46904c51d46198920122d638f2001c70b00051c563e5831c8def0d0c4f0469d9eca215a292c5251f391a562ce92148d1b1b944c2434b980a0d2a343c56f173d18e635c875a8c5f07048e645f9804e17e21d3c413074d186e35a86948bab037c4fd45b98d4a16e2259c081096514b6268922a8a3b14dc6ec450f80b2310a074c0cb21fd018606a90bc8007000c48080e90a3a143c8ac8b9900c214b42cfc08f15e515f617081068a5b0184296808f16fd14b61288061011e18c404c898b14de2dd2074c0e90a3b1c3c030820081d3143c2988b9922b23ae403080e90a3a2be40a487590fa2023c5798b7503ee2dfa28ec06115e9143e3888061155907de31881f68a0714dc35e8f9089fb0acc10e43a387fe0e8a27bc39b073a0512264cdfb1b3608fc63842ad8d4a0ab224dcf0f0fd5124e68c8ce1051633f2244c48d22c5120e27185330d4a1ae436b85872302421c1cc87330d760cc4725882b0b9e38f216bc2d7131d110e04d8537120d106e27186a7234d0e8e2218e8e871f45148c34329862e40c418e4061800601847f98900864b42444f042fb88f62062156c52f1d6e13a45fc85870da5018600183250e223d6403082ad11822404352870f118a0bea156c37102e649544c680dd173501861948f59055a1a9439980cb071e0e8c452806087473dc479b88a704aa01821c7c8d70e1e3cdc5a542ad86860ca45a4879d1e0a09a4167879f1d7a1e443d582ad16de08bc57d43798a5a00b21b6cc71048a37ea192c0030546240217dcf3713c101861678337227601843d484f7071d0b5e4f0901516950a8e35285330dca48fa0aec43901350496372924280070574092800306e20a8c131846901460b5c1b5808f01d229d45798b7f15f209443188c650cee320a0aec12505460b5c7748003024a2e640ae8971130620ec4c5415d85f6033c001815d0a562cf4574825105c2018217dc00300ba023c5a382e11e110b5e15180a702490a8e001870f0403023c5c5417d899a110c264415d868a0cf456a41258e22000c556411f8a1e3a6a08ec203040215ac00f86bd215503a61a2834714890236094812f14b1000e0468003024a03a408e8129068e0ca437b878717be1a5c3a488c516fa04445cc911908d2029c08f8bd51f962c5a08fcb0922c22c6a08ec52b08f2034c5cc911908d204744628697014e294c09786df067a39cc8398749093612742668111105e1e9c5328a671676106c382411d9732029c529812f24ca29345ea8a4a81d30494001808d023a1c4407483470252120c1b883290dee1e1c5ef86970e9223145be879b105e2c2c7dc81490dbe12a41808705047e1c5208ec08d0006049417d80e98e2203a408e88c50d2e1ae4612837102ba2f2c07a811f04ce458a0aec6b909e2177c8c386d70d1e45140b88c3e823b03a43888a5524ca293a074c483064a06b407486b9184a231434b811d04ce1c4408fc52b14d2034c19482df099a0a8a08ec4f11c6a03d435c815c81d30c9438881ad09e214ac24183711132225c0748a4f01a60ca46c2861b15da1a5c16b8bbb098a12e425f817d099a29a40b8811f023a45a48a88cd882fb1acc19480d30a56122c3fe87d50fbe140c41787af0e0a05f45b742d7949e120c1b885dd14d2133424587df0f5e0b5c38a4325864a1ae47d18bca864b0dc40b8871101d2293c167831986da3412152c6790cfe088a135c6b70d6a3b82092c08d00060dc418c8efb064a0494388826a824b0a9419283711df60492192c3711df621f218cc08d00060a9417dc2fb05fb1a5c57642fb868e1e92152c3711df6120c06e837102de1fbc3888940824b1c441bc40e986860d1c5274003811a000c77482a505f61ae44628c251f461a5c388852b01d2049406984f320e6018426682df15510bee0468003054a13c471a8ee906e21a441b382fb034a1c440748329024a0c946f98db51a0a376c6c1821111aa35640d98c2b022e034c66442fb811a000c152837106ce1c447d18f7106323ba434b82fb05fa49943bb90728633177c36d42fd96162b44167825104be36d2152c2a505fa1c447748319064a0cc406983291be6340c6638155022e31c40548c28864b0b3c16f8a8c86330d141a18ac885fb1c441528ee905fa023c58f42fd859e3ba417e833104be0ca46d942fd9ee23e8c2ef824b04a2471c43186231b0a1a1c34186db24150bee1a283430e222b22152c4f11c6a03c435c831882f706546c1412584aa094454140038a72023400184e9173244642988469024a029c0bd86b901fa004c34b808f12d63dbc4be417b811e25ac9328962824b0234001911908d213a42988b990a72120c05381250d7203f472188a101ba01dc009869710a21f7c3a88f11011e033c0bd401381363b7436885d50cf21bd428c8f0f0026124a0bdc645166a2a4c02e832904aa2fac5f48be50c46)) (q (ReplayFast.packedGroup 6 0xbba255c5eb139212ac0a9842920e224dc51485310df61b9410f80ab0c120ba463844ab82a617ac3448b99095611a442a907100ee0e2c4c683908957054c2f586890a621bec2348b990dc21b940b48603074a088c32185ad043e164c3208a690316003c355913f00e2462c7a241538bd627241d2816902a6221453384ab1376087c53285ad038e3e0401a89628957054c2f589c9074a299c35286a3144a2a4c0b48711151a087c1c589071442221430383dd1d26273c2d68bbb03e624dc06e84ab01a231341168cae94cf17ac4e481532191235e85489ae885f299431b8ac882a7087c0b485eb14ce0e940a986a501be2a4c344860715b23944321839910ee119c21788d7074221ca533c15302d217ac47e8a6715b318dc3448ac9878611ba562c9cd0e22270a554c71110dd12667c08499043d054e5298153049e29320a9c3a502a6164c1114153843e2a9c1d2816904462aa42ad85a90b5641e40a9471d86be05b20a9c607074a1bec6f385190a260814534818b001e1aac1c58391022a05b403881530e39045608c8115098d2aa60b486070bd61a243218467085e39e446b80ab18e231fc63e86c90826285a553d0cf15331c443858a26952705fc0c1821a951b27fc38689fc94df16848ea821f001a299247ec8fd10dd29a684b89828bd705a42f58a5d8b42292e1ee821e8bd73fd40b485a1149617ac52e8a67843e29960c186071ca1297642f824f10c517ae2f58b99149a093c529cca913a1293685789bc949705a4339822303d20242518c5a107b9215642a82511d3122762738f0702d921564e1824f135d112e22588551ae22272508d0f90ba5071e0e381af037635a20e3cd29038e36324fdc5a90db10be62c482f89393198c3348e1a878713b471a40698c0e2c0c760864301f601a429c85a9078639d24c9ce010826381a46bc0ab18f10bbe321846f09d238d2112c6c91cc502ee05d8c5d044a316205dc2291b7902ce05d8c3701662f6a119c1ef0b5a47720b4c1690466371c6e48649142a0bbc11183a50d4a39d446e45d391ea1c4448d45cb806a4372177c1690466371c6e48649044610a451485cb144a14c483886fb126e1b8437185d313760bbc6d945d3910a05fc6d986c91b8a174c0f488511839172e0b482331b8e372432490c686ff104c2088dc1114e370a0b4c223046605a46e386850d06177c4538dc10b9605fc10f841310ee0e94728916923aa080c65880091ce10bb641d899282d30bb411982230d0a1a0c4538dc111ae371c6d98391082626cc50b82ef125e05a43848a1285db235c11186850466371c6d982ed06fe11ac4b8ce7911bb104c6e0437f91ae08cc6d982ed0d061a146e3822306fe104c1f28dc085db0bb44d9437f9cf20dfc6e048d784461a0c2c482331b8e05fc2e685e11cf237042098a1710ee1c24509853120910dfe2098a1713ee1c5c509423391b60dfc3418233127626ea119c37f11ba1a0c10f88db11ae236c1bf8683044623740ed8233139d23761bf868311b625c41bf821f11ba07cc1c583911306247e040891e930b067c1b748dd86fe1a0c46e49258102457a1bfc22315d60dfa40acb5f16ca2d5c22a8b668edf27dc12a89b28d2b33542098cd0885327fc3858a28846708cc6c8822d19010dfe1bf82230b2a10a20acc08102b1193605a8c3b187a30d460685f30af21a5440a864c88530dfc4c18aa7016a1dbc61d8c3d186a3034209822f14fd0dfe46d82230852177c2f18e7906fe0e444c28924931b48644c1498582d2285442889819876104c61a492588ee024605a80b901210dfe46d80b5187630a461a837f08262d7a214c22303ba236c21489cf016a30f41178c0c8853088c0ee858902fe1a142f085cd1cf226041c58391158610a4234853101364122214c46f0a6e260c2148155060e3c3c00d80b5187a303461a822f1249260e05a80ab17b5260611185e113020dfc2e685890b6a05fc4fb89f510de28043628f0f0df614cc2ea80b507b5260605a8c2892fb02d461e495b92b62c122d9c7631d261b6425885b2809b01cc03b84f1009925c64b189ba8f0313a436c41d383a606e46c6476f8ede30340dbc1b718511dbe0dc825b839e3602000cc17187a3034112825b0f0a1e043b787310001258e4b18c39039e37da4b1c1d303a230a2115ce31045608a464049419b8a072c6d9493f836e355a49dc24f139d071688e81c5035e303248fc15522bd241e1c8898113fd08c61188d8691af12cc46b41fb8af607ea119c22f046631621fcc37f07f105161cd814491f710346e040bb817602bc63d46338b3a18cc84d48dd91ae236e33186571c3d235e4e7825113fd23566408ac518fd230633b922086ef1d8c1bb478f8b421e3a44cc3f1113122ce2d68607085e190a176ca1705da27da453c3e51cf122663398898914b19e47e248a18cfe3f12216c45b08591dce45987730d2922662d081e91e39225e491805d136121f64d9805f14052146505805d126d18f6217863c867f016c4284339813227e219bc33f0672270419b89be867f27944e1834913a90ce619c833f13a518a6314862b1391182630491e290f725cc02f894890d721ac49f805f127521ae02d8a3090af215c04a90c090af297404c8a3e90a30174554483b812a025c4e4482b81a213448114829868e0d4c4f248239fd62a6a40cc3ff0ff5) (ReplayFast.packedGroup 6 0x2fc423b85eb07e20fbc5ab81b503fe27ec8f045eb8b1210040e08bf108ee0e945a18b3b23c21a7c35191f10bd62d5c36c86b703fd17ae11081830b9e1b3487c820301f229e4655458983822fc423b858907e206d45c1458996762e0a1facbf707d702dc68741c197e210041d28c2107d6164c10385eb0c7e165452581c10cc20be430283130d9e10d48e583f48383165431f8593156230d4578823b239610d43c68aff0b1207022f5cb390f6a25621f5c3a517e217ac0ff85a90b4219840da83eb15621a9436c8a4b09da3ed22f5cc2117e22ce41f58401074a1a9406f8b3917e22e0c1d286a30d4a1a7c7148b390442060c34b8ac3036a2b9c30185eb170e132c21690730b9e0ff45a243eba3c206d459d85ed07d6292c61acb8b0e122e1a610cb4308012fce66f8ceb0362340a5f8c26108012f9627184ed1ced2f8e0018936974f2e9c26a4bd5958a494c0018adb8e1a2b6a592cb5f0e222e1a40dc6611496206c50a44018802099240dc00316bd17ae59c881b1429100620082070bd62dc240dca4b164a41fc7ef45eb8bd619d40da45eb97aa17ac0018be30d0217743018ae71036117c5ae45eb8c0617ac4fb4bd597aa2f8e33f81b497ab2a9c0018681173e292c1d98b25964a3b5c5e581b3082235aa5e5c41118752ea66ba8d9b037a305a200cb7104420e9458b8400973f2d743848b6088032e6c2008b9f0cea19dc5d44bc78c6e39425d4c1c10f1b303405b8d8a83832e9c03f887d03821e325d3cd1103822fda5cfcb9b0f26100611083a51736100458bc0351f0110060b486750cee34b420081c1162d2e6e5628003170b023c56b4b6796ce000c5124b839376023c5584aa192fe0e1c11d8a8595062a1246bc8d700062a843868a9e96e3235c3d4c0030f51145e02a830887db11dc1f6851708752d6e3c488a18db213b403b45898b120c4a301c1b5167622841d9860315cd2d5e5ab8b5a96df344c3248d14956b2ad404b8a3696b7386c3248e1c96af193c32d8e1e95cf2b9c6fa4a838e1a2a0a302c5a10c7e18ec21886051ea20c4a59ac25d12fe2cd45424b4988ee173c8f94b25964a30da5a1c38712fd2cfe5dd8f6703e11506230854096772cec9368d8096772cec0d98de11aad2cee60181b1185119863308e170cb63852330c6610cce386a59ccb391c32192470b4b398caa198470f4b0380a22c0a59ac3870f6921f660b8235186506d643e81b51bee06c46b44b259ace06cc6c54aa5954a01744a54b05986e02b45ed42439c3e363c1218e0682a7054c6c548fb8d922f1a321c8fb1879180e3018642847708ec5824b1d9c7e360258dc7250cea2b6258cc4111c3515d62b785751ad52c5e5ed8237182d08ee11d8c59046a317211dc241047635d258acb091a8e09fc6534b0984fa0a5465d4b0598ee361c11b8da095f730946c28076836b06d443e4af99b4a08f47024ae9987630f40cb8c3895b32b646b48c0303aa355a56ccad90392072c61c4a7d94fa1c445414ad99bee07346144ac99c3a369411f8c7c836b06fc0da8d56954738ec5514a6982d21e4e3da807f0f25292e30186431c2d26364c68a4a94cf234466f4a4d94ba29340da8d6d0486358a52ece1d04863812526ca4d048623446b64a4d91a2358a525c60912e223462cd85750b82411c01548c991a223224c6c609036a25c670e824518f9234646881b50382300a483ca7b195517e62ba81cd21b617e247dcc17027e2f6a46ecc17187a08fc5ed48d19ad230e40d98d8c8f271e4c67547b591a21ed46c882351b4d23466d08e090472361a43ecd8d1a52072c6c047b5848608f46ba47878be6184c0cb857b1ad1190e2078e108c1335b41228c548c0710448aa40b18e46169c85c8c7f016230ea200cd8b181a02c462c416982d236446ba823f18b105a60b488d1047232020b4cda7048a31720a9ce19048a31ea034c15302d201a429886fb074a088c2c98a930802371c37086031b8a182437e863e8c13196c4b88a148c0743b41bf8876880301a429886fb0dca054c0b48b990c061a2423482231cf237046e3821f0826425c200460382d2054c03485310df61b846e38a930ce63fd48768dc3073223ec43b4401941e271c04c8c628787137c2004069878601a40a98dc702d2180c6e2865b144a0e9435287110baa18245dd85a91495182649b80dd01a232d2301c3c314ba05a21e1c06902a6371c5498169074a180c10f860704463e042ca800d006a37047288c1d08260f0c43e460380d20e9434f86a50d46054c6e38a9302d2177c1118689043e181c56c83e30ad639dc46e88768bd71c4450943e3a1e6119c04d8e928437166c2e0406982a6371c0b480690436294c864865b0cc237146e185a105f248841ee85ea843705a40a980690436371c86483e307b917ae0ee92688b8706cc60e43e38b420e9e32d8dc480d301a40a98169149a087c30383a70c8642642d08d791b8a06fc6d943a78446054c6e386031b8610448684069844619140a98dc702d2087c30385eb0d12180c32185971b8a15bc0d6846f0796170c40187b5074e37042a683e3183a01a43c3460382a6371c2338e791b82104c86845eb82d2054c33981e90957370c05b8c1c85df02c46314153952605a41d285eb1392054c29886fb0c0612ac35184e905de22146fe42ef82a612ac88c85310df605a43018b9908d2))))) (q (q (q (ReplayFast.packedGroup 6 0x8946e04119804e079408c4243843e1a0c303868900d2000c549846f0e962f1a0f2c027004a178411181e903ca19cc32281ad1cf211bc20b864d1b8e30746e485f30c661c0c122842e83cb088c0e0c09109550666013811983e60092021c2ef1b85009e012825d004d00ae17a84c5177500a61e8917d0051009e013802b09aa090c6c68025074a360467586c902e60aac5dd86a50db63ed423b881a8057009412e80430486009c01281c10cc22d5c46082070cc206b40f281191c3635ac2cd857500561da43f48df90d9206642e241198cb604620f2cb5710c61c4c532859703ca386c63f8d6b0aea01142bf802a83cb196c63e8d69008a15fc90b41c18086090c0138025035a2d9c10381c11c3635ac46886c10e2e0f7421441c18086090c0e08207025a009c01281ad06ea10ac0f2807f02e601b4035847516d20db459f4475a3de2932215c025004e010c10381f086eb081c09681ad1ad234442bd921700fe1da452e872b1182385458c86188383090c0218027004a04b41038119035a07040f2817306ea10a41f5c00307bb023c5af437597760db635b83dc855710a40018b6a83cb299c3648d0283832634364836c82332f345e78c7d12e202b468880a91c2a05cc0b88c3900da03c408c84750856131c2d483dc8087009c02182ab004a09741218043004a08840f2812d0f2607041ba807f11260e9c11a80b71b450e9e05b8e0286eb224c1f54043804a0974012822103ca009c1ba80630442079432d8043015231f21bac025044207940318243004a08840f28027035a010c0968d2d163a166c2b786c90b82200c3f680a91c8a3172178c5c110061fb430c42ab8cc2224c5ab40439872196c021424384be009211dc07f1a2106ee0dd8c3282a3170c582412b848a493a031cc7f015230ea021cc39182e2f6c0958c28804f009c01281eb0086097c11d80630bd61e32031c025004e010c12f8d8f00c6054211dc02503ce0882031c6491b21010e01281eb004e30340548c58804f00940f3822104be28c4012802703d630ec6fc825d0086344c03f82431c0e2b141ba8b84808702a463f4027804a07ac0f3825f04ba0e9c32482210476010c01380630bd635b42f58dfb04ba06b425287650f32345403f81731c12040c5b4837505561b0417845eb8b4218f2031c1e704be08845188b38804f170c2f68173004e02a462a4027820600940d68027094a1d9c3978062874f009412e825f03d6079c1d38151835a079c0f5825d0bd605447f88b6883f706b468a8cdf0be607ec90b415184ba07ac1f5817302e205445b485e305ea0e9410a8a4b164917ae601857b242e1da439585eb186e184c2f988c1187917ae90b87690e5615ec5e58618874f08840968025035a0e9c51885ea8bdb02a462845eb8c1202a446a45c3816e02a463d43a7825a2f6c122823b946230f20e0c87d037701fc5fb406380c606661e58476825b273c0018adc817702ec9344025838200941d28b17044504ae2b788fa804b070411d8199037600941d38105157222b44558069074a1a942f68697156e1adc0698bbb12a203743fc8caf17d2334c66a8bb5025a04ac021862f00463f621d3c4a1020b27241d38dc6804b06ec0cc81c1020a0092217ccf118c612ec6df41058d12087c1118237001a10ba012c199047607045518025181a35e40578ceb18b21ca490c838a804b070411d8199004a2a8c1c8838b13061ca490c402580d20e9455186451b8e30746e2856f044645a465a859b00860e446d986c9020a2aec2e0924f12a6149c40381630e5e28e42e180248377066411d81c10d062d5c2f5823b094106660cc81c11af202d46064199847607040cc81bb0bd616842f6ca93074a1a7c351821f0c0e0be453245eb87c201a4200c3a50d2e1a9455c852720f506ee0e08199037629bc11141bb8376066411d81c10802070434285dd0c8a165423784170c9910062008b708b8704a41b9440180d20e94352916901be034c65a4199847607040cc84a107c2168483743e191b610046e34199833202d41f0419987c206ec322823b038201a40018c29033219cc0484199987a08bc2ce821f03320a9c15582a91866308c186870087c307040dd823b1b8e0dfc5578709156506ee0e08222809b1b34367804c835f06bc69e404d87c201320dcc8cd037606e461c44018c92372212dcd7904b6303211dc4010476170c60681c11af236040e88aeb1b19170e0e0823b04b635e211dc401038208ec0dbc5c3037206da2e1cc1d037a36ca200c1c1080235e469481c31b0110060e081af127e34f20d7c1b1035e36ca1fec1c50b8634f217cd0f9115d08ee01a82379f020e920ffc387199907060ff8401074a164c8e581c117e2100423981ff074a1654103859302fe2b0c11b91e112fe1a7c8f98b49070e06443668d7d001a1b8c20183fd0c1a03e44498a790476264c53f4237846e07045f8840108e607fc1d28595040e45a42c982f90d3e1a945a480df1afa1b8c201860d112617ac11d8d1b0bda1c3457745ed81a61a522f5c38719d6448c68142f985f20e1c2f587b5112608ea2f5ca53011e1c1c57942f996de0be45d3423783fe0e942008593239607fc2ca840103822fc45c18473040e0e942c98ba90b121a7c5a48d7d12b21b8c201860d112608ec1c38ceb046e31422c4cc35011e43220ffc5890382) (q (ReplayFast.packedGroup 6 0x88a048c025043d022e7498bba80c7008c0138bb7004a16b485c81e480af015c012802303ba088a02bc027004a008c5db878f03c9010e05980431839009e01286830046009411181dd046e001485940258046024401391ad004a0974011802503c22d5c048820700ae07ec6894057804e008c01281e1074a05cc5b486a5010201566bd8fac804f097c012c0230122009c8d680248083169c85980570a2d0096013802517a22f4c011808b0b4e42cc86c805700aa0662013c0250046009c3928bb700c5009e13080251c3e19140118091040e35ac5e88bd30162386c3408599008230ec013804b21720af42d885af020a03f408c8b41000e0fbc1028077022a3012082c1711a2500960118091004a46b4012810501172d5c011809104ca022c103817915b242e42d785891e0e22820bccb570116008c0488207216e2b62082c02301224364859800f00aa015c25785a7004a09940bc810483333fd418441798046436485980550e46170c09586b907da144421d412b8b4e41ba082cc3d17262e5438183091866154c1ae8204804b008c048820704c2009458d85ad1546069c00a8a64804b009402c809104c202c41038ad916e1009604882610162008c0c08027004a24940c78b030aa215642ad855d23c630140b98f07074a187c3554025812202c43228023040e041485c8024820b098404880b1004e1a0401182070ab216c42d781a1020a04640038033040a3b440b88cf6823301cc03783ef01ea2b8437d90b10a124572082c091016219141038025980630f408280250ed1041604880b1040e2b6490b40278046024410390c3216e068c5ca8c3d17262f6c02a9141004e091c6198de902e613c456c8aa28163008c39184af0cfe0542048c02304420764095811900460884048810516ae386c0588c3b03b209940bc808a81632f445e981d9216e42e401a804b0b963d0c0394091804608840ec812b04c2046401182210122386c5e88bd303b21a040588c3b16e205e60ea8df88163012c2e58035016201ca048c1d901210466011811904420764095c5ad034e001411b407580ea1b6208cc023044207640828b57023204ac132808b00b2008c11081d904ca05e40ea8b5712b237ec6cd823d03fe37ca0bccb571c3a008c11081d904ca25640ff8af88257008c11081d9020a0464130812b012601645b88b9b02f207546fd8d9b047a33343bb817082f3387411d8af882572dc45cd8ac903aa132208cc02304420764095811904ca22dc2a891ca823304ac0828b571872305c03d8119182e2ba44058731008a433208ccc3d0c8623743be89cf0e560462095c023044207640958035116e15440c8412b84c204ac0228b9a825723745cd4119811e1a1a082c02304420764859800523a902c685c90b701ea0fbc2a540918cfe02c470b408b84ba26ec20091e081033c1c3c481aa808b305c61e823d037501062fc81cd0d822a8a013cad914f9009639587868047009401380231af2010404081f30116087a020c0450d82008c6c780271af2198c01281ad043e088c0208d8d012202e40558d8b18b202d46068ceb175e12ec1188d90812315bc08240418046009c11180451b1e35e43318069000600942ef85e300822d7a022c023004e35e4048821f008a022e259808a820b1e143c186ff0fda171c2e083cb00821522048c027004635e40128045043e088c5b481e90d121a0c5d7808b81563162040c027004a01140f48222808b008c6068027016a35e2020c4131cf23622011c027043e010408c8027004a008c1c583910446087c5498081006a07a4259889d0da601142c9808b13c202ac63882a918da0c348e8408b87222274259838b00d21a24341860707c6022c0b6836f1f460c347498863045a023c6388c6d055222fa045c16306be22f403840818232009c01280230446442c0f985e308ee39e45258091079e2dca011c027043e008c020c64507c228c40824023804e087c08c802309660202011c0410046009c0bc4045835a371c6d98dc518c6022c364856f008a04ac6e4417980d205e4055808f18fa31c43648b8a82f336cc6e286c90401022e10f81ad1b8e36cc6e28c630b361b242b780450b82200418a8f3d054e0aa46d591bb061a005c402408180460662020c027043e008c3418689004a01045d781f28083008c0138689044601a401281ad03e61534020808f015631f463f8c710b361b242b782f0808306b46e38db31b8a37042cd86c90ade104c17840238b12009c10f822501020464111802507220e2c0aa809d0082486420b84f90bc207a40348e7900460244339864c804717841118e7903d205e40d68dc7183a37041bf8023072602dc2bc8dc30ce637242ce85f30116185440583150d26153c0ce868b04da0a9c13b8daa844b0094013822303d207964c1878a8233009c03480250232088c0f281e9020a0faa0f2c11916d2009c10f8a93004a08941f081050c0e16842ec81e4844b04645b48027004a07cc034800316be088c10f8a930ba2178c73c8a4b130211b420b8069000623d41d286a514ca39445b285f10fde37043b98e1283cb43e42b38e508233009c01281e50232088c1128f710b261a0c10f860700d2000c549824308463a4a121cc2504850896341821f0d122ebc11180690006153411280ab011e31f463886c916c108966e38db31b8a) (ReplayFast.packedGroup 6 0x1d608c80230002053c10985fb0c7616a431f8433244219c4105808b006e1b4c36c81f10dd61bbc2768e5f095a453c0ab8159020a150403a4159825a2d9c2168074829f00dc12e80010232008c2fd863b0b52157c20284310ce2022c01b8213004616e436c8bbb09da07c423b88b102e6343c6868d110a820f3208aca11022905165088f988117008c08c808b029e00043389221028a16220a7c08b0232008c0a790e5041e02ea0a7c1c5011607bc01b408b82322da412e803680eb362c6d182351c0500de08c8023000217ec0bb808b02b619c401b804900ea1adc31d40378046000408c8177006e022c0a7815b0ce2163c0bf85fb037244b42ca800d210e3a4c06f8bbb2442008c0a2815915722ac44a88d171555056e0a7808b006e05dc36081190002008c33881790432425c31f9221236e10d40a2815b09da382a0adcab1156e2aac2c683a1033105662fd84ed102e488c2d58158829f00dc08c80010046235c0a781af0ce2008a0a7c8d70ce205e20a2c1450cda199c6e241459b8619a470a408b806e008c0458cc503c9022e0e28145006e05dc08c8023000217ec0bc81e5029e1104312847323e211dc29b842707ce421c89c8219011605642d486410da22eec37286970dde037c0ec8a8304a62f1487b8cf082b3074c368869f05f21d8a0a7c0370061051601b81190046235c0f38037000205140f2889900610516011811911ae00dc0b488a502b60564336819c806f000408c80230bf6051431d85a90c7e10cc1e29221038a05dc132821317762d0c01b88c912fe1b4c36c86eb0dde12b40a79053120d00de03b912709da00dc1f94145804604640e28145042606d41058aa0828b071408c8023028a235a0e2c0230ce200020bbc023000205dc08c91e1038a079e0bc81af8b1e06ba0e2d1e102ee051610981b48063051401841af82f206e40c8c035032106666c48d6511a2383a0aec00311dd028607b91f480af0e6c1ce815c8063318c0568dc28003008c000820f014200c40f78031014205e401880a1007a04648f080230002060c30088af00d2015a0a9cb9f0e161c445c4408b8032022c8fc40578b661b4a018c0230002083c02b83b30046160c08c80010c0202840188199096613dc1c58391030622940e281af0bc6174474987630daa3bd4258843d02da2db40a98282835f30d40a282248333015c1d980230b06046400086010062028445281c5033238a40c18e9309660e440d784ed0b9e1daa0d7c5e900ee16940b1843d16da056c55a8c7a8333478461a815b081e47da0a2c0b9015631ea018c057028a008c1d98001041622940e2815902b6359c6e18e191b163834018822f0ec20fe46fa4159964a116c5b34145828a015c00080230c02060c2c186791c523a4c2ef80230c02060c57d41458046188c5b44057814207b40d78199014205a40a2800102b2015a0eccab9234625420acc0230b0618040c181e508ee11cc8f885cf07be14dc23f81d3098e05641c541b78ace28420d7c0a1033205a40f688d683330284011867900ad051608c80a102d207b48f040a18046082c000405780ae370c05a8c3680af02dc05c8c1c807b07ec0ff400180ae008c01e8213006a0664000858f02fe188c050912d0c3a0e2c369882d0d2e1bac377869f0b6638cc2ae839d013605140ab90f92112246c7e1806d08962782050c05715d600f608c81990002008c02b858f02fe06dc0ec86d3105a07cc878869f000a001c006803d035e3d742ff8477086e02840a841d9836e00042f1805703ce046410041b78232000402b8023036e165410991f3038106de0ec802300ae0464000861d0046163c0bf81b70382229c8f88b4903a61b54896800d0ec5074e35a82f91d2501d601a807480e7177c2ee80728333000401180570b1e05fc0cc86230da61a7c30e85b30aba28420dcc1b903a635e20ccc00103b2015c08c819903d2178c100419980ae2bac08c8198844b37042078dc2840311dc0e0419983b206dc46b400183b2000408c819903f616220ffcdc90c9e3712000c00115d6015a0fdc6570cd238720e9c1b903a500060fd81ad023207fc4be865716d20dc405a800083ff076408c8199833243920fdc11903b206dc8ef84a1150e094c0cc41d383a630320dbc1b704b5076602b81c78426008a02bc057043107160e286550cda37220e2cdc30cae38620ddc5df03dd06be5fd8f990b65015e02b81af04ba29a45ea41b18cce195470e41af84be015e02b821880d3162c8fe405780d2015c0d7897f166a0e1c3da8a82835f098402b40698432015c5f98387035e1c0c03441af9be6361c0d88d6280af015c10c419d835e35e20cccd791b2a08e46e4415b9b86056c6c54179838e35e483b8dc482d30ff40e28d7880af015c08c879317a904663118022822b1d8c7a6405782d2015c5ea41058e1e2b6a02bc05714f901a66c88d6d036237ea02bc0230cf606d2013c3f100ed00968cf8cf080470094111821f004e01a401191ad07c2015c08a802500d2009c011821f235a0f840828401044608dc00280352166024208ac1db03ca0e4448f838a820b009c0128023043e46b41f08588816708ac4c340b192b6128412789868123258c6e28db303aa3072031c95b0942093c4a08d3c80af023c5924027804a015c3448023004e024445980630162076c0f240b1804a))) (q (q (ReplayFast.packedGroup 6 0x3f47218013033a1a5c083881f091506c678388c50b6a1a5c3eb419d8206016c44b4145804a067488c844109d227dc497870f246e3ba450a802d133a2e642348a03141e133404b81450e6e3f5c4d98f011f46276435684fa833b009488c844109d20c844fb870f142a2e642348a03141e136c02e82e1066227a4311833d0dbe067408380cb01a21ccc016419d93ee1cf43a18741105e1f0c3d68ef9070216d4125876f0d063c04313884913b106664c58a751eea2d1a08ac4dd019a0ba47414025866606640d88199022a06640ce8003036e288c77489a7068e285c5cc9159141a287474880970fa61d740128424836f000c77489a7068e13ac2f38441142e04544d384eb1732098c5068a1d0776025c798915702fa1f5407680591f9e134c4f141998e1606740db8199011e067438581b703321c1c7748a5b16be04a45cc915916a22d640ae8ad6833313ac38f89f70f6207040cc915913f23a443e9875d22c20cc44f241b7833a13ac2f384410e3e3ba43858321036e023c01682c514b506de4fb85d50f6207040cc869b0ea6098c3ea814513f104062358465020106760db81b1036e06740dc81b70662023c4f2819903820ba402e8f5b005e45644fc8105138507060cc8b9913e906e60db8331064227dc594812f0e0e2d7c5cc8b5100ba06e48ac8b59020a2b5a0dcc02f06f2033c3fc86c51e2d06de385800306620c844f98939142e0cf436f870f05562e6450682e11e66288c8ac8a1d036e09444e841b780063b94254841d13a106d623d85310a6a2bdc3bc86f50012187467241b196c206be0478a00833b25d4047892a83331c1c4ff41798d7205a607a82c882bb07dc7b0857082b704c44f241578e0e26920a8ce89101905167c187031e6104ae383896e823316ec5f741158e1e0aaa082c6af0fc104068bb89fe81671b7c18040b191ce000c43a409194be000c4d0408385a62c32040c12914a101d616a899480c727cc1a989a6809f0d4c1a88a3e809728bc1a98a8e808b013c080403d97ea02a4627403592d20d4c49e40318d623ca2017c9010ba900964e886311439008e05480b7190d006e05480b718bd00060118001003600940ef802f0c460992017c01b04c20004018801b004a077c02190b90b6242dc392802304161c8c8728035007a0d8401781b10b1100be0178e02807b028c8af8083086d00d60008031003600940ef80430046478402890b7007a42e4109872308e611dc1f780350a0500f607e80f5223e01ba01acbcd1772072c5e440258046188c012801b04ca00945b48001006a067c00d80250062008c39181810da601a434f86ef0c3a045201ac0010036009401880230e4601447cf81ab0b5e2da436c8b6909da2f5410591f1020a01141d3802f03621bdc8c4402f9c3208f46d1402580360984012803100360004391802f02f2000400d8031005e063c2d78bb721860094011820b0e463c1c36c8ad909da2a140228aa5011e225a017c25d003500960e3801b8046188c000801b0062008c012802f031e157415e8051216601d45b4402f998a00ba012c001003600c402890b3004a006c01180910c46235a012c119000200c400d80510046063c86190b30b5e056c36984e70db21bac3778e5f0139006e00080310046009400d862303b600bc5b4401b8046188c0128b6900620004011801b043229b40288ff72009006e08c802516d2008c000803103ba163c028818107220e2c90c907502aa14dc88f809d060e020c0e080350762420423d86a100360df42b586e5130900d60e0847702d20fda012c0230c46000401281e3004604ac01e803103b600bc2e986d30d4a01a40288081030208643008e93006900be2598218804b00c4012802f0002067c0fa802300c601a40c0804b04310096000803100a20774040806302e60092031c05107160e4448f815504320774040816c809718045368145036e0dda021d0b90b5e012c8598081114100c601186230002010c01881df0e4a13dc02590b3057a008c109820b00ea4784872815d1592072c26440318002010c025802302a200c485c90b30b5a188c01e80b1041e018a018c0230c4605445b4804307220e2c0ab815121ca02cc018843b08ee182c036871c82a30004021804b0046054485c82bd2166157403a41518046188c0218001004604ac27b806903b6060410c80310c0211dc74990f28257012c0f180810da6076c0c085fb0b5a08cc3b18fc3001a01c2021c04302a2008a021c0430002008c0ce812b03ca06648f0419d808606745b4416989de05b2021c023008605460f2867d02a1010e0b4804304ca0792021c151008600040c081af004505a60a88023000206740b48181035f189430e91f323e20e646fe41698b0642cc00a861d02d1067612e81e48333084c56c4075830201a403a8e9316b5010e00081e303c2178c23b804282f32b648f0417785ae28920aec15d1ad905a60c085a70bd213b40a7415d98aa08fc69a40358db213b401a415b812247820abc023000216b40ab41598e662da20abc5fb0c75022e0018a9880eb1d8c369403782ba21fa01acb670e22243440a400180ea022c01b8119004600042fd86710c7616a40ab81f303de1b645dd803509da3d9a0abc023000201d401b808b023217ec31d85a921e611dc018414f8ec6352203ac03704ba01d2082c07f07e9) (ReplayFast.packedGroup 6 0x3cd2028c0830a76014405cc08f02a5020e0cb80510172040408182a315da1a5c0478003005a2c340418ed8820708ec22d9255020504060018051011e25d205cc1970a7601440b980fd180a1ae431181c70202138c221841b0a661a9405c87328203000c0be86b901ba2e8c0808b2d041e20c45da87f70d2e1d047b880e3151d083e22f8451164e3c9c59541018a4e000c09789c5064e2af4047845f02022d420e3c00302fa149c4b490ff0e9a1cb43ec87f511fe25cc79686970d4a2fb44bb41978a7601445b4819709ae000c02881c716263ebc3a087f71cba08da0e3c1970a7601440b98527000630143868b31025e27141939189157a3f0c46b419780a2071a05ccedd1d4236b2028c24500a2065c09b835f065e1b9418e9209065e14ec26b8527017246dc4ab8faf0e821fdc0c48e5d08c630d205cc53b0002033429380df01ba255c07582d31ebe3de434b829d074a082c10780b91941065e028824509ae149c29d81970666188c1308001074a0c9c34b825101d63ebc1698741090a3d7c3fb882701be062429986a50d5211049248689196616d47de88e311c23c3a128c3330a7600041938d44832f091402884d70a4e065c76789571f5e1d043fb81891cba118c5a2419789ae149c3a6872d0e821fd47d7818908c62782049c44120cd01463618245019a0d8429d825b026e0cbc3728ed106360c74049826f04a2014487291e1049e038c02d8743011e1ce43168c3480a3094407e83610d7246bc27382cb01ba1c8c0c7820700a2010c36c85510aba065c27683af007d096e29d825b066600040edc3270e1a076a12dc245019a03f41b0853b0d7246bc16580dd06660004193825100862a5c12ac2e500b62f9a128c25d09cd0916122835f026e0cbc372916b063a080c12892490c46098457685330d2e037c069808f176a213c2208709196639444c542518e1a0eda122c245048f023c4b542458a760c9c1998000848718dc31a8e508477135c0018831138a1fdc6f28b0684731acc1ab923a846f14ec3868b24846b39e43bf42338c42088a118c35f241108be86290d90d05076612981d880630b74018422b8a5e0f0a112c28f1611024606f80908403004c3f541ff8dc2186a08ec183023907ee12f81f283db0c8c28341e78026126a0f2c4bf1811077e35b8ef280a712f402941db8e122d3a0ecc257128903ee86181a301f63d520e9c35f071506d60da8f9511fe2d420e3c70d036d057e078815f1e750716440800311e10706588800313bd013e19e804e8373298400189a2836f2f8c4bd41b589962d4a0d8cd831a560724607419da2660f220cbc1831ff604d20a2c45f08b62d42081c379000625d4586802d165213447d78e691d9d004e1998012804b067444b805f1259004e012801302060514047879702d6000c1908a5b16a248dc094802d17be441c3a4869716fa23147dd8b0c828b040c0098003173214c437e8331011e296c5948b5f11522d62081c02500263ba492a8ee9011e000c2748975005a13441988b29212241cc69d8b0c82033f0c54d4013804a44642208797028a13a4190810300263ba491b87b10baa11e4294833113ca20a436f8131103227e423289f502022754134875e82033c1c46286b901ea16d434b869f07b601641c781208027004c08189ff004a44640a2892b0662279436f817d032e275419b86b301d6311c3ca8791056e20d47338705020227d20cbc17d1256446427486b9036227d402e8196836311042328fc313f226bc02d82e5020e1d0c39c813d1385065e92a86d908ae17520bec0cb0e662432081c013004a4464220814509d2040c38789371dd248dc4d28a2108f214a419889f10dbe04c443c89e11e0e231435c80f50b6a1a5c40c8a1b08ca282c1ed805909120482081c013004a44642988145020605f43878a1b08ca2144505833113e20b84799833d14421a943998bf90196245408386ad0d721cf494489e082fb040c0098025223213a41908417013611c43878883066227c40be8a21210e1a941d581b507ca393c368417d867a0b8426880d1249a26ec7e181b713c1004e0098025223211a45cc8797028a05f449587b113ea27e41568e910baa1f343e781b10b921e444ea87531f9e1acc1ac80ed0f7505f60098025223211a42208145032e070477482ad02fa267c50c833113d621e44ed8f07118a390c2da869724c626d20bec321066205f44d0844713d905f61dd83a1099a05f405483a30f9a1f3c2e487c10ea63c841ea417d82fa025c4cb833d037107060cb911908d20c84498833112520cf436f86230382248c02f81b924aa24ca0e0c4e91e02177c12f89270d061acc3138db8837313341d0817d22ce02ac3df87c50b921ebc3a98fcf05320e020cbd11908d22e64220892d140a3ba491b83ff1336281c23c85290662279c36f81310ff5004e0128103223211a45cc864508820514360853b00261c6c4fa89f9107a1fb492a83bb07fe040c2ea890d1e3249040cb884680270094081814506420cc4009925500ba136c0dc83371e6627b44ee86b3188e3f8440641b9a23211a47218f33143227b44db82e1067a1b7c12a8ee5095210744e54013804a05143cb810302d60cc45cc89e700264954503401385c20cf45cc84d10a52034400989d7036f1acc945901a8027134488c8469173214c427485350d72)) (q (ReplayFast.packedGroup 6 0xbe43f342b389ca16541598f8124a10f761ae833322d61b9407a847b0a6613947fb825d0df6450c10582cb063a14545a043d59d8236ea1e8c92700a225921e7c98f032e24da1e6c75301bd0ca61c5820b06510f263c481a4878b10b42a08b7908b22e1a124c09524221d6c12442db8d660b6a1e1c50f00410a7606684dd05d20a7213cc27523a209e2188c3111022044a1e0c5d1234103ce1cd839907e5035682b8779017e0fa2032c06501e5032606a80c887672c2c16a8b4c865b44944f041d3865a074a1d8c9a30e1a26921c9c393077a3e1c4e043af82c6065c4a743ad8da61afc58b856c85b70b4476a417b85b605ea1d5c49904450e9e35b84ed2339095e12b89e0872f2b4404a8a548727274c6c989be871f25fc1c84355832a0d546c143838c3a38f47498fa487030e045a54233831a08ca1c0c70716990dfe38389e086fb0c9c34d8cd680c7269c0318ca51f0d0dee71b8156865f0cbc4f9437785ae24e21bac6af0d950db626b84dd144d020e23d84e30a661a9484387330d4223e437c83a5209e138401d8e3d0a263efc05f808286b3034c193906b17d2073466942458d5e20840d68244869306b403b85b705ae016c0688bee84572e64311822b04450c5616b832f0e0e0c52197c70713e10c6e3ba8742862b26943bd89ce861f0c3c1a889be861f0d5c1a689c08613277c4e68d7f13dd0c1e12b893a8603116c2318a1485fb0e5c1874235807608d217cc24f04ae2c0217ac08f0e0e30d2138c62504161aac138831685e3033482c873d16fa023c7e68a3285df26f438389ba85bb254c383895085af1c1c49b42c5865a3a3482683a4857b2c5c81342ad93761c344dc42a987820f1423842a3939a18ac512429d9dde391c7a440bd81ce016c1278095129a02f214cc1d9049e2572007c08f1295001e00c800f000e005c09d42938526350c51342938e121c1c512428f8e0e250a13fc307080909de138913c827745ac09d426f891a39c408f812084db039c2c0425199b609fc66e42458b7a2a42049c70914b101e6049807901be0914128832f04da0254311826115da46142b080d30d2e2b0c34686e5176a2fb422087d50d1232cc5be8ff50ad61edc0a4426d8e12167a128c0790a760ccc0008709064e2b1a122c0790e12014457a409380a201e40c0812901be1c3429d90e50302132c9178b7d0fe63e5461a407981be01e4122832f04a2034c3118aed04c21a3434b825b01262ed212dc623043e080c6c2800d1f02088a128c53b00a201e40b6912a848b037c069853b00a201e41998001064e188c13083a50d2e2ed4220845f08a21b9c60f8685119e090c59b412589e230b435c88c501ea3c040908043059239c408fc011120501e603c80df011e034c122832f099601441078125023e34bc6bd800b013a10144ab80ed02ea1a5c5da8ffd08c60d5457841759dea48c41d2411f824a091403c820f01be023c06984cb0a4e14ec08f869709162ed43ea846312ae2df41de8af0824b023c028825080f3037c0698245065e014429d816d01ba49d464a80790249047e278832f0dca3a3477a8edf0da60e9408f8acb1f4e04847fa90df15d622940ba814f0bfa18041c3821884a31c34539424581be0144128824504da1a5c12d426d8252034c265852720e6122c5da87d508c62df49178ad284a3037c02882510d2e091412dc8c51dea33e4369836f0d6e1ad419983a506223fd41c5861d1af9094606984cb00a241cc5da846314ad0916028853b02da0ccc11cd14b052508de24688c4819f1fdc3a087f316fa033c0738c191e91083e278835d0d723fdc07a8f070c72482412e82cb0b4e42cc2f48d7b190901e609480d309961c344f083590d662b9403c898883031c243868a76824b01443868a4313c21acc1ab80d300a2149c4a180eb05a6464c6228b9681d345a458b811a813f0a5c6444051813e065c001870901d214cc0c0805101d214cc09283ad032e027c38684e501e214e415180031196083c5984125800601440cb809f0e121c340748533024a0606599921f2329049609288cb04762cc2074c08f0e12065c0018b61005a06040cb8051000608e488d8b0d15ae03a49438b588303023c0c0802d0e1a065c0018237028a034c17e8bb48303027c0cb8003165a2c9c0c08b2884731c340cb82378a762c920c0c0d308a905d62ae85630c7638a2074c451013218c47ea87f3022220bc21084ff0471027e0cb8003013e03a438488f681d30144001809f032e22e4134812f0a4e1c3436f8f050f3a23cc3cf87a10f46188c3ec874f02ea03a43994175800621040ba8181030a149c475800b08f2132c0698bed1e0614146568cc30d3210242fb859d1861027e028809f0a76065c11b80b9047714cc35290871d420e646c2423780a2027c29d81970a4e000c5b487330d4a032c462900d1625027e29d819701720144278809f046e240419385dd025e149c265907301a62f7c34b874d0e5a3cb43ec87f509823c0c7ea839f08820fca11bc197025e0c9c480800317be1cb43fa81b4813f065c0288003013e08dc34b88c524ca2c4a11bc3fb013d083e1d5853308f6177439986a50106071c7508f0a838f00741cc837a82f70d240bd4197832e097402881632509065e028911702c6065c94283830525065e02881631511040e19380008203191c6e740838d6e) (ReplayFast.packedGroup 6 0x974130907105de0ddc03a89a71452274450b845d017901d6018826104ba0bbc046907106ee016c17285311bce082c30e8625096a09fc37282f301aa0ccc1b8815709ba018c1ae8007062e09c418e913709be3934093881d088239246148c15017a0cac73d81f880c72c841c385548063023483880d50d2e0ccc1c8838b02ce0cd40188063022602ec03a822b03f60dba05dc333011a41c4298839102ce00c40318113022a14d4066812b148a29dc52c862b04a60c9c5e28cb51b92246456091ed1cb618ec2d68205013a02ea095c33307160cd4298902d0eae1d04136808f168e2e2c5ba810b0dfa2dfa08ac0630062023483880ae8227018c018833307160cd4046839102ce14c48388ff7243e02bc57a902d0eae1d04047826d15e62c8c5c58b75012a0b4c12986fd01463182057c08f131501d6047881280c700c4199838b011a0e440b3807506de023403182010dc2188c06a8333071641c40574063811a41c4199839102ce0e2c19a803101aa1a5c03a8531021e09fc031828f09ba033417487071136295c521832720e6331c6d980df12322b0412786a10d52027451b83df18e2067c1168d8080c70ccc1c5833520e2018a087d071021e0a3c383832514ad043e838811512ce38dc095407586660e2c1c881670a6241c490f833500c61c1c0cd4063822a1c1c1db403186660e2c19a808d0722059c298907101aa1a5c018807513e6269c49c8f1300c61d544f185c913a2024c5148b9903f6283450b822b0799024e098814d0216283437e8a1c80eb0ccc1c5808d20e20354049862304021b8403a80af83f6088c115901e80eb0234049803106660e2c19a839102ce035434b86af173241c40578921132a265c03a899b205e496c62340af973241c405789d3124e275c789902f075102be5cc90711c6e24a44f38e61096e037c8ac89ea812700c4199838b066a02341c881670a6241c406a8697065e044c18a82d702ae04c417780e709ba0ba4789852d04fe1d5c06f87e30e821a84354810f00b247941ef819f03e616d41ba403186660e2c19a808d0722059c298907101aa1a5c7fb921f0062278c51489d1134e285c49c82d30c56094c04a845d1b6e0f5463040318d5e0b5c81782e906fe00c43ab8157077a1c1c4e7403189ba1f8c3a087910d963bb408780310b6a3fa4177408d86660004046826104ba024c8f081db015e2ab4872819700f2060413f819924ea0f740b6419985b6255a057c08d04c20bd4049c08d04c20a4a046c333015e091c046805101260ccc0578247011a01441c8816307c20e2c14184e70332035435784dd066644e4311838b066a000434b8327076603348258b0b1db2222c3f880df0e7a2a5429986a10d5220bc37d901307bd023612380af0666066489c90b107160e4400080d502da0dbc158808d0127040c5a6408d811a03d419980790a4e11ec29986a10d521394193809315aa238c1b983df22ba2cf2158c333048e0e2c1b780af033203543848333072205b407a8623227242c41c5833500020c9c1cb88d914aa05243aa85c91dc60dea123c0af03320ccc1c5833503a63fdc90f853301be01e45568247011e29c2123cee30faa2df4094808f1c5a2c7a057c33307160cd41c8800101aa091c0b1835f09ce05548e882d51272278c834836d05a603ac3598da918d60ac40578795056e304216ac3330716091c1af80d509ce47441c8815502c60cd438483e113be27bc1b682e9203a09a43ca8da918d60adc057880c848f0664199838b072203540b682d5048e0dbc1bc80f50666188c89c90b113e62744513888906fa0dee06f847b0a661a8435484e506f50df62658525142d0de61998247072205b41c5836f01ea06643119139216203541bc847b0a661a8435484e50e1222041bdc3df0a0632cc8ae846e86f30ccc12382d50332188c00080d50d2e037c23c84cf0446164c5bb86ab0dc249242908709139a27bc50986df0262364c3aa85c90f8e122c243840705220a146ef424785aa0664199838b066a000406a86971fee487c2908533048e037a16accf31345091e12389e313a2285c3ff8a26848f133c357870913be273416a80ed077a1d543ab85c90f22410c24541998526066438683e48333023c61a4113865e044c49c806313c5044e1bd837e81ab0ccc1f385310df21b8474683a501aa084c57e40d586660f9c29886f90dc23a3483883a50c4a188c1c8838b2272059c1b7827f22860f7c0898e4d05520352089c3e706660e440b385310df21b747469071074a188c06f80dd022639d41c0837901a6091c87f837d0e92023c5be8198848f2b1c46f8246870303741978381127228a44e889a7142e03441298833026240642048cb68703237c16b41db83b60c9c1c043e7866600041d2862307ce0a4c0ed810307010f9e19983a50c463a34149853300f22e041f2c70715590ae671a84690136079a0c2c185057212040ef83de808b146c570843f09f20112163c3331ba10afe7fa861080af188c342805719663944303821e82eb065c180400b82ea002c48e414f89e21b94199838b22d60b1459086a30406082c749814f1bce255436c8acb046703bc8464041871603e412e804109020b1a0fdc5350c4608045cc913904660e9428c86e10d56137c7369159057e079c34e85cd03f50f8649a810312d90f7e787905485f3)))) (q (q (ReplayFast.packedGroup 6 0x474400591cb007e01141f080d104aa29e40074045832e010668380930559009e1d2821306210086011801b04ba001c29c800506661b941af8137208a03ec1c6916b058a2c848cb8031211a080c10380110012007407b8e5100de0e9c0ef8477078a1b3c1e18021055a014419f83ae80470ccc0038163071d006e003800506660e441c581d309ce059c0b181550506020c06f80dd00361a5c8e8838b05060e440b1816709ce009c2a281751962094c011832c804f32c412983cf13c2468c011c2d302ed006e04180dd080a000436983a512123fd4338861d087644e474986d509da0f1401388050022005c004820500e2008400d8023047e319a01fc387050d009e0138291050a3772013ccbf04f6332a005ccb9044a0a4413d8ca2800f002c8388333000a020c06f80dd0f2e14c47a584e90a6a09fc01f8007008a1ae480186390db21a5c34f8041070e061404683c11962009c03180af09a215cc8398a2c815f07644a8406381a6095414c4045800e00fc00590710666001404180df01ba13a413c836f01a628ec007cccf197a09ec6644007801609fc8388333000a020c06e85311e9613a43cb86e51d1a379c34f86a30c3a001c00585311bce001474686a30d3e1a5c372803f04fe41c4199808301be03743cb84e906520e1c89c83df017a02bc29580d3196201140078573146e094c515404584ae3c8c14c403f801609fc8388333000a020c06e84e90f2e14c429a803f008a1ae480186390db21a7c0208185070e32c403183c1011b44e41ef4063860e26ec12989a8808b00fc005827f20e20ccc002808301ba13a4298836f058e09e412e81ff00c61a8c02281a507be210c432886910c205ec42e404586de1adc1d386d900ee0c4c15f85a5011a011437d82131972357c3818904811b0dbc0518095011a29ec4dd8a81190502361b78a3b18b62f740de8c72807f002c13f90710666001404180dd0a623d2c27487970dca3a346f3869f0d46187404680078d723fdc1ae86d904ba084c01880071186009c01f81391095023600585311bce18740028e8d0d461a7c34b86e504fe41c4199808301be0374274879706520e1c89c83df017a3a4c1d386d90b6a02bc0468307196102be2748535018a465c0ef4099a1f201e448d40758aae15742b485630ee1002e199800b02da0e3a005c333000a002c03a8099235e01e408184f281330ccc000800506de0e2c12e83c9013201e4352853300c502661b7832715a22c2c52a8a9505a20d5203ac00b000a13c41998001076201d48d788c501ea3c1c06f86970b6a02644f78a251426273436f813108ba18ac41982531b2640643ac840b0cdd02661808bb501960a6c148812115d63f146ad40758666002c1d8800506de1a441c9838b16fa09743f983c9055a0c2403a86a50a660acc188407580ea037a005c00509e209fc19991b701be083c0a7809900f2002c34b80bb070e44e405e83c905f202bc51a8a41149e06541688bbd16f502be05780d4817b1a7c05e40d5811e2aba057c0af011e2bba057c0d3025214ac91787550eae17243c8808f09162c7c24e92108133001413f91b7041e053c06f84f10666002c34f8099076202ec1c380af055a02f61e08e3d09ea1d8a057c697066a00040d6830707920eb436680bd015e277a05ec301176a032c1488cb1178236dc5e180c5226902ee199914b0aa902be15189cd0d66092204cc87f10ca218443a87ff10b10256176883b0132267a046c9b3112e0f6c4d8407586023f52031c3a50df2084c3708afc8063082c1c3831c800b0ccc04680bb012a02bc19980d5011a00c4130825d000a018c11c838700ea291452c8a3906a20c9c1728df280eb04541728075158d0256199808d012a02ee0b3838e812b0234838803104c2001419980d504ba018c13f80af0a6214d406682e9017611ec7a284df0d421aa41c38095017a0b0c1ef86bd008203e417d8b41021e29ec51683271be5043e02d8c2f04aa17bc24884c2817b28ec0874095853a0254047811281770ba406680df01ba3b8c73f8cc70fbe0c9c2429009145902be19980d5011a00c4130825d000a018c83880af00620974130808d20e20b7419980d5000a018c29882e70176059c7a2854301be037417e807706b2091205dc03104ba0984046907105ba0b9c19980d5000a018c1478239070e1c1c4b78075864e0d4c6f940638a6241c419782ef06ee018c51489d100ea059c7a2854301be037403b809381a2095203ac351134e04c4049922e80c741c4177853100c6059c7a2854301be037455f834880c70c54177400580620974130808d0a620ccc37284b51bce09fc312861d041601d405d800500c60d740038317226e447c57a80bd05ca04560478ab2817b167c04a835b18e5018e018808d0a62379c10586e504ba03541998062800b02ec03a8031011a14c46f3820b0c3a189413084b504fe1b9412e907101aa0ccc05e916b000e0c5c59091430d1e44dc1388e3d000a393467482a907d2039415d911f05d2023c08982f100b62f6461582411815044e3838af0817b2d0c01840bb80ea00c404685311bce084c105861d0c4a098425a827f0dca097483880d5066602bc16e828f05ce018c1ae827722d6001c18b875104e2450c89b84df1c9a207415483e9057602ec6ac8c2b036606c205dc707224101d604684b50062) (q (ReplayFast.packedGroup 6 0x13a42d140158a621bf2006c00d000a0072006c01501362094006804702ce1d2a023c09b08d21b9a006c00d10a5007600687e4802b00544878707001a244200ac00d1c5e001400a800308a50036002801d038a227c006401d8e220074002889100a221ba00ec01d09ae00141cc8711210e23b44748f95019e21ba00ec005008e0072006c005008e003400ec84d0006211200cc0d10af90036002800d019a221400ac70f10dd0036002804701360e64006801d0aba155c00a801900de0164437888510be0bac02d81070e821fdc0388e6d077e036c43985e9023101c60e2889509ae3fe202cc015001a011c00c806f000a158c2b385690aba155c00188f51146016c0394019800a011c04d8537001a11f41cd80150032016403884ed0bc603cc2208465038a225426b853d0fee1d0408480e501d6131c35c8867000622ea00cc0050ac6159c2b4855d0aae006400188f5035201ce87c8005008e026c1cc800d003a39b41df80db11ca43bc5f54019800a011c04d8399001a007400c801510de01cc0b9816b1cda13a41df8ae31fca21cc433805d05b203ac086887680e7011c04d8399001a007400c801500ea39b41df80db1fca21dc7a08872808f02143cb80470732421c042800d002a071c7d3811b177601cc03a85630ace15a42ae85570131011e04287970732421c278809b0a6e440c2b185670ad215742ab81c5010e0224001889111763eec87c8b7d11ea1fcc02381b4811302143cb88fc810f02143cb8086810b02140b28163010f07140288aa8810b00140b8809b073a158c1cd80190aba005404e86e7087e11a431d40758ace01d2041c083147a0d1c566408386b60d14528407981d63f9a018c24b006200fa031c1bf0435015e031800300ad01865ae800314250116599800313e5009e47980031105008e0c187ca8037009c00d847b09ca03d48ae8005004614d419890b116d1009e002801b08f6139407a915d0a0614e41b580a31caa2e745d888568047006c35e84e50d4a3e9200dc4e501ea156c022802300f2020c01180050a6601141598027003603d4272847b00c2021418682650c460882042c6e50d7a157409d83c7098e42c413240838046011427280f50ab60cc403cd14504de125a011c02709ca11ec07a85030d7a157c2ae801b00f2245c16685390a2214540d080a30192007c01182090111008e0228027000a03d435e807904ca188c23d84e50a06008c48b4079800a1af42ae855b0aa2006c07a84e508f60b242a58515214a0324198811d063d011601386bd0ab603d40cf87a5059201141c3921d1d8d011601380f500f2156c35e819f0592011412f86bb228a120c5b44079804e156c07a87a50d7a067c164804504be0d8c8a28158808b009c12f80f509ca11ec28184e508e2179a021ca2f00062642013c0270d7a03d4272853308f6010c2a585ad033e169c15982af008a1b5c00980051545011600986a50de21a0c8f04043804e004c07a86bd0ab60b2c1648305228a3b1c1c290ad004e1af407a82cb0ab60b2418291450089009e013853321c2009c021822280c726bc19189ac80af0c9c54740438a66010c159404588f613948ae801b0a663c92021c4e501ea11ec2a586bd05921e94013855b0ab2087c1868272808301046e58dd30c963752020c0410cba19446eb40418202373201fce210cb2199471340318ca619ac7124027800a139423d80f5003614cc31180270566067c01886a5007e45748108f2523163d145b4403f800a00fa013c623000a006c299821900621a943758027007f14d45b4403181ea1394299847b092e494411a90d522b9009e272847b01ea140c04386bd0abe15748ae84c70a3e3c941e380851d99006e07a85330035008e28985330df5008604f8c928037139406b915a801f27344dc89ef0b22277a003c30f19f50016199800704c2188c0078231000a00642b18205043d001600d800704c20ccc00780050bbe139c3118683035a44ac89c8f7f02aa015c1d286a502c6037406f920f000208c48e882830d4619143608371048600841f0871b107e1bfc23783cb07c6171c3038c7501a209ec66040218666001c1308623000a006c2ef86832256003c89c82431efe055402b8441074a1a940b180dd01be483c00084e70462474414186a30d2e3f545da87f50b9241841cf846f074e0f8c7ae860723b632c4148828518ae365a00dc005000e09843118333074a087c00782310756181c34185dd09ce08bc89591391efe055402b84410d4a058c06e80df241e47441418697057a32c400d83e1067e03440558bd68037065c8d1892907a21644491400f801e001419980070c460e94351912b04c244e4010801b02d90086002800704c23fdc35c83330c460e940928fa322d2409a007c0050666001c31183a50d46098489c800f003714c427482b91e95003e0028333000e188c1d286a504c244e47bf912b02da13c41b7800f00aa02f443190f5001a007400c80df00f2132c447885b238221da007d13904b5001e00d825d000a001c9078333001e46bc35c84d906c203f406f80dd0596010c01080010082014419380d307c2095454a4021800a1ae4003836101fa0b2c1a5825d241e0ccc37281371da200c437d831d031e2edc2858b03074e16c4844400f80360974003800506660004011808301be037401080270d46) (ReplayFast.packedGroup 6 0xa5c009807f02e6340203fcd0100fe045c6f58c27039202dc3908ded047a224c6f840bd852e09f40028013015202f205fc005002602d405ecd010262309a052c01f026a03a402091d1000a0462048c12501aa000c54783fb1539020e48282888083007c198869f0d4a04d4020406592be35bc6dd8d4104fa36ba020cf070d7230fc8a28d7b216605a2014d169162e048200fc135017e007c01480c31e0e423467692268053007c09c869700260c840028029008206e44bc91a90d4a2d8a020c029000a149c0be8029000a007c05f8135010a0c8419886a501ba326c64e865b025a298c30b8b308053007c00980051519007e020820d000a007c12f8645017e04d40d686c10d2e0214344844100ca3c042718be501ba020c4868c9b193a323c6468c99014a104c114802918962f8437986ed1cbe1ca484f40838026000c02a81b91242468c04840658026001400f813506621a7c352808306d609d406e8c9719fa05f4001871101fd010600f825f017e04d40fa804101b20cc407e404184be02fc04286830d1207bc020846721320872020c25f017e007c00488c6803f097c05f801f03762eec35c8040803f007c09a80ef1892030412f80bf010a164c01b86f31f4602f4341401f826a13c4032825f017e00dc07681f500d6007a076c13509e2019401b818b003f007c01b823b1a5e3ea2061c0bf026a021400280c30422164c0768ea90212128c00a4109806e0cc435286f31aba02f45dd40ed8e2a00543528139121a326c3348c8e818704d406186a5026d030e09a8089017e004c00280c3021203b2061ce5700da03bc3a3910c817f00142f185df017e042400985d115be04d406180ed88ee338a061c0bf03c21b3400283310d1e09d41b580f8817f177c3678135010a001405f80ed0186495409c890d002a32743318c8e8187021401b80dd12322b0473580c3091e13f400f40ed8d9a1b3c08d8ced004e03d47d981e301d9046e3678c490eda08ca05fc135000a04ec05f811b15d6049a05fc1350276178c10a814b210e02fa0a5c13b0d9a04d40028331230e046205fc18b15d6038405f88388277178c09d80dd042a421a09dc0050bbe178c09a8085011208340ee87331cee04e44868c9d191e32646458c8d0cc6242a09cc013000601544d18719134904de06e8088826b00140098170808313c401b823b1c6a0102098c11702e504ae5ae8aaf049a2bba042c6230109049e00981710111020e02780828213004c8c48055021206e2092c99100aa26ba042c217006e004c00286250de218745b480c51dea0214010801302e504760c48e9700f104661a783691b39044e6ee8d5b051637fa084c46308be29aa080c05513f903560098a35153e0156388810101aa0bcc02a814306e2004c0e086b906d6044c07a8d2705960464387810882331ae44628f071f46481c859411381aa0bcc0a1837106d6004c19d8003126a05bc1708d0482031c2c0018013144d035619880d481db466c16440d58e22000c00989ee80ab0b3c1a082a702860dc400981710631010602a81aa807f2cbc00189ee80630104018865f007d026638885d4804f08dc4084015800a04743888109002a009c5af8015004e046204bc0130039009e0a1802700061c2c155879701ee05ac0898a152232110427485310006004c04b8a0b0132278478388c50b6a161434b869f07b6017c4dd83c1001902661d08529000621e44f886e50df21bec34b860f0ea61f543ed8b7d0f921f742808414812f44642208531068e000c009846514360ffc04b80d50f2204944f086b301da0b3c71c810122e20ad48ab89f104ce1d640c983b9240207fc3e88099206a1adc2e785da824b3c1c46283a70b0a043634f800c81ab025c3ab87cf2252052a00ac027023a1c2c15580f70226000c08681b7002a04945054015823a000c08681b70e160aac009853101aa1be41708697004e03dc08991190882005450a8a1b0a5220ac1ff8f5f0faa1f7c2538111090a107c054801881ab009c27480130dc6049c08183a701a9040e37086eb0205049e01380f70006282c08981b7024b3ccc50a40f789be004c39986a5210e1a8408a83a5007603dc7df411d96be046604789fe822b004c83f86a91c45044e510800316c9043e00986a5210e41fc5fc410d9dd22692084cb811449040e31280f682030d0c81f40ff93de09a44ef40fd804239c4044407580ea34c469b82811a6503ee82084451009003600683de8047003401140f7801a0e0a079c00d02bd036e00681e681af003413540d5801a3942067c00d1a4503360068de2819300346c240c5801a3a4a05ec00d03c902ee0068ee0815f003407f40ab801a3c3a04fc00d1011027600687628137003409a4099801a38f200fc00d003d024e4a382d105be0b944b0408d94b6000c4ce40218042023414a8ce6811b342c1508cdc8113022424a825081133244649827d191100860108c9e810f021c4d782d113a9021e16f82cf135502162b28ef501b901d603a8d9f04fa366203ac2970516365a039c4d71ac101c66a68d730502356a034c0131cc9016635c8366806f011c3888036808f00140234037800a00dc023c86d011e239a01bc037008e000c385888709d2179c0018013030605fc38788830cfa0882023c037002644e2005c00b162900de0028036803b00341d280690a62))) (q (q (ReplayFast.packedGroup 6 0x20a026c0a5005500ce07885390056009c2788037022e00cc8e980f3009a016436c40618026000c028807b007e49945b14031866e000c028807b069a00fa015c005006e004c77a86d30d6a018400a809f019200ac04282090cea043a015cef50d6a231427880270da63b7c0158e2b11a6306c00283310206004c42a8051011e04aa015c12115d600c2013c4f1004e00ac4628ef50da63b7c35a812103d200c63a2833104e900ae002806d0666009c2ef8fa9002605c412f80850d06009c2ef802b00d63e8c26284bf097213c47808fa91f5a015c01b86f3013a0cc472d836720ea026a013c031004e004c7b886d31dbe00540f588390712018201cc00501a500c601886a5018235ec0708039006601947d1804880db004c069406580ae1ae436681ab03e100c601885df00930054002801300c100c637986a509e21bb402b8037013a3c1c36c84c5097212fc28f8403000a0cc400f83670f7a0582013c057004e012403286cd03ea00e436d803080cb1b4c2f180270d6a3dc402486b91c56004c23b83c5182602d41134049804e1ad435c8e2b00ae004c036806b00623dc436981e901da11dc0244031897e12e401b80130d9a1a94379809d0de203840608e5b0d0611dc0184027a43613c436a8215210e1bb402b8037013a1bcc7d1801306620294013853908ee019401c88b501c204cc0ce406589e21b54378821d0c0e019400a405580aa2eaa080c013020206e2077cc07039603ba02acbb305162eb2025c04b00aa0cf451640b9925601444bc4081817204bc04040b982b62662044c005002602e45534071802605cc0444049878a012413e80708207004c1b4834f02e2124a043c08713aa420c4e140ed802611dc1e2811281c72d840018a16806300c400a40458026025c4d589af135a26dc291804481a70054030c70f0e1a018204bca9f000626e2030c01d13f9015e27883c0803b023c00e402d82523ce200ec01d0e1a018200ec127003a034c480401d81c6046c093808f01da00b477480030a56133400e86e500d21a5c24585c914b620cc56b401d899a14ac01b801300ae1d343ec801d0915015e2958ee90006015c87f8a5080af133429580372232110429884e9002604a40a080970d2e1a7c351848b001a1f543ed8b7d0f86040c1e08056820716ec02f83d90ffa3ee204bc037012d03b6081800301cb023c5a840e3811e038a00ec6970039038e08d80e3024e04c406e8103005a000c5a8800312ea13342958037223214c427480130a6a000c322805d025a2ca4372920100d22b5c30e86250d2e094c04e80c50e6a0aa407284c7171e2e940768076825b14ac097832720e63c5c14b8ca681c7040c0c3811b0262000c322812d004a023c5a889751536208c07182e50b760c6c0eb4131800605f2096c037031a043629884e900260f04086801c820714c4009811b025a175c2e78037021a040a096c11b074e14c42748013006e1b6436986b50d460032081c4e9002601a408183a4824f3fcc08dc7070236000c0478b6082371c3c3838a0081d71a5c0758fec82331a5c415411588b627da05bc0b700aa21aa088c6b90f01043e285850c815302a454f4109828a43a207fc0d101c503be0df81d517f9002e0058cb881db07ac36c40df8c0e1a0a06cc38902e5030e06f8977000624ca05dc4f11c6902c631b8635013901fe311825f250501e63878019002901d62688078808b0b3c0f6401b8c52005200ccb990e16000c00980190a5e393423480450162221c50e86a1022a030c03f801b127201d402e80031c9a11a450e844101b2041c06583b5073e2efc3e780ba81b3000c39e8111017707dc4e8407f8776000c50b89e306861acc03f8ee924ae269a03fc00300fe278c49c869d09b601740758b9102a102c60878018808b043c50640198e16000c0098019141a21c427480d880331c2c0018045142e00b488c8469141e02c4497805d00321cf408881f7138d02c6009853100061c2c50b8371016202ec351869f0186156406440458e16000c1b880e9144614c479989391dd2269c1318a1d088e487c02240e9806e13a400980d98a6202ec34f86a31c6a030a05dc4e9002601a41d28edd0dc202ea061c0bb017f02ac37d40bd8672270a012c0b70006009205bc7b910f502b623485e709623d5c05684390a360802056c0a723c502a602889ae80ff000c16789e280f72c4402889d480eb000c17182e11271018e16f82d11491012603f844d010a35440618075043a01246a780631aa6191c00a8599089a02146a886471aaa1b1c03d85770e8a097c722880b101e1cc437f81fd06ca16fc69281d517fe0f2c8a9406380fe35540248d4f0d8e113404280c3043a01d46a885770152191433b807100c63912054c0a90029018e40786ff07a6018c5ff87251a4902a603f80491a9e1134042865b1aa10126226808500fe35440098745017a191402486491aa6001481b8c53015202fa024c07f089a0214061821d0e8a01c405b80ad17fe336c62981eb0092244a05ec07f089a02146a880c300ea01ec2fa821d017a03646a98675002902f66aa85770e8a1df439586150e4e02f206cc13f03fa314c3918d24818701fc226800500261d141048c1b016a02fe66d813117fd02f62088d4b1d4a01c203fc44d010a14fc002827d052e1d1405f8db1041201d405e8c6f04fa) (ReplayFast.packedGroup 6 0x52002c2f300090096012921f0029001e1798006809b4804012404b8dca009201fc00f089200a201bc0670029000e0018060806b000c04a40078006001a019c0030f6100a600180328043000c010401180060042005c003001500260018008803f000c12c82530015000e0478003001d00760148014801f003c00e801e804b014c012801d159d004e31180128063173c01a40278bae00d200ec001003a00a4032401d803a000c026401d803a0002011c037004d00760478023003a00fa011c04b0006017c0538b9900b23ba401180350fa600c4082844f0e7604f40228e430079017e02f812902ba010a033c46b0069019600e8014809700740018001002a00a4025804d811e0132025c001003a0054001808f00961acc1ab80650c621c1441b87d100b1019636e820080b32e6402c401b8036005202cc1f700690156232803480330064000405380f2000201cc741177e3db4083400180720004029808f00a9006e00d800300b100c602e8030807f2854001803e805302b40328623005101960bf862308d2004c1008593019900160028080803b001400e4063800a046a030c0050179017e002808c809f00140274059800a1eaa02ac00502a5014e0028aa680a30014132404d800a2d62025c005161900fe0028b5e806700144fc4031800a25d2012c00513c9008e0028b28804300144ea401f800a27da008c0051255003e0028ad6801700144e14009800a2662000c0050012188c00986a501ba002c07481730002003c0088be1162e33d2008c005007a00942ee8c9b03aa324a007c005121a04c401080d1003d002e311825f006e004c03f80b10bbe1a24351803b021a30942374009801e188c00480130d461a7c58b80290016446c018400b8c46004c58b800a801f001400484f10c46004c351869f006e38d40078011148e00048b483230052008c388803e801f188c00986a3006e003c05d80da801f001400484f10c46012c014804d0016291c00280090096188c014804d001600f401a805f09e2004c3528d7b021238d411381a70066003a005c62300261a9408f812309e2188c00986a30d3e38d400580231ce1013631180130d461a7c2ee911b009a00c60338031074e002c01191d0806333b44898030809b00f478386a5009a35ec0d1800e809b0014446404b800a00242788623002645a458b8a46801300dc31185df0192097c00440498a661a940154045808a022c03c8045808a00140d74045800a038a021cb99006b010c03c80350087001407289f4806b1c44002803516a901062dd846122f100f601e800516e100f600287a9000a01e44d7403b81ae002406240358006282200bc0ab00550026004801680670024152400d80120032018c009050d002e004800a805b00247fa402b80121be2014c00904410006004800080270e94004c00500120222007c0ef180e003c1608c00801f073437440098052004c004800f00a200aa007c01301a600c400f802d13fa003c00480b9006627d422f85e5234500ce00989fd0a4613447e189d5022a0472018c013005a003c48680090172037405482e524f500b6009800f00420b84001801f01a20374007801324f5008600187111269007e04c8a1e80130cc400f800f00260c8400480970086049402585270e2247144a440098052007c00780dd00260c840188003004204c4004803f12d2294429380728013003c01480310006004c190800912f206e43d98b628013003c01480dd002605bc00f802d0012323c0428c9d174200c400180810642149c0a087490e9a1cb45be879b0fb21fd401980c3127a00d42658f031faa1b7c0a480b3081a1e9c03e85f5061610641ca40338a4e0c8455e403182021c44486892b13320b9474389e4803f004c00f80d2805b0d3c1b48c968053003c92a40218052008200fc01f1ee100ae001808f16b900860018093005a00ac0b780310042002434b817d24aa322464781c306620242015c003005500c60b78cf6805b00740748014805300dc01480930d7200b4274801d05ee005471a80da805b00a4049859500060004004817d210e00b454e8949015228bc06a852b099605bc09480e720da323a016c00305ca02e40b78c8f03a2073c64d8aeb17c100a62ca803100521314078802d05a2018c094800f0006000477a83b50d2e00745878015220e023c6128b50805b00c40078595000628bc5458001076a00b454e402989e204840148cfe806313c435c80f505ee0644090402b81720b940544027802604447fa810c802f037c10f4011802614c405f40098d72003c009802706620014042821100621ccc01080fd0d2e1a7c0088017001201bc019809106d603e48af80d3007a309416f802a80670cc40028211001e009c0098085006201c401080c70dda1bcc24080fd006e03ec05080d3171a014c058851d1eae033c34040318d72003c01b80dd123211ec27190870d4a14cc01d86d120a2015437a8587015e4084055402b81ba01dc05b890d17c1009e00980d8801f00ac00780270081003e00780310055009e002806d004e00ac00780f109e200c488d833104dd00c619891d0801f0cc401884f1009238d40158697004e004c002804d0d4a291c6bd80cb034e05e4030804506ce003c3888086806313c40248e35004e42e40138331000a00ac0268033162e004c0bc803106ce)) (q (ReplayFast.packedGroup 4 0x8c02a87bf004a00f2007c7550017003c2e48ebd0006004c0038011006600240148165000a013c27580470dbe00342f380f700aa00bc7e78753051a0a7c17f4009803a4582001c001001e14c402580070022011c00584eb003e1c7c00685e7009a00ac0248ee90066187434b802f003202742e480570ea600b402a8002800f003c0008047001a03dc017852900120084003804b01d601a2003c0470002003407b802f001200843598007188e3f8403a4009801e13a429880230d7200f402d82e501fe3d6c39f80090b920464368401380260052007c053001d00563cb80448007000c00a8035014631a2004c009004e00c400b40038036000a016c0430005007e00f8002804b0104001401d8216000a00cc83300050056850800280271c1c001400d80c6000a004c02d0d3e00c400640038032000400e80030002005400c8039002200dc0048001003a00a400783a3002600bc2978447004900de000801d003200a400781430066151c7a28037005e004c1d1403980020054000801d003200a40078047007e0eec1d1805d09b61f3c3e980130f821cec0178ef907ae137c29785b5073e388c181803904961b2402286a700761b62009c7cd0b921d4c34b80128037191400d40438c8a014200ac0430029006600c8014807700ec00a40138026) (ReplayFast.packedGroup 1 0x530002001c008800309d6004c0b28033009e00140048029001e3e140a38021093e129c00685e70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26428 : (runProg 6 (evenMask 217) (s26428,get4 s26428 0) p26428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26428 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1076 86),(R Z5154 u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1913,(R Z6783 u92 92),Z1913,Z1913⟩,⟨(R u113 Z2714 113),Z7769,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4172 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1311 26),(R Z5333 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7142,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2887 u128 128)⟩,⟨⟨Z559,Z4604,Z559,Z559⟩,⟨Z1490,(R Z5577 u87 87),Z1490,Z1490⟩,⟨(R u45 Z2310 45),(R Z7351 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5024,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1646 u16 16),(R Z5823 u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2532 49),(R Z7522 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R u86 (R Z1146 u70 70) 86),(R Z5179 u78 78),(R u86 (R Z1146 u70 70) 86),(R u86 (R Z1146 u70 70) 86)⟩,⟨(R Z2020 u47 47),Z6824,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u86 Z2773 86),Z7833,(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4268,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1327 26),Z5378,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2216 43),Z7190,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z615 u92 92),(R Z4904 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1519,(R Z5683 u102 102),Z1519,Z1519⟩,⟨Z2329,(R Z7392 u16 16),Z2329,Z2329⟩,Z3320⟩,⟨⟨Z982,(R Z5067 u78 78),Z982,Z982⟩,⟨Z1742,(R Z6169 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2602 113),Z7597,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,⟨Z1165,(R Z5230 u87 87),Z1165,Z1165⟩,⟨Z2049,Z6863,Z2049,Z2049⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R u65 Z437 65),Z4494,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R Z5522 u87 87),Z1404,Z1404⟩,⟨(R u107 Z2238 107),Z7243,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3052⟩,⟨⟨(R Z694 u16 16),Z4932,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1578,(R Z5726 u102 102),Z1578,Z1578⟩,⟨(R Z2482 u128 128),Z7431,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3434⟩,⟨⟨Z999,(R (R Z5104 u78 78) u87 87),Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z6454 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2650,Z7653,Z2650,Z2650⟩,Z3654⟩⟩,⟨⟨⟨Z161,(R (R Z4134 u78 78) u87 87),Z161,Z161⟩,⟨(R u86 Z1242 86),Z5272,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u8 Z2068 8),(R Z7108 u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u64 Z2854 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4542,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1425 26),(R (R Z5551 u87 87) u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2270 107),(R Z7299 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z776,Z4992,Z776,Z776⟩,⟨Z1604,(R Z5765 u102 102),Z1604,Z1604⟩,⟨(R u113 Z2515 113),(R Z7451 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩,⟨⟨Z1022,(R Z5134 u78 78),Z1022,Z1022⟩,⟨Z1873,(R Z6748 u16 16),Z1873,Z1873⟩,⟨Z2673,(R Z7694 u92 92),Z2673,Z2673⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1123 86),(R Z5160 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u6 Z1950 6),Z6794,(R u6 Z1950 6),(R u6 Z1950 6)⟩,⟨(R u113 Z2725 113),Z7773,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4180 u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1315 26),Z5352,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,(R Z7173 u16 16),Z2177,Z2177⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z587 u16 16),(R Z4626 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1497,(R Z5655 u102 102),Z1497,Z1497⟩,⟨(R u109 Z2314 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z906 u22 22),(R Z5032 u102 102),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1665,(R Z5829 u102 102),Z1665,Z1665⟩,⟨(R u113 Z2552 113),Z7532,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1151,(R Z5187 u78 78),Z1151,Z1151⟩,⟨Z2026,(R Z6839 u92 92),Z2026,Z2026⟩,(R u63 Z2795 63)⟩,⟨⟨(R u8 (R u6 Z354 6) 8),Z4296,(R u8 (R u6 Z354 6) 8),(R u8 (R u6 Z354 6) 8)⟩,⟨Z1362,Z5385,Z1362,Z1362⟩,⟨(R u43 Z2224 43),Z7194,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u45 Z622 45),(R Z4910 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u26 Z1531 26),(R Z5709 u102 102),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 Z2334 45),Z7402,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3327⟩,⟨⟨Z986,(R (R Z5074 u78 78) u87 87),Z986,Z986⟩,⟨Z1756,Z6202,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z7633 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1173,Z5248,Z1173,Z1173⟩,⟨(R u8 Z2053 8),Z6872,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u64 Z2842 64)⟩,⟨⟨Z455,Z4504,Z455,Z455⟩,⟨(R Z1410 u92 92),(R Z5527 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,(R Z7249 u92 92),Z2242,Z2242⟩,(R u64 Z3070 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4942,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1583,Z5738,Z1583,Z1583⟩,⟨(R u49 Z2490 49),Z7436,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3451⟩,⟨⟨Z1003,(R (R Z5108 u78 78) u87 87),Z1003,Z1003⟩,⟨Z1833,(R Z6534 u92 92),Z1833,Z1833⟩,⟨Z2654,Z7657,Z2654,Z2654⟩,Z3675⟩⟩,⟨⟨⟨Z177,(R Z4146 u78 78),Z177,Z177⟩,⟨(R u26 Z1255 26),Z5280,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2083,Z7115,Z2083,Z2083⟩,(R u64 Z2858 64)⟩,⟨⟨(R u43 Z521 43),(R Z4560 u102 102),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1429 26),(R Z5556 u87 87),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2274 107),(R (R Z7310 u16 16) u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z822,Z5002,Z822,Z822⟩,⟨(R Z1621 u127 127),Z5780,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2520 113),Z7456,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3496⟩,⟨⟨Z1031,(R (R Z5140 u78 78) u102 102),Z1031,Z1031⟩,⟨Z1877,Z6755,Z1877,Z1877⟩,⟨Z2677,Z7703,Z2677,Z2677⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1132 86),(R (R Z5166 u78 78) u102 102),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u6 Z1959 6),Z6800,(R u6 Z1959 6),(R u6 Z1959 6)⟩,⟨(R Z2755 u62 62),Z7778,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R u6 Z272 6) u22 22),Z4216,(R (R u6 Z272 6) u22 22),(R (R u6 Z272 6) u22 22)⟩,⟨(R u26 Z1319 26),Z5364,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2201,(R Z7177 u16 16),Z2201,Z2201⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z591 u16 16),(R Z4640 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,Z5667,Z1507,Z1507⟩,⟨(R u109 Z2319 109),(R Z7365 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R Z933 u90 90),(R Z5057 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5989 u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2556 113),Z7536,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1157,Z5199,Z1157,Z1157⟩,⟨Z2035,(R Z6846 u92 92),Z2035,Z2035⟩,(R u63 Z2807 63)⟩,⟨⟨(R u8 Z360 8),(R Z4376 u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1383,(R Z5393 u102 102),Z1383,Z1383⟩,⟨(R u107 Z2228 107),Z7227,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u45 Z634 45),(R Z4914 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u126 (R u86 Z1554 86) 126),Z5713,(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7412,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3372⟩,⟨⟨Z991,(R Z5079 u78 78),Z991,Z991⟩,⟨(R Z1779 u102 102),(R Z6264 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2617 113),Z7641,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),Z5258,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2058 8),(R Z7059 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2846⟩,⟨⟨(R u26 Z475 26),Z4520,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1415 26),(R Z5537 u87 87),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2246 43),Z7258,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z755,Z4948,Z755,Z755⟩,⟨(R u63 Z1587 63),(R Z5753 u102 102),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2506 113),Z7440,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩,⟨⟨Z1007,(R (R Z5112 u78 78) u87 87),Z1007,Z1007⟩,⟨Z1853,Z6586,Z1853,Z1853⟩,⟨Z2663,Z7676,Z2663,Z2663⟩,Z3684⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4154 u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1293,(R Z5287 u102 102),Z1293,Z1293⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z7128 u92 92),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,Z2867⟩,⟨⟨(R u107 Z545 107),Z4572,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1438,(R (R Z5562 u87 87) u102 102),Z1438,Z1438⟩,⟨(R u107 Z2278 107),(R Z7334 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5009,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1625,(R Z5791 u102 102),Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z7474,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩,⟨⟨(R Z1039 u92 92),(R Z5144 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1882,Z6760,Z1882,Z1882⟩,⟨Z2681,Z7730,Z2681,Z2681⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R Z1142 u70 70) 86),(R Z5172 u78 78),(R u86 (R Z1142 u70 70) 86),(R u86 (R Z1142 u70 70) 86)⟩,⟨Z2000,Z6812,Z2000,Z2000⟩,⟨(R (R Z2760 u22 22) u62 62),Z7784,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u8 Z310 8),Z4236,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1323 26),Z5373,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2206,(R Z7181 u16 16),Z2206,Z2206⟩,(R u26 Z2956 26)⟩,⟨⟨Z609,Z4684,Z609,Z609⟩,⟨Z1514,Z5675,Z1514,Z1514⟩,⟨(R u109 Z2323 109),(R Z7375 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z958,(R Z5063 u78 78),Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6008,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),Z7586,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,Z5205,Z1161,Z1161⟩,⟨Z2044,Z6851,Z2044,Z2044⟩,(R Z2834 u127 127)⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z4474,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨Z1398,Z5408,Z1398,Z1398⟩,⟨(R u107 Z2233 107),(R Z7238 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u109 Z663 109),(R Z4918 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1574,Z5720,Z1574,Z1574⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7423,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3395⟩,⟨⟨Z995,(R Z5083 u78 78),Z995,Z995⟩,⟨Z1784,Z6314,Z1784,Z1784⟩,⟨Z2646,(R Z7647 u92 92),Z2646,Z2646⟩,Z3641⟩⟩,⟨⟨⟨Z141,(R Z4122 u78 78),Z141,Z141⟩,⟨(R u8 Z1221 8),Z5265,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2062 8),Z7086,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2850⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4536,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1419,(R Z5544 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2250 43),(R Z7293 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z767,(R Z4973 u87 87),Z767,Z767⟩,⟨(R u63 Z1591 63),(R Z5761 u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2511 113),(R Z7445 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3464⟩,⟨⟨Z1016,(R (R Z5130 u78 78) u102 102),Z1016,Z1016⟩,⟨Z1862,(R Z6738 u92 92),Z1862,Z1862⟩,⟨Z2669,(R Z7688 u92 92),Z2669,Z2669⟩,Z3710⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4164 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1305 u90 90),(R Z5328 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7138,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨(R u107 Z554 107),Z4580,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,(R Z5569 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R (R Z7343 u16 16) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5016,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1636,Z5807,Z1636,Z1636⟩,⟨(R u49 Z2528 49),Z7503,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3519⟩,⟨⟨(R Z1063 u22 22),(R Z5150 u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1887,(R Z6772 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z7737 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1077 86),(R (R Z5157 u78 78) u102 102),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R u109 Z1930 109),Z6784,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),Z7770,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4174 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1312 26),(R Z5335 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2155,Z7149,Z2155,Z2155⟩,(R Z2888 u128 128)⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨Z1492,(R Z5578 u87 87),Z1492,Z1492⟩,⟨(R u45 Z2311 45),(R (R Z7353 u16 16) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5026,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1653,(R Z5824 u102 102),Z1653,Z1653⟩,⟨(R u113 Z2549 113),(R Z7523 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3860,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u86 (R Z1147 u70 70) 86),(R Z5180 u78 78),(R u86 (R Z1147 u70 70) 86),(R u86 (R Z1147 u70 70) 86)⟩,⟨(R Z2021 u47 47),Z6830,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u126 (R u86 Z2775 86) 126),Z7834,(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4276,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1330 26),Z5379,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2218 43),Z7191,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u126 Z2983 126)⟩,⟨⟨(R Z616 u92 92),(R Z4905 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1520 26),(R Z5684 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2330 45),Z7399,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3322⟩,⟨⟨(R Z983 u87 87),(R Z5068 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1749,(R Z6170 u16 16),Z1749,Z1749⟩,⟨(R u113 Z2603 113),Z7599,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4050 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1166,(R Z5231 u87 87),Z1166,Z1166⟩,⟨Z2050,Z6869,Z2050,Z2050⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),(R Z5523 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2239 107),Z7244,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3063 64)⟩,⟨⟨Z724,Z4933,Z724,Z724⟩,⟨(R u63 Z1579 63),(R Z5727 u102 102),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R Z2484 u128 128),Z7432,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3436⟩,⟨⟨Z1000,(R (R Z5105 u78 78) u87 87),Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R Z6456 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,Z7654,Z2651,Z2651⟩,Z3656⟩⟩,⟨⟨⟨Z165,(R (R Z4136 u78 78) u87 87),Z165,Z165⟩,⟨Z1245,Z5273,Z1245,Z1245⟩,⟨(R u8 Z2069 8),Z7109,(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u64 Z2855 64)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4544,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1426 26),(R Z5552 u87 87),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2271 107),(R Z7301 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z809,(R Z4994 u102 102),Z809,Z809⟩,⟨Z1610,Z5774,Z1610,Z1610⟩,⟨(R u113 Z2516 113),Z7453,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩,⟨⟨Z1025,(R Z5135 u78 78),Z1025,Z1025⟩,⟨Z1874,Z6751,Z1874,Z1874⟩,⟨Z2674,(R Z7695 u92 92),Z2674,Z2674⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1125 86),(R Z5161 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u6 Z1953 6),(R Z6796 u92 92),(R u6 Z1953 6),(R u6 Z1953 6)⟩,⟨(R u113 Z2726 113),Z7774,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 (R u6 Z249 6) 8),(R Z4200 u87 87),(R u8 (R u6 Z249 6) 8),(R u8 (R u6 Z249 6) 8)⟩,⟨(R u26 Z1316 26),Z5353,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2178,(R Z7174 u16 16),Z2178,Z2178⟩,Z2893⟩,⟨⟨(R Z588 u16 16),(R Z4628 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1498,Z5658,Z1498,Z1498⟩,⟨(R u109 Z2315 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u86 Z921 86),(R Z5033 u102 102),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5832 u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),Z7533,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3868,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1152,(R Z5194 u87 87),Z1152,Z1152⟩,⟨Z2028,(R Z6840 u92 92),Z2028,Z2028⟩,(R u63 Z2796 63)⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z4297,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨Z1365,Z5386,Z1365,Z1365⟩,⟨(R (R u43 Z2225 43) u47 47),Z7200,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u45 Z625 45),(R Z4911 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1543 u22 22) u62 62),Z5710,(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u45 Z2336 45),Z7403,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3328⟩,⟨⟨(R Z988 u87 87),(R Z5076 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1771,(R Z6236 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2613 113),Z7634,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z5249,Z1201,Z1201⟩,⟨Z2054,(R Z7037 u16 16),Z2054,Z2054⟩,Z2843⟩,⟨⟨Z459,Z4514,Z459,Z459⟩,⟨(R Z1411 u92 92),(R Z5529 u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2243 43),(R Z7251 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3076⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4944 u102 102),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1584,Z5743,Z1584,Z1584⟩,⟨(R u49 Z2491 49),Z7437,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3452⟩,⟨⟨Z1004,(R (R Z5109 u78 78) u87 87),Z1004,Z1004⟩,⟨Z1837,(R Z6552 u92 92),Z1837,Z1837⟩,⟨Z2659,Z7673,Z2659,Z2659⟩,Z3680⟩⟩,⟨⟨⟨Z181,(R Z4148 u78 78),Z181,Z181⟩,⟨(R u26 Z1257 26),Z5281,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2092,(R Z7118 u92 92),Z2092,Z2092⟩,Z2859⟩,⟨⟨(R u43 Z522 43),Z4566,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1430,(R (R Z5559 u87 87) u102 102),Z1430,Z1430⟩,⟨(R u107 Z2275 107),(R Z7311 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5004 u102 102),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5783,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),Z7457,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩,⟨⟨Z1034,(R Z5141 u78 78),Z1034,Z1034⟩,⟨Z1879,Z6757,Z1879,Z1879⟩,⟨Z2678,Z7710,Z2678,Z2678⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1134 86),(R (R Z5167 u78 78) u102 102),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u6 Z1962 6),Z6801,(R u6 Z1962 6),(R u6 Z1962 6)⟩,⟨(R (R Z2756 u22 22) u62 62),Z7779,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z300,(R Z4224 u102 102),Z300,Z300⟩,⟨(R u26 Z1320 26),(R Z5365 u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2202,(R (R Z7178 u16 16) u92 92),Z2202,Z2202⟩,(R u113 Z2937 113)⟩,⟨⟨Z592,Z4656,Z592,Z592⟩,⟨Z1509,Z5668,Z1509,Z1509⟩,⟨(R u109 Z2320 109),(R Z7366 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3281 64)⟩,⟨⟨Z936,(R (R Z5059 u78 78) u87 87),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5994,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),Z7552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R Z5200 u102 102),Z1158,Z1158⟩,⟨Z2038,Z6848,Z2038,Z2038⟩,Z2810⟩,⟨⟨(R u8 Z363 8),(R Z4388 u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1384,(R Z5394 u102 102),Z1384,Z1384⟩,⟨(R u107 Z2229 107),(R Z7228 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R u109 Z657 109),(R Z4915 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u126 (R u86 Z1560 86) 126),Z5714,(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7413 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3375⟩,⟨⟨Z992,(R (R Z5080 u78 78) u102 102),Z992,Z992⟩,⟨(R Z1780 u102 102),(R Z6288 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2626,(R Z7643 u92 92),Z2626,Z2626⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1211 8),(R Z5260 u102 102),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2059 8),Z7071,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2847⟩,⟨⟨(R u26 Z478 26),(R Z4524 u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1416 26),(R Z5538 u87 87),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2247 43),Z7260,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z756,Z4949,Z756,Z756⟩,⟨(R u63 Z1588 63),Z5755,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2507 113),Z7441,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨Z1008,(R Z5127 u78 78),Z1008,Z1008⟩,⟨Z1856,Z6588,Z1856,Z1856⟩,⟨Z2664,Z7678,Z2664,Z2664⟩,Z3688⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4156 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1301 u90 90),(R Z5288 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z7129 u92 92),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,Z2872⟩,⟨⟨(R u107 Z547 107),Z4574,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,(R (R Z5563 u87 87) u102 102),Z1466,Z1466⟩,⟨(R u45 Z2298 45),(R Z7338 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5012,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1630,(R Z5792 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2525 49),Z7477,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨(R Z1040 u92 92),(R Z5145 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1884,Z6761,Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R Z7733 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1143 86),(R Z5174 u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2012,(R Z6819 u92 92),Z2012,Z2012⟩,⟨(R u126 Z2762 126),Z7787,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z320,Z4238,Z320,Z320⟩,⟨(R u26 Z1324 26),(R Z5374 u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2212 43),(R Z7183 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R Z612 u92 92),Z4696,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1515,(R Z5680 u102 102),Z1515,Z1515⟩,⟨(R u109 Z2325 109),(R Z7380 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 (R Z3290 u62 62) 64)⟩,⟨⟨Z959,(R Z5064 u78 78),Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6108 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7588 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1162,(R Z5223 u87 87),Z1162,Z1162⟩,⟨Z2046,Z6852,Z2046,Z2046⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R u8 Z372 8),Z4476,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1400,Z5409,Z1400,Z1400⟩,⟨(R u107 Z2234 107),Z7239,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 Z664 109),Z4921,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,Z5721,Z1575,Z1575⟩,⟨Z2435,(R Z7424 u92 92),Z2435,Z2435⟩,Z3399⟩,⟨⟨Z996,(R Z5084 u78 78),Z996,Z996⟩,⟨(R u43 Z1789 43),Z6332,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,(R Z7649 u92 92),Z2647,Z2647⟩,Z3651⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4124 u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1223 u22 22),(R Z5269 u102 102),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u8 Z2064 8),Z7087,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u64 Z2851 64)⟩,⟨⟨(R Z507 u78 78),Z4537,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1421,(R Z5546 u87 87),Z1421,Z1421⟩,⟨(R u43 Z2251 43),(R Z7296 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z772,(R Z4974 u87 87),Z772,Z772⟩,⟨(R u63 Z1592 63),(R Z5762 u102 102),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2512 113),(R Z7447 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩,⟨⟨Z1018,(R Z5131 u78 78),Z1018,Z1018⟩,⟨Z1863,Z6739,Z1863,Z1863⟩,⟨Z2670,(R Z7689 u92 92),Z2670,Z2670⟩,Z3712⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),(R Z4166 u78 78),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u26 Z1308 26),(R Z5329 u87 87),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7139,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2879⟩,⟨⟨(R u107 Z556 107),(R Z4592 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1487,(R Z5572 u87 87),Z1487,Z1487⟩,⟨(R u45 Z2306 45),(R Z7344 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5017,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1638 64),(R Z5817 u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2529 49),Z7507,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3521⟩,⟨⟨(R Z1064 u22 22),(R Z5151 u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1888,(R Z6773 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R Z7738 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1094 u87 87),(R Z5158 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1939 u102 102),Z6787,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),Z7771,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4176 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1313 26),(R Z5336 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2175,Z7152,Z2175,Z2175⟩,(R Z2890 u128 128)⟩,⟨⟨Z579,Z4612,Z579,Z579⟩,⟨Z1493,(R Z5581 u87 87),Z1493,Z1493⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7354 u16 16) u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5030 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1654,(R Z5825 u102 102),Z1654,Z1654⟩,⟨(R u113 Z2550 113),(R Z7526 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,(R Z5183 u78 78),Z1149,Z1149⟩,⟨(R Z2022 u47 47),Z6833,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u126 (R u86 Z2778 86) 126),Z7837,(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4280,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1333 26),(R Z5382 u102 102),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2222 43),(R Z7192 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z2984 126)⟩,⟨⟨(R Z617 u92 92),(R (R Z4907 u78 78) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1522,Z5688,Z1522,Z1522⟩,⟨(R u45 Z2331 45),Z7400,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3325⟩,⟨⟨(R Z984 u87 87),(R Z5069 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1753,Z6186,Z1753,Z1753⟩,⟨(R u113 Z2604 113),Z7600,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4052 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5232 u87 87),Z1167,Z1167⟩,⟨Z2051,Z6870,Z2051,Z2051⟩,Z2840⟩,⟨⟨(R u65 Z446 65),Z4498,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1408 u92 92),(R (R Z5524 u87 87) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2240 107),Z7246,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 Z3065 64)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4938 u87 87),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1581 63),(R Z5728 u102 102),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R Z2485 u128 128),(R Z7434 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3437⟩,⟨⟨Z1001,(R (R Z5106 u78 78) u87 87),Z1001,Z1001⟩,⟨(R u107 Z1827 107),Z6458,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,Z7655,Z2652,Z2652⟩,Z3660⟩⟩,⟨⟨⟨Z175,(R Z4142 u78 78),Z175,Z175⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5277 u102 102),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2080,Z7110,Z2080,Z2080⟩,Z2856⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨(R u26 Z1427 26),(R Z5553 u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2272 107),(R Z7302 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z810,Z4997,Z810,Z810⟩,⟨(R Z1619 u87 87),Z5775,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2517 113),Z7454,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3493⟩,⟨⟨Z1027,(R Z5138 u78 78),Z1027,Z1027⟩,⟨Z1875,Z6752,Z1875,Z1875⟩,⟨Z2675,Z7697,Z2675,Z2675⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1126 86),(R Z5162 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1955,Z6797,Z1955,Z1955⟩,⟨Z2731,Z7776,Z2731,Z2731⟩⟩,⟨⟨(R u8 (R u6 Z258 6) 8),Z4206,(R u8 (R u6 Z258 6) 8),(R u8 (R u6 Z258 6) 8)⟩,⟨(R u26 Z1317 26),Z5358,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2197,(R Z7175 u16 16),Z2197,Z2197⟩,(R u49 Z2902 49)⟩,⟨⟨Z589,(R Z4632 u102 102),Z589,Z589⟩,⟨Z1503,(R Z5664 u102 102),Z1503,Z1503⟩,⟨(R u109 Z2316 109),(R Z7363 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u86 Z922 86),Z5042,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5863,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),Z7534,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1154,Z5197,Z1154,Z1154⟩,⟨Z2029,(R Z6842 u92 92),Z2029,Z2029⟩,Z2797⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z4299,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1381,(R Z5391 u102 102),Z1381,Z1381⟩,⟨(R u107 Z2226 107),Z7204,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩,⟨⟨(R u45 Z627 45),(R Z4912 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u86 Z1547 86),Z5711,(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u45 Z2338 45),Z7405,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨Z989,(R Z5077 u78 78),Z989,Z989⟩,⟨Z1772,(R Z6252 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2614 113),Z7637,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1206,(R Z5250 u102 102),Z1206,Z1206⟩,⟨Z2055,Z7044,Z2055,Z2055⟩,Z2844⟩,⟨⟨(R u26 Z471 26),Z4516,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1412,(R Z5532 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2244 43),(R Z7255 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3080⟩,⟨⟨(R Z750 u47 47),Z4946,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1585 63),Z5744,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2495 49),Z7438,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3454⟩,⟨⟨Z1005,(R (R Z5110 u78 78) u87 87),Z1005,Z1005⟩,⟨Z1849,Z6582,Z1849,Z1849⟩,⟨Z2661,Z7674,Z2661,Z2661⟩,Z3682⟩⟩,⟨⟨⟨Z187,(R Z4150 u78 78),Z187,Z187⟩,⟨Z1270,Z5282,Z1270,Z1270⟩,⟨(R Z2096 u102 102),Z7119,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u64 Z2860 64)⟩,⟨⟨(R u43 Z531 43),Z4568,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1431,(R (R Z5560 u87 87) u102 102),Z1431,Z1431⟩,⟨(R u107 Z2276 107),(R Z7315 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u126 Z3191 126)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5007,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5789 u102 102),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨Z2522,Z7458,Z2522,Z2522⟩,Z3500⟩,⟨⟨(R Z1036 u92 92),(R Z5142 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1880,Z6758,Z1880,Z1880⟩,⟨Z2679,Z7721,Z2679,Z2679⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1136 86),(R (R Z5168 u78 78) u102 102),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1964,(R Z6808 u92 92),Z1964,Z1964⟩,⟨(R Z2757 u22 22),Z7782,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u8 Z308 8),Z4232,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1321 26),Z5368,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2203,(R Z7179 u16 16),Z2203,Z2203⟩,Z2942⟩,⟨⟨Z596,Z4676,Z596,Z596⟩,⟨Z1510,(R Z5672 u102 102),Z1510,Z1510⟩,⟨(R u109 Z2321 109),(R Z7367 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3282 64)⟩,⟨⟨Z941,(R Z5061 u78 78),Z941,Z941⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5996,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),Z7569,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1159,Z5203,Z1159,Z1159⟩,⟨Z2041,Z6849,Z2041,Z2041⟩,Z2816⟩,⟨⟨(R u8 (R u6 Z365 6) 8),(R (R Z4392 u87 87) u102 102),(R u8 (R u6 Z365 6) 8),(R u8 (R u6 Z365 6) 8)⟩,⟨Z1385,Z5399,Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z7229,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u109 Z659 109),(R Z4916 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z5717 u102 102),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7414,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3378⟩,⟨⟨Z993,(R Z5081 u78 78),Z993,Z993⟩,⟨Z1781,Z6304,Z1781,Z1781⟩,⟨Z2628,(R Z7644 u92 92),Z2628,Z2628⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1218 8),Z5263,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2060,Z7073,Z2060,Z2060⟩,(R u64 Z2848 64)⟩,⟨⟨Z489,Z4532,Z489,Z489⟩,⟨(R u26 Z1417 26),(R Z5539 u87 87),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2248 43),Z7261,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z758,(R Z4967 u87 87),Z758,Z758⟩,⟨Z1589,Z5756,Z1589,Z1589⟩,⟨(R u113 Z2508 113),Z7442,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩,⟨⟨Z1009,(R Z5128 u78 78),Z1009,Z1009⟩,⟨Z1858,Z6664,Z1858,Z1858⟩,⟨Z2665,Z7679,Z2665,Z2665⟩,Z3707⟩⟩,⟨⟨⟨Z191,(R (R Z4158 u78 78) u102 102),Z191,Z191⟩,⟨(R Z1302 u90 90),(R Z5289 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2100 u72 72),(R Z7132 u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2873⟩,⟨⟨(R u107 Z548 107),Z4576,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,(R Z5566 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2299 45),(R Z7339 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z830,(R Z5013 u102 102),Z830,Z830⟩,⟨(R u64 Z1632 64),(R Z5793 u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2526 49),Z7492,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3512⟩,⟨⟨(R Z1041 u92 92),(R Z5148 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1885,(R (R Z6769 u16 16) u92 92),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z7735 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R Z1144 u70 70) 86),(R Z5175 u78 78),(R u86 (R Z1144 u70 70) 86),(R u86 (R Z1144 u70 70) 86)⟩,⟨(R Z2017 u47 47),Z6820,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u126 (R u86 Z2769 86) 126),Z7788,(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4240,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1325 26),Z5376,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2213 43),(R Z7184 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u26 Z2966 26)⟩,⟨⟨Z613,Z4700,Z613,Z613⟩,⟨Z1516,(R Z5681 u102 102),Z1516,Z1516⟩,⟨(R u109 Z2327 109),(R Z7388 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3317⟩,⟨⟨Z960,(R (R Z5065 u78 78) u102 102),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6140,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7592 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3888,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1163,(R Z5224 u87 87),Z1163,Z1163⟩,⟨Z2047,Z6853,Z2047,Z2047⟩,(R Z2836 u87 87)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4480,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1401,Z5412,Z1401,Z1401⟩,⟨(R u107 Z2235 107),Z7240,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z665 u78 78),Z4927,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u63 Z1576 63),Z5722,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7425,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3432⟩,⟨⟨Z997,(R Z5085 u78 78),Z997,Z997⟩,⟨Z1807,(R Z6364 u92 92),Z1807,Z1807⟩,⟨Z2648,(R Z7650 u92 92),Z2648,Z2648⟩,Z3652⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4126 u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u86 Z1238 86),Z5270,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u8 Z2065 8),Z7098,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2852⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4539,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1423,(R Z5547 u87 87),Z1423,Z1423⟩,⟨(R u43 Z2252 43),(R (R Z7297 u16 16) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3105⟩,⟨⟨Z773,(R Z4975 u87 87),Z773,Z773⟩,⟨Z1599,(R Z5763 u102 102),Z1599,Z1599⟩,⟨(R u113 Z2513 113),(R Z7448 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3467⟩,⟨⟨Z1019,(R Z5132 u78 78),Z1019,Z1019⟩,⟨Z1866,Z6740,Z1866,Z1866⟩,⟨Z2671,(R Z7691 u92 92),Z2671,Z2671⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4168 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1309 26),(R Z5330 u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7140,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2882⟩,⟨⟨(R u107 Z557 107),Z4596,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1488,(R Z5573 u87 87),Z1488,Z1488⟩,⟨(R u45 Z2308 45),(R Z7345 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1640 64),(R Z5819 u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2530 49),(R Z7512 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3525⟩,⟨⟨(R Z1065 u22 22),(R Z5152 u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1889,Z6779,Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z7739 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1122 86),(R Z5159 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1949,Z6788,Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z7772,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4178 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1314 26),(R Z5337 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2176,Z7160,Z2176,Z2176⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z586 u16 16),(R Z4624 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1495,Z5653,Z1495,Z1495⟩,⟨(R u109 Z2313 109),(R (R Z7356 u16 16) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z883,(R Z5031 u102 102),Z883,Z883⟩,⟨Z1659,(R Z5828 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2551 113),Z7531,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1150,(R Z5184 u78 78),Z1150,Z1150⟩,⟨Z2025,Z6837,Z2025,Z2025⟩,⟨Z2787,Z7843,Z2787,Z2787⟩⟩,⟨⟨(R Z352 u87 87),Z4294,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,Z5384,Z1360,Z1360⟩,⟨(R u43 Z2223 43),Z7193,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2986⟩,⟨⟨Z618,(R Z4909 u78 78),Z618,Z618⟩,⟨(R u26 Z1525 26),Z5708,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u45 Z2333 45),(R Z7401 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3326⟩,⟨⟨(R Z985 u87 87),(R Z5070 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1754,(R Z6194 u92 92),Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z7602,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4066 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,Z5247,Z1168,Z1168⟩,⟨Z2052,Z6871,Z2052,Z2052⟩,Z2841⟩,⟨⟨(R u65 Z449 65),Z4500,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1409 u92 92),(R Z5526 u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2241 107),(R Z7248 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3067⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4940,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1582 63),(R Z5729 u102 102),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R Z2486 u128 128),Z7435,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3439⟩,⟨⟨Z1002,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1002,Z1002⟩,⟨(R u107 Z1830 107),Z6476,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2653,Z7656,Z2653,Z2653⟩,Z3670⟩⟩,⟨⟨⟨Z176,(R Z4144 u78 78),Z176,Z176⟩,⟨Z1254,Z5278,Z1254,Z1254⟩,⟨Z2081,Z7112,Z2081,Z2081⟩,(R u64 Z2857 64)⟩,⟨⟨(R u43 Z519 43),(R Z4558 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1428 26),(R Z5554 u87 87),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2273 107),(R Z7305 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z813,Z4998,Z813,Z813⟩,⟨(R (R Z1620 u87 87) u127 127),Z5779,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2518 113),Z7455,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩,⟨⟨Z1028,(R Z5139 u78 78),Z1028,Z1028⟩,⟨Z1876,(R Z6754 u92 92),Z1876,Z1876⟩,⟨Z2676,Z7702,Z2676,Z2676⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1128 86),(R (R Z5165 u78 78) u102 102),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u6 Z1956 6),Z6798,(R u6 Z1956 6),(R u6 Z1956 6)⟩,⟨Z2734,Z7777,Z2734,Z2734⟩⟩,⟨⟨(R u8 (R u6 Z262 6) 8),Z4208,(R u8 (R u6 Z262 6) 8),(R u8 (R u6 Z262 6) 8)⟩,⟨(R u26 Z1318 26),Z5363,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2200,(R Z7176 u16 16),Z2200,Z2200⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z590 u16 16),(R Z4636 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1506,Z5666,Z1506,Z1506⟩,⟨(R u109 Z2317 109),(R Z7364 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u86 Z928 86),Z5047,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5962,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),Z7535,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,Z5198,Z1155,Z1155⟩,⟨Z2032,(R Z6843 u92 92),Z2032,Z2032⟩,(R u63 Z2801 63)⟩,⟨⟨(R u8 Z359 8),Z4300,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1382,(R Z5392 u102 102),Z1382,Z1382⟩,⟨(R u107 Z2227 107),Z7206,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u45 Z628 45),(R (R Z4913 u78 78) u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u126 Z1549 126),Z5712,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2356 109),Z7406,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3357⟩,⟨⟨Z990,(R Z5078 u78 78),Z990,Z990⟩,⟨(R Z1778 u102 102),(R (R Z6253 u16 16) u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2616 113),Z7640,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4092 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1207 8),Z5253,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2056 8),(R (R Z7058 u16 16) u92 92),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u64 Z2845 64)⟩,⟨⟨Z472,Z4518,Z472,Z472⟩,⟨(R u26 Z1414 26),(R (R Z5534 u87 87) u102 102),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2245 43),Z7257,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3092⟩,⟨⟨Z752,Z4947,Z752,Z752⟩,⟨Z1586,Z5747,Z1586,Z1586⟩,⟨(R u49 Z2505 49),Z7439,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩,⟨⟨Z1006,(R (R Z5111 u78 78) u87 87),Z1006,Z1006⟩,⟨Z1850,Z6584,Z1850,Z1850⟩,⟨Z2662,Z7675,Z2662,Z2662⟩,Z3683⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4152 u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1292,(R Z5286 u102 102),Z1292,Z1292⟩,⟨(R (R Z2097 u72 72) u102 102),Z7126,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2863⟩,⟨⟨(R u107 Z542 107),Z4570,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1433,(R (R Z5561 u87 87) u102 102),Z1433,Z1433⟩,⟨(R u107 Z2277 107),(R Z7323 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z826 u78 78),Z5008,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5790 u102 102),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2523 49),Z7459,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩,⟨⟨(R Z1037 u92 92),(R Z5143 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1881,Z6759,Z1881,Z1881⟩,⟨Z2680,Z7728,Z2680,Z2680⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1139 86),(R (R Z5169 u78 78) u102 102),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1996,Z6809,Z1996,Z1996⟩,⟨(R (R Z2759 u22 22) u62 62),Z7783,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u8 Z309 8),Z4234,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1322 26),Z5369,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2204,(R Z7180 u16 16),Z2204,Z2204⟩,Z2946⟩,⟨⟨Z602,Z4680,Z602,Z602⟩,⟨Z1513,Z5673,Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R Z7368 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3283 64)⟩,⟨⟨Z957,(R Z5062 u78 78),Z957,Z957⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6006,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2575,(R Z7578 u92 92),Z2575,Z2575⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z5204,Z1160,Z1160⟩,⟨Z2043,Z6850,Z2043,Z2043⟩,Z2819⟩,⟨⟨(R u8 (R u6 Z366 6) 8),(R Z4400 u87 87),(R u8 (R u6 Z366 6) 8),(R u8 (R u6 Z366 6) 8)⟩,⟨Z1397,Z5404,Z1397,Z1397⟩,⟨(R u107 Z2232 107),Z7231,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u109 Z660 109),(R Z4917 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,Z5718,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7421,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3392⟩,⟨⟨Z994,(R Z5082 u78 78),Z994,Z994⟩,⟨(R Z1782 u102 102),(R Z6312 u92 92),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2645,(R Z7646 u92 92),Z2645,Z2645⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1220 8),Z5264,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2061,(R Z7085 u92 92),Z2061,Z2061⟩,(R u64 Z2849 64)⟩,⟨⟨Z500,Z4534,Z500,Z500⟩,⟨Z1418,(R (R Z5543 u87 87) u102 102),Z1418,Z1418⟩,⟨(R u43 Z2249 43),Z7263,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3102 u92 92)⟩,⟨⟨Z764,(R (R Z4971 u87 87) u102 102),Z764,Z764⟩,⟨(R u63 Z1590 63),Z5757,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2509 113),(R Z7444 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨Z1015,(R Z5129 u78 78),Z1015,Z1015⟩,⟨Z1859,Z6731,Z1859,Z1859⟩,⟨Z2668,Z7682,Z2668,Z2668⟩,Z3708⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4160 u78 78) u102 102),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1304 u90 90),Z5307,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2101 u72 72) u102 102),Z7137,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,Z2876⟩,⟨⟨(R u107 Z551 107),Z4578,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,(R Z5568 u87 87),Z1471,Z1471⟩,⟨(R u45 Z2300 45),(R Z7340 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5015,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1634 64),Z5798,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2527 49),(R Z7502 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3517⟩,⟨⟨Z1042,(R (R Z5149 u78 78) u102 102),Z1042,Z1042⟩,⟨Z1886,(R Z6770 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2693 49),(R Z7736 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 (R Z1145 u70 70) 86),(R Z5178 u78 78),(R u86 (R Z1145 u70 70) 86),(R u86 (R Z1145 u70 70) 86)⟩,⟨(R Z2018 u47 47),Z6823,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u126 Z2771 126),Z7791,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z348 u72 72),Z4244,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1326 26),Z5377,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2214 43),(R Z7186 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z2973 126)⟩,⟨⟨(R Z614 u92 92),Z4712,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1517,(R Z5682 u102 102),Z1517,Z1517⟩,⟨(R u109 Z2328 109),(R Z7389 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3318⟩,⟨⟨Z971,(R Z5066 u78 78),Z971,Z971⟩,⟨Z1731,Z6148,Z1731,Z1731⟩,⟨(R u49 Z2591 49),(R Z7595 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3593⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3889,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1164,(R Z5225 u87 87),Z1164,Z1164⟩,⟨Z2048,Z6857,Z2048,Z2048⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R u65 Z434 65),(R Z4484 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R Z5521 u87 87),Z1403,Z1403⟩,⟨(R u107 Z2236 107),Z7242,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u6 Z688 6),Z4928,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1577,(R Z5725 u102 102),Z1577,Z1577⟩,⟨Z2476,Z7429,Z2476,Z2476⟩,Z3433⟩,⟨⟨Z998,(R (R Z5103 u78 78) u87 87),Z998,Z998⟩,⟨(R u107 Z1815 107),Z6428,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2649,Z7652,Z2649,Z2649⟩,Z3653⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4128 u78 78),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u86 Z1240 86),Z5271,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u8 Z2067 8),Z7101,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2853⟩,⟨⟨(R Z509 u90 90),Z4540,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1424 26),(R Z5548 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2269 107),(R Z7298 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z775,(R Z4976 u87 87),Z775,Z775⟩,⟨Z1601,(R Z5764 u102 102),Z1601,Z1601⟩,⟨(R u113 Z2514 113),(R Z7450 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩,⟨⟨Z1021,(R Z5133 u78 78),Z1021,Z1021⟩,⟨Z1869,Z6742,Z1869,Z1869⟩,⟨Z2672,(R Z7693 u92 92),Z2672,Z2672⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4170 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1310 26),(R (R Z5332 u87 87) u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7141,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2885⟩,⟨⟨(R u107 Z558 107),Z4600,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1489,(R Z5574 u87 87),Z1489,Z1489⟩,⟨(R u45 Z2309 45),(R Z7347 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5023,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1643 64),(R Z5820 u102 102),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2531 49),Z7514,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3540⟩,⟨⟨(R Z1067 u22 22),(R Z5153 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u45 Z1892 45),Z6782,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R Z7757 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26428 ok26428)
